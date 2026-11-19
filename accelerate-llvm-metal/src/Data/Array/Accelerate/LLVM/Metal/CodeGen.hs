{-# LANGUAGE GADTs #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TupleSections #-}

module Data.Array.Accelerate.LLVM.Metal.CodeGen
  ( MetalCode(..)
  , codegen
  ) where

import Data.Type.Equality ((:~:)(Refl))

import qualified Data.Array.Accelerate.AST.Environment as Env
import Data.Array.Accelerate.LLVM.Metal.Foreign
import Data.Array.Accelerate.AST.Idx (Idx)
import Data.Array.Accelerate.AST.LeftHandSide (Exists (..), flattenTupR)
import Data.Array.Accelerate.AST.Partitioned
import Data.Array.Accelerate.Representation.Type (TupR(..), TupleIdx (..))

import Data.Array.Accelerate.LLVM.Metal.Operation (MetalOp(..))
import Data.Array.Accelerate.Error (internalError)

import qualified Data.ByteString.Short.Char8 as SBS
import Data.Array.Accelerate.LLVM.CodeGen.Cluster (OpCodeGen, genSequential, opCodeGens, ParLoopCodeGen (..), GPULoopAnalysis (..), parCodeGens, parCodeGenHasMultipleTileLoops, parCodeGenMemory, parCodeGenInitMemory, genParallel, ParTileLoops (..), ParTileLoop (..), parCodeGenFinish)
import Data.Array.Accelerate.LLVM.CodeGen.Default (defaultCodeGenPermuteUnique, defaultCodeGenFold, defaultCodeGenFold1, defaultCodeGenScan1, defaultCodeGenScan', defaultCodeGenScan, defaultCodeGenBackpermute, defaultCodeGenMap, defaultCodeGenGenerate, defaultCodeGenPermute, FoldScanCodeGen (..), ParCodeGenFoldCommutative, ParCodeGenChainedScan, ScanInclusiveness (..), foldCommKernelMemory, foldCommInit, foldCommFinishThread, defaultParCodeGenFold1, defaultParCodeGenFold, defaultParCodeGenScan, defaultParCodeGenScan', defaultParCodeGenScan1)
import Data.Array.Accelerate.LLVM.CodeGen.IR

import qualified LLVM.AST.Type.Function as LLVM
import Data.Array.Accelerate.LLVM.CodeGen.Environment
import Data.Array.Accelerate.LLVM.CodeGen.Monad
import LLVM.AST.Type.Representation
import LLVM.AST.Type.Module
import Data.Array.Accelerate.LLVM.CodeGen.Exp
import qualified Data.Array.Accelerate.LLVM.CodeGen.Arithmetic as A
import Data.Array.Accelerate.LLVM.CodeGen.Constant
import Data.Array.Accelerate.LLVM.CodeGen.Base
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Base
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Loop
import LLVM.AST.Type.Operand
import LLVM.AST.Type.Metadata (MetadataNodeID, Metadata (..), MetadataNode (..))
import LLVM.AST.Type.Constant (Constant(ScalarConstant))
import LLVM.AST.Type.Downcast
import Data.Array.Accelerate.LLVM.CodeGen.Sugar
import Data.String
import LLVM.AST.Type.Instruction
import LLVM.AST.Type.Instruction.Volatile
import Data.Array.Accelerate.Representation.Shape (shapeRFromRank, rank)
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Permute
import Data.Array.Accelerate.LLVM.CodeGen.Array (tupleArrayGep, tupleAlloca, tupleStore, tupleLoad, tuplePtrs)
import Data.Array.Accelerate.LLVM.CodeGen.Loop (tileRange)
import Control.Monad
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Simd (simdgroupBarrier, threadGroupBarrier)
import LLVM.AST.Type.Instruction.Atomic
import qualified LLVM.AST.Type.Instruction.RMW as RMW
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Fold

data MetalCode env = MetalCode
  { metalCodeElements :: ![Idx env Int]
  , metalCodeElementsPerThread :: Int
  , metalCodeKernelMemory :: Int  -- The size of the kernel data, shared by all threads working on this kernel.
  , metalCodeInit :: Maybe (Module (KernelType env))
  , metalCodeWork :: Module (KernelType env)
  , metalCodeSkipEmpty :: Bool -- ^ Whether the kernel may be skipped if the input is empty
  }

codegen :: forall env args.
           String
        -> Env AccessGroundR env
        -> Clustered MetalOp args
        -> Args env args
        -> LLVM Metal (MetalCode env)
codegen name env cluster args
  | Refl <- marshalFunResultUnit env = if
    independentLoopDepth == 0 && loopDepth /= 0
    -- Parallelise over the first dimension using parallel folds or scans
    then codegenDim1 name env flat
    else codegenIndependent name env flat independentLoopDepth
  where
    flat = toFlatClustered cluster args
    independentLoopDepth = flatClusterIndependentLoopDepth flat
    loopDepth = flatClusterLoopDepth flat

codegenIndependent
  :: forall env.
     LLVM.Result (MarshalFun env) ~ ()
  => String
  -> Env AccessGroundR env
  -> FlatCluster MetalOp env
  -> Int
  -> LLVM Metal (MetalCode env)
codegenIndependent name env flatCluster parallelDepth
  | FlatCluster shr idxLHS sizes dirs localR localLHS flatOps <- flatCluster
  , Exists parallelShr <- shapeRFromRank parallelDepth
  , (gamma, makeKernel') <- makeKernel name env = do
    kernelWork <- makeKernel' "" $ do
      let (envs, loops) = initEnv gamma shr idxLHS sizes dirs localR localLHS
          parSizes = parallelIterSize parallelShr loops
      parSize <- shapeSize parallelShr parSizes
      tpig <- threadPosInGrid
      linearIdx <- A.fromIntegral TypeWord32 numType tpig

      A.when (A.lt singleType linearIdx parSize) $ do
        idx <- indexOfInt parallelShr parSizes linearIdx
        let envs' = envs
             { envsLoopDepth = parallelDepth
             , envsIdx =
                 foldr (uncurry Env.partialUpdate) (envsIdx envs)
                 $ zip (shapeOperandsToList parallelShr idx) (map (\(i, _, _) -> i) loops)
             , envsIsFirst = OP_Bool $ boolean False
             , envsDescending = False
             }
        genSequential envs' (drop parallelDepth loops) $ opCodeGens opCodeGen flatOps

      return_

    return $ MetalCode
      (take parallelDepth $ map sizeVar $ flattenTupR sizes)
      1 -- Each thread handles one element
      0 -- We don't need kernel memory here
      Nothing -- No need to initialize kernel memory
      kernelWork
      True

sizeVar :: Exists (Var GroundR env) -> Idx env Int
sizeVar (Exists (Var (GroundRscalar (SingleScalarType (NumSingleType (IntegralNumType TypeInt)))) idx))
  = idx
sizeVar _ = internalError "Expected Int variable"

-- Generates code for a Metal module.
makeKernel
  :: LLVM.Result (MarshalFun env) ~ ()
  => String
  -> Env AccessGroundR env
  -> (Gamma env, String -> CodeGen Metal () -> LLVM Metal (Module (KernelType env)))
makeKernel name env =
  let (envType, extractEnv, gamma) = bindMetalEnvFromStruct env in
  ( gamma
  , \postfix body ->
    snd <$> codeGenKernel
      (name ++ postfix)
      ( LLVM.Lam (PtrPrimType envType (AddrSpace 2)) "env"
      . LLVM.Lam (PtrPrimType (primType @Word32) (AddrSpace 1)) "locks_array"
      . LLVM.Lam (PtrPrimType (primType @Word8)  (AddrSpace 1)) "kernel_data"
      . LLVM.Lam primType "tpig"
      . LLVM.Lam primType "tidxitg"
      . LLVM.Lam primType "smdgidxitg"
      . LLVM.Lam primType "tpsmdg"
      . LLVM.Lam primType "tptg"
      . LLVM.Lam primType "tpg"
      . LLVM.Lam primType "smdgptg"
      . LLVM.Lam primType "threadgroups_per_grid"
      )
      (do typedef "Env" (downcast (skipTypeAlias envType)) >> extractEnv >> body)
      (descFuncAttributes env envType)
  )

metalFieldType :: AccessGroundR t -> PrimType (MarshalStorageArg t)
metalFieldType (AccessGroundRscalar tp)
  | Refl <- marshalScalarArg tp = bufferEltR tp
metalFieldType (AccessGroundRbuffer _ tp) = PtrPrimType (bufferEltR tp) (AddrSpace 1)

metalEnvFields :: Env AccessGroundR env -> TupR PrimType (MarshalEnv env)
metalEnvFields Empty = TupRunit
metalEnvFields (Push env arg) = TupRpair (metalEnvFields env) (TupRsingle (metalFieldType arg))

-- TODO: it is maybe not such a good idea to replace the bindEnvFromStruct call
-- with a purpose built bindMetalEnvFromStruct for scalability purposes
bindMetalEnvFromStruct
  :: forall env. Env AccessGroundR env
  -> (PrimType (Struct (MarshalEnv env)), CodeGen Metal (), Gamma env)
bindMetalEnvFromStruct e =
  let (gen, gamma, _, bfrcnt) = go id e
  in (envTp, do declareAliasScopes bfrcnt >> gen, gamma)
  where
    envTp = NamedPrimType "Env" $ StructPrimType False $ metalEnvFields e
    operandEnv = LocalReference (PrimType (PtrPrimType envTp (AddrSpace 2))) "env"
    go :: forall env'.
          (forall t.
            TupleIdx (MarshalEnv env') t
            -> TupleIdx (MarshalEnv env) t)
       -> Env AccessGroundR env'
       -> (CodeGen Metal () -- Gets names of scopes as argument
          , Gamma env'
          , Int -- Next fresh scalar variable index
          , Int -- Next fresh buffer variable index
          )
    go _ Empty = (return (), Empty, 0, 0)
    go toTupleIdx (Push env (AccessGroundRscalar tp))
      | Refl <- marshalScalarArg tp =
        ( do
            cg
            instr_ $ downcast $
              namePtr := GetElementPtr (gepStruct (bufferEltR tp) operandEnv $ toTupleIdx $ TupleIdxRight TupleIdxSelf)
            let (operandPtr', align) = ptrAsUnalignedVecPtr tp operandPtr
            instr_ $ downcast $
              name := Load NonVolatile operandPtr' align
        , gamma `Push` GroundOperandParam operand
        , sclrcnt + 1
        , bfrcnt
        )
      where
        (cg, gamma, sclrcnt, bfrcnt) = go (toTupleIdx . TupleIdxLeft) env
        operand    = LocalReference (PrimType $ ScalarPrimType tp) name
        operandPtr = LocalReference (PrimType $ PtrPrimType (bufferEltR tp) (AddrSpace 2)) namePtr
        name = fromString $ "param." ++ show sclrcnt
        namePtr = fromString $ "param." ++ show sclrcnt ++ ".ptr"

    go toTupleIdx (Push env (AccessGroundRbuffer m (tp :: ScalarType t))) =
      ( do
        cg
        instr_ (downcast $
          namePtr := GetElementPtr (gepStruct ptrTp operandEnv $ toTupleIdx $ TupleIdxRight TupleIdxSelf)
          )
        instr_ (downcast $ name := Load NonVolatile operandPtr Nothing)
      , gamma `Push` GroundOperandBuffer irBuffer
      , sclrcnt
      , bfrcnt + 1
      )
      where
        (cg, gamma, sclrcnt, bfrcnt) = go (toTupleIdx . TupleIdxLeft) env
        ptrTp = PtrPrimType (bufferEltR tp) (AddrSpace 1)
        operand = LocalReference (PrimType ptrTp) name
        operandPtr = LocalReference (PrimType $ PtrPrimType ptrTp (AddrSpace 2)) namePtr
        prefix = case m of
          In  -> "in."
          Out -> "out."
          Mut -> "mut."
        name = fromString $ prefix ++ show bfrcnt
        namePtr = fromString $ prefix ++ show bfrcnt ++ ".ptr"

        bfrcnt' = case m of
          In -> bfrcnt
          _  -> bfrcnt + 1

        alias = case m of
          In -> Just (3, 4)
          _  -> Just (3 * bfrcnt' + 6, 3 * bfrcnt' + 7)

        irBuffer = IRBuffer operand (AddrSpace 1) NonVolatile IRBufferScopeArray alias

descFuncAttributes ::Env AccessGroundR env -> PrimType (Struct (MarshalEnv env)) -> CodeGen Metal [MetadataNodeID]
descFuncAttributes env envTp = do
    innerBuff <- buildInnerArgBuff env

    let (sz, al) = primSizeAlignment envTp

    env <- addMetadata $ const $ map Just
      [ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 0
      , MetadataStringOperand "air.indirect_buffer"
      , MetadataStringOperand "air.buffer_size"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral sz
      , MetadataStringOperand "air.location_index"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 0
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
      , MetadataStringOperand "air.read"
      , MetadataStringOperand "air.address_space"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 2
      , MetadataStringOperand "air.struct_type_info"
      , MetadataNodeOperand $ MetadataNodeReference innerBuff
      , MetadataStringOperand "air.arg_type_size"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral sz
      , MetadataStringOperand "air.arg_type_align_size"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral al
      , MetadataStringOperand "air.arg_type_name"
      , MetadataStringOperand "Env"
      , MetadataStringOperand "air.arg_name"
      , MetadataStringOperand "env"
      ]

    locksArray <- addMetadata $ const $ map Just
      [ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
      , MetadataStringOperand "air.buffer"
      , MetadataStringOperand "air.location_index"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
      , MetadataStringOperand "air.read_write"
      , MetadataStringOperand "air.address_space"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
      , MetadataStringOperand "air.arg_type_size"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 4
      , MetadataStringOperand "air.arg_type_align_size"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 4
      , MetadataStringOperand "air.arg_type_name"
      , MetadataStringOperand "uint"
      , MetadataStringOperand "air.arg_name"
      , MetadataStringOperand "locks_array"
      ]

    memoryArray <- addMetadata $ const $ map Just
      [ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 2
      , MetadataStringOperand "air.buffer"
      , MetadataStringOperand "air.location_index"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 2
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
      , MetadataStringOperand "air.read_write"
      , MetadataStringOperand "air.address_space"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
      , MetadataStringOperand "air.arg_type_size"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
      , MetadataStringOperand "air.arg_type_align_size"
      , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
      , MetadataStringOperand "air.arg_type_name"
      , MetadataStringOperand "uchar"
      , MetadataStringOperand "air.arg_name"
      , MetadataStringOperand "kernel_data"
      ]

    -- For the explanation of these Kernel Function Input Attributes see
    -- Section 5.2.3.6. of the MSL Language Specs
    -- TODO: It could be possible that adding these attributes for each kernel introduces an overhead
    -- TODO: Change names to be more readable
    -- I do not think this is likely, but may be worth checking.
    -- This can be mitigated by checking if a kernel is instantiated which needs any of these attributes

    -- !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tpig"}
    tpig <- addMetadata $ const
      [ Just $ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 3
      , Just $ MetadataStringOperand "air.thread_position_in_grid"
      , Just $ MetadataStringOperand "air.arg_type_name"
      , Just $ MetadataStringOperand "uint"
      , Just $ MetadataStringOperand "air.arg_name"
      , Just $ MetadataStringOperand "tpig"
      ]

    -- !{i32 3, !"air.thread_index_in_simdgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"tidxitg"}
    tidxitg <- addMetadata $ const
      [ Just $ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 4
      , Just $ MetadataStringOperand "air.thread_index_in_simdgroup"
      , Just $ MetadataStringOperand "air.arg_type_name"
      , Just $ MetadataStringOperand "uint"
      , Just $ MetadataStringOperand "air.arg_name"
      , Just $ MetadataStringOperand "tidxitg"
      ]
    -- !{i32 4, !"air.simdgroup_index_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"smdgidxitg"}
    smdgidxitg <- addMetadata $ const
      [ Just $ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 5
      , Just $ MetadataStringOperand "air.simdgroup_index_in_threadgroup"
      , Just $ MetadataStringOperand "air.arg_type_name"
      , Just $ MetadataStringOperand "uint"
      , Just $ MetadataStringOperand "air.arg_name"
      , Just $ MetadataStringOperand "smdgidxitg"
      ]
    -- !16 = !{i32 5, !"air.threads_per_simdgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"tpsmdg"}
    tpsmdg <- addMetadata $ const
      [ Just $ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 6
      , Just $ MetadataStringOperand "air.threads_per_simdgroup"
      , Just $ MetadataStringOperand "air.arg_type_name"
      , Just $ MetadataStringOperand "uint"
      , Just $ MetadataStringOperand "air.arg_name"
      , Just $ MetadataStringOperand "tpsmdg"
      ]

    -- !{i32 6, !"air.threads_per_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"tptg"}
    tptg <- addMetadata $ const
      [ Just $ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 7
      , Just $ MetadataStringOperand "air.threads_per_threadgroup"
      , Just $ MetadataStringOperand "air.arg_type_name"
      , Just $ MetadataStringOperand "uint"
      , Just $ MetadataStringOperand "air.arg_name"
      , Just $ MetadataStringOperand "tptg"
      ]

    -- !{i32 6, !"air.threads_per_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tpg"}
    tpg <- addMetadata $ const
      [ Just $ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 8
      , Just $ MetadataStringOperand "air.threads_per_grid"
      , Just $ MetadataStringOperand "air.arg_type_name"
      , Just $ MetadataStringOperand "uint"
      , Just $ MetadataStringOperand "air.arg_name"
      , Just $ MetadataStringOperand "tpg"
      ]

    -- !{i32 7, !"air.simdgroups_per_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"smdgptg"}
    smdgptg <- addMetadata $ const
      [ Just $ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 9
      , Just $ MetadataStringOperand "air.simdgroups_per_threadgroup"
      , Just $ MetadataStringOperand "air.arg_type_name"
      , Just $ MetadataStringOperand "uint"
      , Just $ MetadataStringOperand "air.arg_name"
      , Just $ MetadataStringOperand "smdgptg"
      ]

    -- !{i32 7, !"air.simdgroups_per_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"threadgroups_per_grid"}
    threadgroups_per_grid <- addMetadata $ const
      [ Just $ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 10
      , Just $ MetadataStringOperand "air.threadgroups_per_grid"
      , Just $ MetadataStringOperand "air.arg_type_name"
      , Just $ MetadataStringOperand "uint"
      , Just $ MetadataStringOperand "air.arg_name"
      , Just $ MetadataStringOperand "threadgroups_per_grid"
      ]

    pure [env, locksArray, memoryArray, tpig, tidxitg, smdgidxitg, tpsmdg, tptg, tpg, smdgptg, threadgroups_per_grid]

buildInnerArgBuff :: Env AccessGroundR env -> CodeGen Metal MetadataNodeID
buildInnerArgBuff env = do
  (_, _, _, fields) <- buildEnvDesc env
  addMetadata $ const $ map Just fields

metalStorageElementLayout :: ScalarType t -> (Int, Int)
metalStorageElementLayout (VectorScalarType (VectorType _ s)) = primSizeAlignment (bufferEltR (SingleScalarType s))
metalStorageElementLayout t = primSizeAlignment (bufferEltR t)

buildEnvDesc :: Env AccessGroundR env -> CodeGen Metal (Int, Int, Int, [Metadata])
buildEnvDesc Empty = pure (0, 0, 0, [])
buildEnvDesc (Push env arg@(AccessGroundRscalar t)) = do
  (n, locIdx, cursor, r) <- buildEnvDesc env
  let (sz, al) = primSizeAlignment (metalFieldType arg)
      (elementSz, _) = metalStorageElementLayout t
      offset   = makeAligned cursor al
      arrayLength = case t of
        (VectorScalarType (VectorType l _)) -> l
        _ -> 0 :: Int
      locIdx' = if arrayLength == 0 then locIdx + 1 else locIdx + arrayLength

  d <- addMetadata $ const $ map Just
    [ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral n
    , MetadataStringOperand "air.indirect_constant"
    , MetadataStringOperand "air.location_index"
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral locIdx
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
    , MetadataStringOperand "air.arg_type_name"
    , MetadataStringOperand $ SBS.pack $ metalTypeName t
    , MetadataStringOperand "air.arg_name"
    , MetadataStringOperand $ SBS.pack $ "field" ++ show n
    ]
  pure (n + 1, locIdx', offset + sz,
    r ++
    [ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral offset
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral elementSz
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral arrayLength
    , MetadataStringOperand $ SBS.pack $ metalTypeName t
    , MetadataStringOperand $ SBS.pack $ "field" ++ show n
    , MetadataStringOperand "air.indirect_argument"
    , MetadataNodeOperand $ MetadataNodeReference d
    ])
buildEnvDesc (Push env arg@(AccessGroundRbuffer m t)) = do
  (n, locIdx, cursor, r) <- buildEnvDesc env

  let (sz, al)   = primSizeAlignment (metalFieldType arg)
      offset     = makeAligned cursor al
      (sz', al') = metalStorageElementLayout t

  d <- addMetadata $ const $ map Just
    [ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral n
    , MetadataStringOperand "air.buffer"
    , MetadataStringOperand "air.location_index"
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral locIdx
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
    , MetadataStringOperand $
        case m of
          In -> "air.read"
          Out  -> "air.write"
          Mut  -> "air.read_write"
    , MetadataStringOperand "air.address_space"
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 1
    , MetadataStringOperand "air.arg_type_size"
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral sz'
    , MetadataStringOperand "air.arg_type_align_size"
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral al'
    , MetadataStringOperand "air.arg_type_name"
    , MetadataStringOperand $ SBS.pack $ metalTypeName t
    , MetadataStringOperand "air.arg_name"
    , MetadataStringOperand $ SBS.pack $ "field" ++ show n
    ]
  pure (n + 1, locIdx + 1, offset + sz,
    r ++
    [ MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral offset
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 $ fromIntegral sz
    , MetadataConstantOperand $ ScalarConstant scalarTypeInt32 0
    , MetadataStringOperand $ SBS.pack $ metalTypeName t
    , MetadataStringOperand $ SBS.pack $ "field" ++ show n
    , MetadataStringOperand "air.indirect_argument"
    , MetadataNodeOperand $ MetadataNodeReference d
    ])

opCodeGen
  :: FlatOp MetalOp env idxEnv
  -> (LoopDepth, OpCodeGen Metal MetalOp env idxEnv)
opCodeGen flatOp@(FlatOp op args idxArgs) = case op of
  MetalGenerate -> defaultCodeGenGenerate args idxArgs
  MetalMap -> defaultCodeGenMap args idxArgs
  MetalBackpermute -> defaultCodeGenBackpermute args idxArgs
  MetalPermute' -> defaultCodeGenPermuteUnique args idxArgs
  MetalFold -> defaultCodeGenFold flatOp args idxArgs
  MetalFold1 -> defaultCodeGenFold1 flatOp args idxArgs
  MetalScan1 dir -> defaultCodeGenScan1 dir flatOp args idxArgs
  MetalScan' dir -> defaultCodeGenScan' dir flatOp args idxArgs
  MetalScan dir -> defaultCodeGenScan dir flatOp args idxArgs
  MetalPermute -> defaultCodeGenPermute lockArraySize atomically args idxArgs

-- Helper function for converting types to metal accepted names
-- See Chapter on Data Types in the language specs:
-- https://developer.apple.com/metal/Metal-Shading-Language-Specification.pdf
metalTypeName :: ScalarType t -> String
metalTypeName (SingleScalarType (NumSingleType (IntegralNumType t))) = case t of
  TypeInt     -> "long"
  TypeInt8    -> "char"
  TypeInt16   -> "short"
  TypeInt32   -> "int"
  TypeInt64   -> "long"
  TypeWord    -> "ulong"
  TypeWord8   -> "uchar"
  TypeWord16  -> "ushort"
  TypeWord32  -> "uint"
  TypeWord64  -> "ulong"
metalTypeName (SingleScalarType (NumSingleType (FloatingNumType t))) = case t of
  TypeHalf   -> "half"
  TypeFloat  -> "float"
  TypeDouble -> internalError "Double not supported on Metal"
metalTypeName (VectorScalarType (VectorType _ t)) = metalTypeName (SingleScalarType t)

codegenDim1
  :: forall env.
     LLVM.Result (MarshalFun env) ~ ()
  => String
  -> Env AccessGroundR env
  -> FlatCluster MetalOp env
  -> LLVM Metal (MetalCode env)
codegenDim1 name env flatCluster
  | FlatCluster shr idxLHS sizes dirs localR localLHS flatOps <- flatCluster
  -- Prepare environment
  , (gamma, makeKernel') <- makeKernel name env
  , (envs, loops) <- initEnv gamma shr idxLHS sizes dirs localR localLHS
  -- Get a list of loops
  , ((idxVar, direction, size), loops') <- case loops of
    [] -> internalError "Expected at least one loop since rank shr /= 0"
    (l:ls) -> (l, ls)
  -- Get the code of the individual operations in this kernel
  , Just (Exists parCodes) <- parCodeGens (parCodeGen $ isDescending direction) 0 $ opCodeGens opCodeGen flatOps
  , _hasScan <- parCodeGenHasMultipleTileLoops parCodes
  -- TODO: Better heuristic, possibly using hasScan and/or other information on register usage of the operations in this kernel
  , elementsPerThread <- if rank shr > 1 then 1 else 4
  , envs1 <- envs{
      envsLoopDepth = 0,
      -- TODO: Set number of tiles
      -- The number of tiles needs to be available in the finalization kernel, but we cannot properly compute the
      -- number of tiles there, as that is dynamically computed in the 'regular' kernel based on blockDim
      -- (which varies per GPU and exact instantiation of scan based on register pressure)
      -- We either need a way to properly propagate that information,
      -- or move the finalization into the 'regular' kernel (and make sure that kernel runs on empty inputs).
      envsDescending = isDescending direction
    }
  -- Kernel memory
  -- work index (atomic counter for self scheduling), #finished thread blocks (to determine end of kernel), 
  , memoryTp' <- TupRsingle (ScalarPrimType scalarTypeWord32) `TupRpair` TupRsingle (ScalarPrimType scalarTypeInt32) `TupRpair` parCodeGenMemory parCodes
  , memoryTp <- StructPrimType False memoryTp'
  , kernelMem <- LocalReference (PrimType $ PtrPrimType memoryTp (AddrSpace 1)) "kernel_data"
  = do
    kernelInit <- makeKernel' "_init" $ do
      perThreadBlock $ do
        workIndex <- instr' $ GetElementPtr $ gepStruct (ScalarPrimType scalarTypeWord32) kernelMem $ TupleIdxLeft $ TupleIdxLeft TupleIdxSelf
        _ <- instr' $ Store NonVolatile workIndex (integral TypeWord32 0) Nothing
        groupsFinished <- instr' $ GetElementPtr $ gepStruct (ScalarPrimType scalarTypeInt32) kernelMem $ TupleIdxLeft $ TupleIdxRight TupleIdxSelf
        _ <- instr' $ Store NonVolatile groupsFinished (integral TypeInt32 0) Nothing

        parCodeGenInitMemory kernelMem envs1 (TupleIdxRight TupleIdxSelf) parCodes
      return_

    kernelWork <- makeKernel' "" $ do
      -- Atomic counter used for self scheduling
      workIndex <- instr' $ GetElementPtr $ gepStruct (ScalarPrimType scalarTypeWord32) kernelMem $ TupleIdxLeft $ TupleIdxLeft TupleIdxSelf

      -- Compute the tile sizeptxbase
      tptg' <- threadsPerThreadgroup >>= A.fromIntegral TypeWord32 numType
      OP_Int tileSize <- A.mul numType tptg' $ A.liftInt elementsPerThread

      -- Compute the number of tiles
      tileSizeSub <- A.sub numType (OP_Int tileSize) (A.liftInt 1)
      sizeAdd <- A.add numType size tileSizeSub
      OP_Int tileCount <- A.quot TypeInt sizeAdd (OP_Int tileSize)

      -- Emit code to initialize a thread, and get the codes for the tile loops
      tileLoops <- genParallel kernelMem envs1 (TupleIdxRight TupleIdxSelf) parCodes

      -- Declare fused away arrays
      envs2 <- bindLocalsInTile (\_ -> not $ null $ ptOtherLoops tileLoops) 1 elementsPerThread
        -- and add tile count to environment
        (envs1{ envsTileSizeCount = [(OP_Int tileSize, OP_Int tileCount)] })

      -- Loop to claim tile
      OP_Word32 tileCount' <- A.fromIntegral TypeInt numType (OP_Int tileCount)
      loopSelfScheduled workIndex tileCount' $ \tileIdx' -> do
        OP_Int tileIdx <- A.fromIntegral TypeWord32 numType (OP_Word32 tileIdx')
        (_, lower, upper, full) <- tileRange (isDescending direction) (op TypeInt size) tileSize tileCount tileIdx

        -- Compute the number of simdgroups that are active
        (OP_Word32 groupCount, OP_Word32 activeSimdgroups) <- do
          size' <- A.sub numType (OP_Int upper) (OP_Int lower)
          -- ceil(size'/simdgroupSize) = (size' + simdgroupSize - 1) / simdgroupSize
          a <- A.sub numType size' (OP_Int $ integral TypeInt 1) >>= A.fromIntegral TypeInt numType
          simdgroupSz <- threadsPerSimdgroup
          b <- A.add numType a simdgroupSz
          count1 <- A.quot TypeWord32 b simdgroupSz
          -- Since each thread can handle multiple ('elementsPerThread')
          -- elements, 'count' may be more than the number of warps within a
          -- threadblock. Now compute the actual number of warps within the
          -- threadblock. Threadblock size should be a multiple of the warp
          -- size, so we don't have to worry about rounding here.
          threadblockSize <- threadsPerThreadgroup
          count2 <- A.quot TypeWord32 threadblockSize simdgroupSz
          count <- A.min singleType count1 count2
          return (count1, count)

        OP_Int32 gc <- A.fromIntegral TypeWord32 numType (OP_Word32 groupCount)
        OP_Int32 acSmds <- A.fromIntegral TypeWord32 numType (OP_Word32 activeSimdgroups)

        let envs3 = envs2{
            envsTileIndex = OP_Int tileIdx,
            envsGpuActiveWarps = acSmds
          }

        -- Handle one tile, with index tileIndex
        -- For each tile loop
        forM_ ((True, ptFirstLoop tileLoops) : map (False, ) (ptOtherLoops tileLoops)) $ \(isFirstTileLoop, tileLoop) -> do
          let loops'' = if isFirstTileLoop then loops' else []

          unless isFirstTileLoop simdgroupBarrier

          ptBefore tileLoop envs3
          let peel = gpuLoopPeel (ptAnalysis tileLoop) && null loops''
          loopInThreadblock (isDescending direction) peel elementsPerThread lower upper full gc acSmds $ \isFirst activeInSimdgroup idxForThread globalIdx -> do
            localIdx <- A.sub numType (OP_Int globalIdx) (OP_Int lower)

            let envs4 = envs3{
                envsLoopDepth = 1,
                envsIdx = Env.partialUpdate globalIdx idxVar $ envsIdx envs3,
                envsIsFirst = OP_Bool isFirst,
                envsTileLocalIndex = localIdx,
                envsTileStorageIndex = OP_Int idxForThread,
                envsGpuWarpActiveThreads = activeInSimdgroup
              }
            genSequential envs4 loops' $ ptIn tileLoop
          simdgroupBarrier
          ptAfter tileLoop envs3

      ptExit tileLoops envs2

      -- Increment counter with number of finished thread blocks
      perThreadBlock $ do
        groupsFinishedPtr <- instr' $ GetElementPtr $ gepStruct (ScalarPrimType scalarTypeInt32) kernelMem $ TupleIdxLeft $ TupleIdxRight TupleIdxSelf
        groupsFinishedSub1 <- instr' $ AtomicRMW numType NonVolatile RMW.Add groupsFinishedPtr (integral TypeInt32 1) (CrossThread, AcquireRelease)
        -- Atomic fetch-and-add returns the value before the increment
        groupsFinished <- A.add numType (OP_Int32 groupsFinishedSub1) (A.liftInt32 1)
        tg <- threadgroupsPerGrid >>= A.fromIntegral TypeWord32 numType
        -- Check whether all thread blocks have finished
        A.when (A.eq singleType groupsFinished tg) $ do
          -- If so, perform finalization work

          -- Declare fused-away and dead arrays at level zero.
          -- This is for instance needed for `map (+1) $ fold ...`,
          -- or a scanl' or scanr' whose reduced value is not used (like in prescanl).
          envs3 <- bindLocals 0 envs2
          -- Execute code for after the parallel work of this kernel, for
          -- instance to write the result of a fold to the output array.
          parCodeGenFinish kernelMem envs3 (TupleIdxRight TupleIdxSelf) parCodes

      return_

    return $ MetalCode
      (take 1 $ map sizeVar $ flattenTupR sizes)
      elementsPerThread
      (fst $ primSizeAlignment memoryTp)
      (Just kernelInit)
      kernelWork
      False

  | otherwise
  = internalError "Could not generate code for a cluster as parCodeGens returned Nothing. Does parCodeGen lack a case for a collective parallel operation?"

type MetalParLoopCodeGen = ParLoopCodeGen Metal GPULoopAnalysis

parCodeGen :: Bool -> FlatOp MetalOp env idxEnv -> Maybe (Exists (MetalParLoopCodeGen env idxEnv))
parCodeGen descending (FlatOp op' args idxArgs) = case op' of
  MetalScan1 _ -> defaultParCodeGenScan1 scanCode descending args idxArgs
  MetalScan' _ -> defaultParCodeGenScan' scanCode descending args idxArgs
  MetalScan _ -> defaultParCodeGenScan scanCode descending args idxArgs
  MetalFold -> defaultParCodeGenFold scanCode descending args idxArgs
  MetalFold1 -> defaultParCodeGenFold1 scanCode descending args idxArgs
  _ -> Nothing

scanCode :: FoldScanCodeGen Metal GPULoopAnalysis
scanCode = FoldScanCodeGen (Just parCodeGenFoldCommutative) parCodeGenChainedScan

parCodeGenFoldCommutative :: ParCodeGenFoldCommutative Metal GPULoopAnalysis env idxEnv sh e
parCodeGenFoldCommutative _ tp fun seed identity input output = Exists $ ParLoopCodeGen
  analysis
  (bufferEltsR $ foldCommKernelMemory tp)
  -- Initialize kernel memory
  (\ptr envs -> foldCommInit envs tp ptr seed)
  -- Initialize a thread
  (\_ envs -> do
    -- Store one value per simdgroup in shared memory
    smemAll <- staticSharedMemTuple tp maxSimdgroups
    idx' <- simdgroupIdxInThreadgroup
    idx <- A.fromIntegral TypeWord32 numType idx'
    -- The entry in shared memory for this warp
    smemWarp <- tupleArrayGep tp smemAll idx
    -- Local value of thread
    accumVar <- tupleAlloca tp
    -- Initialize local value to identity
    value <- llvmOfExp (compileArrayInstrEnvs envs) identity
    tupleStore tp accumVar value
    return (smemAll, smemWarp, accumVar)
  )
  -- Code before the tile loop
  (\_ _ _ _ -> return ())
  -- Code within the tile loop
  (\_ (_, _, accumVar) _ envs -> do
    x <- input envs
    accum <- tupleLoad tp accumVar
    new <- app2 (llvmOfFun2 (compileArrayInstrEnvs envs) fun) accum x
    tupleStore tp accumVar new
  )
  -- Code after the tile loop
  (\_ _ _ _ -> return ())
    -- Code at the end of a thread (block)
  (\(smemAll, smemWarp, accumVar) ptr envs -> do
    let fun' = llvmOfFun2 (compileArrayInstrEnvs envs) fun
    threadLocal <- tupleLoad tp accumVar
    -- Perform a reduction per warp
    activeThreads <- traverse
      (A.fromIntegral TypeInt32 (IntegralNumType TypeWord32) . OP_Int32)
      (envsGpuWarpActiveThreads envs)
    simdgroupValue <- reduceSimdgroup tp fun' activeThreads threadLocal

    -- Share value of the warp
    perSimdgroup $ tupleStore tp smemWarp simdgroupValue

    OP_Word32 simdgroupCount <- simdgroupsPerThreadgroup

    -- Reduce values per simdgroup to single value for this thread block
    threadGroupBarrier
    simdgroupPerThreadBlock $ do
      aggregate <- reduceFromSMem tp fun' simdgroupCount smemAll
      perSimdgroup $ do
        foldCommFinishThread envs tp ptr fun aggregate
  )
  -- Code after the loop
  (\ptr envs -> do
    ptrs <- tuplePtrs memoryTp ptr
    case ptrs of
      TupRsingle _ -> internalError "Pair impossible"
      TupRpair _ valuePtrs -> do
        value <- tupleLoad tp valuePtrs
        output envs value
  )
  Nothing
  where
    memoryTp = TupRsingle scalarTypeWord8 `TupRpair` tp
    analysis = mempty
      { gpuLoopScheduleAscending = False
      , gpuLoopFullWarp = False
      , gpuLoopPeel = False
      }

parCodeGenChainedScan
  :: forall env idxEnv sh e. ParCodeGenChainedScan Metal GPULoopAnalysis env idxEnv sh e
parCodeGenChainedScan = internalError "parCodeGenChainedScan not implemented"

-- parCodeGenChainedScan
--   :: forall env idxEnv sh e. ParCodeGenChainedScan Metal GPULoopAnalysis env idxEnv sh e
-- parCodeGenChainedScan descending foldOrScan inclusiveness tp fun seed identity input codeSeed codeElement codeEnd = Exists $ ParLoopCodeGen
--   analysis
--   -- In kernel memory, store the index of the block we must now handle and the
--   -- reduced value so far. 'Handle' here means that we should now add the value
--   -- of that block.
--   (TupRsingle memoryTp)
--   -- Initialize kernel memory
--   (\ptr envs -> do
--     valuePtrs <- chainedScanInit descriptorsLength tp ptr
--     case seed of
--       Nothing -> return ()
--       Just s -> do
--         value <- llvmOfExp (compileArrayInstrEnvs envs) s
--         codeSeed envs value
--         tupleStore tp valuePtrs value
--   )
--   -- Initialize a thread(group)
--   (\_ _ -> do
--     -- Store one value per warp in shared memory
--     smemAll <- staticSharedMemTuple tp maxWarps
--     idx <- threadIdxInSimdgroup
--     -- The entry in shared memory for this warp
--     smemWarp <- tupleArrayGep tp smemAll idx
--     -- State of look-back
--     lookbackIndex <- staticSharedMemSingle scalarTypeInt
--     lookbackValue <- staticSharedMemTupleSingle tp
--     return (smemAll, smemWarp, lookbackIndex, lookbackValue)
--   )
--   -- Code before the tile loop: initialize value of this warp to identity (zero)
--   (\_ (_, smemWarp, _, _) _ envs -> do
--     case identity of
--       Nothing -> return ()
--       Just identity' -> perThreadBlock $ do
--         value <- llvmOfExp (compileArrayInstrEnvs envs) identity'
--         tupleStore tp smemWarp value
--   )
--   -- Code within the tile loop: perform reduction
--   (\_ (_, smemWarp, _, _) _ envs -> do
--     dev <- liftCodeGen $ asks ptxDeviceProperties
--     let fun' = llvmOfFun2 (compileArrayInstrEnvs envs) fun
--     x <- input envs
--     -- TODO: When 'fun' is commutative, we can optimize this by only doing the
--     -- warp-wide reduction once, at the end.
--     warpValue <- reduceSimdgroup
--       dev tp fun'
--       (OP_Int32 <$> envsGpuWarpActiveThreads envs)
--       x
--     perSimdgroup $ do
--       accum <- tupleLoad tp smemWarp
--       new <- combineInDirection envs tp fun identity (envsIsFirst envs) False accum warpValue
--       tupleStore tp smemWarp new
--   )
--   -- Code after the tile loop
--   (\_ (smem, _, lookbackIndex, lookbackValue) kernelMem envs -> warpPerThreadBlock $ do
--     let identity' = fmap (llvmOfExp $ compileArrayInstrEnvs envs) identity
--     let fun' = llvmOfFun2 (compileArrayInstrEnvs envs) fun
--     dev <- liftCodeGen $ asks ptxDeviceProperties
--
--     aggregate <-
--       if foldOrScan == IsFold then
--         -- Reduce all per-warp values in smem to a single value.
--         reduceFromSMem dev tp fun' (fromIntegral maxWarps) (envsGpuActiveWarps envs) smem
--       else
--         -- Perform an exclusive over the per-warp values in smem,
--         -- and compute the total aggregate (reduced value).
--         -- This is executed on a single warp.
--         scanFromSMem dir dev tp identity' fun' (fromIntegral maxWarps) (envsGpuActiveWarps envs) smem
--
--     -- Perform look-back to find exclusive prefix for this tile
--     exclusivePrefix <- perWarp' tp $ fst <$> chainedScanLookback envs gridDim' descriptorsLength tp kernelMem lookbackIndex lookbackValue fun seed identity aggregate
--
--     when (foldOrScan == IsScan) $ do
--       -- Add exclusivePrefix to all values in smem
--       lane <- laneId
--
--       let action =
--             A.when (A.lt singleType lane $ OP_Int32 $ envsGpuActiveWarps envs) $ do
--               ptr <- tupleArrayGep tp smem lane
--               value <- tupleLoad tp ptr
--               new <-
--                 -- If there is no identity, do not do anything with the (undefined) value in the first lane
--                 if isNothing identity then do
--                   A.ifThenElse (tp, firstLane dir dev (Just $ OP_Int32 $ envsGpuActiveWarps envs) >>= A.eq singleType lane)
--                     -- First lane directly gets the exclusive prefix
--                     (return exclusivePrefix)
--                     (if envsDescending envs then app2 fun' value exclusivePrefix else app2 fun' exclusivePrefix value)
--                 else do
--                   if envsDescending envs then app2 fun' value exclusivePrefix else app2 fun' exclusivePrefix value
--               tupleStore tp ptr new
--
--       -- If this scan does not have a seed, we need to check if we are in the first tile
--       if isNothing seed then
--         A.when (A.neq singleType (envsTileIndex envs) (A.liftInt 0)) action
--       else
--         action
--   )
--   -- Finialize a thread(group)
--   (\_ _ _ -> return ())
--   -- Finalize the kernel
--   (\ptr envs -> do
--     value <- chainedScanFinish envs descriptorsLength tp ptr
--     codeEnd envs value
--   )
--   -- Code in next tile loop
--   (if foldOrScan == IsFold then Nothing else Just (analysis, \(_, smemWarp, _, _) _ envs -> do
--     dev <- liftCodeGen $ asks ptxDeviceProperties
--     let fun' = llvmOfFun2 (compileArrayInstrEnvs envs) fun
--     x <- input envs
--
--     (scanned, reduced) <- case seed of
--       Just _ -> do
--         -- If there is a seed, then each block and each warp will have a
--         -- prefix.
--         accum <- tupleLoad tp smemWarp
--         scanWarp dir inclusiveness dev tp (Just (False, return accum)) fun'
--           (OP_Int32 <$> envsGpuWarpActiveThreads envs) x
--       Nothing
--         | ScanExclusive <- inclusiveness -> internalError "Exclusive scans (scanl, scanl', scanr') should have a seed"
--         | otherwise -> do
--           -- Not all blocks and warps have a prefix: the first block does not
--           -- have one.
--           --
--           -- Combine the first value of this warp with the prefix of this warp.
--           -- When we then scan over the values in this warp, the prefix is part
--           -- of each value in the warp
--           lane <- laneId
--           -- Combine item in first lane with prefix
--           y <- A.ifThenElse (tp, firstLane dir dev (OP_Int32 <$> envsGpuWarpActiveThreads envs) >>= A.eq singleType lane)
--             ( do
--               -- The first tile does not have a prefix
--               isFirstTile <- A.eq singleType (envsTileIndex envs) (A.liftInt 0)
--               A.ifThenElse (tp, A.land isFirstTile $ envsIsFirst envs)
--                 (return x)
--                 ( do
--                   accum <- tupleLoad tp smemWarp
--                   if envsDescending envs then
--                     app2 fun' x accum
--                   else
--                     app2 fun' accum x
--                 )
--             )
--             (return x)
--
--           scanWarp dir inclusiveness dev tp Nothing fun'
--             (OP_Int32 <$> envsGpuWarpActiveThreads envs) y
--
--     codeElement envs scanned
--
--     perSimdgroup $ do
--       tupleStore tp smemWarp reduced
--   ))
--   where
--     memoryTp = chainedScanKernelMemory descriptorsLength tp
--
--     dir = if descending then RightToLeft else LeftToRight
--     analysis = mempty
--       { gpuLoopScheduleAscending = True
--       , gpuLoopFullWarp = True
--       -- If we know an identity value, we can implement this without loop peeling
--       , gpuLoopPeel = isNothing identity
--       }
--
--     gridDim' :: CodeGen Metal (Operand Word32)
--     gridDim' = do
--       i <- gridDim
--       OP_Word32 w <- A.fromIntegral TypeInt32 numType i
--       return w

-- Maximum number of simdgroups per threadgroup
maxSimdgroups :: Word64
maxSimdgroups = 32

-- Ideally at least three times the number of shading multiprocessors (SMPs).
-- Should be a power of 2, and at least 2
descriptorsLength :: Int
descriptorsLength = 2048

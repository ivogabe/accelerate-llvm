{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE TypeApplications #-}

module Data.Array.Accelerate.LLVM.Metal.CodeGen.Base where

import Data.Array.Accelerate.LLVM.Metal.Target (Metal)
import Data.Array.Accelerate.LLVM.CodeGen.Monad


import Data.Array.Accelerate.LLVM.State

import LLVM.AST.Type.Constant
import LLVM.AST.Type.Downcast
import LLVM.AST.Type.Function
import LLVM.AST.Type.Global
import LLVM.AST.Type.Metadata
import LLVM.AST.Type.Module
import LLVM.AST.Type.Representation

import qualified Data.Array.Accelerate.LLVM.Internal.LLVMPretty     as LP
import Data.String
import Data.Maybe
import Prelude                                                      as P
import Data.Array.Accelerate.LLVM.CodeGen.Arithmetic                as A
import Data.Array.Accelerate.LLVM.CodeGen.Environment
import Data.Array.Accelerate.LLVM.CodeGen.IR (Operands (..))
import Data.Array.Accelerate.LLVM.CodeGen.Base
import LLVM.AST.Type.Operand
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Simd (simdFirst, simdBroadcastFirst)
import LLVM.AST.Type.Instruction.Volatile
import Data.Array.Accelerate.LLVM.CodeGen.Sugar
import Data.Array.Accelerate.Representation.Type
import Data.Array.Accelerate.Analysis.Match
import LLVM.AST.Type.Name
import LLVM.AST.Type.GetElementPtr
import Data.Array.Accelerate.Representation.Elt
import qualified Data.Array.Accelerate.LLVM.CodeGen.Constant as A
import Data.Bits
import Data.Array.Accelerate.Error (internalError)

-- -- The struct passed as argument to a call contains:
-- --  * work_function: ptr
-- --  * continuation: ptr, u32 (program, location)
-- --  * active_threads: u32,
-- --  * work_index: u64,
-- --  * work_per_thread: ptr (to array of u64),
-- --  * tracy_srcloc: ptr,
-- --  * In the future, perhaps also store a work_size: u32
-- -- We store the work function as a pointer to a struct, as that makes it easy
-- -- to separate pointers to a kernel from pointers to buffers, when compiling
-- -- a schedule.
-- type Header = ((((((Ptr (Struct Int8), Ptr Int8), Word32), Word32), Word64), Ptr Word64), Ptr TracySrcloc)
--
-- TODO: for the header I need:
-- - Pointer to locks
-- - work_index
--
--
-- type KernelType env
--   -- Ptr to the kernel struct
--   = Ptr (Struct ((Header, Struct (MarshalEnv env)), SizedArray Word))
--   -- Ptr to the locks array (for any permutes)
--   -> Ptr Word8
--   -- thread_index, or a magic value for single-threaded initialization or finalization
--   -> Word32
--   -- max_thread_count
--   -> Word32
--   -- Only in initialization, this function returns whether the kernel should run sequentially or in parallel
--   -> Word8

type KernelType env
  -- Ptr to the environment
  = Ptr (Struct (MarshalEnv env))
  -- Ptr to the locks array (for any permutes)
  -- unlike the Native backend, we use unsigned integers here for the lock array.
  -- The Metal Shading Language Specifications in the section Atomic Data Types says the following:
  -- Metal supports atomic<T>, where T can be int, int32_t, uint, uint32_t, bool, or
  -- ulong for all OSes that support Metal 2.4 and later, or T can be float for all OSes that
  -- support Metal 3 and later.
  -> Ptr Word32
  -- Ptr to kernel memory
  -> Ptr Word8
  -- air.thread_position_in_grid
  -> Word32
  -- air.thread_index_in_simdgroup
  -> Word32
  -- air.simdgroup_index_in_threadgroup
  -> Word32
  -- air.threads_per_simdgroup
  -> Word32
  -- air.threads_per_simdgroup
  -> Word32
  -- air.threads_per_grid
  -> Word32
  -- air.simdgroups_per_threadgroup
  -> Word32
  -- air.threadgroups_per_grid
  -> Word32
  -> ()

codeGenKernel
  :: forall f a. Result f ~ ()
  => String
  -> (forall k. Function k () -> Function k f)
  -> CodeGen Metal a
  -> CodeGen Metal [MetadataNodeID]
  -> LLVM Metal (a, Module f)
codeGenKernel name args body metadata =
  codeGenFunction Nothing name VoidType args $ do
    result <- body -- calls declareAliasScopes, so it needs to be the first to add metadata
    returnDescription <- addMetadata (const [])

    argDescs <- metadata
    argumentsDescription <- addMetadata $ const $ map id2ref argDescs

    let functionReference = MetadataPretty $ LP.ValMdValue $ LP.Typed  (LP.decFunType (downcast declare)) (LP.ValSymbol (fromString name))

    addNamedMetadata "air.kernel" [Just functionReference, id2ref returnDescription, id2ref argumentsDescription]
    addNamedMetadata "air.version" (map (Just . int2metadata) [2, 8, 0])

    addNamedMetadata "air.language_version" [Just (MetadataStringOperand "Metal"), Just (int2metadata 4), Just (int2metadata 0), Just (int2metadata 0)]
    
    -- TODO: these values should probably be retrieved by asking the OS, for now it is hardcoded
    -- it should have the shape: !llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
    -- !0 = !{i32 2, !"SDK Version", [2 x i32] [i32 26, i32 5]}
    let i32 = LP.PrimType (LP.Integer 32)
    addNamedMetadata "llvm.module.flags"
      [ Just (int2metadata 2)
      , Just (MetadataStringOperand "SDK Version")
      , Just $ MetadataPretty $ LP.ValMdValue $ LP.Typed (LP.Array 2 i32) (LP.ValArray i32 [LP.ValInteger 26, LP.ValInteger 5])]

    -- !1 = !{i32 1, !"wchar_size", i32 4}
    addNamedMetadata "llvm.module.flags" [Just (int2metadata 1), Just (MetadataStringOperand "wchar_size"), Just (int2metadata 4)]

    -- !2 = !{i32 7, !"frame-pointer", i32 2}
    addNamedMetadata "llvm.module.flags" [Just (int2metadata 7), Just (MetadataStringOperand "frame-pointer"), Just (int2metadata 2)]

    -- !3 = !{i32 7, !"air.max_device_buffers", i32 31}
    addNamedMetadata "llvm.module.flags" [Just (int2metadata 7), Just (MetadataStringOperand "air.max_device_buffers"), Just (int2metadata 31)]

    -- !4 = !{i32 7, !"air.max_constant_buffers", i32 31}
    addNamedMetadata "llvm.module.flags" [Just (int2metadata 7), Just (MetadataStringOperand "air.max_constant_buffers"), Just (int2metadata 31)]

    -- !5 = !{i32 7, !"air.max_threadgroup_buffers", i32 31}
    addNamedMetadata "llvm.module.flags" [Just (int2metadata 7), Just (MetadataStringOperand "air.max_threadgroup_buffers"), Just (int2metadata 31)]

    -- !6 = !{i32 7, !"air.max_textures", i32 128}
    addNamedMetadata "llvm.module.flags" [Just (int2metadata 7), Just (MetadataStringOperand "air.max_textures"), Just (int2metadata 128)]

    -- !7 = !{i32 7, !"air.max_read_write_textures", i32 8}
    addNamedMetadata "llvm.module.flags" [Just (int2metadata 7), Just (MetadataStringOperand "air.max_read_write_textures"), Just (int2metadata 8)]
    -- !8 = !{i32 7, !"air.max_samplers", i32 16}
    addNamedMetadata "llvm.module.flags" [Just (int2metadata 7), Just (MetadataStringOperand "air.max_samplers"), Just (int2metadata 18)]

    pure result
  where
    declare :: GlobalFunction f
    declare = args $ Body VoidType Nothing (fromString name)

    id2ref = Just . MetadataNodeOperand . MetadataNodeReference 

    int2metadata = MetadataConstantOperand . ScalarConstant scalarTypeInt32

-- Simple local reference helper
lr :: Name Word32 -> CodeGen Metal (Operands Word32)
lr = pure . OP_Word32 . LocalReference (PrimType primType)

threadPosInGrid, threadIdxInSimdgroup, simdgroupIdxInThreadgroup, threadsPerSimdgroup, threadsPerThreadgroup, threadsPerGrid, simdgroupsPerThreadgroup, threadgroupsPerGrid :: CodeGen Metal (Operands Word32)
threadPosInGrid           = lr "thread_position_in_grid"
threadIdxInSimdgroup      = lr "thread_index_in_simdgroup"
simdgroupIdxInThreadgroup = lr "simdgroup_index_in_threadgroup"
threadsPerSimdgroup       = lr "threads_per_simdgroup"
threadsPerThreadgroup     = lr "threads_per_threadgroup"
threadsPerGrid            = lr "threads_per_grid"
simdgroupsPerThreadgroup  = lr "simdgroups_per_threadgroup"
threadgroupsPerGrid       = lr "threadgroups_per_grid"

perSimdgroup' :: TypeR e -> CodeGen Metal (Operands e) -> CodeGen Metal (Operands e)
perSimdgroup' tp action = do
  value <- A.ifThenElse
    (tp, simdFirst)
    action
    (return $ A.undefs tp)
  simdBroadcastFirst tp value

-- Executes code in only one simd group per threadblock
simdgroupPerThreadBlock :: CodeGen Metal () -> CodeGen Metal ()
simdgroupPerThreadBlock action = do
  id' <- simdgroupIdxInThreadgroup
  when (A.eq singleType id' (liftWord32 0)) action

-- Executes code only once per simdgroup (instead of once per thread)
perSimdgroup :: CodeGen Metal () -> CodeGen Metal ()
perSimdgroup = A.when simdFirst

-- Executes code only once per thread block (instead of once per thread)
perThreadBlock :: CodeGen Metal () -> CodeGen Metal ()
perThreadBlock = simdgroupPerThreadBlock <$> A.when simdFirst

-- Shared memory
-- -------------

sharedMemAddrSpace :: AddrSpace
sharedMemAddrSpace = AddrSpace 3

sharedMemVolatility :: Volatility
sharedMemVolatility = Volatile

staticSharedMem
    :: ScalarType e
    -> Word64
    -> CodeGen Metal (Operand (Ptr (SizedArray (BufferEltR e))))
staticSharedMem tp n = do
  name <- freshGlobalName
  let tp' = bufferEltR tp
  let arrayTp = ArrayPrimType n tp'
  let ptrArrayTp = PrimType (PtrPrimType arrayTp sharedMemAddrSpace)
  let sm = ConstantOperand $ GlobalReference ptrArrayTp name

  declareGlobalVar $ LP.Global
    { LP.globalSym = nameToPrettyS name
    , LP.globalAttrs = LP.GlobalAttrs
        { LP.gaLinkage = Just LP.Internal
        , LP.gaVisibility = Nothing
        , LP.gaAddrSpace = sharedMemAddrSpace
        , LP.gaConstant = False }
    , LP.globalType = downcast arrayTp
    , LP.globalValue = Just LP.ValUndef
    , LP.globalAlign = Just (4 `P.max` P.snd (primSizeAlignment tp'))
    , LP.globalMetadata = mempty
    }

  return sm

staticSharedMemSingle
    :: ScalarType e
    -> CodeGen Metal (Operand (Ptr (BufferEltR e)))
staticSharedMemSingle tp = ptrCastUnSizedArray <$> staticSharedMem tp 1

staticSharedMemTuple
  :: forall e.
     TypeR e
  -> Word64
  -> CodeGen Metal (TupR Operand (Distribute Ptr (Distribute SizedArray (BufferEltR e))))
staticSharedMemTuple tp n = case tp of
  TupRunit -> return TupRunit
  TupRpair t1 t2 -> TupRpair <$> staticSharedMemTuple t1 n <*> staticSharedMemTuple t2 n
  TupRsingle t
    | t' <- bufferEltR t
    , Refl <- reprIsSingle @PrimType @(BufferEltR e) @Ptr t'
    , Refl <- reprIsSingle @PrimType @(BufferEltR e) @SizedArray t' ->
      TupRsingle <$> staticSharedMem t n

staticSharedMemTupleSingle
  :: forall e.
     TypeR e
  -> CodeGen Metal (TupR Operand (Distribute Ptr (BufferEltR e)))
staticSharedMemTupleSingle tp = case tp of
  TupRunit -> return TupRunit
  TupRpair t1 t2 -> TupRpair <$> staticSharedMemTupleSingle t1 <*> staticSharedMemTupleSingle t2
  TupRsingle t
    | t' <- bufferEltR t
    , Refl <- reprIsSingle @PrimType @(BufferEltR e) @Ptr t' ->
      TupRsingle <$> staticSharedMemSingle t
--
-- -- External declaration in shared memory address space. This must be declared in
-- -- order to access memory allocated dynamically by the CUDA driver. This results
-- -- in the following global declaration:
-- --
-- -- > @__shared__ = external addrspace(3) global [0 x i8]
-- --
initialiseDynamicSharedMemory :: CodeGen Metal (Operand (Ptr Int8))
initialiseDynamicSharedMemory = do
  declareGlobalVar $ LP.Global
    { LP.globalSym = LP.Symbol "__shared__"
    , LP.globalAttrs = LP.GlobalAttrs
        { LP.gaLinkage = Just LP.External
        , LP.gaVisibility = Nothing
        , LP.gaAddrSpace = sharedMemAddrSpace
        , LP.gaConstant = False }
    , LP.globalType = LP.Array 0 (LP.PrimType (LP.Integer 8))
    , LP.globalValue = Nothing
    , LP.globalAlign = Nothing
    , LP.globalMetadata = mempty
    }
  return $ ConstantOperand
    $ ConstantGetElementPtr (GEP (GlobalReference (PrimType (PtrPrimType (ArrayPrimType 0 $ ScalarPrimType scalarType) sharedMemAddrSpace)) "__shared__")
                                 (ScalarConstant (scalarType @Int32) 0)
                                 (GEPArray (ScalarConstant (scalarType @Int32) 0) GEPEmpty))

sharedMemorySizeAdd
  :: TypeR e
  -> Int -- number of array elements
  -> Int -- #bytes of shared memory the have already been allocated
  -> Int
sharedMemorySizeAdd tp n i = case tp of
  TupRunit -> i
  TupRpair t2 t1 ->
    -- First handle the second element of the tuple, then the first,
    -- to match the behaviour of dynamicSharedMem
    sharedMemorySizeAdd t2 n $ sharedMemorySizeAdd t1 n i
  TupRsingle t ->
    let
      bytes = scalarTypeSize t
      -- Align 'i' to the alignment of t
      aligned = alignToInt (scalarTypeAlignment t) i
    in
      aligned + bytes * n

-- Declare a new dynamically allocated array in the __shared__ memory space
-- with enough space to contain the given number of elements.
--
-- dynamicSharedMem
--     :: forall e.
--        IRBufferScope
--     -> ScalarType e
--     -> Operands Int32 -- number of array elements
--     -> Operands Int32 -- #bytes of shared memory that have already been allocated
--     -> CodeGen Metal (Operands Int32, IRBuffer e)
-- dynamicSharedMem scope tp n offset = do
--   smem <- initialiseDynamicSharedMemory
--   let tpSize = P.fromIntegral $ scalarTypeSize tp
--   -- Align 'offset' to compute start offset & pointer
--   OP_Int32 start <- alignTo tpSize offset
--   startPtr <- instr' $ GetElementPtr (GEP1 smem start)
--   startPtr' <- instr' $ PtrCast (PtrPrimType (bufferEltR tp) sharedMemAddrSpace) startPtr
--   -- Compute allocated size and end of this allocation
--   size' <- A.mul numType n $ OP_Int32 $ A.integral TypeInt32 tpSize
--   end <- A.add numType (OP_Int32 start) size'
--   -- Construct the buffer
--   let buffer = IRBuffer startPtr' sharedMemAddrSpace sharedMemVolatility scope Nothing
--   return (end, buffer) 

-- Align 'ptr' to the given alignment.
-- Assumes 'align' is a power of 2.
alignTo :: Int32 -> Operands Int32 -> CodeGen Metal (Operands Int32)
alignTo align ptr = do
  x <- A.add numType ptr $ OP_Int32 $ A.integral TypeInt32 $ align - 1
  A.band TypeInt32 x $ OP_Int32 $ A.integral TypeInt32 $ Data.Bits.complement $ align - 1

-- Align 'ptr' to the given alignment.
-- Assumes 'align' is a power of 2.
alignToInt :: Int -> Int -> Int
alignToInt align ptr = (ptr + align - 1) .&. Data.Bits.complement (align - 1)

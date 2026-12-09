{-# LANGUAGE TypeFamilies        #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE OverloadedStrings   #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DataKinds #-}

module Data.Array.Accelerate.LLVM.Metal.Kernel
  ( MetalKernel(..)
  , MetalKernelMetadata(..)
  , MetalKernelPhase(..)
  , kernelArgLayout
  , alignArgumentOffset
  ) where

import Control.DeepSeq
import System.IO.Unsafe (unsafePerformIO)
import Data.String (fromString)

import Data.Array.Accelerate.Analysis.Hash.Operation
import Data.Array.Accelerate.AST.Idx (Idx)
import Data.Array.Accelerate.AST.Operation
import Data.Array.Accelerate.AST.Kernel (IsKernel(..), KernelArgR(..), OpenKernelFun(..), CompiledKernel (..))
import Data.Array.Accelerate.Error (internalError)
import Data.Array.Accelerate.Type
import Data.Array.Accelerate.LLVM.CodeGen.Environment (sizeOfEnv)

import Data.Array.Accelerate.LLVM.Metal.CodeGen (MetalCode(..), codegen)
import Data.Array.Accelerate.LLVM.Metal.Compile (compile, ObjectR)
import Data.Array.Accelerate.LLVM.Metal.State (evalMetal, defaultTarget)
import Data.Array.Accelerate.LLVM.Compile.Cache (UID)
import Data.Array.Accelerate.LLVM.Metal.Operation (MetalOp (..))
import Foreign.Ptr (Ptr)
import Foreign.Storable (alignment, sizeOf)
import Data.Array.Accelerate.AST.Schedule (generateKernelNameAndDescription)
import Data.Array.Accelerate.LLVM.Metal.Link
import Data.Array.Accelerate.Pretty.Schedule
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Base
import Data.Array.Accelerate.LLVM.Metal.Target
import LLVM.AST.Type.Module
import Data.Array.Accelerate.LLVM.State
import Crypto.Hash.XKCP
import Data.Array.Accelerate.AST.Partitioned
import qualified Data.ByteString.Char8 as Char8
import Data.ByteString.Short                                        ( ShortByteString, fromShort )
import Prettyprinter

data MetalKernel env = MetalKernel
  { kernelInit       :: !(Maybe (MetalKernelPhase env))
  , kernelMain       :: !(MetalKernelPhase env)
  , kernelUID        :: !UID
  , kernelElements   :: ![Idx env Int]
  , kernelMemorySize :: Int
  , kernelDescDetail :: String
  , kernelDescBrief  :: String
  , kernelSkipEmpty  :: Bool -- ^ Whether the kernel may be skipped if the input is empty
  }

data MetalKernelPhase env = MetalKernelPhase
  { kernelPhaseObject :: ObjectR (KernelType env)
  , kernelPhaseLinked :: KernelObject
  , kernelPhaseId     :: {-# UNPACK #-} !ShortByteString
  }

instance NFData' MetalKernel where
  rnf' (MetalKernel ini main uid elements mem desc brief _) =
    maybe () rnf' ini `seq` rnf' main `seq` uid `seq` rnf elements `seq` mem `seq` rnf desc `seq` rnf brief

instance NFData' MetalKernelPhase where
  rnf' (MetalKernelPhase obj !_ !_) = rnf' obj

data MetalKernelMetadata f = MetalKernelMetadata
  { kernelArgSize       :: !Int
  , kernelArgsAlignment :: !Int
  }
  deriving Show

instance NFData' MetalKernelMetadata where
  rnf' (MetalKernelMetadata bytes al) = rnf bytes `seq` rnf al

-- Simple aligment offset calculator
alignArgumentOffset :: Int -> Int -> Int
alignArgumentOffset off al = off + ((-off) `mod` al)

kernelArgLayout :: forall t r. KernelArgR t r -> (Int, Int)
kernelArgLayout (KernelArgRbuffer _ _)
  | pointerLayout == addressLayout = addressLayout
  | otherwise = internalError "Metal GPU addresses must match the pointer layout used by sizeOfEnv"
  where
    pointerLayout = (alignment (undefined :: Ptr ()), sizeOf (undefined :: Ptr ()))
    addressLayout = (alignment (undefined :: Word64), sizeOf (undefined :: Word64))
kernelArgLayout (KernelArgRscalar (SingleScalarType tp))
  | SingleDict <- singleDict tp = (alignment (undefined :: r), sizeOf (undefined :: r))
kernelArgLayout (KernelArgRscalar tp)
  | ScalarDict <- scalarDict tp = (alignment (undefined :: r), sizeOf (undefined :: r)) 

kernelArgumentsAlignment :: OpenKernelFun MetalKernel env f -> Int
kernelArgumentsAlignment (KernelFunBody _) = 1
kernelArgumentsAlignment (KernelFunLam arg rest) = max (fst (kernelArgLayout arg)) (kernelArgumentsAlignment rest)

instance IsKernel MetalKernel where
  type KernelOperation MetalKernel = MetalOp
  type KernelMetadata  MetalKernel = MetalKernelMetadata

  kernelMetadata func =
    MetalKernelMetadata
    { kernelArgSize = alignArgumentOffset (sizeOfEnv func) (kernelArgumentsAlignment func)
    , kernelArgsAlignment = kernelArgumentsAlignment func
    }

  compileKernel (ExecClustered cluster) = CompactedKernel $ \parameterTypes args -> 
    unsafePerformIO $ evalMetal defaultTarget $ do
      let fullName = name ++ "-" ++ show uid
          uid = hashCluster cluster args
          (name, detail, brief) = generateKernelNameAndDescription operationName cluster

      metalCode <- codegen fullName parameterTypes cluster args

      phaseInit <- compilePhase uid 1 `mapM` metalCodeInit metalCode
      phaseMain <- compilePhase uid 0 $      metalCodeWork metalCode

      pure MetalKernel
        { kernelInit       = phaseInit
        , kernelMain       = phaseMain
        , kernelUID        = uid
        , kernelElements   = metalCodeElements metalCode
        , kernelMemorySize = metalCodeKernelMemory metalCode
        , kernelDescDetail = detail
        , kernelDescBrief  = brief
        , kernelSkipEmpty  = metalCodeSkipEmpty metalCode
        }

  encodeKernel = Left . kernelUID

compilePhase :: UID -> Int -> Module (KernelType env) -> LLVM Metal (MetalKernelPhase env)
compilePhase uid variant m = do
  let uid' = hashIncrement (fromIntegral variant) uid
  let name = fromString $ moduleName m
  obj <- compile uid' name m
  obj `seq` return ()
  linked <- link obj
  return $ MetalKernelPhase obj linked name

instance PrettyKernel MetalKernel where
  prettyKernel = PrettyKernelFun go
    where
      go :: OpenKernelFun MetalKernel env t -> Adoc
      go (KernelFunLam _ f) = go f
      go (KernelFunBody (MetalKernel _ phase  _ _ _ _ "" _))
        = fromString $ take 32 $ toString $ kernelPhaseId phase
      go (KernelFunBody (MetalKernel _ phase  _ _ _ detail brief _))
        = fromString (take 32 $ toString $ kernelPhaseId phase)
        <+> flatAlt (group $ line' <> "-- " <> desc)
          ("{- " <> desc <> " -}")
        where desc = group $ flatAlt (fromString brief) (fromString detail)

      toString :: ShortByteString -> String
      toString = Char8.unpack . fromShort

operationName :: MetalOp Fusible t -> (Int, String, String)
operationName = \case
  MetalMap               -> (2, "map", "maps")
  MetalBackpermute       -> (1, "backpermute", "backpermutes")
  MetalGenerate          -> (2, "generate", "generates")
  MetalPermute           -> (5, "permute", "permutes")
  MetalPermute'          -> (5, "permute", "permutes")
  MetalScan LeftToRight  -> (4, "scanl", "scanls")
  MetalScan RightToLeft  -> (4, "scanr", "scanrs")
  MetalScan1 LeftToRight -> (4, "scanl", "scanls")
  MetalScan1 RightToLeft -> (4, "scanr", "scanrs")
  MetalScan' LeftToRight -> (4, "scanl", "scanls")
  MetalScan' RightToLeft -> (4, "scanr", "scanrs")
  MetalFold              -> (3, "fold", "folds")
  MetalFold1             -> (3, "fold", "folds")


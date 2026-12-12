{-# LANGUAGE TypeFamilies #-}

-- |
-- Module      : Data.Array.Accelerate.LLVM.Native.Kernel
-- Copyright   : [2014..2022] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--

module Data.Array.Accelerate.LLVM.Native.Kernel (
  NativeKernel(..),
  NativeKernelMetadata(..),
  KernelType,
  linkNativeKernel,
  thLinkNativeKernelObject,
) where

-- accelerate

import Data.Array.Accelerate.AST.Exp
import Data.Array.Accelerate.AST.Kernel
import Data.Array.Accelerate.AST.Partitioned (ExecCluster(..))
import Data.Array.Accelerate.AST.Schedule
import Data.Array.Accelerate.AST.Schedule.Uniform
import Data.Array.Accelerate.Backend
import Data.Array.Accelerate.Lifetime
import Data.Array.Accelerate.Pretty.Schedule

import Data.Array.Accelerate.LLVM.State
import Data.Array.Accelerate.LLVM.Native.State
import Data.Array.Accelerate.LLVM.Native.Target
import Data.Array.Accelerate.LLVM.Native.Operation
import Data.Array.Accelerate.LLVM.Native.Compile.Cache
import Data.Array.Accelerate.LLVM.Native.CodeGen
import Data.Array.Accelerate.LLVM.Native.Compile
import Data.Array.Accelerate.LLVM.Native.Link
import Data.Array.Accelerate.LLVM.CodeGen.Environment
import Data.Array.Accelerate.LLVM.Native.CodeGen.Base
import Data.ByteString.Short                                        ( ShortByteString, fromShort )
import qualified Data.ByteString.Char8 as Char8
import System.IO.Unsafe
import Control.DeepSeq
import Foreign.Ptr
import Prettyprinter
import Data.String
import Language.Haskell.TH (CodeQ)
import qualified Language.Haskell.TH.Syntax as TH

-- | either a code of fun pointer (native foreign) or object file contents
data NativeKernelObject env
    = NativeKernelObjectFgn (FunPtr (KernelType env)) (CodeQ (FunPtr (KernelType env)))
    | NativeKernelObject (ObjectR (KernelType env))

data NativeKernel env where
  NativeKernel
    :: { kernelObject     :: !(NativeKernelObject env)
       , kernelId         :: {-# UNPACK #-} !ShortByteString
       , kernelUID        :: {-# UNPACK #-} !UID
       -- Note: [Kernel Memory]
       -- Each kernel call gets a memory that is shared between all the threads
       -- working on this kernel.
       -- The storage can for instance be used to synchronise the threads in
       -- case of a parallel scan.
       -- This additional memory is word aligned (e.g. 64-bit on a 64-bit system).
       -- This field contains the size of the kernel memory for this kernel.
       , kernelMemorySize :: {-# UNPACK #-} !Int
       , kernelDescDetail :: String
       , kernelDescBrief  :: String
       }
    -> NativeKernel env

instance NFData' NativeKernel where
  -- TODO: rnf kernelObject, alternative we could ensure that the value doesn't have thunks in the first place.
  rnf' (NativeKernel !_ !_ !_ !_ s l) = rnf s `seq` rnf l

newtype NativeKernelMetadata f =
  NativeKernelMetadata { kernelArgsSize :: Int }
    deriving Show

instance NFData' NativeKernelMetadata where
  rnf' (NativeKernelMetadata sz) = rnf sz

linkNativeKernel :: NativeKernel env -> Lifetime (FunPtr (KernelType env))
linkNativeKernel = linkNativeKernelObject . kernelObject

linkNativeKernelObject :: NativeKernelObject env -> Lifetime (FunPtr (KernelType env))
linkNativeKernelObject (NativeKernelObjectFgn funPtr _) =
    unsafePerformIO (newLifetime funPtr)
linkNativeKernelObject (NativeKernelObject obj) =
    unsafePerformIO $ evalLLVM defaultTargetNative $ link obj

thLinkNativeKernelObject :: forall env. NativeKernelObject env -> CodeQ (FunPtr (KernelType env))
thLinkNativeKernelObject (NativeKernelObjectFgn _ codeFunPtr) = codeFunPtr
thLinkNativeKernelObject (NativeKernelObject obj) = TH.joinCode $ do
    TH.addForeignFilePath TH.RawObject (staticObjPath obj)

    -- let cName = objSym obj
    -- hsName <- TH.newName "kernel"

    -- TODO: we need to either have TypeQ version of KernelType env
    -- or just FFI import at "close-enough" function pointer type and cast.
    -- let ty = [| Double -> Double |]

    -- TH.addTopDecls $ singleton $ TH.ForeignD $ TH.ImportF TH.CCall TH.Safe cName hsName ty
    -- let codeFunPtr :: CodeQ (FunPtr (KernelType env)
    --     codeFunPtr = TH.unsafeCodeCoerce $ TH.varE hsName

    fail "TODO"
    -- return $ codeFunPtr

instance IsKernel NativeKernel where
  type KernelConfig    NativeKernel = Native
  type KernelOperation NativeKernel = NativeOp
  type KernelMetadata  NativeKernel = NativeKernelMetadata

  compileKernel target (ExecClustered cluster) = CompactedKernel $ \env args ->
    let
      (name, detail, brief) = generateKernelNameAndDescription operationName cluster
      fullName = name ++ "-" ++ show uid
      uid = hashCluster cluster args
    in
      unsafePerformIO $ evalLLVM target $ do
        (sz, module') <- codegen fullName env cluster args
        !obj <- compile uid (fromString $ fullName) module'
        return $ NativeKernel (NativeKernelObject obj) (fromString $ fullName) uid sz detail brief
  compileKernel _ (ExecSingle op@(NForeign name _ kernelMem !funPtr !codeFunPtr)) = FirstOrderKernel $ NativeKernel
      (NativeKernelObjectFgn funPtr codeFunPtr)
      (fromString $ fullName)
      uid
      kernelMem
      "Foreign function call" "Foreign function call"
    where
      fullName = name ++ "-" ++ show uid
      uid = hashOperation op

  kernelMetadata kernel = NativeKernelMetadata $ sizeOfEnv kernel

  encodeKernel = Left . kernelUID

instance PrettyKernel NativeKernel where
  prettyKernel = PrettyKernelFun go
    where
      go :: OpenKernelFun NativeKernel env t -> Adoc
      go (KernelFunLam _ f) = go f
      go (KernelFunBody (NativeKernel _ name _ _ "" _))
        = fromString $ take 32 $ toString name
      go (KernelFunBody (NativeKernel _ name _ _ detail brief))
        = fromString (take 32 $ toString name)
        <+> flatAlt (group $ line' <> "-- " <> desc)
          ("{- " <> desc <> " -}")
        where desc = group $ flatAlt (fromString brief) (fromString detail)

      toString :: ShortByteString -> String
      toString = Char8.unpack . fromShort

operationName :: NativeOp Fusible t -> (Int, String, String)
operationName = \case
  NMap         -> (2, "map", "maps")
  NBackpermute -> (1, "backpermute", "backpermutes")
  NGenerate    -> (2, "generate", "generates")
  NPermute     -> (5, "permute", "permutes")
  NPermute'    -> (5, "permute", "permutes")
  NScan LeftToRight
               -> (4, "scanl", "scanls")
  NScan RightToLeft
               -> (4, "scanr", "scanrs")
  NScan1 LeftToRight
               -> (4, "scanl", "scanls")
  NScan1 RightToLeft
               -> (4, "scanr", "scanrs")
  NScan' LeftToRight
               -> (4, "scanl", "scanls")
  NScan' RightToLeft
               -> (4, "scanr", "scanrs")
  NFold        -> (3, "fold", "folds")
  NFold1       -> (3, "fold", "folds")

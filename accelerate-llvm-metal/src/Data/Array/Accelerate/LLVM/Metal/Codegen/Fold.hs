{-# LANGUAGE RankNTypes #-}
module Data.Array.Accelerate.LLVM.Metal.CodeGen.Fold where

import LLVM.AST.Type.Operand
import LLVM.AST.Type.Representation
import Data.Array.Accelerate.LLVM.CodeGen.Monad
import Data.Array.Accelerate.LLVM.Metal.Target (Metal)
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Base
import Data.Array.Accelerate.LLVM.CodeGen.IR
import qualified Data.Array.Accelerate.LLVM.CodeGen.Arithmetic as A
import Data.Array.Accelerate.Representation.Type
import Data.Array.Accelerate.LLVM.CodeGen.Sugar
import Prelude as P
import qualified Data.Array.Accelerate.LLVM.CodeGen.Loop as Loop
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Simd
import qualified Data.Array.Accelerate.LLVM.CodeGen.Constant as C
import Data.Array.Accelerate.LLVM.CodeGen.Array

-- Efficient simdgroup-wide reduction using shared memory. The aggregate reduction
-- value for the warp is stored in thread lane zero.
--
-- This function may be used under divergent control flow. The 'size' argument
-- specifies how many lanes/threads are active in this warp. The first 'size'
-- threads must be active. When 'size' is Nothing, all threads are assumed to
-- be active.
reduceSimdgroup
    :: TypeR e
    -> IRFun2 Metal (e -> e -> e) -- ^ combination function
    -> Maybe (Operands Word32)     -- ^ number of items that will be reduced by this simdgroup, otherwise all lanes are active
    -> Operands e                 -- ^ this thread's input value
    -> CodeGen Metal (Operands e) -- ^ final result
reduceSimdgroup tp combine size value = do
  lane <- threadIdxInSimdgroup
  count <- maybe threadsPerSimdgroup pure size

  let indexR = TupRsingle scalarTypeWord32

  Loop.iter [] indexR tp
    (A.liftWord32 1)
    value
    (\offset -> A.lt singleType offset count)
    (\offset -> A.add numType offset offset)
    (\offset acc -> do
      next  <- A.add numType lane offset
      valid <- A.lt singleType next count

      source <- A.select indexR valid next lane
      sourceU <- A.fromIntegral TypeWord32 numType offset

      other <- simdShuffleDown tp acc sourceU

      A.ifThenElse (tp, pure valid)
        (app2 combine acc other)
        (pure acc)
    )

-- In a simdgroup, reduce the values from shared memory to a single value.
-- The first 'size' threads must be active
-- TODO: I removed a runtime check here for the max size which is done in the PTX backend
-- for the same function. Do I need to introduce this or is a LLVM runtime error acceptable?
reduceFromSMem ::
    TypeR e
    -> IRFun2 Metal (e -> e -> e)
    -> Operand Word32 -- Number of warps = number of used entries in shared memory
    -> TupR Operand (Distribute Ptr (Distribute SizedArray (BufferEltR e)))
    -> CodeGen Metal (Operands e)
reduceFromSMem tp fun size smem = do
    lane <- threadIdxInSimdgroup

    A.ifThenElse (tp, A.lt singleType lane (OP_Word32 size))
      (do
        lane' <- A.fromIntegral TypeWord32 numType lane
        ptr <- tupleArrayGep tp smem lane'
        value <- tupleLoad tp ptr
        reduceSimdgroup tp fun (Just $ OP_Word32 size) value
      )
      (pure $ C.undefs tp)


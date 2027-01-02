{-# LANGUAGE RankNTypes #-}
module Data.Array.Accelerate.LLVM.Metal.CodeGen.Loop where
import LLVM.AST.Type.Operand
import LLVM.AST.Type.Representation
import Data.Array.Accelerate.LLVM.CodeGen.Monad
import Data.Array.Accelerate.LLVM.Metal.Target (Metal)
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Base
import qualified Data.Array.Accelerate.LLVM.CodeGen.Loop        as Loop
import LLVM.AST.Type.Instruction.Atomic
import Data.Array.Accelerate.LLVM.CodeGen.Constant
import LLVM.AST.Type.Instruction
import LLVM.AST.Type.Instruction.Volatile
import Data.Array.Accelerate.LLVM.CodeGen.Arithmetic
import Data.Array.Accelerate.LLVM.CodeGen.IR
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Simd
import qualified Data.Array.Accelerate.LLVM.CodeGen.Arithmetic as A
import qualified LLVM.AST.Type.Instruction.RMW as RMW

-- Self scheduled loop, where work is distributed per thread block.
--
-- The given function is called with the same index on all threads
-- in a threadblock.
--
loopSelfScheduled
  :: Operand (Ptr Word32) -- Atomic counter
  -> Operand Word32       -- Total number of iterations
  -> (Operand Word32 -> CodeGen Metal ())
  -> CodeGen Metal ()
loopSelfScheduled counter size doWork = do
  claim    <- newBlock "selfscheduled.loop.claim"
  work     <- newBlock "selfscheduled.loop.work"
  exit     <- newBlock "selfscheduled.exit"

  _ <- br claim

  _ <- setBlock claim
  index' <- staticSharedMem scalarTypeWord32 1
  let index = ptrCast (ScalarPrimType scalarTypeWord32) index'
  -- With one thread per threadblock, claim a new tile
  simdgroupBarrier
  perThreadBlock $ do
    -- TODO: I replaced atomicAdd call with its implementation and now call it with Word32
    -- There was no implementation for Word32, only Word64
    claimed <- instr' $ AtomicRMW numType NonVolatile RMW.Add counter (integral TypeWord32 1) (CrossThread, Monotonic)
    -- TODO: Should we change the volatile operations to normal non-volatile
    -- operations, or atomic operations?
    _ <- instr' $ Store Volatile index claimed Nothing
    return ()
  simdgroupBarrier

  index'' <- instr' $ Load Volatile index Nothing

  condition <- lt singleType (OP_Word32 index'') (OP_Word32 size)
  _ <- cbr condition work exit

  _ <- setBlock work
  doWork index''
  _ <- br claim

  _ <- setBlock exit
  return ()

-- | Generates a loop over a range, handled together by all threads in the
-- threadblock. The loop is split in contiguous parts assigned to simd groups, and
-- within a simd group we use a strided loops with the simd group size as stride.
--
-- This function generates two variants. It specializes the code on whether
-- the tile is full.
loopInThreadblock
  :: Bool -- Descending
  -> Bool -- Loop peeling
  -> Int -- Items per thread, if the tile is full
  -> Operand Int -- Lower bound (inclusive)
  -> Operand Int -- Upper bound (exclusive)
  -> Operand Bool -- Whether the tile is full (i.e. upper - lower == perThread * #threads in threadblock)
  -- | Number of groups (sets with the same number of elements as the number of
  -- threads in a simd group) in the loop. Should be equal to ceil((upper-lower) / simdgroupSize)
  -> Operand Int32
  -- | Number of active simd groups
  -> Operand Int32
  -> (Operand Bool -> Maybe (Operand Int32) -> Operand Int -> Operand Int -> CodeGen Metal ())
  -> CodeGen Metal ()
loopInThreadblock descending peel perThread lower upper isFull groupCount activeSimdgroups body = do
  full    <- newBlock "threadblockloop.full"
  partial <- newBlock "threadblockloop.partial"
  exit    <- newBlock "threadblockloop.exit"
  _ <- cbr (OP_Bool isFull) full partial

  simdgroupSz <- threadsPerSimdgroup  >>= A.fromIntegral TypeWord32 numType
  laneIdx     <- threadIdxInSimdgroup >>= A.fromIntegral TypeWord32 numType 

  _ <- setBlock full
  -- The tile is full.
  -- Local 'do' to introduce variables locally to the full-mode
  do
    -- Start index for this simd group: lower + simdgroupSize * perThread * simdgroupIdx
    startIdx <- do
      a <- A.mul numType simdgroupSz (OP_Int $ integral TypeInt perThread)
      simdgroupIdx <- simdgroupIdxInThreadgroup >>= A.fromIntegral TypeWord32 numType
      b <- A.mul numType a simdgroupIdx
      A.add numType (OP_Int lower) b

    let ann = Loop.LoopNonEmpty : [Loop.LoopPeel | peel]

    Loop.loopWith ann descending (OP_Int $ integral TypeInt 0) (OP_Int $ integral TypeInt perThread) $ \(OP_Bool isFirstForThread) idxForThread -> do
      simdgroupBarrier
      OP_Int globalIdx <- A.mul numType idxForThread simdgroupSz >>= A.add numType laneIdx >>= A.add numType startIdx
      body isFirstForThread Nothing (op TypeInt idxForThread) globalIdx

  _ <- br exit

  _ <- setBlock partial
  -- Handle final, non-full tile
  do
    -- Distribute the groups over the simd group.
    -- The groups have the size of a simd group, so all (but the last, potentially)
    -- simd groups are full.
    -- First group index = groupCount * simdgroupIdx / activeSimdgroups
    -- Last index (exclusive) = groupCount * (simdgroupIdx + 1) / activeSimdgroups
    simdgroupIdx <- simdgroupIdxInThreadgroup >>= A.fromIntegral TypeWord32 numType
    A.when (A.lt singleType simdgroupIdx $ OP_Int32 activeSimdgroups) $ do
      groupFirst <- do
        a <- A.mul numType (OP_Int32 groupCount) simdgroupIdx
        b <- A.quot TypeInt32 a (OP_Int32 activeSimdgroups)
        A.fromIntegral TypeInt32 numType b
      groupLast <- do
        a <- A.add numType simdgroupIdx $ OP_Int32 $ integral TypeInt32 1
        b <- A.mul numType (OP_Int32 groupCount) a
        c <- A.quot TypeInt32 b (OP_Int32 activeSimdgroups)
        A.fromIntegral TypeInt32 numType c
      -- Number of groups for this simdgroup
      simdgroupGroupCount <- A.sub numType groupLast groupFirst

      startIdx <- do
        a <- A.mul numType simdgroupSz groupFirst
        A.add numType (OP_Int lower) a

      let ann = [Loop.LoopPeel | peel]

      Loop.loopWith ann descending (OP_Int $ integral TypeInt 0) simdgroupGroupCount $ \(OP_Bool isFirstForThread) idxForThread -> do
        simdgroupBarrier
        simdgroupFirst <- A.mul numType idxForThread simdgroupSz >>= A.add numType startIdx
        OP_Int globalIdx <- A.add numType simdgroupFirst laneIdx
        -- Compute the number of threads active in this simdgroup
        OP_Int32 activeInSimdgroup <- do
          a <- A.sub numType (OP_Int upper) simdgroupFirst
          b <- A.min singleType a simdgroupSz
          A.fromIntegral TypeInt numType b
        activeCount <- A.fromIntegral TypeInt32 numType (OP_Int32 activeInSimdgroup)

        A.when (A.lt singleType laneIdx activeCount) $
          body isFirstForThread (Just activeInSimdgroup) (op TypeInt idxForThread) globalIdx

  _ <- br exit

  _ <- setBlock exit
  return ()


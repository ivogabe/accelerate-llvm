{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TupleSections #-}
module Data.Array.Accelerate.LLVM.Metal.CodeGen.Scan
  ( scanSimdgroup
  , scanFromSMem
  , firstLane
  ) where

import Data.Array.Accelerate.LLVM.CodeGen.IR
import Data.Array.Accelerate.LLVM.Metal.Target (Metal)
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Simd
import Data.Array.Accelerate.LLVM.CodeGen.Monad
import Data.Array.Accelerate.LLVM.CodeGen.Constant
import qualified Data.Array.Accelerate.LLVM.CodeGen.Arithmetic as A
import Data.Array.Accelerate.Type
import LLVM.AST.Type.Representation
import Data.Array.Accelerate.AST hiding (undefs)
import Data.Array.Accelerate.LLVM.CodeGen.Default
import Data.Array.Accelerate.Representation.Type
import Data.Array.Accelerate.LLVM.CodeGen.Sugar
import Data.Array.Accelerate.LLVM.CodeGen.Loop
import Data.Array.Accelerate.LLVM.CodeGen.Array
import Prelude as P
import LLVM.AST.Type.Operand
import Data.Array.Accelerate.LLVM.CodeGen.Arithmetic
import Data.Array.Accelerate.LLVM.Metal.CodeGen.Base
import qualified Data.Array.Accelerate.LLVM.CodeGen.Loop as Loop

scanSimdgroup
    :: forall e.
       Direction
    -> ScanInclusiveness
    -> TypeR e
    -> Maybe (Bool, IRExp Metal e)               -- ^ Seed value, and whether the seed is the identity value
    -> IRFun2 Metal (e -> e -> e)                -- ^ combination function
    -> Maybe (Operands Word32)                  -- ^ number of items that will be reduced by this simdgroup, when Nothing all lanes are active
    -> Operands e                              -- ^ calling thread's input element
    -> CodeGen Metal (Operands e, Operands e)    -- ^ the scanned values and the reduced value. The latter is the same on all lanes of the simdgroup.
-- In an inclusive scan without a seed the first value is undefined.
scanSimdgroup dir ScanExclusive tp seed combine size' value = do
  lane <- threadIdxInSimdgroup >>= A.fromIntegral TypeWord32 numType
  isFirst <- firstLane dir size' >>= A.eq singleType lane

  (value', seed') <- case seed of
    Nothing -> return (value, Nothing)
    Just (True, s) -> do
      -- Seed is an identity value, so we don't need to combine it with the
      -- first value. We do need the seed, as the first lane of this exclusive
      -- scan needs this value.
      return (value, Just s)
    Just (False, s) -> do
      OP_Pair value' seed' <- A.ifThenElse (TupRpair tp tp, return isFirst)
        ( do
          seed' <- s
          value' <- case dir of
            LeftToRight -> app2 combine seed' value
            RightToLeft -> app2 combine value seed'
          return $ OP_Pair value' seed'
        )
        (return $ OP_Pair value $ undefs tp)
      return (value', Just $ return seed')
  (inclusive, reduced) <- scanSimdgroup dir ScanInclusive tp Nothing combine size' value'
  exclusive <- simdShuffle (shuffleOp dir) tp inclusive (liftWord32 1)
  case seed' of
    Nothing ->
      -- If there is no identity or seed, then the first value is undefined.
      -- Hence we don't need to 'fix' anything there.
      return (exclusive, reduced)
    Just seed'' -> do -- seed or identity
      seed''' <- seed''
      -- Change value of lane zero to the seed or identity
      result <- select tp isFirst seed''' exclusive
      return (result, reduced)
scanSimdgroup dir ScanInclusive tp (Just (False, seed)) combine size' value = do
  -- Inclusive scan with a seed, that is not the identity value.
  lane <- threadIdxInSimdgroup >>= A.fromIntegral TypeWord32 numType
  value' <- A.ifThenElse (tp, firstLane dir size' >>= A.eq singleType lane)
    ( do
      seed' <- seed
      case dir of
        LeftToRight -> app2 combine seed' value
        RightToLeft -> app2 combine value seed'
    )
    ( return value
    )
  scanSimdgroup dir ScanInclusive tp Nothing combine size' value'
scanSimdgroup dir ScanInclusive tp (Just (True, _)) combine size' value =
  -- An inclusive with an identity value as seed can ignore the seed.
  scanSimdgroup dir ScanInclusive tp Nothing combine size' value
scanSimdgroup dir ScanInclusive tp Nothing combine size' value = do
  lane <- threadIdxInSimdgroup
  count <- maybe threadsPerSimdgroup pure size'

  let indexR = TupRsingle scalarTypeWord32
  scanned <- Loop.iter [] indexR tp
    (A.liftWord32 1)
    value
    (\offset -> A.lt singleType offset count)
    (\offset -> A.add numType offset offset)
    (\offset acc -> do
      let condition = case dir of
            LeftToRight -> A.gte singleType lane offset
            RightToLeft -> do
              source <- A.add numType lane offset
              A.lte singleType source count

      sourceU <- A.fromIntegral TypeWord32 numType offset
      other <- simdShuffle (shuffleOp dir) tp acc sourceU

      A.ifThenElse (tp, condition)
        (do
           case dir of
             LeftToRight -> app2 combine other acc
             RightToLeft -> app2 combine acc other
        )
        (pure acc)
    )
  
  l <- case dir of
    LeftToRight -> A.sub numType count (liftWord32 1)
    RightToLeft -> pure $ liftWord32 0

  reduced <- simdShuffleIdx tp scanned l
  pure (scanned, reduced)

shuffleOp :: Direction -> ShuffleOp
shuffleOp LeftToRight = Up
shuffleOp RightToLeft = Down

-- TODO: validate whether this is correct
firstLane :: Direction -> Maybe (Operands Word32) -> CodeGen Metal (Operands Word32)
firstLane LeftToRight _ = return $ liftWord32 0
firstLane RightToLeft Nothing = do
  count <- threadsPerSimdgroup
  A.sub numType count $ liftWord32 1
firstLane RightToLeft (Just sz) = A.sub numType sz (liftWord32 1)

-- In a simd group, scan the values from shared memory. Computes a left-to-right
-- exclusive scan. The first value of the output is undefined, unless an
-- identity value is given. Returns the reduced value.
scanFromSMem
    :: forall e.
       Direction
    -> TypeR e
    -> Maybe (IRExp Metal e) -- Identity
    -> IRFun2 Metal (e -> e -> e)
    -> Operand Word32 -- Number of simd groups = number of used entries in shared memory
    -> TupR Operand (Distribute Ptr (Distribute SizedArray (BufferEltR e)))
    -> CodeGen Metal (Operands e)
scanFromSMem dir tp identity fun size' smem = do
    lane <- threadIdxInSimdgroup
    active <- A.lt singleType lane (OP_Word32 size')
    masked tp active $ do
      ptr <- A.fromIntegral TypeWord32 numType lane >>= tupleArrayGep tp smem
      value <- tupleLoad tp ptr
      (scanned, reduced) <- scanSimdgroup dir ScanExclusive tp ((True,) <$> identity) fun (Just $ OP_Word32 size') value
      tupleStore tp ptr scanned
      return reduced

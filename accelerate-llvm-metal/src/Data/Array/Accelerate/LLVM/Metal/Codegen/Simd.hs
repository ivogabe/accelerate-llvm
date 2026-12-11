{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Data.Array.Accelerate.LLVM.Metal.CodeGen.Simd
  ( simdFirst
  , simdAny
  , simdBroadcastFirst
  , simdgroupBarrier
  , threadGroupBarrier

  , ShuffleOp(..)
  , simdShuffle
  , simdShuffleIdx
  , simdShuffleUp
  , simdShuffleDown
  , simdShuffleXOR
  ) where

import Data.Array.Accelerate.LLVM.Metal.Target (Metal)
import Data.Array.Accelerate.LLVM.CodeGen.Monad
import LLVM.AST.Type.Function
import LLVM.AST.Type.Representation
import Data.Maybe
import Prelude as P
import Data.Array.Accelerate.LLVM.CodeGen.IR (Operands (..), IROP (..))
import Data.Array.Accelerate.LLVM.CodeGen.Base
import Data.Array.Accelerate.Representation.Type (TypeR, TupR (..))
import Data.Type.Equality ((:~:)(Refl))
import Control.Monad
import qualified Data.Array.Accelerate.LLVM.CodeGen.Constant as C
import qualified Data.Array.Accelerate.LLVM.CodeGen.Arithmetic as A
import Data.Array.Accelerate.Error
import LLVM.AST.Type.Operand
import Data.Primitive.Vec
import Data.Bits
import GHC.TypeLits
import Data.Proxy
import qualified Data.Array.Accelerate.LLVM.Internal.LLVMPretty     as LP
import LLVM.AST.Type.Name
import LLVM.AST.Type.Downcast
import Data.Primitive
import qualified Data.Array.Accelerate.LLVM.CodeGen.Constant as A
import LLVM.AST.Type.Instruction

-- | Below functions can be found as described in MSL language specs 6.10.2: SIMD-Group Functions
--
-- In the specs is stated that the following types are allowed:
-- the functions use the placeholder T to represent a scalar or vector of any integer or floating-point
-- type, except:
-- - bool
-- - bfloat
-- - long
-- - ulong
-- - void
-- - size_t
-- - ptrdiff_t
--
-- these types are accounted for by splitting up larger types (such as longs) into 2 32-bit values.
-- this follows the same pattern as the __shfl function in the PTX backend

-- | Returns true if the current thread is the first
--  active thread — the active thread with the
--  smallest index — in the current SIMD-group; otherwise, false.
--  The language specs defines simd_any in Table 6.14.
simdFirst :: CodeGen Metal (Operands Bool)
simdFirst = call (Body (PrimType BoolPrimType) Nothing "air.simd_is_first")
  ArgumentsNil
  [NoUnwind, Convergent]

-- | This function returns true if at least one active thread evaluates expr to true.
--   The language specs defines simd_any in Table 6.14.
simdAny :: Operands Bool -> CodeGen Metal (Operands Bool)
simdAny (OP_Bool p) = call (Lam BoolPrimType "expr" $ Body (PrimType BoolPrimType) Nothing "air.simd_any")
  (ArgumentsCons p [] ArgumentsNil)
  [NoUnwind, Convergent]

-- TODO: simdBroadcastFirst and simdShuffle share quite some logic for converting values to 32-bit values
-- This may be abstracted away

-- | Broadcasts data from the first active thread
--   (the active thread with the smallest index)
--  in the SIMD-group to all active threads.
simdBroadcastFirst :: TypeR a -> Operands a -> CodeGen Metal (Operands a)
simdBroadcastFirst = go
  where
    go :: TypeR s -> Operands s -> CodeGen Metal (Operands s)
    go TupRunit         OP_Unit       = return OP_Unit
    go (TupRpair aR bR) (OP_Pair a b) = OP_Pair <$> go aR a <*> go bR b
    go (TupRsingle t)   a             = scalar t a

    scalar :: ScalarType s -> Operands s -> CodeGen Metal (Operands s)
    scalar (SingleScalarType t) = single t
    scalar (VectorScalarType t) = vector t

    single :: SingleType s -> Operands s -> CodeGen Metal (Operands s)
    single (NumSingleType t) = num t

    vector :: forall n s. VectorType (Vec n s) -> Operands (Vec n s) -> CodeGen Metal (Operands (Vec n s))
    vector v@(VectorType w t) a
      | SingleDict <- singleDict t
      = let bytes = sizeOf (undefined::s)
            (m,r) = P.quotRem (w * bytes) 4

            withSomeNat :: Int -> (forall m. KnownNat m => Proxy m -> b) -> b
            withSomeNat n k =
              case someNatVal (toInteger n) of
                Nothing          -> error "Welcome to overthinkers club. The first rule of overthinkers club is: yet to be decided."
                Just (SomeNat p) -> k p
         in
         if r == 0
            -- bitcast into a <m x i32> vector
            -- special case for a single element vector
            then
              if m == 1
                 then do
                   b <- A.bitcast (VectorScalarType v) (scalarType @Int32) a
                   c <- integral (integralType @Int32) b
                   A.bitcast scalarType (VectorScalarType v) c

                 else
                   let vec :: forall m. KnownNat m => Proxy m -> CodeGen Metal (Operands (Vec n s))
                       vec _ = do
                         let v' = VectorType m (singleType @Int32)

                         b <- A.bitcast (VectorScalarType v) (VectorScalarType v') a

                         let c = op v' b

                             repack :: Int32 -> CodeGen Metal (Operands (Vec m Int32))
                             repack 0 = return $ ir v' (A.undef (VectorScalarType v'))
                             repack i = do
                               d <- instr $ ExtractElement (i-1) c
                               e <- integral integralType d
                               f <- repack (i-1)
                               instr $ InsertElement (i-1) (op v' f) (op integralType e)

                         h <- repack (P.fromIntegral m)
                         A.bitcast (VectorScalarType v') (VectorScalarType v) h
                   in
                   withSomeNat m vec

            -- Round up to the next multiple of 32:
            --
            --   1. bitcast to an integer of the same number of bits: e.g. bitcast <3 x i16> i48
            --   2. extend that to the next multiple of 32: e.g. zext i48 i64
            --   3. bitcast to <m+1 x i32>: e.g. bitcast i64 <2 x i32>
            --
            else
              let raw :: LP.Type -> LP.Instr -> CodeGen Metal (LP.Typed LP.Value)
                  raw ty ins = do
                    name <- freshLocalName
                    instr_ (LP.Result (nameToPrettyI name) ins [] [])
                    return (LP.Typed ty (LP.ValIdent (nameToPrettyI name)))

                  rawUp :: Type u -> LP.Instr -> CodeGen Metal (Operand u)
                  rawUp ty ins = do
                    name <- freshLocalName
                    instr_ (LP.Result (nameToPrettyI name) ins [] [])
                    return (LocalReference ty name)

                  vec :: forall m. KnownNat m => Proxy m -> CodeGen Metal (Operands (Vec n s))
                  vec _ = do
                    let t0Up :: Type (Vec n s)
                        t0Up = PrimType (ScalarPrimType (VectorScalarType v))
                        t0 = downcast t0Up

                        t1 = LP.PrimType (LP.Integer (P.fromIntegral ((w*bytes) * 8)))
                        t2 = LP.PrimType (LP.Integer (P.fromIntegral ((m+1) * 4 * 8)))

                        v' :: VectorType (Vec m Int32)
                        v' = VectorType (m+1) (singleType @Int32)
                        t3Up :: Type (Vec m Int32)
                        t3Up = PrimType (ScalarPrimType (VectorScalarType v'))
                        t3 = downcast t3Up

                    b <- raw t1 (LP.Conv LP.BitCast (downcast (op v a)) t1)
                    c <- raw t2 (LP.Conv (LP.ZExt False) b t2)
                    d <- rawUp t3Up (LP.Conv LP.BitCast c t3)
                    e <- vector v' (ir v' d)
                    f <- raw t2 (LP.Conv LP.BitCast (downcast (op v' e)) t2)
                    g <- raw t1 (LP.Conv (LP.Trunc False False) f t1)
                    h <- rawUp t0Up (LP.Conv LP.BitCast g t0)
                    return (ir v h)
               in withSomeNat (m+1) vec

    num :: NumType s -> Operands s -> CodeGen Metal (Operands s)
    num (IntegralNumType t) = integral t
    num (FloatingNumType t) = floating t

    integral :: forall s. IntegralType s -> Operands s -> CodeGen Metal (Operands s)
    integral TypeInt32 a = simdBroadcastOp (scalarType @Int32) a
    integral t         a
      | IntegralDict <- integralDict t
      = case finiteBitSize (undefined::s) of
          64 -> do
            let ta = SingleScalarType (NumSingleType (IntegralNumType t))
                tb = scalarType @(Vec 2 Int32)

            b <- A.bitcast ta tb a
            c <- vector (VectorType 2 singleType) b
            A.bitcast tb ta c

          _  -> do
            b <- A.fromIntegral t (numType @Int32) a
            c <- integral integralType b
            A.fromIntegral integralType (IntegralNumType t) c

    floating :: FloatingType s -> Operands s -> CodeGen Metal (Operands s)
    floating TypeFloat  a = simdBroadcastOp (scalarType @Float) a
    floating TypeDouble _ = internalError "Double is not supported in Metal Backend"
    floating TypeHalf   a = do
      b <- A.bitcast scalarType (scalarType @Int16) a
      c <- integral integralType b
      A.bitcast scalarType (scalarType @Half) c

simdBroadcastOp :: ScalarType a -> Operands a -> CodeGen Metal (Operands a)
simdBroadcastOp t a 
  | Refl <- scalarTypeIsResult t =
    call (Lam (ScalarPrimType t) "expr" $ Body (PrimType (ScalarPrimType t)) Nothing (funcName t))
      (ArgumentsCons (op t a) [] ArgumentsNil)
      [NoUnwind, Convergent]
  where 
    base :: Label
    base = "air.simd_broadcast_first"

    funcName :: ScalarType a -> Label
    funcName (SingleScalarType (NumSingleType (IntegralNumType TypeInt32)))  = base <> ".s.i32"
    funcName (SingleScalarType (NumSingleType (IntegralNumType TypeWord32))) = base <> ".u.i32"
    funcName (SingleScalarType (NumSingleType (IntegralNumType TypeInt16)))  = base <> ".s.i16"
    funcName (SingleScalarType (NumSingleType (IntegralNumType TypeWord16))) = base <> ".u.i16"
    funcName (SingleScalarType (NumSingleType (FloatingNumType TypeFloat)))  = base <> ".f32"
    funcName _ = internalError "illegal type in simd broadcast op"

-- | All threads in a SIMD-group executing the
--  kernel, fragment, mesh, or object need to
--  execute this function before any thread can
--  continue execution beyond the
--  simdgroup_barrier.
--  
--  When generating the LLVM code for this Metal snippet:
--    simdgroup_barrier(mem_flags::mem_threadgroup);
--  it emits:
--    tail call void @air.simdgroup.barrier(i32 2, i32 4)
simdgroupBarrier :: CodeGen Metal ()
simdgroupBarrier = void $ call (Lam primType "flags" $ Lam primType "scope" $ Body VoidType (Just Tail) "air.simdgroup.barrier")
  (ArgumentsCons (C.integral TypeInt32 2) [] $ ArgumentsCons (C.integral TypeInt32 4) [] ArgumentsNil)
  [NoUnwind, Convergent]

-- | All threads in a threadgroup executing the
--  kernel, fragment, mesh, or object need to
--  execute this function before any thread can
--  continue execution beyond the threadgroup_barrier.
--
--  When generating the LLVM code for this Metal snippet:
--    threadgroup_barrier(mem_flags::mem_threadgroup);
--  it emits:
--    tail call void @air.wg.barrier(i32 2, i32 1)
-- TODO: move this to a different file
threadGroupBarrier :: CodeGen Metal ()
threadGroupBarrier = void $ call (Lam primType "flags" $ Lam primType "scope" $ Body VoidType (Just Tail) "air.wg.barrier")
  (ArgumentsCons (C.integral TypeInt32 2) [] $ ArgumentsCons (C.integral TypeInt32 1) [] ArgumentsNil)
  [NoUnwind, Convergent]

data ShuffleOp
  = Idx  -- air.simd_shuffle
  | Up   -- air.simd_shuffle_up
  | Down -- air.simd_shuffle_down
  | XOR  -- air.simd_shuffle_xor

simdShuffleIdx, simdShuffleUp, simdShuffleDown, simdShuffleXOR
  :: TypeR a
  -> Operands a
  -> Operands Word32
  -> CodeGen Metal (Operands a)
simdShuffleIdx  = simdShuffle Idx
simdShuffleUp   = simdShuffle Up
simdShuffleDown = simdShuffle Down
simdShuffleXOR  = simdShuffle XOR

-- | Performs a SIMD-group shuffle
-- The implementation closely follows that of __shfl in the PTX backend.
simdShuffle
  :: ShuffleOp
  -> TypeR a
  -> Operands a
  -> Operands Word32
  -> CodeGen Metal (Operands a)
simdShuffle sop tR val delta = go tR val
  where
    delta' :: CodeGen Metal (Operand Word16)
    delta' = op integralType <$> A.fromIntegral TypeWord32 numType delta

    go :: TypeR s -> Operands s -> CodeGen Metal (Operands s)
    go TupRunit         OP_Unit       = return OP_Unit
    go (TupRpair aR bR) (OP_Pair a b) = OP_Pair <$> go aR a <*> go bR b
    go (TupRsingle t)   a             = scalar t a

    scalar :: ScalarType s -> Operands s -> CodeGen Metal (Operands s)
    scalar (SingleScalarType t) = single t
    scalar (VectorScalarType t) = vector t

    single :: SingleType s -> Operands s -> CodeGen Metal (Operands s)
    single (NumSingleType t) = num t

    vector :: forall n s. VectorType (Vec n s) -> Operands (Vec n s) -> CodeGen Metal (Operands (Vec n s))
    vector v@(VectorType w t) a
      | SingleDict <- singleDict t
      = let bytes = sizeOf (undefined::s)
            (m,r) = P.quotRem (w * bytes) 4

            withSomeNat :: Int -> (forall m. KnownNat m => Proxy m -> b) -> b
            withSomeNat n k =
              case someNatVal (toInteger n) of
                Nothing          -> error "Welcome to overthinkers club. The first rule of overthinkers club is: yet to be decided."
                Just (SomeNat p) -> k p
         in
         if r == 0
            -- bitcast into a <m x i32> vector
            -- special case for a single element vector
            then
              if m == 1
                 then do
                   b <- A.bitcast (VectorScalarType v) (scalarType @Int32) a
                   c <- integral (integralType @Int32) b
                   A.bitcast scalarType (VectorScalarType v) c

                 else
                   let vec :: forall m. KnownNat m => Proxy m -> CodeGen Metal (Operands (Vec n s))
                       vec _ = do
                         let v' = VectorType m (singleType @Int32)

                         b <- A.bitcast (VectorScalarType v) (VectorScalarType v') a

                         let c = op v' b

                             repack :: Int32 -> CodeGen Metal (Operands (Vec m Int32))
                             repack 0 = return $ ir v' (A.undef (VectorScalarType v'))
                             repack i = do
                               d <- instr $ ExtractElement (i-1) c
                               e <- integral integralType d
                               f <- repack (i-1)
                               instr $ InsertElement (i-1) (op v' f) (op integralType e)

                         h <- repack (P.fromIntegral m)
                         A.bitcast (VectorScalarType v') (VectorScalarType v) h
                   in
                   withSomeNat m vec

            -- Round up to the next multiple of 32:
            --
            --   1. bitcast to an integer of the same number of bits: e.g. bitcast <3 x i16> i48
            --   2. extend that to the next multiple of 32: e.g. zext i48 i64
            --   3. bitcast to <m+1 x i32>: e.g. bitcast i64 <2 x i32>
            --
            else
              let raw :: LP.Type -> LP.Instr -> CodeGen Metal (LP.Typed LP.Value)
                  raw ty ins = do
                    name <- freshLocalName
                    instr_ (LP.Result (nameToPrettyI name) ins [] [])
                    return (LP.Typed ty (LP.ValIdent (nameToPrettyI name)))

                  rawUp :: Type u -> LP.Instr -> CodeGen Metal (Operand u)
                  rawUp ty ins = do
                    name <- freshLocalName
                    instr_ (LP.Result (nameToPrettyI name) ins [] [])
                    return (LocalReference ty name)

                  vec :: forall m. KnownNat m => Proxy m -> CodeGen Metal (Operands (Vec n s))
                  vec _ = do
                    let t0Up :: Type (Vec n s)
                        t0Up = PrimType (ScalarPrimType (VectorScalarType v))
                        t0 = downcast t0Up

                        t1 = LP.PrimType (LP.Integer (P.fromIntegral ((w*bytes) * 8)))
                        t2 = LP.PrimType (LP.Integer (P.fromIntegral ((m+1) * 4 * 8)))

                        v' :: VectorType (Vec m Int32)
                        v' = VectorType (m+1) (singleType @Int32)
                        t3Up :: Type (Vec m Int32)
                        t3Up = PrimType (ScalarPrimType (VectorScalarType v'))
                        t3 = downcast t3Up

                    b <- raw t1 (LP.Conv LP.BitCast (downcast (op v a)) t1)
                    c <- raw t2 (LP.Conv (LP.ZExt False) b t2)
                    d <- rawUp t3Up (LP.Conv LP.BitCast c t3)
                    e <- vector v' (ir v' d)
                    f <- raw t2 (LP.Conv LP.BitCast (downcast (op v' e)) t2)
                    g <- raw t1 (LP.Conv (LP.Trunc False False) f t1)
                    h <- rawUp t0Up (LP.Conv LP.BitCast g t0)
                    return (ir v h)
               in withSomeNat (m+1) vec

    num :: NumType s -> Operands s -> CodeGen Metal (Operands s)
    num (IntegralNumType t) = integral t
    num (FloatingNumType t) = floating t

    integral :: forall s. IntegralType s -> Operands s -> CodeGen Metal (Operands s)
    integral TypeInt32 a = do
      d <- delta'
      shuffleOp sop ShuffleInt32 d a
    integral t         a
      | IntegralDict <- integralDict t
      = case finiteBitSize (undefined::s) of
          64 -> do
            let ta = SingleScalarType (NumSingleType (IntegralNumType t))
                tb = scalarType @(Vec 2 Int32)
            --
            b <- A.bitcast ta tb a
            c <- vector (VectorType 2 singleType) b
            A.bitcast tb ta c

          _  -> do
            b <- A.fromIntegral t (numType @Int32) a
            c <- integral integralType b
            A.fromIntegral integralType (IntegralNumType t) c

    floating :: FloatingType s -> Operands s -> CodeGen Metal (Operands s)
    floating TypeFloat  a =  do
      d <-  delta'
      shuffleOp sop ShuffleFloat d a
    floating TypeDouble _ = internalError "Double is not supported in Metal Backend"
    floating TypeHalf   a = do
      b <- A.bitcast scalarType (scalarType @Int16) a
      c <- integral integralType b
      A.bitcast scalarType (scalarType @Half) c

data ShuffleType a where
  ShuffleInt32 :: ShuffleType Int32
  ShuffleFloat :: ShuffleType Float

shuffleOp
    :: forall a.
       ShuffleOp
    -> ShuffleType a
    -> Operand Word16
    -> Operands a                 -- value to give
    -> CodeGen Metal (Operands a) -- value received
shuffleOp sop t delta val
  | Refl <- result t = do
  let
      asm   = "air.simd_shuffle"
           <> case sop of
                Idx  -> "."
                Up   -> "_up."
                Down -> "_down."
                XOR  -> "_xor."
           <> case t of
                ShuffleInt32 -> "s.i32"
                ShuffleFloat -> "f32"

      t_val = case t of
                ShuffleInt32 -> primType :: PrimType Int32
                ShuffleFloat -> primType :: PrimType Float
  call
    (lamUnnamed t_val $ lamUnnamed primType $ Body (PrimType t_val) (Just Tail) asm)
    (ArgumentsCons (op t_val val) [] $ ArgumentsCons delta [] ArgumentsNil)
    [Convergent, NoUnwind, InaccessibleMemOnly]
  where
    result :: ShuffleType a -> a :~: Result a
    result ShuffleFloat = Refl
    result ShuffleInt32 = Refl

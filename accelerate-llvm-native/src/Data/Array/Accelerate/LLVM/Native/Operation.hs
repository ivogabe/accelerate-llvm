{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeFamilies    #-}
{-# LANGUAGE ViewPatterns    #-}

-- |
-- Module      : Data.Array.Accelerate.LLVM.Native.Accelerate
-- Copyright   : [2014..2022] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--

module Data.Array.Accelerate.LLVM.Native.Operation
  where

-- accelerate

import Data.Array.Accelerate.AST.Exp
import Data.Array.Accelerate.AST.Operation
import Data.Array.Accelerate.AST.Partitioned
import Data.Array.Accelerate.AST.Kernel
import Data.Array.Accelerate.Analysis.Hash.Exp
import Data.Array.Accelerate.Analysis.Hash.Operation
import Data.Array.Accelerate.Backend
import Data.Array.Accelerate.Trafo.Fusion
import Data.Array.Accelerate.Trafo.Partitioning.ILP.Graph
import Data.Array.Accelerate.Trafo.Partitioning.ILP.Labels
import Data.Array.Accelerate.Trafo.Partitioning.ILP.ConstraintLanguage (Constraint (..))
import Data.Array.Accelerate.Trafo.Exp.Substitution
import Data.Array.Accelerate.Trafo.Operation.Bounds
import Data.Array.Accelerate.Representation.Array (ArrayR(..))
import Data.Array.Accelerate.Representation.Shape (ShapeR (..), rank)
import Data.Array.Accelerate.Representation.Type (TupR (..))
import Data.Array.Accelerate.Representation.Ground
import Data.Array.Accelerate.Type (scalarTypeInt)
import Data.Array.Accelerate.Trafo.Partitioning.ILP.LinearConstraint
import Data.Array.Accelerate.Trafo.Partitioning.ILP.Solver
import qualified Data.Array.Accelerate.Sugar.Foreign as Sugar
import qualified Data.Array.Accelerate.LLVM.Native.CodeGen.Base as CodeGen
import Lens.Micro
import Lens.Micro.Mtl

import qualified Data.Map as M
import qualified Data.Set as S
import Foreign.Ptr
import Control.Monad.State.Strict
import Data.Typeable
import Data.ByteString.Builder
import Data.String
import Language.Haskell.TH (CodeQ)

data NativeOp (fusible :: IsFusible) t where
  NMap         :: NativeOp Fusible (Fun' (s -> t)    -> In sh s -> Out sh  t -> ())
  NBackpermute :: NativeOp Fusible (Fun' (sh' -> sh) -> In sh t -> Out sh' t -> ())
  NGenerate    :: NativeOp Fusible (Fun' (sh -> t)              -> Out sh  t -> ())
  NPermute     :: NativeOp Fusible (Fun' (e -> e -> e)
                                 -> Mut sh' e
                                 -> In sh (PrimMaybe (sh', e))
                                 -> ())
  NPermute'    :: NativeOp Fusible (Mut sh' e
                                 -> In sh (PrimMaybe (sh', e))
                                 -> ())
  NScan        :: !Direction
               -> NativeOp Fusible (Fun' (e -> e -> e)
                                 -> Exp' e
                                 -> In (sh, Int) e
                                 -> Out (sh, Int) e
                                 -> ())
  NScan1       :: !Direction
               -> NativeOp Fusible (Fun' (e -> e -> e)
                                 -> In (sh, Int) e
                                 -> Out (sh, Int) e
                                 -> ())
  NScan'       :: !Direction
               -> NativeOp Fusible (Fun' (e -> e -> e)
                                 -> Exp' e
                                 -> In (sh, Int) e
                                 -> Out (sh, Int) e
                                 -> Out sh e
                                 -> ())
  NFold        :: NativeOp Fusible (Fun' (e -> e -> e)
                                 -> Exp' e
                                 -> In (sh, Int) e
                                 -> Out sh e
                                 -> ())
  NFold1       :: NativeOp Fusible (Fun' (e -> e -> e)
                                 -> In (sh, Int) e
                                 -> Out sh e
                                 -> ())

  -- | Operation via foreign function interface
  NForeign     :: !String
               -> !Bool -- whether this operation allows in-place updates
               -> !Int -- size of (word-aligned) kernel memory in bytes
               -> !(ForeignAfun f)
               -> !(CodeQ (ForeignAfun f))
               -> NativeOp NonFusible f

type ForeignAfun f = FunPtr (CodeGen.KernelType (SFunToEnv (FirstOrderSArgs f)))

instance PrettyOperation NativeOp where
  prettyOperation NMap         = "map"
  prettyOperation NBackpermute = "backpermute"
  prettyOperation NGenerate    = "generate"
  prettyOperation NPermute     = "permute"
  prettyOperation NPermute'    = "permuteUnique"
  prettyOperation (NScan dir) = case dir of
    LeftToRight -> "scanl"
    RightToLeft -> "scanr"
  prettyOperation (NScan1 dir) = case dir of
    LeftToRight -> "scanl1"
    RightToLeft -> "scanr1"
  prettyOperation (NScan' dir) = case dir of
    LeftToRight -> "scanl'"
    RightToLeft -> "scanr'"
  prettyOperation NFold        = "fold"
  prettyOperation NFold1       = "fold1"
  prettyOperation (NForeign name _ _ _ _) = fromString $ "foreign." ++ name

instance NFDataOp NativeOp where
  rnfOp !_ = ()

instance OperationBounds NativeOp where
  boundsOptimizeOp = \case
    NMap -> boundsOptimizeMap
    NGenerate -> boundsOptimizeGenerate
    NBackpermute -> boundsOptimizeBackpermute
    NScan _ -> boundsOptimizeScan
    NScan1 _ -> boundsOptimizeScan1
    NScan' _ -> boundsOptimizeScan'
    NFold -> boundsOptimizeFold
    NFold1 -> boundsOptimizeFold1
    _ -> boundsOptimizeOpDefault

instance LowerAcc NativeOp where
  mkMap         a b c   = Exec (ExecOp FusibleR NMap)         (a :>: b :>: c :>:       ArgsNil)
  mkBackpermute a b c   = Exec (ExecOp FusibleR NBackpermute) (a :>: b :>: c :>:       ArgsNil)
  mkGenerate    a b     = Exec (ExecOp FusibleR NGenerate)    (a :>: b :>:             ArgsNil)
  mkScan dir f (Just seed) i o
    = Exec (ExecOp FusibleR $ NScan dir) (f :>: seed :>: i :>: o :>: ArgsNil)
  mkScan dir f Nothing i o
    = Exec (ExecOp FusibleR $ NScan1 dir) (f :>: i :>: o :>: ArgsNil)
  mkScan' dir f seed i o1 o2
    = Exec (ExecOp FusibleR $ NScan' dir) (f :>: seed :>: i :>: o1 :>: o2 :>: ArgsNil)
  mkPermute (Just a) b c = Exec (ExecOp FusibleR NPermute) (a :>: b :>: c :>: ArgsNil)
  mkPermute Nothing a b = Exec (ExecOp FusibleR NPermute') (a :>: b :>: ArgsNil)
  mkFold a (Just seed) b c = Exec (ExecOp FusibleR NFold) (a :>: seed :>: b :>: c :>: ArgsNil)
  mkFold a Nothing b c = Exec (ExecOp FusibleR NFold1) (a :>: b :>: c :>: ArgsNil)

  mkForeign _ (ff :: asm (as -> bs)) as
    | Just Refl        <- eqT @asm @ForeignAcc
    , ForeignAcc _ asm <- ff = Just $ asm as
    | otherwise              = Nothing

instance SimplifyOperation NativeOp where
  detectCopy NMap         = detectMapCopies
  detectCopy NBackpermute = detectBackpermuteCopies
  detectCopy _            = const []

instance SLVOperation NativeOp where
  slvOperation NGenerate    = defaultSlvGenerate    NGenerate
  slvOperation NMap         = defaultSlvMap         NMap
  slvOperation NBackpermute = defaultSlvBackpermute NBackpermute
  slvOperation _ = Nothing

instance EncodeOperation NativeOp where
  encodeOperation NMap         = intHost $(hashQ ("Map" :: String))
  encodeOperation NBackpermute = intHost $(hashQ ("Backpermute" :: String))
  encodeOperation NGenerate    = intHost $(hashQ ("Generate" :: String))
  encodeOperation NPermute     = intHost $(hashQ ("Permute" :: String))
  encodeOperation NPermute'    = intHost $(hashQ ("Permute'" :: String))
  encodeOperation (NScan LeftToRight)  = intHost $(hashQ ("Scanl" :: String))
  encodeOperation (NScan RightToLeft)  = intHost $(hashQ ("Scanr" :: String))
  encodeOperation (NScan1 LeftToRight) = intHost $(hashQ ("Scanl1" :: String))
  encodeOperation (NScan1 RightToLeft) = intHost $(hashQ ("Scanr1" :: String))
  encodeOperation (NScan' LeftToRight) = intHost $(hashQ ("Scanl'" :: String))
  encodeOperation (NScan' RightToLeft) = intHost $(hashQ ("Scanr'" :: String))
  encodeOperation NFold        = intHost $(hashQ ("Fold" :: String))
  encodeOperation NFold1       = intHost $(hashQ ("Fold1" :: String))
  encodeOperation (NForeign name inplace' kernelMem _ptr _code) =
    intHost $(hashQ ("Foreign" :: String))
      <> (int8 $ if inplace' then 1 else 0)
      <> intHost kernelMem
      <> intHost (length name)
      <> stringUtf8 name

instance SetOpIndices NativeOp where
  setOpIndices _ NGenerate _ idxArgs = Just $ Right idxArgs -- Generate has no In arrays
  setOpIndices _ NMap _ (_ :>: _ :>: IdxArgIdx d i :>: ArgsNil)
    = Just $ Right $ IdxArgNone :>: IdxArgIdx d i :>: IdxArgIdx d i :>: ArgsNil
  setOpIndices _ NMap _ _ = error "Missing indices for NMap"
  setOpIndices _ NBackpermute _ _ = Just $ Left IsBackpermute
  setOpIndices _ (NScan _) _ (_ :>: _ :>: _ :>: IdxArgIdx d i :>: ArgsNil)
    -- Annotate the input with an index.
    -- Don't annotate the output. We don't fuse over the output of a normal scan,
    -- as the output of a scan is one longer than the input.
    -- We do fuse the other scans (scan' and scan1).
    = Just $ Right $ IdxArgNone :>: IdxArgNone :>: IdxArgIdx d i :>: IdxArgNone :>: ArgsNil
  setOpIndices _ (NScan _) _ _ = error "Missing indices for NScan"
  setOpIndices _ (NScan1 _) _ (_ :>: _ :>: IdxArgIdx d i :>: ArgsNil)
    = Just $ Right $ IdxArgNone :>: IdxArgIdx d i :>: IdxArgIdx d i :>: ArgsNil
  setOpIndices _ (NScan1 _) _ _ = error "Missing indices for NScan1"
  setOpIndices _ (NScan' _) _ (_ :>: _ :>: _ :>: IdxArgIdx d i :>: o :>: ArgsNil)
    = Just $ Right $ IdxArgNone :>: IdxArgNone :>: IdxArgIdx d i :>: IdxArgIdx d i :>: o :>: ArgsNil
  setOpIndices _ (NScan' _) _ _ = error "Missing indices for NScan'"
  setOpIndices indexVar NFold _ (_ :>: _ :>: _ :>: IdxArgIdx d i :>: ArgsNil)
    | Just i' <- indexVar d
    = Just $ Right $
      IdxArgNone :>: IdxArgNone :>: IdxArgIdx (d + 1) (i `TupRpair` TupRsingle (Var scalarTypeInt i')) :>: IdxArgIdx d i :>: ArgsNil
    | otherwise
    = Nothing
  setOpIndices _ NFold _ _ = error "Missing indices for NFold"
  setOpIndices indexVar NFold1 _ (_ :>: _ :>: IdxArgIdx d i :>: ArgsNil)
    | Just i' <- indexVar d
    = Just $ Right $
      IdxArgNone :>: IdxArgIdx (d + 1) (i `TupRpair` TupRsingle (Var scalarTypeInt i')) :>: IdxArgIdx d i :>: ArgsNil
    | otherwise
    = Nothing
  setOpIndices _ NFold1 _ _ = error "Missing indices for NFold1"
  setOpIndices indexVar NPermute (_ :>: _ :>: ArgArray _ (ArrayR shr _) _ _ :>: _) (_ :: IdxArgs idxEnv f)
    | Just i <- findIndex shr
    = Just $ Right $
      IdxArgNone :>: IdxArgNone :>: IdxArgIdx (rank shr) i :>: ArgsNil
    | otherwise
    = Nothing
    where
      findIndex :: ShapeR sh -> Maybe (ExpVars idxEnv sh)
      findIndex ShapeRz = Just TupRunit
      findIndex (ShapeRsnoc shr')
        | Just a <- findIndex shr'
        , Just b <- indexVar (rank shr')
        = Just $ a `TupRpair` TupRsingle (Var scalarTypeInt b)
        | otherwise = Nothing
  setOpIndices indexVar NPermute' (_ :>: ArgArray _ (ArrayR shr _) _ _ :>: _) (_ :: IdxArgs idxEnv f)
    | Just i <- findIndex shr
    = Just $ Right $
      IdxArgNone :>: IdxArgIdx (rank shr) i :>: ArgsNil
    | otherwise
    = Nothing
    where
      findIndex :: ShapeR sh -> Maybe (ExpVars idxEnv sh)
      findIndex ShapeRz = Just TupRunit
      findIndex (ShapeRsnoc shr')
        | Just a <- findIndex shr'
        , Just b <- indexVar (rank shr')
        = Just $ a `TupRpair` TupRsingle (Var scalarTypeInt b)
        | otherwise = Nothing

  getOpLoopDirections (NScan dir) _ (_ :>: _ :>: IdxArgIdx _ i :>: _)
    | _ `TupRpair` TupRsingle var' <- i = [(varIdx var', dir')]
    where
      dir' = case dir of
        LeftToRight -> LoopAscending
        RightToLeft -> LoopDescending
  getOpLoopDirections (NScan1 dir) _ (_ :>: _ :>: IdxArgIdx _ i :>: _)
    | _ `TupRpair` TupRsingle var' <- i = [(varIdx var', dir')]
    where
      dir' = case dir of
        LeftToRight -> LoopAscending
        RightToLeft -> LoopDescending
  getOpLoopDirections (NScan' dir) _ (_ :>: _ :>: _ :>: IdxArgIdx _ i :>: _)
    | _ `TupRpair` TupRsingle var' <- i = [(varIdx var', dir')]
    where
      dir' = case dir of
        LeftToRight -> LoopAscending
        RightToLeft -> LoopDescending
  getOpLoopDirections NFold _ (_ :>: _ :>: IdxArgIdx _ i :>: _)
    | _ `TupRpair` TupRsingle var' <- i = [(varIdx var', LoopMonotone)]
  getOpLoopDirections NFold1 _ (_ :>: IdxArgIdx _ i :>: _)
    | _ `TupRpair` TupRsingle var' <- i = [(varIdx var', LoopMonotone)]
  getOpLoopDirections _ _ _ = []

instance FusionOp NativeOp where
  fusionOp NGenerate (_ :>: output :>: ArgsNil) = do
    dir <- freshDir
    outputFusible dir output
  fusionOp NMap (_ :>: input :>: output :>: ArgsNil) = do
    dir <- freshDir
    inputFusible dir input
    outputFusible dir output
  fusionOp (NScan d) (_ :>: _ :>: input :>: output :>: ArgsNil) = do
    dir <- dirConst' d
    inputFusible dir input
    outputStrict output
  fusionOp (NScan1 d) (_ :>: input :>: output :>: ArgsNil) = do
    dir <- dirConst' d
    inputFusible dir input
    outputFusible dir output
  fusionOp (NScan' d) (_ :>: _ :>: input :>: output :>: outputFold :>: ArgsNil) = do
    dir <- dirConst' d
    dirFold <- freshDirManifest
    inputFusible dir input
    outputFusible dir output
    outputFusible dirFold outputFold
  fusionOp NFold (_ :>: _ :>: input :>: output :>: ArgsNil) = do
    -- TODO: This does not allow a fold to fuse into a backpermute.
    -- Previous implementation of fusion did allow this, and set the
    -- input direction equal to the output direction. That does prevent
    -- fusion in other cases, and feels like a hack.
    -- Should we reimplement that, implement these constraints differently,
    -- or is it ok to not fuse this?
    -- The reason we need to be careful here, is that the input of the fold
    -- cannot be made manifest, if the fold only outputs for a few rows of the
    -- input. Same for fold1.
    dirIn <- freshDirManifest
    dirOut <- freshDirManifest
    inputFusible dirIn input
    outputFusible dirOut output
  fusionOp NFold1 (_ :>: input :>: output :>: ArgsNil) = do
    dirIn <- freshDirManifest
    dirOut <- freshDirManifest
    inputFusible dirIn input
    outputFusible dirOut output
  fusionOp NPermute (_ :>: _ :>: input :>: ArgsNil) = do
    dir <- freshDirManifest
    inputFusible dir input
  fusionOp NPermute' (_ :>: input :>: ArgsNil) = do
    dir <- freshDirManifest
    inputFusible dir input
  fusionOp NBackpermute (_ :>: input :>: output :>: ArgsNil) = do
    (dirIn, _) <- freshConstDir
    dirOut <- freshDir
    inputFusible dirIn input
    outputFusible dirOut output

-- TODO: factor out more common parts of mkGraph
-- TODO: do the TODO's in here, and also do them in the Interpreter
-- TODO: constraints and bounds for the new variable(s)
-- TODO: remove commented out old code
instance MakesILP NativeOp where
  type BackendArg NativeOp = Int -- direction: used to separate clusters later, preventing accidental horizontal fusion of backpermutes
  defaultBA :: BackendArg NativeOp
  defaultBA = 0

  mkGraph :: Node Comp
          -> NativeOp Fusible args
          -> LabelledArgs env args
          -> State (BackendGraphState NativeOp env) ()
  mkGraph c@(Node _i _) NBackpermute (_fun :>: L _ lIn :>: L _ lOut :>: ArgsNil) = do
    let bsIn  = getLabelArrDeps lIn
    let bsOut = getLabelArrDeps lOut
    wsIn <- use $ allWriters bsIn
    fusionILP.constraints %= (
        <> [SameFoldSize c]
        <> [SameFoldSizeIfFused w c | w <- S.toList wsIn]
        <> [SameDirection [] (S.toList $ S.map (c,) bsOut)]
        <> [PinnedDirection c (S.toList $ S.map (,c) bsIn) []])
    fusionILP.bounds %= (<> defaultBounds bsIn c bsOut)
    -- Different order, so no in-place paths.

  mkGraph c NGenerate (_fun :>: L _ lOut :>: ArgsNil) = do
    let bsOut = getLabelArrDeps lOut
    fusionILP.constraints %= (
        <> [SameDirection [] (S.toList $ S.map (c,) bsOut)])
    fusionILP.bounds %= (<> defaultBounds mempty c bsOut)
    -- No input, so no in-place paths.

  mkGraph c NMap (L (ArgFun fun) _ :>: L _ lIn :>: L _ lOut :>: ArgsNil) = do
    let bsIn  = getLabelArrDeps lIn
    let bsOut = getLabelArrDeps lOut
    wsIn <- use $ allWriters $ getLabelArrDeps lIn
    fusionILP.constraints %= (
        <> [SameFoldSize c]
        <> [SameFoldSizeIfFused w c | w <- S.toList wsIn]
        <> [SameDirection (S.toList $ S.map (,c) bsIn) (S.toList $ S.map (c,) bsOut)])
    fusionILP.bounds %= (<> defaultBounds bsIn c bsOut)
    fusionILP.inplacePaths %= case isIdentity fun of
      Just Refl -> (<> mkUnitInplacePaths (Number nComps * Number nComps) c lIn lOut)
      _         -> (<> mkUnitInplacePaths 1 c lIn lOut)

  mkGraph c NPermute (_fun :>: L _ lTargets :>: L _ lIn :>: ArgsNil) = do
    let bsTargets = getLabelArrDeps lTargets
    let bsIn      = getLabelArrDeps lIn
    wsTargets <- use $ allWriters bsTargets
    wsIn      <- use $ allWriters bsIn
    fusionILP %= wsTargets `allBefore` c
    fusionILP.constraints %= (
        <> [SameFoldSize c]
        <> [SameFoldSizeIfFused w c | w <- S.toList wsIn])
    fusionILP.bounds %= (<> foldMap (\v -> lowerUpper (-2) (ReadDir v c) (-1)) bsIn
                         <> foldMap (equal (-3) . WriteDir c)    bsTargets)
    -- No output, so no in-place paths.

  mkGraph c NPermute' (L _ lTargets :>: L _ lIn :>: ArgsNil) = do
    let bsTargets = getLabelArrDeps lTargets
    let bsIn      = getLabelArrDeps lIn
    wsTargets <- use $ allWriters bsTargets
    wsIn      <- use $ allWriters bsIn
    fusionILP %= wsTargets `allBefore` c
    fusionILP.constraints %= (
        <> [SameFoldSize c]
        <> [SameFoldSizeIfFused w c | w <- S.toList wsIn])
    fusionILP.bounds %= (<> foldMap (\v -> lowerUpper (-2) (ReadDir v c) (-1)) bsIn
                         <> foldMap (equal (-3) . WriteDir c) bsTargets)
    -- No output, so no in-place paths.

  mkGraph c (NScan (dirToInt -> dir)) (_fun :>: _exp :>: L _ lIn :>: L _ lOut :>: ArgsNil) = do
    let bsIn  = getLabelArrDeps lIn
    let bsOut = getLabelArrDeps lOut
    wsIn <- use $ allWriters $ getLabelArrDeps lIn
    fusionILP.constraints %= (
        <> [SameFoldSize c]
        <> [SameFoldSizeIfFused w c | w <- S.toList wsIn])
    fusionILP.bounds %= (<> foldMap (equal dir  . (`ReadDir` c)) bsIn
                         <> foldMap (equal (-3) . WriteDir c) bsOut)
    -- Output size is one larger, so no in-place paths.

  mkGraph c (NScan1 (dirToInt -> dir)) (_fun :>: L _ lIn :>: L _ lOut :>: ArgsNil) = do
    let bsIn  = getLabelArrDeps lIn
    let bsOut = getLabelArrDeps lOut
    wsIn <- use $ allWriters bsIn
    fusionILP.constraints %= (
        <> [SameFoldSize c]
        <> [SameFoldSizeIfFused w c | w <- S.toList wsIn])
    fusionILP.bounds %= (<> foldMap (equal dir . (`ReadDir` c)) bsIn
                         <> foldMap (equal dir . WriteDir c) bsOut)
    fusionILP.inplacePaths %= (<> mkUnitInplacePaths 1 c lIn lOut)

  mkGraph c (NScan' (dirToInt -> dir)) (_fun :>: _exp :>: L _ lIn :>: L _ lOut1 :>: L _ lOut2 :>: ArgsNil) = do
    let bsIn   = getLabelArrDeps lIn
    let bsOut1 = getLabelArrDeps lOut1
    let bsOut2 = getLabelArrDeps lOut2
    wsIn <- use $ allWriters $ getLabelArrDeps lIn
    fusionILP.constraints %= (
        <> [NewFoldSize c]
        <> [SameFoldSizeIfFused w c | w <- S.toList wsIn])
    fusionILP.bounds %= (<> foldMap (equal dir . (`ReadDir` c)) bsIn
                         <> foldMap (equal dir . WriteDir c) (bsOut1 <> bsOut2))
    fusionILP.inplacePaths %= (<> mkUnitInplacePaths 1 c lIn lOut1)

  mkGraph c NFold (_fun :>: _exp :>: L _ lIn :>: L _ lOut :>: ArgsNil) = do
    let bsIn  = getLabelArrDeps lIn
    let bsOut = getLabelArrDeps lOut
    wsIn <- use $ allWriters bsIn
    fusionILP.constraints %= (
        <> [NewFoldSize c]
        <> [SameFoldSizeIfFused w c | w <- S.toList wsIn]
        <> [SameDirection (S.toList $ S.map (,c) bsIn) (S.toList $ S.map (c,) bsOut)])
    fusionILP.bounds %= (<> defaultBounds bsIn c bsOut)
    -- Not the same shape, so no in-place paths.

  mkGraph c NFold1 (_fun :>: L _ lIn :>: L _ lOut :>: ArgsNil) = do
    let bsIn  = getLabelArrDeps lIn
    let bsOut = getLabelArrDeps lOut
    wsIn <- use $ allWriters bsIn
    fusionILP.constraints %= (
        <> [NewFoldSize c]
        <> [SameFoldSizeIfFused w c | w <- S.toList wsIn]
        <> [SameDirection (S.toList $ S.map (,c) bsIn) (S.toList $ S.map (c,) bsOut)])
    fusionILP.bounds %= (<> defaultBounds bsIn c bsOut)
    -- Not the same shape, so no in-place paths.

  opInplace (NForeign _ inplace' _ _ _) = inplace'

  labelLabelledArg :: Solution -> Node Comp -> LabelledArg env a -> LabelledArgOp NativeOp env a
  labelLabelledArg vars c (L x@(ArgArray In  _ _ _) y) = LOp x y (vars M.! ReadDir  (getLabelArrDep y) c)
  labelLabelledArg vars c (L x@(ArgArray Out _ _ _) y) = LOp x y (vars M.! WriteDir c (getLabelArrDep y))
  labelLabelledArg _ _ (L x y) = LOp x y 0

  -- For each label: If the output is manifest, then its direction is negative (i.e. not in a backpermuted order)
  finalize :: FusionGraph -> [Constraint]
  finalize g = map NegativeDirIfManifest $ S.toList $ g^.writeEdges

defaultBounds :: Nodes GVal -> Node Comp -> Nodes GVal -> Bounds
defaultBounds bsIn c bsOut = foldMap (lower (-2) . (`ReadDir` c)) bsIn
                          <> foldMap (lower (-2) . WriteDir c) bsOut

-- | Foreign functions in the Native backend.
--
-- TODO: Could we generalize this data type and move it to Accelerate, by
-- adding a 'target' type parameter? The Typeable checks could then be done
-- on target
data ForeignAcc f where
  ForeignAcc :: String
             -> (forall env. GroundVars env (LoweredArrays as) -> OperationAcc NativeOp env (LoweredArrays bs))
             -> ForeignAcc (as -> bs)

instance Sugar.Foreign ForeignAcc where
  strForeign (ForeignAcc s _) = s

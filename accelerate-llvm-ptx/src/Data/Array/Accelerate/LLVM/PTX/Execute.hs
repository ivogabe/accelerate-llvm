{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-orphans #-}
-- |
-- Module      : Data.Array.Accelerate.LLVM.PTX.Execute
-- Copyright   : [2014..2020] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--

module Data.Array.Accelerate.LLVM.PTX.Execute (
  {- instance Execute UniformScheduleRC PTXKernel -}
) where

import Data.Array.Accelerate.Analysis.Match
import Data.Array.Accelerate.Array.Buffer
import Data.Array.Accelerate.AST.Idx
import Data.Array.Accelerate.AST.IdxSet                             ( IdxSet )
import qualified Data.Array.Accelerate.AST.IdxSet                   as IdxSet
import Data.Array.Accelerate.AST.Execute
import Data.Array.Accelerate.AST.Kernel
import Data.Array.Accelerate.AST.LeftHandSide
import Data.Array.Accelerate.AST.Schedule
import Data.Array.Accelerate.AST.Schedule.Uniform
import Data.Array.Accelerate.Error
import Data.Array.Accelerate.Lifetime
--import Data.Array.Accelerate.Representation.Array
import Data.Array.Accelerate.Representation.Shape
import Data.Array.Accelerate.Representation.Type
import Data.Array.Accelerate.Type
import Data.Array.Accelerate.Interpreter                            ( evalExp, EvalArrayInstr(..) )

--import Data.Array.Accelerate.LLVM.State

import Data.Array.Accelerate.LLVM.PTX.Execute.Buffer
import Data.Array.Accelerate.LLVM.PTX.Execute.Environment
import Data.Array.Accelerate.LLVM.PTX.Execute.Par
import Data.Array.Accelerate.LLVM.PTX.Kernel
import Data.Array.Accelerate.LLVM.PTX.Execute.Stream (Stream)
import qualified Data.Array.Accelerate.LLVM.PTX.Execute.Event       as Event
import Data.Array.Accelerate.LLVM.PTX.Link.Object

-- import Data.Array.Accelerate.LLVM.Execute

--import Data.Array.Accelerate.LLVM.PTX.Analysis.Launch               ( multipleOf )
-- import Data.Array.Accelerate.LLVM.PTX.Array.Data
-- import Data.Array.Accelerate.LLVM.PTX.Array.Prim                    ( memsetArrayAsync )
-- import Data.Array.Accelerate.LLVM.PTX.Execute.Async
-- import Data.Array.Accelerate.LLVM.PTX.Execute.Environment
-- import Data.Array.Accelerate.LLVM.PTX.Execute.Marshal
-- import Data.Array.Accelerate.LLVM.PTX.Execute.Stream                ( Stream )
-- import Data.Array.Accelerate.LLVM.PTX.Link
import Data.Array.Accelerate.LLVM.PTX.Target
import Data.Array.Accelerate.LLVM.PTX.State
-- import qualified Data.Array.Accelerate.LLVM.PTX.Debug               as Debug
-- import qualified Data.Array.Accelerate.LLVM.PTX.Execute.Event       as Event

import qualified Foreign.CUDA.Driver                                as CUDA
--import qualified Foreign.CUDA.Driver.Stream                         as CUDA

import Control.Monad                                                ( forM_, unless )
import Control.Monad.Reader                                         ( asks )
import Control.Monad.State                                          ( liftIO )
import Control.Concurrent.MVar
import Data.Maybe                                                   ( fromMaybe )
import qualified Data.Text                                          as Text

instance Execute UniformScheduleFunRC PTXKernel where
  data Linked UniformScheduleFunRC PTXKernel t = PTXLinked (UniformScheduleFunRC PTXKernel () t)

  linkAfunSchedule = PTXLinked

  executeAfunSchedule _ (PTXLinked f) = executeFun f

executeFun :: UniformScheduleFunRC PTXKernel () f -> IOFun f
executeFun (Sbody _) = return ()
executeFun (Slam lhs1 (Slam lhs2 f)) = \a -> \b ->
  executeFun (Slam (LeftHandSidePair lhs1 lhs2) f) (a, b)
executeFun (Slam lhs (Sbody body)) = \arguments -> evalPTX defaultTarget $ evalPar $ do
  arguments' <- baseToValues (lhsToTupR lhs) arguments
  env <- executeBind Empty lhs arguments'
  execute env body

executeUnaryFun :: Gamma env -> UniformScheduleFunRC PTXKernel env (s -> ()) -> Distribute Value s -> Par ()
executeUnaryFun env (Slam lhs (Sbody body)) arguments = do
  env' <- executeBind env lhs arguments
  execute env' body

executeBinaryFun :: Gamma env -> UniformScheduleFunRC PTXKernel env (a -> b -> ()) -> Distribute Value a -> Distribute Value b -> Par ()
executeBinaryFun env (Slam lhs1 (Slam lhs2 f)) a b = executeUnaryFun env (Slam (LeftHandSidePair lhs1 lhs2) f) (a, b)

executeTernaryFun :: Gamma env -> UniformScheduleFunRC PTXKernel env (a -> b -> c -> ()) -> Distribute Value a -> Distribute Value b -> Distribute Value c -> Par ()
executeTernaryFun env (Slam lhs1 (Slam lhs2 f)) a b = executeBinaryFun env (Slam (LeftHandSidePair lhs1 lhs2) f) (a, b)

execute :: Gamma env -> UniformScheduleRC PTXKernel env -> Par ()
execute env = \case
  Return -> return ()
  Alet lhs bnd next -> do
    bnd' <- executeBinding env (lhsToTupR lhs) bnd
    env' <- executeBind env lhs bnd'
    execute env' next
  Effect effect next -> do
    executeEffect env effect
    execute env next
  Acond cond split true false next
    | Released subTrue true' <- leadingRelease true
    , Released subFalse false' <- leadingRelease false
    -> do
      let cond' = case prj' (varIdx cond) env of
            ValueScalar _ c -> c
      if cond' == 1 then do
        (env', _) <- executeSplitRelease env split subTrue
        execute env' true'
      else do
        (env', _) <- executeSplitRelease env split subFalse
        execute env' false'
      -- The reference counts of bindings in the environment were already
      -- updated in the true and false branch. Here we do not need to update
      -- these counts, but we do need to construct the new environment.
      let envNext = subsetEnv (splitSubsetRight split) env
      execute envNext next
  Awhile split1 split2 io step initial next -> do
    (envI, env') <- executeSplitEnv env split1
    executeAwhileInitial envI split1 initial
    executeAwhile env' split2 io step (prjVars initial envI) next
  AwhileSeq split1 split2 io step initial next -> do
    (envI, env') <- executeSplitEnv env split1
    executeAwhileInitial envI split1 initial
    executeAwhileSeq env' split2 io step (prjVars initial envI) next
  Spawn split a b -> do
    (env1, env2) <- executeSplitEnv env split
    spawnPar (execute env1 a)
    execute env2 b
  Release sub next -> do
    env' <- executeRelease env sub
    execute env' next

executeBinding :: Gamma env -> BasesR t -> Binding env t -> Par (Distribute Value t)
executeBinding env baseTp = \case
  Compute expr -> do
    result <- evalExp expr $ evalArrayInstr env
    return $ scalarToValues (mapTupR expectScalarType baseTp) result
  NewSignal _ -> do
    signal <- liftIO signalNew -- sets reference count to 2: one for Signal, one for SignalResolver
    return (ValueSignal signal, ValueSignalResolver signal)
  NewRef _ -> do
    r <- liftIO refNew
    return (ValueRef r, ValueOutputRef r)
  Alloc shr tp sh -> do
    let n = size' shr $ prjVars sh env
    ValueBuffer <$> mallocDevice tp n
  Use tp _ buffer ->
    ValueBuffer <$> copyToDevice tp buffer
  Unit var -> case prj' (varIdx var) env of
    ValueScalar tp value -> do
      mbuffer@(MutableBuffer buffer) <- liftIO $ newBuffer tp 1
      liftIO $ writeBuffer tp mbuffer 0 value
      ValueBuffer <$> copyToDevice tp (Buffer buffer)
    _ -> internalError "Buffer impossible"
  RefRead ref -> case prj' (varIdx ref) env of
    ValueScalar _ _ -> internalError "Ref impossible"
    ValueRef r -> do
      value <- refRead False r
      -- TODO: Optimize for common case where next instruction is Release that
      -- drops 'ref'. We can then use `refRead True', and avoid a
      -- retain & direct release on ref. These reference count updates
      -- cancel each other out.
      case reprIsSingle @Value @_ @Value value of
        Refl -> return value
  where
    expectScalarType :: BaseR tp -> ScalarType tp
    expectScalarType (BaseRground (GroundRscalar tp)) = tp
    expectScalarType _ = internalError "Expected scalar type"

executeEffect :: forall env. Gamma env -> Effect PTXKernel env -> Par ()
executeEffect env = \case
  Exec _ kernelFun (args :: SArgs env fun) -> case kernelFunKernel kernelFun of
    PTXKernelGpu kernel -> do
      -- Execute a kernel on the GPU (not a foreign kernel)
      stream <- asks ptxStream

      -- Allocate kernel memory
      -- TODO: Pre-allocate these like we do in Native, instead of allocating them per kernel launch?
      (kernelMemoryLifetime, kernelMemoryPtr) <-
        if kernelMemorySize kernel == 0 then
          return (Nothing, CUDA.nullDevPtr)
        else do
          PTXBuffer _ lifetime <- mallocDevice (scalarTypeWord8) (kernelMemorySize kernel)
          return (Just lifetime, unsafeGetValue lifetime)

      let (lifetimes, intArgs, args') = kernelArgs env args
      let intArgs' = reverse intArgs
      let n = product
            $ fmap (\idx -> fromMaybe (internalError "Expected Int argument for kernel grid size") $ intArgs' Prelude.!! idxToInt idx)
            $ kernelElements kernel
      -- Kernels with 1-dimensional folds and scans always need to be started
      -- with at least 1 thread block. Other kernels may be skipped if their
      -- input is empty.
      -- TODO: Only perform the 'max 1' when the kernel contains a dim1 fold
      -- or scan.
      let maxGridSize = max 1 $ (n + kernelElementsPerThread kernel - 1) `div` kernelElementsPerThread kernel

      locks <- unsafeGetValue <$> liftPar (asks ptxLocks)

      case kernelInit kernel of
        Just p -> do
          liftIO $ launch p stream 1 kernelMemoryPtr locks args'
          -- Ensure 'touchLifetime' is called when we next synchronise.
          cleanUpTouchLifetime $ kernelPhaseLinked p
        Nothing -> return ()

      -- We start a kernel with the grid size being the minimum of the
      -- iteration size ('maxGridSize') and the maximum number of threads the GPU can
      -- concurrently run for this kernel (computed in 'launchConfig').
      -- To simplify things, we could also always launch the latter number of
      -- threads and ignore the input size (the code in the kernel works with
      -- any grid size).
      unless (n == 0 && kernelSkipEmpty kernel) $ liftIO $ launch (kernelMain kernel) stream maxGridSize kernelMemoryPtr locks args'

      -- Ensure 'touchLifetime' is called when we next synchronise.
      cleanUpTouchLifetime $ kernelPhaseLinked $ kernelMain kernel

      mapM_ (\(Exists l) -> cleanUpTouchLifetime l) lifetimes
      case kernelMemoryLifetime of
        Just l -> cleanUpTouchLifetime l
        Nothing -> return ()
      liftPar (asks ptxLocks) >>= cleanUpTouchLifetime
    PTXKernelForeign (PTXForeignKernel _ fun) -> do
      -- Execute a foreign kernel.
      -- These 'kernels' are represented as host-side functions, and these may
      -- start any actual GPU kernels on the CUDA Stream passed to them.
      stream <- asks ptxStream
      let (args', lifetimes) = kernelForeignArgs @() env args ()
      ForeignCleanup cleanUp <- liftIO $ fun stream args'
      mapM_ (\(Exists l) -> cleanUpTouchLifetime l) lifetimes
      mapM_ cleanUpIO cleanUp
  SignalAwait signals -> do
    stream <- asks ptxStream
    liftIO $ forM_ signals $ \signal -> case prj' signal env of
      ValueSignal (PTXSignal _ eventVar) -> do
        event <- readMVar eventVar
        Event.after event stream
      ValueScalar _ _ -> internalError "Signal impossible"
  SignalResolve signals -> do
    stream <- asks ptxStream
    -- TODO: Instead of creating an Event per signal, we could consider to
    -- create one Event for the entire SignalResolve. We do need to introduce
    -- an additional layer of reference counting then, since multiple
    -- PTXSignals will then point to the same SignalResolve.
    forM_ signals $ \signalIdx -> case prj' signalIdx env of
      ValueSignalResolver signal@(PTXSignal _ eventVar) -> do
        event <- liftPar $ Event.waypoint stream
        liftIO $ putMVar eventVar event
        -- SignalResolvers contribute to ref count as 1, until signal is resolved
        liftIO $ signalReleaseBy 1 signal
      ValueScalar _ _ -> internalError "SignalResolver impossible"
  RefWrite refVar valueVar
    | ValueOutputRef r <- prj' (varIdx refVar) env
    , value <- prj' (varIdx valueVar) env
    , Refl <- reprIsSingle @Value @_ @Value value -> do
      refWrite False r value
      -- TODO: Optimize for common case where next instruction is Release that
      -- drops 'valueVar'. We can then use `refWrite True', and avoid a
      -- retain & direct release on valueVar. These reference count updates
      -- cancel each other out.
    | otherwise -> internalError "Ref or scalar impossible"
  Aassert msg cond -> do
    result <- evalExp cond $ evalArrayInstr env
    unless (result == 1) $ errorWithoutStackTrace $ "\n*** Assertion failed: " ++ Text.unpack msg
  Atrace{} -> internalError "TODO: Support Atrace in PTX"

size' :: ShapeR sh -> Distribute Value sh -> Int
size' ShapeRz _ = 1
size' (ShapeRsnoc shr) (sh, ValueScalar _ sz)
  | sz <= 0 = 0
  | otherwise = size' shr sh * sz

-- Execute a device function with the given thread configuration and function
-- parameters.
--
launch :: HasCallStack => PTXKernelPhase f -> Stream -> Int -> CUDA.DevicePtr Word8 -> CUDA.DevicePtr Word8 -> [CUDA.FunParam] -> IO ()
launch kernel stream n kernelMemory locks args = do
  let obj = unsafeGetValue $ kernelPhaseLinked kernel
  let cta = (kernelObjThreadBlockSize obj, 1, 1)
  let grid = (kernelObjThreadBlocks obj n, 1, 1)
  let smem = kernelObjSharedMemBytes obj
  CUDA.launchKernel (kernelObjFun obj) grid cta smem (Just stream) (CUDA.VArg kernelMemory : CUDA.VArg locks : reverse args)

kernelArgs :: Gamma env -> SArgs env f -> ([Exists Lifetime], [Maybe Int], [CUDA.FunParam])
kernelArgs _ ArgsNil = ([], [], [])
kernelArgs env (SArgScalar (Var tp idx) :>: args) = case prj' idx env of
  ValueScalar _ value
    | ScalarDict <- scalarDict tp ->
      let
        intArg :: Maybe Int
        intArg = case tp of
          SingleScalarType (NumSingleType (IntegralNumType TypeInt)) -> Just value
          _ -> Nothing
      in
        (lifetimes, intArg : intArgs, CUDA.VArg value : args')
  _ -> internalError "Scalar impossible"
  where
    (lifetimes, intArgs, args') = kernelArgs env args
kernelArgs env (SArgBuffer _ (Var _ idx) :>: args) = case prj' idx env of
  ValueBuffer (PTXBuffer _ lifetime) ->
    (Exists lifetime : lifetimes, Nothing : intArgs, CUDA.VArg (unsafeGetValue lifetime) : args')
  ValueScalar _ _ -> internalError "Scalar impossible"
  where
    (lifetimes, intArgs, args') = kernelArgs env args

-- @accum@ is ambiguous; explicit type applications are needed.
kernelForeignArgs :: forall accum env f. Gamma env -> SArgs env f -> ForeignArgs accum -> (ForeignArgs (SFunToEnv' f accum), [Exists Lifetime])
kernelForeignArgs _ ArgsNil accum = (accum, [])
kernelForeignArgs env (SArgScalar (Var (tp :: ScalarType e) idx) :>: args) accum =
  case prj' idx env of
    ValueScalar _ value
      | Refl <- foreignArgScalar tp -> kernelForeignArgs @(accum, e) env args (accum, value)
    _ -> internalError "Scalar impossible"
kernelForeignArgs env (SArgBuffer _ (Var (_ :: GroundR (Buffer e)) idx) :>: args) accum =
  case prj' idx env of
    ValueBuffer (PTXBuffer _ lifetime) ->
      (Exists lifetime :) <$>
        kernelForeignArgs @(accum, Buffer e) env args (accum, unsafeGetValue lifetime)
    ValueScalar _ _ -> internalError "Scalar impossible"

evalArrayInstr :: Gamma env -> EvalArrayInstr Par (ArrayInstr env)
evalArrayInstr env = EvalArrayInstr $ \instr arg -> case instr of
  Index (Var gtp bufferIdx)
    | GroundRbuffer tp <- gtp
    , ValueBuffer buffer <- prj' bufferIdx env ->
      readFromDevice tp buffer arg
    | otherwise -> internalError "Buffer impossible"
  Parameter (Var _ idx) -> case prj' idx env of
    ValueScalar _ value -> return value
    _ -> internalError "Scalar impossible"

executeAwhile
  :: Gamma env
  -> Split True env envS envN
  -> InputOutputR input output
  -> UniformScheduleFunRC PTXKernel envS (input -> Output PrimBool -> output -> ())
  -> Distribute Value input
  -> UniformScheduleRC PTXKernel envN
  -> Par ()
executeAwhile env split io step input next = do
  -- Reference counting:
  -- At the beginning of each iteration, we increment the reference counts of
  -- all free variables of the step function. The step function then 'owns'
  -- these references, and will decrement their reference counts or return
  -- those values.
  --
  -- At the end of the loop, before we execute 'next',
  -- we decrement the reference counts of all terms used by step that are not
  -- used by 'next' (ie 'splitOnlyLeft split').
  --
  -- Here we increment the bindings used by the step function:
  retain env (IdxSet.splitLeft split)

  -- Set up the output variables for this iteration (and the input for the next)
  signal@(PTXSignal _ eventVar) <- liftIO signalNew
  r <- liftIO refNew
  (output, nextInput) <- bindAwhileIO io

  -- Check condition when it is available
  spawnPar $ do
    stream <- asks ptxStream
    event <- liftIO $ readMVar eventVar
    liftIO $ Event.after event stream
    liftIO $ signalReleaseBy 1 signal
    condition <- refRead True r
    case condition of
      ValueScalar _ c
        | c == 1 -> executeAwhile env split io step nextInput next
        | otherwise -> do
          -- End of the while loop
          -- Release bindings only used by step function
          release env (IdxSet.splitOnlyLeft split)
          let env' = subsetEnv (splitSubsetRight split) env
          execute env' next

  -- Execute a step
  let env' = subsetEnv (splitSubsetLeft split) env
  executeTernaryFun env' step input (ValueSignalResolver signal, ValueOutputRef r) output

executeAwhileSeq
  :: Gamma env
  -> Split True env envS envN
  -> InputOutputR input output
  -> UniformScheduleFunRC PTXKernel envS (input -> OutputRef PrimBool -> output -> ())
  -> Distribute Value input
  -> UniformScheduleRC PTXKernel envN
  -> Par ()
executeAwhileSeq env split io step input next = do
  -- Reference counting: same as in 'executeAwhile'
  retain env (IdxSet.splitLeft split)

  -- Set up the output variables for this iteration (and the input for the next)
  r <- liftIO refNew
  (output, nextInput) <- bindAwhileIO io

  -- Execute a step
  let envS = subsetEnv (splitSubsetLeft split) env
  executeTernaryFun envS step input (ValueOutputRef r) output

  -- Check condition
  condition <- refRead True r
  case condition of
    ValueScalar _ c
      | c == 1 -> executeAwhileSeq env split io step nextInput next
      | otherwise -> do
        release env (IdxSet.splitOnlyLeft split)
        let envN = subsetEnv (splitSubsetRight split) env
        execute envN next

bindAwhileIO :: InputOutputR input output -> Par (Distribute Value output, Distribute Value input)
bindAwhileIO InputOutputRsignal = do
  signal <- liftIO signalNew
  return (ValueSignalResolver signal, ValueSignal signal)
bindAwhileIO (InputOutputRref _) = do
  r <- liftIO refNew
  return (ValueOutputRef r, ValueRef r)
bindAwhileIO (InputOutputRpair io1 io2) = do
  (output1, input1) <- bindAwhileIO io1
  (output2, input2) <- bindAwhileIO io2
  return ((output1, output2), (input1, input2))
bindAwhileIO InputOutputRunit =
  return ((), ())

executeRelease :: Gamma env -> Subset env env' -> Par (Gamma env')
executeRelease env subset = do
  release env $ IdxSet.subsetDropped subset
  return $ subsetEnv subset env

executeSplitEnv :: Gamma env -> Split True env env1 env2 -> Par (Gamma env1, Gamma env2)
executeSplitEnv env split = do
  retain env $ IdxSet.splitBoth split
  return
    ( subsetEnv (splitSubsetLeft split) env
    , subsetEnv (splitSubsetRight split) env )

executeSplitRelease :: Gamma env -> Split True env env1 env2 -> Subset env1 env1' -> Par (Gamma env1', Gamma env2)
executeSplitRelease env split subLeft = do
  let subLeft' = splitSubsetLeft split `composeSubsets` subLeft
  retain env (IdxSet.splitRight split IdxSet.\\ IdxSet.subsetDropped subLeft')
  return
    ( subsetEnv (splitSubsetLeft split `composeSubsets` subLeft) env
    , subsetEnv (splitSubsetRight split) env )

release :: Gamma env -> IdxSet env -> Par ()
release env set = IdxSet.envForEach env set $ releaseValueBy 1

retain :: Gamma env -> IdxSet env -> Par ()
retain env set = IdxSet.envForEach env set $ retainValueBy 1

-- | Returns whether values of this type track a reference count
needsRC :: BaseR t -> Bool
needsRC = \case
  BaseRground (GroundRscalar _) -> False
  -- TODO: Make more accurate, more types do not need RC
  _ -> True

executeAwhileInitial :: Gamma envI -> Split True env envI env' -> BaseVars envI t -> Par ()
executeAwhileInitial env split initial =
  forM_ (awhileInitialRCRetains needsRC split initial)
    $ \(Exists var, count) -> retainValueBy count $ prj' (varIdx var) env

-- | Binds new values in an environment, based on a LeftHandSide.
-- If values are ignored (ie bound to LeftHandSideWildcard), their reference
-- count is decremented (released).
executeBind :: Gamma env -> BLeftHandSide t env env' -> Distribute Value t -> Par (Gamma env')
executeBind env lhs values = do
  go lhs values
  return $ push' env (lhs, values)
  where
    -- Releases (decrements the reference count) of bindings that are not used
    go :: BLeftHandSide s e1 e2 -> Distribute Value s -> Par ()
    go (LeftHandSideSingle _) _ = return ()
    go (LeftHandSidePair l1 l2) (v1, v2) = go l1 v1 >> go l2 v2
    go (LeftHandSideWildcard t) v = releaseValues t v

    releaseValues :: forall s. BasesR s -> Distribute Value s -> Par ()
    releaseValues TupRunit _ = return ()
    releaseValues (TupRpair t1 t2) (v1, v2) = releaseValues t1 v1 >> releaseValues t2 v2
    releaseValues (TupRsingle t) v
      | Refl <- reprIsSingle @BaseR @s @Value t
      = releaseValueBy 1 v

{- -- Skeleton implementation
-- -----------------------

-- Simple kernels just need to know the shape of the output array
--
{-# INLINE simpleOp #-}
simpleOp
    :: HasCallStack
    => ShortByteString
    -> ArrayR (Array sh e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> sh
    -> Par PTX (Future (Array sh e))
simpleOp name repr exe gamma aenv sh =
  withExecutable exe $ \ptxExecutable -> do
    future <- new
    result <- allocateRemote repr sh
    --
    let paramR = TupRsingle $ ParamRarray repr
    cleanup <- executeOp (ptxExecutable !# name) gamma aenv (arrayRshape repr) sh paramR result
    putCleanup future cleanup result
    return future

-- Mapping over an array can ignore the dimensionality of the array and
-- treat it as its underlying linear representation.
--
{-# INLINE mapOp #-}
mapOp
    :: HasCallStack
    => Maybe (a :~: b)
    -> ArrayR (Array sh a)
    -> TypeR b
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Array sh a
    -> Par PTX (Future (Array sh b))
mapOp inplace repr tp exe gamma aenv input@(shape -> sh) =
  withExecutable exe $ \ptxExecutable -> do
    let reprOut = ArrayR (arrayRshape repr) tp
    future <- new
    result <- case inplace of
                Just Refl -> return input
                Nothing   -> allocateRemote reprOut sh
    --
    let paramsR = TupRsingle (ParamRarray reprOut) `TupRpair` TupRsingle (ParamRarray repr)
    cleanup <- executeOp (ptxExecutable !# "map") gamma aenv (arrayRshape repr) sh paramsR (result, input)
    putCleanup future cleanup result
    return future

{-# INLINE generateOp #-}
generateOp
    :: HasCallStack
    => ArrayR (Array sh e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> sh
    -> Par PTX (Future (Array sh e))
generateOp = simpleOp "generate"

{-# INLINE transformOp #-}
transformOp
    :: HasCallStack
    => ArrayR (Array sh a)
    -> ArrayR (Array sh' b)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> sh'
    -> Array sh a
    -> Par PTX (Future (Array sh' b))
transformOp repr repr' exe gamma aenv sh' input =
  withExecutable exe $ \ptxExecutable -> do
    future <- new
    result <- allocateRemote repr' sh'
    let paramsR = TupRsingle (ParamRarray repr') `TupRpair` TupRsingle (ParamRarray repr)
    cleanup <- executeOp (ptxExecutable !# "transform") gamma aenv (arrayRshape repr') sh' paramsR (result, input)
    putCleanup future cleanup result
    return future

{-# INLINE backpermuteOp #-}
backpermuteOp
    :: HasCallStack
    => ArrayR (Array sh e)
    -> ShapeR sh'
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> sh'
    -> Array sh e
    -> Par PTX (Future (Array sh' e))
backpermuteOp (ArrayR shr tp) shr' = transformOp (ArrayR shr tp) (ArrayR shr' tp)

-- There are two flavours of fold operation:
--
--   1. If we are collapsing to a single value, then multiple thread blocks are
--      working together. Since thread blocks synchronise with each other via
--      kernel launches, each block computes a partial sum and the kernel is
--      launched recursively until the final value is reached.
--
--   2. If this is a multidimensional reduction, then each inner dimension is
--      handled by a single thread block, so no global communication is
--      necessary. Furthermore are two kernel flavours: each innermost dimension
--      can be cooperatively reduced by (a) a thread warp; or (b) a thread
--      block. Currently we always use the first, but require benchmarking to
--      determine when to select each.
--
{-# INLINE fold1Op #-}
fold1Op
    :: HasCallStack
    => ArrayR (Array sh e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array sh e))
fold1Op repr exe gamma aenv arr@(delayedShape -> sh@(sx, sz))
  = boundsCheck "empty array" (sz > 0)
  $ case size (ShapeRsnoc $ arrayRshape repr) sh of
      0 -> newFull =<< allocateRemote repr sx  -- empty, but possibly with one or more non-zero dimensions
      _ -> foldCore repr exe gamma aenv arr

{-# INLINE foldOp #-}
foldOp
    :: HasCallStack
    => ArrayR (Array sh e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array sh e))
foldOp repr exe gamma aenv arr@(delayedShape -> sh@(sx, _))
  = case size (ShapeRsnoc $ arrayRshape repr) sh of
      0 -> generateOp repr exe gamma aenv sx
      _ -> foldCore repr exe gamma aenv arr

{-# INLINE foldCore #-}
foldCore
    :: HasCallStack
    => ArrayR (Array sh e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array sh e))
foldCore repr exe gamma aenv arr
  | ArrayR ShapeRz tp <- repr
  = foldAllOp tp exe gamma aenv arr
  --
  | otherwise
  = foldDimOp repr exe gamma aenv arr

{-# INLINE foldAllOp #-}
foldAllOp
    :: forall aenv e. HasCallStack
    => TypeR e
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Vector e)
    -> Par PTX (Future (Scalar e))
foldAllOp tp exe gamma aenv input =
  withExecutable exe $ \ptxExecutable -> do
    future <- new
    let
        ks        = ptxExecutable !# "foldAllS"
        km1       = ptxExecutable !# "foldAllM1"
        km2       = ptxExecutable !# "foldAllM2"
        sh@((), n) = delayedShape input
        paramsRinput = TupRsingle $ ParamRmaybe $ ParamRarray $ ArrayR dim1 tp
        paramsRdim0  = TupRsingle $ ParamRarray $ ArrayR dim0 tp
        paramsRdim1  = TupRsingle $ ParamRarray $ ArrayR dim1 tp
    --
    if kernelThreadBlocks ks n == 1
      then do
        -- The array is small enough that we can compute it in a single step
        result <- allocateRemote (ArrayR dim0 tp) ()
        let paramsR = paramsRdim0 `TupRpair` paramsRinput
        cleanup <- executeOp ks gamma aenv dim1 sh paramsR (result, manifest input)
        putCleanup future cleanup result

      else do
        -- Multi-kernel reduction to a single element. The first kernel integrates
        -- any delayed elements, and the second is called recursively until
        -- reaching a single element.
        -- The cleanup function is accumulated.
        let
            rec :: Vector e -> IO () -> Par PTX ()
            rec tmp@(Array ((),m) adata) cleanup
              | m <= 1    = putCleanup future cleanup (Array () adata)
              | otherwise = do
                  let sh' = ((), m `multipleOf` kernelThreadBlockSize km2)
                  out <- allocateRemote (ArrayR dim1 tp) sh'
                  let paramsR2 = paramsRdim1 `TupRpair` paramsRdim1
                  cleanup2 <- executeOp km2 gamma aenv dim1 sh' paramsR2 (tmp, out)
                  rec out (cleanup >> cleanup2)
        --
        let sh' = ((), n `multipleOf` kernelThreadBlockSize km1)
        tmp <- allocateRemote (ArrayR dim1 tp) sh'
        let paramsR1 = paramsRdim1 `TupRpair` paramsRinput
        cleanup <- executeOp km1 gamma aenv dim1 sh' paramsR1 (tmp, manifest input)
        rec tmp cleanup
    --
    return future


{-# INLINE foldDimOp #-}
foldDimOp
    :: HasCallStack
    => ArrayR (Array sh e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array sh e))
foldDimOp repr@(ArrayR shr tp) exe gamma aenv input@(delayedShape -> (sh, sz))
  | sz == 0   = generateOp repr exe gamma aenv sh
  | otherwise =
    withExecutable exe $ \ptxExecutable -> do
      future <- new
      result <- allocateRemote repr sh
      --
      let paramsR = TupRsingle (ParamRarray repr) `TupRpair` TupRsingle (ParamRmaybe $ ParamRarray $ ArrayR (ShapeRsnoc shr) tp)
      cleanup <- executeOp (ptxExecutable !# "fold") gamma aenv shr sh paramsR (result, manifest input)
      putCleanup future cleanup result
      return future


{-# INLINE foldSegOp #-}
foldSegOp
    :: HasCallStack
    => IntegralType i
    -> ArrayR (Array (sh, Int) e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Delayed (Segments i)
    -> Par PTX (Future (Array (sh, Int) e))
foldSegOp intTp repr exe gamma aenv input@(delayedShape -> (sh, sz)) segments@(delayedShape -> ((), ss)) =
  withExecutable exe $ \ptxExecutable -> do
    let
        ArrayR (ShapeRsnoc shr') _ = repr
        reprSeg = ArrayR dim1 $ TupRsingle $ SingleScalarType $ NumSingleType $ IntegralNumType intTp
        n       = ss - 1  -- segments array has been 'scanl (+) 0'`ed
        m       = size shr' sh * n
        foldseg = if (sz`quot`ss) < (2 * kernelThreadBlockSize foldseg_cta)
                    then foldseg_warp
                    else foldseg_cta
        --
        foldseg_cta   = ptxExecutable !# "foldSeg_block"
        foldseg_warp  = ptxExecutable !# "foldSeg_warp"
        -- qinit         = ptxExecutable !# "qinit"
    --
    future  <- new
    result  <- allocateRemote repr (sh, n)
    let paramsR = TupRsingle (ParamRarray repr) `TupRpair` TupRsingle (ParamRmaybe $ ParamRarray repr) `TupRpair` TupRsingle (ParamRmaybe $ ParamRarray reprSeg)
    cleanup <- executeOp foldseg gamma aenv dim1 ((), m) paramsR ((result, manifest input), manifest segments)
    putCleanup future cleanup result
    return future


{-# INLINE scanOp #-}
scanOp
    :: HasCallStack
    => ArrayR (Array (sh, Int) e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array (sh, Int) e))
scanOp repr exe gamma aenv input@(delayedShape -> (sz, n)) =
  case n of
    0 -> generateOp repr exe gamma aenv (sz, 1)
    _ -> scanCore repr exe gamma aenv (n+1) input

{-# INLINE scan1Op #-}
scan1Op
    :: HasCallStack
    => ArrayR (Array (sh, Int) e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array (sh, Int) e))
scan1Op repr exe gamma aenv input@(delayedShape -> sh@(_, n)) =
  case n of
    0 -> newFull =<< allocateRemote repr sh
    _ -> scanCore repr exe gamma aenv n input

{-# INLINE scanCore #-}
scanCore
    :: HasCallStack
    => ArrayR (Array (sh, Int) e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Int                    -- output size of innermost dimension
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array (sh, Int) e))
scanCore repr exe gamma aenv m input
  | ArrayR (ShapeRsnoc ShapeRz) tp <- repr
  = scanAllOp tp exe gamma aenv m input
  --
  | otherwise
  = scanDimOp repr exe gamma aenv m input

{-# INLINE scanAllOp #-}
scanAllOp
    :: HasCallStack
    => TypeR e
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Int                    -- output size
    -> Delayed (Vector e)
    -> Par PTX (Future (Vector e))
scanAllOp tp exe gamma aenv m input@(delayedShape -> ((), n)) =
  withExecutable exe $ \ptxExecutable -> do
    let
        k1  = ptxExecutable !# "scanP1"
        k2  = ptxExecutable !# "scanP2"
        k3  = ptxExecutable !# "scanP3"
        --
        c   = kernelThreadBlockSize k1
        s   = n `multipleOf` c
        --
        repr = ArrayR dim1 tp
        paramR = TupRsingle $ ParamRarray repr
        paramsR1 = paramR `TupRpair` paramR `TupRpair` TupRsingle (ParamRmaybe $ ParamRarray repr)
        paramsR3 = paramR `TupRpair` paramR `TupRpair` TupRsingle ParamRint
    --
    future  <- new
    result  <- allocateRemote repr ((), m)

    -- Step 1: Independent thread-block-wide scans of the input. Small arrays
    -- which can be computed by a single thread block will require no
    -- additional work.
    tmp     <- allocateRemote repr ((), s)
    cleanup1 <- executeOp k1 gamma aenv dim1 ((), s) paramsR1 ((tmp, result), manifest input)

    -- Step 2: Multi-block reductions need to compute the per-block prefix,
    -- then apply those values to the partial results.
    cleanup2 <-
      if s > 1
        then do
          cleanup2a <- executeOp k2 gamma aenv dim1 ((), s)   paramR tmp
          cleanup2b <- executeOp k3 gamma aenv dim1 ((), s-1) paramsR3 ((tmp, result), c)
          return (cleanup2a >> cleanup2b)
        else
          return (return ())

    putCleanup future (cleanup1 >> cleanup2) result
    return future

{-# INLINE scanDimOp #-}
scanDimOp
    :: HasCallStack
    => ArrayR (Array (sh, Int) e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Int
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array (sh, Int) e))
scanDimOp repr exe gamma aenv m input@(delayedShape -> (sz, _)) =
  withExecutable exe $ \ptxExecutable -> do
    let ArrayR (ShapeRsnoc shr') _ = repr
    future  <- new
    result  <- allocateRemote repr (sz, m)
    let paramsR = TupRsingle (ParamRarray repr) `TupRpair` TupRsingle (ParamRmaybe $ ParamRarray repr)
    cleanup <- executeOp (ptxExecutable !# "scan") gamma aenv dim1 ((), size shr' sz) paramsR (result, manifest input)
    putCleanup future cleanup result
    return future


{-# INLINE scan'Op #-}
scan'Op
    :: HasCallStack
    => ArrayR (Array (sh, Int) e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array (sh, Int) e, Array sh e))
scan'Op repr exe gamma aenv input@(delayedShape -> (sz, n)) =
  case n of
    0 -> do
      future  <- new
      result  <- allocateRemote repr (sz, 0)
      sums    <- generateOp (reduceRank repr) exe gamma aenv sz
      fork $ do sums' <- get sums
                put future (result, sums')
      return future
    --
    _ -> scan'Core repr exe gamma aenv input

{-# INLINE scan'Core #-}
scan'Core
    :: HasCallStack
    => ArrayR (Array (sh, Int) e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array (sh, Int) e, Array sh e))
scan'Core repr exe gamma aenv input
  | ArrayR (ShapeRsnoc ShapeRz) tp <- repr
  = scan'AllOp tp exe gamma aenv input
  --
  | otherwise
  = scan'DimOp repr exe gamma aenv input

{-# INLINE scan'AllOp #-}
scan'AllOp
    :: HasCallStack
    => TypeR e
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Vector e)
    -> Par PTX (Future (Vector e, Scalar e))
scan'AllOp tp exe gamma aenv input@(delayedShape -> ((), n)) =
  withExecutable exe $ \ptxExecutable -> do
    let
        repr = ArrayR dim1 tp
        paramRdim0 = TupRsingle $ ParamRarray $ ArrayR dim0 tp
        paramRdim1 = TupRsingle $ ParamRarray repr
        k1  = ptxExecutable !# "scanP1"
        k2  = ptxExecutable !# "scanP2"
        k3  = ptxExecutable !# "scanP3"
        --
        c   = kernelThreadBlockSize k1
        s   = n `multipleOf` c
    --
    future  <- new
    result  <- allocateRemote repr ((), n)
    tmp     <- allocateRemote repr ((), s)

    -- Step 1: independent thread-block-wide scans. Each block stores its partial
    -- sum to a temporary array.
    let paramsR1 = paramRdim1 `TupRpair` paramRdim1 `TupRpair` TupRsingle (ParamRmaybe $ ParamRarray repr)
    cleanup1 <- executeOp k1 gamma aenv dim1 ((), s) paramsR1 ((tmp, result), manifest input)

    -- If this was a small array that was processed by a single thread block then
    -- we are done, otherwise compute the per-block prefix and apply those values
    -- to the partial results.
    if s == 1
      then
        case tmp of
          Array _ ad -> putCleanup future cleanup1 (result, Array () ad)

      else do
        sums <- allocateRemote (ArrayR dim0 tp) ()
        let paramsR2 = paramRdim1 `TupRpair` paramRdim0
        let paramsR3 = paramRdim1 `TupRpair` paramRdim1 `TupRpair` TupRsingle ParamRint
        cleanup2 <- executeOp k2 gamma aenv dim1 ((), s)   paramsR2 (tmp, sums)
        cleanup3 <- executeOp k3 gamma aenv dim1 ((), s-1) paramsR3 ((tmp, result), c)
        putCleanup future (cleanup1 >> cleanup2 >> cleanup3) (result, sums)
    --
    return future

{-# INLINE scan'DimOp #-}
scan'DimOp
    :: HasCallStack
    => ArrayR (Array (sh, Int) e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array (sh, Int) e)
    -> Par PTX (Future (Array (sh, Int) e, Array sh e))
scan'DimOp repr@(ArrayR (ShapeRsnoc shr') _) exe gamma aenv input@(delayedShape -> sh@(sz, _)) =
  withExecutable exe $ \ptxExecutable -> do
    future  <- new
    result  <- allocateRemote repr sh
    sums    <- allocateRemote (reduceRank repr) sz
    let paramsR = TupRsingle (ParamRarray repr) `TupRpair` TupRsingle (ParamRarray $ reduceRank repr) `TupRpair` TupRsingle (ParamRmaybe $ ParamRarray repr)
    cleanup <- executeOp (ptxExecutable !# "scan") gamma aenv dim1 ((), size shr' sz) paramsR ((result, sums), manifest input)
    putCleanup future cleanup (result, sums)
    return future


{-# INLINE permuteOp #-}
permuteOp
    :: HasCallStack
    => Bool
    -> ArrayR (Array sh e)
    -> ShapeR sh'
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Array sh' e
    -> Delayed (Array sh e)
    -> Par PTX (Future (Array sh' e))
permuteOp inplace repr@(ArrayR shr tp) shr' exe gamma aenv defaults@(shape -> shOut) input@(delayedShape -> shIn) =
  withExecutable exe $ \ptxExecutable -> do
    let
        n        = size shr  shIn
        m        = size shr' shOut
        repr'    = ArrayR shr' tp
        reprLock = ArrayR dim1 $ TupRsingle $ scalarTypeWord32
        paramR   = TupRsingle $ ParamRmaybe $ ParamRarray repr
        paramR'  = TupRsingle $ ParamRarray repr'
        kernel   = case functionTable ptxExecutable of
                      k:_ -> k
                      _   -> internalError "no kernels found"
    --
    future  <- new
    result  <- if inplace
                 then Debug.trace Debug.dump_exec "exec: permute/inplace" $ return defaults
                 else Debug.trace Debug.dump_exec "exec: permute/clone"   $ get =<< cloneArrayAsync repr' defaults
    --
    let kernelName' =
          let kn = kernelName kernel
          in SE.take (S.length kn - 65) kn
    cleanup <- case kernelName' of
      -- execute directly using atomic operations
      "permute_rmw"   ->
        let paramsR = paramR' `TupRpair` paramR
        in  executeOp kernel gamma aenv dim1 ((), n) paramsR (result, manifest input)

      -- a temporary array is required for spin-locks around the critical section
      "permute_mutex" -> do
        barrier     <- new :: Par PTX (Future (Vector Word32))
        Array _ ad  <- allocateRemote reprLock ((), m)
        fork $ do fill <- memsetArrayAsync (NumSingleType $ IntegralNumType TypeWord32) m 0 ad
                  put barrier . Array ((), m) =<< get fill
        --
        let paramsR = paramR' `TupRpair` TupRsingle (ParamRfuture $ ParamRarray reprLock) `TupRpair` paramR
        executeOp kernel gamma aenv dim1 ((), n) paramsR ((result, barrier), manifest input)

      _               -> internalError "unexpected kernel image"
    --
    putCleanup future cleanup result
    return future


{-# INLINE stencil1Op #-}
stencil1Op
    :: HasCallStack
    => TypeR a
    -> ArrayR (Array sh b)
    -> sh
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array sh a)
    -> Par PTX (Future (Array sh b))
stencil1Op tp repr@(ArrayR shr _) halo exe gamma aenv input@(delayedShape -> sh) =
  stencilCore repr exe gamma aenv halo sh paramsR (manifest input)
  where paramsR = TupRsingle $ ParamRmaybe $ ParamRarray $ ArrayR shr tp

-- Using the defaulting instances for stencil operations (for now).
--
{-# INLINE stencil2Op #-}
stencil2Op
    :: HasCallStack
    => TypeR a
    -> TypeR b
    -> ArrayR (Array sh c)
    -> sh
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> Delayed (Array sh a)
    -> Delayed (Array sh b)
    -> Par PTX (Future (Array sh c))
stencil2Op tpA tpB repr@(ArrayR shr _) halo exe gamma aenv input1@(delayedShape -> sh1) input2@(delayedShape -> sh2) =
  stencilCore repr exe gamma aenv halo (intersect (arrayRshape repr) sh1 sh2) paramsR (manifest input1, manifest input2)
  where paramsR = TupRsingle (ParamRmaybe $ ParamRarray $ ArrayR shr tpA) `TupRpair` TupRsingle (ParamRmaybe $ ParamRarray $ ArrayR shr tpB)

{-# INLINE stencilCore #-}
stencilCore
    :: forall aenv sh e params. HasCallStack
    => ArrayR (Array sh e)
    -> ExecutableR PTX
    -> Gamma aenv
    -> Val aenv
    -> sh                       -- border dimensions (i.e. index of first interior element)
    -> sh                       -- output array size
    -> ParamsR PTX params
    -> params
    -> Par PTX (Future (Array sh e))
stencilCore repr@(ArrayR shr _) exe gamma aenv halo shOut paramsR params =
  withExecutable exe $ \ptxExecutable -> do
    let
        inside  = ptxExecutable !# "stencil_inside"
        border  = ptxExecutable !# "stencil_border"

        shIn :: sh
        shIn = trav (\x y -> x - 2*y) shOut halo

        trav :: (Int -> Int -> Int) -> sh -> sh -> sh
        trav f a b = go (arrayRshape repr) a b
          where
            go :: ShapeR t -> t -> t -> t
            go ShapeRz           ()      ()      = ()
            go (ShapeRsnoc shr') (xa,xb) (ya,yb) = (go shr' xa ya, f xb yb)
    --
    future  <- new
    result  <- allocateRemote repr shOut
    parent  <- asksParState ptxStream
    parentStartPoint <- liftPar (Event.waypoint parent)

    -- interior (no bounds checking)
    let paramsRinside = TupRsingle (ParamRshape shr) `TupRpair` TupRsingle (ParamRarray repr) `TupRpair` paramsR
    cleanup1 <- executeOp inside gamma aenv shr shIn paramsRinside ((shIn, result), params)

    -- halo regions (bounds checking)
    -- executed in separate streams so that they might overlap the main stencil
    -- and each other, as individually they will not saturate the device
    forM_ (stencilBorders (arrayRshape repr) shOut halo) $ \(u, v) ->
      fork $ do
        -- synchronise with start of stencil computation, so that the arguments
        -- are available
        child <- asksParState ptxStream
        liftIO (Event.after parentStartPoint child)

        -- launch in a separate stream
        let sh = trav (-) v u
        let paramsRborder = TupRsingle (ParamRshape shr) `TupRpair` TupRsingle (ParamRshape shr)
                              `TupRpair` TupRsingle (ParamRarray repr)
                              `TupRpair` paramsR
        cleanup2 <- executeOp border gamma aenv shr sh paramsRborder (((u, sh), result), params)
        addCleanup future cleanup2

        -- make remainder of the parent stream depend on the border results
        event <- liftPar (Event.waypoint child)
        ready <- liftIO  (Event.query event)
        if ready then return ()
                 else liftIO (Event.after event parent)

    putCleanup future cleanup1 result
    return future

-- Compute the stencil border regions, where we may need to evaluate the
-- boundary conditions.
--
{-# INLINE stencilBorders #-}
stencilBorders
    :: forall sh. HasCallStack
    => ShapeR sh
    -> sh
    -> sh
    -> [(sh, sh)]
stencilBorders shr sh halo = [ face i | i <- [0 .. (2 * rank shr - 1)] ]
  where
    face :: Int -> (sh, sh)
    face n = go n shr sh halo

    go :: Int -> ShapeR t -> t -> t -> (t, t)
    go _ ShapeRz           ()         ()         = ((), ())
    go n (ShapeRsnoc shr') (sha, sza) (shb, szb)
      = let
            (sha', shb')  = go (n-2) shr' sha shb
            (sza', szb')
              | n <  0    = (0,       sza)
              | n == 0    = (0,       szb)
              | n == 1    = (sza-szb, sza)
              | otherwise = (szb,     sza-szb)
        in
        ((sha', sza'), (shb', szb'))


-- Foreign functions
--
{-# INLINE aforeignOp #-}
aforeignOp
    :: HasCallStack
    => String
    -> ArraysR as
    -> ArraysR bs
    -> (as -> Par PTX (Future bs))
    -> as
    -> Par PTX (Future bs)
aforeignOp name _ _ asm arr = do
  stream <- asksParState ptxStream
  Debug.monitorProcTime query msg (Just (unsafeGetValue stream)) (asm arr)
  where
    msg   = Debug.traceM Debug.dump_exec ("exec: " % string % " " % Debug.elapsed) name
    query = if Debug.debuggingIsEnabled
              then return True
              else liftIO $ Debug.getFlag Debug.dump_exec



-- Skeleton execution
-- ------------------

-- | Retrieve the named kernel
--
(!#) :: HasCallStack => FunctionTable -> ShortByteString -> Kernel
(!#) exe name
  = fromMaybe (internalError ("function not found: " % string) (unpack name))
  $ lookupKernel name exe

lookupKernel :: ShortByteString -> FunctionTable -> Maybe Kernel
lookupKernel name ptxExecutable =
  find (\k -> let n = kernelName k in SE.take (S.length n - 65) n == name) (functionTable ptxExecutable)

delayedShape :: Delayed (Array sh e) -> sh
delayedShape (Delayed sh) = sh
delayedShape (Manifest a) = shape a

manifest :: Delayed (Array sh e) -> Maybe (Array sh e)
manifest (Manifest a) = Just a
manifest Delayed{}    = Nothing

-- | Execute some operation with the supplied executable functions
--
withExecutable :: HasCallStack => ExecutableR PTX -> (FunctionTable -> Par PTX b) -> Par PTX b
withExecutable PTXR{..} f =
  localParState (\(s,_) -> (s,Just ptxExecutable)) $ do
    r <- f (unsafeGetValue ptxExecutable)
    liftIO $ touchLifetime ptxExecutable
    return r


-- Execute the function implementing this kernel.
--
executeOp
    :: HasCallStack
    => Kernel
    -> Gamma aenv
    -> Val aenv
    -> ShapeR sh
    -> sh
    -> ParamsR PTX params
    -> params
    -> Par PTX (IO ())
executeOp kernel gamma aenv shr sh paramsR params =
  let n = size shr sh
  in  if n > 0
        then do
          stream <- asksParState ptxStream
          (argv, cleanup) <- marshalParams' @PTX (paramsR `TupRpair` TupRsingle (ParamRenv gamma)) (params, aenv)
          liftIO $ launch kernel stream n $ DL.toList argv
          return cleanup
        else
          return (return ())


-- Execute a device function with the given thread configuration and function
-- parameters.
--
launch :: HasCallStack => Kernel -> Stream -> Int -> [CUDA.FunParam] -> IO ()
launch Kernel{..} stream n args =
  withLifetime stream $ \st ->
    Debug.monitorProcTime query msg (Just st) $
      CUDA.launchKernel kernelFun grid cta smem (Just st) args
  where
    cta   = (kernelThreadBlockSize, 1, 1)
    grid  = (kernelThreadBlocks n, 1, 1)
    smem  = kernelSharedMemBytes

    -- Debugging/monitoring support
    query = if Debug.debuggingIsEnabled
              then return True
              else Debug.getFlag Debug.dump_exec

    fst3 (x,_,_)      = x
    msg wall cpu gpu  = do
      verbose <- Debug.getFlag Debug.verbose
      let kernelName' | verbose   = kernelName
                      | otherwise = SE.take (S.length kernelName - 65) kernelName
      Debug.traceM Debug.dump_exec ("exec: " % string % " <<< " % int % ", " % int % ", " % int % " >>> " % Debug.elapsed)
        (unpack kernelName') (fst3 grid) (fst3 cta) smem wall cpu gpu
-}

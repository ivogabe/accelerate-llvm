-- |
-- Module      : Data.Array.Accelerate.LLVM.PTX.Execute.Environment
-- Copyright   : [2014..2020] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--

module Data.Array.Accelerate.LLVM.PTX.Execute.Environment (

  module Data.Array.Accelerate.AST.Environment,
  module Data.Array.Accelerate.LLVM.PTX.Execute.Environment,

) where

import Data.Array.Accelerate.AST.Environment
import Data.Array.Accelerate.AST.Schedule.Uniform
import Data.Array.Accelerate.Analysis.Match
import Data.Array.Accelerate.Array.Buffer
import Data.Array.Accelerate.Type
import Data.Array.Accelerate.Representation.Type
import Data.Array.Accelerate.Error

import Data.Array.Accelerate.LLVM.PTX.Execute.Buffer
import Data.Array.Accelerate.LLVM.PTX.Execute.Par
import Data.Array.Accelerate.LLVM.PTX.Execute.Event (Event)
import qualified Data.Array.Accelerate.LLVM.PTX.Execute.Event as Event

import Data.IORef
import Data.Atomics
import Control.Concurrent
import Control.Monad
import Control.Monad.Reader

type Gamma = Env Value

data Value t where
  ValueScalar
    :: !(ScalarType t) -> !t -> Value t
  ValueBuffer
    :: !(PTXBuffer t) -> Value (Buffer t)
  ValueSignal
    :: !PTXSignal -> Value Signal
  ValueSignalResolver
    :: !PTXSignal -> Value SignalResolver
  ValueRef
    :: !(PTXRef t) -> Value (Ref t)
  ValueOutputRef
    :: !(PTXRef t) -> Value (OutputRef t)

instance Distributes Value where
  reprIsSingle (ValueScalar tp _) = reprIsSingle tp
  reprIsSingle (ValueBuffer _) = Refl
  reprIsSingle (ValueSignal _) = Refl
  reprIsSingle (ValueSignalResolver _) = Refl
  reprIsSingle (ValueRef _) = Refl
  reprIsSingle (ValueOutputRef _) = Refl

  pairImpossible (ValueScalar tp _) = pairImpossible tp
  unitImpossible (ValueScalar tp _) = unitImpossible tp

type RefCount = Int

releaseValueBy :: Int -> Value t -> Par ()
releaseValueBy refs = \case
  ValueBuffer buffer ->
    bufferReleaseAsyncBy refs buffer
  ValueSignal s ->
    liftIO $ signalReleaseBy refs s
  -- SignalResolvers do not contribute to the reference count of a PTXSignal
  ValueRef r ->
    refReleaseBy refs r
  -- OutputRefs do not contribute to the reference count of a PTXRef
  _ -> return () -- TODO: Handle reference counts of other objects

retainValueBy :: Int -> Value t -> Par ()
retainValueBy refs = \case
  ValueBuffer buffer ->
    liftIO $ bufferRetainBy refs buffer
  ValueSignal s ->
    liftIO $ signalRetainBy refs s
  ValueRef r ->
    refRetainBy refs r
  _ -> return () -- TODO: Handle reference counts of other objects

-- | Representation of Signals in PTX backend for synchronisation between
-- subterms of the program. 'Event' is used for GPU-side synchronisations.
-- Synchronisation via Events is only possible if the host registers the
-- event in some stream *before* it waits on it in another stream. Since we
-- cannot guarantee that in general, we put the Event in an MVar. The MVar
-- is written to in SignalResolve and read (not taken) in SignalAwait.
--
-- The reference count is the number of references as a Signal, plus one if
-- the PTXSignal is unresolved. We thus only count Signals (the wait-side), not
-- SignalResolvers (the resolve-side). All SignalResolvers together count as
-- one, until the PTXSignal is resolved. The PTXSignal may only be resolved
-- once.
data PTXSignal = PTXSignal !(IORef RefCount) !(MVar Event)

-- | Creates a new unresolved PTXSignal. The reference count is set to two,
-- since we always need one resolve-side (SignalResolver) and one wait-side
-- (Signal).
signalNew :: IO PTXSignal
signalNew = PTXSignal <$> newIORef 2 <*> newEmptyMVar

-- | Increment the reference count of a signal
signalRetainBy :: Int -> PTXSignal -> IO ()
signalRetainBy refs (PTXSignal count _) = atomicModifyIORef' count (\x -> (x+refs, ()))

signalReleaseBy :: Int -> PTXSignal -> IO ()
signalReleaseBy refs (PTXSignal count mvar) = do
  old <- atomicModifyIORef' count (\x -> (x-refs, x))
  when (old == refs) $ do
    -- We are the only thread referencing this signal, so there won't be
    -- concurrent updates to the MVar
    event <- tryReadMVar mvar
    case event of
      Nothing -> return ()
      Just e -> Event.destroy e

-- | Representation of Refs in PTX backend.
--
-- Note that a Ref could just become an IORef, but instead we make it an MVar
-- here. If a Ref were an IORef, then we would need to call CUDA.block each
-- time we read from a reference, which may potentially limit the amount of
-- task parallelism. By using an MVar, each Ref already performs the
-- host-side synchronisations, and we use signals (and their Events) mostly
-- for the device-side synchronisations. At some points we will still need to
-- use CUDA.block, but at least we do that less frequently.
--
newtype PTXRef t = PTXRef (IORef (PTXRefState t))

data PTXRefState t
  -- RefCount contains the number of readers (Ref), not writers (OutputRef)
  = PTXRefPending {-# UNPACK #-} !RefCount !(MVar (Value t))
  | PTXRefResolved !(Value t)

refNew :: IO (PTXRef t)
refNew = do
  mvar <- newEmptyMVar
  PTXRef <$> newIORef (PTXRefPending 1 mvar)
  -- Reference count is 1. We only count the number of readers (Ref).
  -- OutputRefs do not contribute to the reference count, since they will not
  -- acquire a value from the PTXRef.

refRetainBy :: forall t. Int -> PTXRef t -> Par ()
refRetainBy n (PTXRef ioref) = liftIO (readForCAS ioref) >>= go
  where
    -- See accelerate_ref_retain in program.c in Native backend
    go :: Ticket (PTXRefState t) -> Par ()
    go ticket = case peekTicket ticket of
      PTXRefResolved value -> retainValueBy n value
      PTXRefPending count var -> do
        (success, nextTicket) <- liftIO $ casIORef ioref ticket $ PTXRefPending (count + n) var
        -- Try again if CAS failed
        unless success $ go nextTicket

refReleaseBy :: forall t. Int -> PTXRef t -> Par ()
refReleaseBy n (PTXRef ioref) = liftIO (readForCAS ioref) >>= go
  where
    -- See accelerate_ref_release in program.c in Native backend
    go :: Ticket (PTXRefState t) -> Par ()
    go ticket = case peekTicket ticket of
      PTXRefResolved value -> releaseValueBy n value
      PTXRefPending count var -> do
        (success, nextTicket) <- liftIO $ casIORef ioref ticket $ PTXRefPending (count - n) var
        -- Try again if CAS failed
        unless success $ go nextTicket

-- | Writes a value to a reference.
-- Argument 'owned': whether this function takes ownership (True) over this
-- value or borrows this value (False).
refWrite :: forall t. Bool -> PTXRef t -> Value t -> Par ()
refWrite _owned (PTXRef ioref) value@ValueScalar{} = liftIO $ do
  -- Scalar values do not need reference counting
  state <- readIORef ioref
  case state of
    PTXRefResolved _ -> internalError "Cannot write to an OutputRef twice"
    PTXRefPending _ mvar -> do
      writeIORef ioref (PTXRefResolved value) -- Share for future threads
      putMVar mvar value -- Wake already-waiting threads
refWrite owned (PTXRef ioref) value =
  -- Variant for buffers, with support for reference counting.
  -- See accelerate_ref_write_buffer in program.c in Native backend
  liftIO (readForCAS ioref) >>= go (if owned then 1 else 0)
  where
    go :: Int -> Ticket (PTXRefState t) -> Par ()
    go !incremented !ticket = case peekTicket ticket of
      PTXRefResolved _ -> internalError "Cannot write to an OutputRef twice"
      PTXRefPending count var -> do
        -- If we didn't increase the reference count of value enough,
        -- increase the reference count further
        when (incremented < count) $ retainValueBy (count - incremented) value

        (success, nextTicket) <- liftIO $ casIORef ioref ticket $ PTXRefResolved value

        if success then do
          -- Check whether we incremented the reference count too much
          when (incremented > count) $ releaseValueBy (incremented - count) value
          liftIO $ putMVar var value
          -- The write is complete, we can exit
        else
          -- Failed, try again and remember by how much the reference count was
          -- incremented
          go (max incremented count) nextTicket

-- | Reads from a reference.
-- Argument 'owned': whether this function takes ownership of the Ref.
refRead :: Bool -> PTXRef t -> Par (Value t)
refRead owned (PTXRef ioref) = do
  state <- liftIO $ readIORef ioref
  value <- case state of
    PTXRefResolved value -> return value
    PTXRefPending _ mvar -> liftIO $ readMVar mvar
  -- If we can take ownership of the reference, we do not need to update
  -- reference counts as the "reference count" on the Ref moves to value
  -- in the Ref, that we return here.
  -- If we cannot take ownership of the reference, we need to increment the
  -- reference count of the resulting value by one.
  unless owned $ retainValueBy 1 value
  return value

-- Partial function, only works on Input and Output of an Acc function.
baseToValues :: BasesR t -> t -> Par (Distribute Value t)
-- Unit
baseToValues TupRunit _ = return ()
-- Scalar input argument
baseToValues (TupRsingle BaseRsignal `TupRpair` TupRsingle (BaseRref (GroundRscalar tp))) (Signal mvar, Ref input) = do
  signal@(PTXSignal _ eventVar) <- liftIO signalNew
  event <- liftPar Event.create
  ref@(PTXRef ioref) <- liftIO refNew

  -- Asynchronously wait on the signal, and fill the ptx signal / event and reference when ready.
  _ <- liftIO $ forkIO $ do
    readMVar mvar
    value <- readIORef input
    let value' = ValueScalar tp value
    -- 'refWrite', but specialized for scalar values and in the IO monad
    -- instead of the Par monad:
    state <- readIORef ioref
    case state of
      PTXRefResolved _ -> internalError "Cannot write to an OutputRef twice"
      PTXRefPending _ refMVar -> do
        writeIORef ioref $ PTXRefResolved value' -- Share for future threads
        putMVar refMVar value' -- Wake already-waiting threads

    putMVar eventVar event
    signalReleaseBy 1 signal
    -- Writers are not counted in the reference count of a PTXRef

  return (ValueSignal signal, ValueRef ref)
-- Buffer input argument
baseToValues (TupRsingle BaseRsignal `TupRpair` TupRsingle (BaseRref (GroundRbuffer tp))) (Signal mvar, Ref input) = do
  signal@(PTXSignal _ eventVar) <- liftIO signalNew
  ref <- liftIO refNew

  -- Asynchronously wait on the signal, and fill the ptx signal / event and reference when ready.
  spawnPar $ do
    liftIO $ readMVar mvar
    buffer <- liftIO $ readIORef input
    ptxBuffer <- copyToDevice tp buffer
    refWrite True ref $ ValueBuffer ptxBuffer
    stream <- asks ptxStream
    event <- liftPar $ Event.waypoint stream
    liftIO $ putMVar eventVar event
    liftIO $ signalReleaseBy 1 signal
    -- Writers are not counted in the reference count of a PTXRef

  return (ValueSignal signal, ValueRef ref)
-- Scalar output argument
baseToValues (TupRsingle BaseRsignalResolver `TupRpair` TupRsingle (BaseRrefWrite (GroundRscalar _))) (SignalResolver mvar, OutputRef output) = do
  signal@(PTXSignal _ eventVar) <- liftIO signalNew
  ref <- liftIO refNew

  spawnPar $ do
    event <- liftIO $ readMVar eventVar
    stream <- asks ptxStream
    liftIO $ Event.after event stream
    liftIO $ signalReleaseBy 1 signal
    block
    v <- refRead True ref
    let value = case v of
          ValueScalar _ x -> x
          _ -> internalError "Scalar impossible"
    liftIO $ writeIORef output value
    liftIO $ putMVar mvar ()

  return (ValueSignalResolver signal, ValueOutputRef ref)
-- Buffer output argument
baseToValues (TupRsingle BaseRsignalResolver `TupRpair` TupRsingle (BaseRrefWrite (GroundRbuffer tp))) (SignalResolver mvar, OutputRef output) = do
  signal@(PTXSignal _ eventVar) <- liftIO signalNew
  ref <- liftIO refNew

  spawnPar $ do
    event <- liftIO $ readMVar eventVar
    stream <- asks ptxStream
    liftIO $ Event.after event stream
    liftIO $ signalReleaseBy 1 signal
    block
    b <- refRead True ref
    let ptxBuffer = case b of
          ValueBuffer x -> x
          _ -> internalError "Buffer impossible"
    buffer <- copyToHost tp ptxBuffer
    bufferReleaseAsyncBy 1 ptxBuffer
    liftIO $ writeIORef output buffer
    block
    liftIO $ putMVar mvar ()

  return (ValueSignalResolver signal, ValueOutputRef ref)
-- Pair
baseToValues (TupRpair t1 t2) (v1, v2) = do
  x1 <- baseToValues t1 v1
  x2 <- baseToValues t2 v2
  return (x1, x2)
baseToValues _ _ = internalError "Unexpected types in the input or output of an Acc function"

scalarToValues :: TypeR tp -> tp -> Distribute Value tp
scalarToValues TupRunit _ = ()
scalarToValues (TupRpair t1 t2) (v1, v2) = (scalarToValues t1 v1, scalarToValues t2 v2)
scalarToValues (TupRsingle tp) value
  | Refl <- reprIsSingle @ScalarType @_ @Value tp
  = ValueScalar tp value

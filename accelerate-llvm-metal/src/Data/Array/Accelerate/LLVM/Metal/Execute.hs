{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE OverloadedStrings #-}

{-# OPTIONS_GHC -Wno-orphans #-}

module Data.Array.Accelerate.LLVM.Metal.Execute () where

import Control.Concurrent.MVar (putMVar, readMVar, newEmptyMVar)
import Control.Monad (forM_, when)
import Control.Monad.IO.Class (liftIO)
import Data.Word (Word32)

import Foreign.C.String (peekCString)
import Foreign.Marshal.Alloc (allocaBytes)
import Foreign.Marshal.Array (withArrayLen)
import Foreign.Ptr (Ptr)

import Data.Array.Accelerate.AST.Idx (Idx)
import Data.Array.Accelerate.AST.Execute (Execute(..))
import Data.Array.Accelerate.AST.LeftHandSide
  ( LeftHandSide(..), lhsToTupR, Exists (..) )
import Data.Array.Accelerate.AST.Schedule (IOFun)
import Data.Array.Accelerate.AST.Schedule.Uniform
  ( UniformScheduleFun(..), UniformSchedule, Effect(..), UniformSchedule' (..), InputOutputR (..), Output, PrimBool, OutputRef )
import Data.Array.Accelerate.AST.Var (Var(..))

import Data.Array.Accelerate.LLVM.Metal.Array.Data (MetalBuffer(..), withBuffer, withOptionalBuffer)
import Data.Array.Accelerate.LLVM.Metal.Context (withContext, Context)
import Data.Array.Accelerate.LLVM.Metal.FFI (RawBuffer)
import qualified Data.Array.Accelerate.LLVM.Metal.FFI as FFI
import Data.Array.Accelerate.LLVM.Metal.Link.Object (KernelObject(..), withKernelObject)
import Data.Array.Accelerate.LLVM.Metal.State (evalMetal, defaultTarget)
import Data.Array.Accelerate.LLVM.Metal.Kernel (MetalKernel(..), MetalKernelPhase (..))
import Data.Array.Accelerate.LLVM.Metal.Execute.Environment
import Data.Array.Accelerate.LLVM.Metal.Execute.Binding (executeBinding)
import Data.Array.Accelerate.LLVM.Metal.Execute.Marshal (baseToValues, MarshalledKernel(..), marshalKernel, withKernelArguments)
import Data.Array.Accelerate.LLVM.Metal.Execute.Par (Par, evalPar, liftPar, spawnPar)
import Data.Array.Accelerate.Error (internalError)
import Formatting
import qualified Data.Array.Accelerate.LLVM.Metal.Array.Prim as Buffer
import Foreign.Marshal.Utils (fillBytes)
import Control.Monad.Reader (asks)
import Data.Array.Accelerate.LLVM.Metal.Target (Metal(metalContext))
import Data.Array.Accelerate.Representation.Type (Distribute)
import Data.Array.Accelerate.AST.Kernel

instance Execute UniformScheduleFun MetalKernel where
  data Linked UniformScheduleFun MetalKernel t =
    MetalLinked (UniformScheduleFun MetalKernel () t)

  linkAfunSchedule = MetalLinked

  executeAfunSchedule _ (MetalLinked function) =
    executeFun function

executeFun :: UniformScheduleFun MetalKernel () f -> IOFun f
executeFun (Sbody body) = evalMetal defaultTarget $ evalPar $ execute Empty body
executeFun (Slam lhs1 (Slam lhs2 function)) =
  curry (executeFun (Slam (LeftHandSidePair lhs1 lhs2) function))
executeFun (Slam lhs (Sbody body)) = \arguments ->
  evalMetal defaultTarget $ evalPar $ do
    context <- liftPar $ asks metalContext
    values <- liftIO $ baseToValues context (lhsToTupR lhs) arguments
    execute (push' Empty (lhs, values)) body

execute :: Gamma env -> UniformSchedule MetalKernel env -> Par ()
execute env = \case
  Return -> pure ()
  Alet lhs binding next -> do
    value <- liftPar $ executeBinding env (lhsToTupR lhs) binding
    execute (push' env (lhs, value)) next
  Effect effect next -> do
    executeEffect env effect
    execute env next
  Acond (Var _ idx) yes no next -> do
    case prj' idx env of
      ValueScalar _ condition ->
        execute env (if condition == 1 then yes else no)
    execute env next
  Spawn SplitDefault l r -> do
    spawnPar (execute env l)
    execute env r
  Awhile io step initial next -> executeAwhile env io step (prjVars initial env) next
  AwhileSeq io step initial next -> executeAwhileSeq env io step (prjVars initial env) next

executeEffect :: Gamma env -> Effect MetalKernel env -> Par ()
executeEffect env = \case
  SignalAwait signals ->
    forM_ signals $ \idx ->
      case prj' idx env of
        ValueSignal signal -> liftIO $ readMVar signal
        _ -> internalError "expected signal"

  SignalResolve signals ->
    forM_ signals $ \idx ->
      case prj' idx env of
        ValueSignalResolver signal -> liftIO $ putMVar signal ()
        _ -> internalError "expected signal resolver"

  RefWrite (Var _ refIdx) (Var _ valueIdx) ->
    case prj' refIdx env of
      ValueOutputRef write ->
        liftIO $ write (prj' valueIdx env)
      _ -> internalError "expected output reference"

  Exec metadata function arguments -> do
    marshalled <- liftIO $ marshalKernel env function arguments

    case marshalled of
      MarshalledKernel kernel kernelEnv -> do
        dims <- mapM (readDimension kernelEnv) (kernelElements kernel)
        let count = product dims
            limit = min (toInteger (maxBound :: Int)) (toInteger (maxBound :: Word32))

        when (count > limit) $ internalError "Generate element count exceeds launch limits"

        when (count > 0) $ liftIO $
          let mainObject = kernelPhaseLinked (kernelMain kernel)
              context = kernelObjContext mainObject in
          Buffer.withNewBuffer context (16 * 1024) $ \locks ->
            Buffer.withBufferContents locks $ \contents ->
              -- Only add kernel memory if the size of the memory is > 0
              withKernelMemory context (kernelMemorySize kernel) $ \memory -> do
                fillBytes contents 0 (bufferBytes locks) -- initialise all bytes in lock array to 0
                withKernelArguments context metadata env function arguments $ \packed resources -> do
                    forM_ (kernelInit kernel) $ \phase ->
                      launch (kernelPhaseLinked phase) packed locks memory resources 1 1

                    launch mainObject packed locks memory resources (fromInteger count) 0

  _ -> internalError "assertion/trace execution is not implemented"

readDimension :: Gamma env -> Idx env Int -> Par Integer
readDimension env idx =
  let ValueScalar _ n = prj' idx env
  in pure (max 0 (toInteger n))

withKernelMemory
  :: Context
  -> Int
  -> (Maybe MetalBuffer -> IO a)
  -> IO a
withKernelMemory context bytes action
  | bytes < 0 = internalError "Negative kernel memory size"
  | bytes == 0 = action Nothing
  | otherwise = Buffer.withNewBuffer context bytes (action . Just)

-- launches a kernel
launch
  :: KernelObject
  -> MetalBuffer
  -> MetalBuffer
  -> Maybe MetalBuffer
  -> [Ptr RawBuffer]
  -> Int
   -- the size of the threadgroup, for init kernels only one thread needs to run
   -- 0 means that we let Metal choose a propery threadgroup size for us 
  -> Word32 
  -> IO ()
launch kernel args locks mem resrs count groupSize
  | count < 0 = internalError string "Negative Metal thread count"
  | toInteger count > toInteger (maxBound :: Word32) = internalError string "Metal thread count exceeds Word32"
  | count == 0 = pure ()
  | otherwise = withContext (kernelObjContext kernel) $ \ctx -> withKernelObject kernel $ \pipe ->
      withBuffer args $ \argBfr ->
        withBuffer locks $ \locksBfr ->
          withOptionalBuffer mem $ \memBfr ->
            withArrayLen resrs $ \resrCnt resrArr ->
              allocaBytes 1024 $ \err -> do
                status <- FFI.runKernel
                  ctx
                  pipe
                  argBfr
                  locksBfr
                  memBfr
                  (fromIntegral count)
                  groupSize
                  resrArr
                  (fromIntegral resrCnt)
                  err
                  1024
                when (status /= 0) $ peekCString err >>= internalError string


executeAwhile
  :: Gamma env
  -> InputOutputR input output
  -> UniformScheduleFun MetalKernel env (input -> Output PrimBool -> output -> ())
  -> Distribute Value input
  -> UniformSchedule MetalKernel env
  -> Par ()
executeAwhile env io step input next = do
  -- Set up the output variables for this iteration (and the input for the next)
  eventVar <- liftIO newEmptyMVar
  mvar <- liftIO newEmptyMVar
  (output, nextInput) <- bindAwhileIO io

  -- Check condition when it is available
  spawnPar $ do
    liftIO $ readMVar eventVar
    condition <- liftIO $ readMVar mvar
    case condition of
      ValueScalar _ c
        | c == 1 -> executeAwhile env io step nextInput next
        | otherwise -> execute env next

  -- Execute a step
  executeTernaryFun env step input (ValueSignalResolver eventVar, ValueOutputRef (putMVar mvar)) output

executeAwhileSeq
  :: Gamma env
  -> InputOutputR input output
  -> UniformScheduleFun MetalKernel env (input -> OutputRef PrimBool -> output -> ())
  -> Distribute Value input
  -> UniformSchedule MetalKernel env
  -> Par ()
executeAwhileSeq env io step input next = do
  -- Set up the output variables for this iteration (and the input for the next)
  mvar <- liftIO newEmptyMVar
  (output, nextInput) <- bindAwhileIO io

  -- Execute a step
  executeTernaryFun env step input (ValueOutputRef (putMVar mvar)) output

  -- Check condition
  condition <- liftIO $ readMVar mvar
  case condition of
    ValueScalar _ c
      | c == 1 -> executeAwhileSeq env io step nextInput next
      | otherwise -> execute env next

executeTernaryFun :: Gamma env -> UniformScheduleFun MetalKernel env (a -> b -> c -> ()) -> Distribute Value a -> Distribute Value b -> Distribute Value c -> Par ()
executeTernaryFun env (Slam lhs1 (Slam lhs2 f)) a b = executeBinaryFun env (Slam (LeftHandSidePair lhs1 lhs2) f) (a, b)

executeBinaryFun :: Gamma env -> UniformScheduleFun MetalKernel env (a -> b -> ()) -> Distribute Value a -> Distribute Value b -> Par ()
executeBinaryFun env (Slam lhs1 (Slam lhs2 f)) a b = executeUnaryFun env (Slam (LeftHandSidePair lhs1 lhs2) f) (a, b)

executeUnaryFun :: Gamma env -> UniformScheduleFun MetalKernel env (s -> ()) -> Distribute Value s -> Par ()
executeUnaryFun env (Slam lhs (Sbody body)) arguments =
  let env' = push' env (lhs, arguments)
  in execute env' body

bindAwhileIO :: InputOutputR input output -> Par (Distribute Value output, Distribute Value input)
bindAwhileIO InputOutputRsignal = do
  eventVar <- liftIO newEmptyMVar
  return (ValueSignalResolver eventVar, ValueSignal eventVar)
bindAwhileIO (InputOutputRref _) = do
  mvar <- liftIO newEmptyMVar
  return (ValueOutputRef (putMVar mvar), ValueRef mvar)
bindAwhileIO (InputOutputRpair io1 io2) = do
  (output1, input1) <- bindAwhileIO io1
  (output2, input2) <- bindAwhileIO io2
  return ((output1, output2), (input1, input2))
bindAwhileIO InputOutputRunit =
  return ((), ())

-- |
-- Module      : Data.Array.Accelerate.LLVM.PTX.Execute.Buffer
-- Copyright   : [2014..2020] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--

module Data.Array.Accelerate.LLVM.PTX.Execute.Buffer where

import Data.Array.Accelerate.Array.Buffer
import Data.Array.Accelerate.Error
import Data.Array.Accelerate.Representation.Elt
import Data.Array.Accelerate.Type

import Data.Array.Accelerate.LLVM.PTX.Execute.Par

import qualified Foreign.CUDA.Ptr                                   as CUDA
import qualified Foreign.CUDA.Driver                                as CUDA

import Control.Monad
import Control.Monad.Reader
import Foreign.Ptr
import Foreign.ForeignPtr
import Data.IORef

data PTXBuffer t = PTXBuffer
  -- | Reference count
  !(IORef Int)
  -- | Size (in number of elements, not bytes)
  !Int
  -- | Pointer to memory on the GPU
  !(CUDA.DevicePtr t)

mallocDevice :: ScalarType t -> Int -> Par (PTXBuffer t)
mallocDevice tp size = do
  refCount <- liftIO $ newIORef 1
  -- Zero-sized allocations are not allowed.
  -- We could return null here (and we might want to do that in the future),
  -- but that would make zeros-sized allocations an edge case in many places.
  -- For now we just change them to a 1-byte allocation for simplicity.
  -- Since zero-sized arrays are not that common, this is probably fine.
  let size' = max size 1
  let byteSize = scalarTypeSize tp * size'
  devicePtr <- liftIO $ CUDA.mallocArray byteSize
  -- TODO: use cudaMallocAsync instead of cudaMalloc? Should probably work
  -- (with perhaps minor changes) since all of our operations are already
  -- linked to a stream.
  return $ PTXBuffer refCount size' $ CUDA.castDevPtr (devicePtr :: CUDA.DevicePtr Word8)

copyToDevice :: ScalarType t -> Buffer t -> Par (PTXBuffer t)
copyToDevice tp (Buffer hostPtr) = do
  refCount <- liftIO $ newIORef 1
  byteSize <- liftIO $ withForeignPtr hostPtr (memoryByteSize . castPtr)
  let byteSize' = max 1 $ fromIntegral byteSize
  devicePtr <- liftIO (CUDA.mallocArray byteSize')
  stream <- asks ptxStream
  hostPtr1 <- liftIO $ withForeignPtr hostPtr (return . castPtr)

  -- Register the buffer to CUDA
  liftIO $ bufferRegister False byteSize' hostPtr1

  liftIO $ CUDA.pokeArrayAsync byteSize' (CUDA.HostPtr hostPtr1) devicePtr (Just stream)

  -- Call 'CUDA.bufferUnregister buffer1' when we next block (sync CPU with GPU)
  cleanUpUnregisterBuffer hostPtr1
  -- Same for touchForeignPtr hostPtr
  cleanUpTouchForeignPtr hostPtr

  let size = fromIntegral byteSize `div` scalarTypeSize tp
  return $ PTXBuffer refCount size $ CUDA.castDevPtr (devicePtr :: CUDA.DevicePtr Word8)

copyToHost :: ScalarType t -> PTXBuffer t -> Par (Buffer t)
copyToHost tp (PTXBuffer _ size devicePtr1) = do
  let devicePtr2 = CUDA.castDevPtr devicePtr1 :: CUDA.DevicePtr Word8
  let byteSize = scalarTypeSize tp * size
  buffer@(Buffer hostPtr) <- unsafeFreezeBuffer <$> liftIO (newBuffer tp size)
  hostPtr1 <- liftIO $ withForeignPtr hostPtr (return . castPtr)

  -- Register the buffer to CUDA
  liftIO $ bufferRegister False byteSize hostPtr1

  stream <- asks ptxStream
  liftIO $ CUDA.peekArrayAsync byteSize devicePtr2 (CUDA.HostPtr hostPtr1) (Just stream)

  -- Call 'bufferUnregister hostPtr1' when we next block (sync CPU with GPU)
  cleanUpUnregisterBuffer hostPtr1
  -- Same for touchForeignPtr hostPtr
  cleanUpTouchForeignPtr hostPtr

  return buffer

readFromDevice :: ScalarType t -> PTXBuffer t -> Int -> Par t
readFromDevice tp (PTXBuffer _ size devicePtr) idx
  | idx >= size || idx < 0 = boundsError "Index outside of bounds, when evaluating a host-side expression (for instance a condition in an array-level if-then-else or the size of an array)"
  | ScalarDict <- scalarDict tp = do
    let devicePtr1 = CUDA.advanceDevPtr devicePtr idx
    let devicePtr2 = CUDA.castDevPtr devicePtr1 :: CUDA.DevicePtr Word8
    let byteSize = scalarTypeSize tp
    buffer@(Buffer hostPtr) <- unsafeFreezeBuffer <$> liftIO (newBuffer tp size)
    hostPtr1 <- liftIO $ withForeignPtr hostPtr (return . castPtr)
    hostPtr2 <- liftIO $ CUDA.registerArray [] byteSize hostPtr1
    stream <- asks ptxStream
    liftIO $ CUDA.peekArrayAsync byteSize devicePtr2 hostPtr2 (Just stream)

    block

    _ <- liftIO $ CUDA.unregisterArray hostPtr2
    liftIO $ touchForeignPtr hostPtr

    return $! indexBuffer tp buffer 0

-- | Increments the reference count of a device buffer.
--
-- Increments always happen synchronously. We don't need a separate
-- asynchrounous version, since it is safe to increment a reference count
-- earlier than needed.
bufferRetainBy :: Int -> PTXBuffer t -> IO ()
bufferRetainBy refs (PTXBuffer refCount _ _) =
  atomicModifyIORef' refCount (\x -> (x+refs, ()))

bufferReleaseSyncBy :: Int -> PTXBuffer t -> IO ()
bufferReleaseSyncBy refs (PTXBuffer refCount _ array) = do
  old <- atomicModifyIORef' refCount (\x -> (x-refs, x))
  when (old == refs) $ CUDA.free array

bufferReleaseAsyncBy :: Int -> PTXBuffer t -> Par ()
bufferReleaseAsyncBy refs buffer =
  -- TODO: Check if refCount = 1, and then perform cudaFreeAsync.
  -- If refCount > 1, we should still call bufferReleaseSyncBy and use the sync
  -- cudaFree.
  cleanUpIO $ bufferReleaseSyncBy refs buffer

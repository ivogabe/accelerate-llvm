module Data.Array.Accelerate.LLVM.Metal.Array.Data
  ( MetalBuffer(..)
  , withBuffer
  , withOptionalBuffer
  , releaseBuffer
  ) where

import Foreign.ForeignPtr
  ( ForeignPtr
  , withForeignPtr
  , finalizeForeignPtr
  )
import Foreign.Ptr (Ptr, nullPtr)

import Data.Array.Accelerate.LLVM.Metal.Context (Context, withContext)
import Data.Array.Accelerate.LLVM.Metal.FFI (RawBuffer)

data MetalBuffer = MetalBuffer
  { bufferContext :: !Context -- necessary to ensure the context stays reachable 
  , bufferBytes   :: !Int     -- size of the buffer
  , bufferHandle  :: !(Maybe (ForeignPtr RawBuffer)) -- Nothing represents a zero-sized allocation which becomes a nullPtr at runtime
  }

-- the pointer must not escape the callback
withBuffer :: MetalBuffer -> (Ptr RawBuffer -> IO a) -> IO a
withBuffer buffer action =
  withContext (bufferContext buffer) $ \_ ->
    case bufferHandle buffer of
      Nothing     -> action nullPtr
      Just handle -> withForeignPtr handle action

withOptionalBuffer :: Maybe MetalBuffer -> (Ptr RawBuffer -> IO a) -> IO a
withOptionalBuffer Nothing action = action nullPtr
withOptionalBuffer (Just buffer) action = withBuffer buffer action

releaseBuffer :: MetalBuffer -> IO ()
releaseBuffer = maybe (pure ()) finalizeForeignPtr . bufferHandle


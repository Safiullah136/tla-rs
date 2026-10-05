//! [O1] Shim for openraft `raft/stream_append.rs` (port's own; TO1 slice). The
//! original (61 code lines) is the pipelined AppendEntries API: it spawns a
//! task and builds a stream, which is host code. The tier names one alias from
//! it (`raft/stream_append.rs:22`), copied verbatim.
use crate::ports::openraft::raft::StreamAppendError;
use crate::ports::openraft::type_config::alias::LogIdOf;

pub type StreamAppendResult<C> = Result<Option<LogIdOf<C>>, StreamAppendError<C>>;

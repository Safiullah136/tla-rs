//! [O1] Shim mod.rs for openraft `core/raft_msg/` (port's own; TO1 slice). The
//! original (185 code lines) is the runtime's message enum; the tier names one
//! alias from it, copied verbatim (`core/raft_msg/mod.rs:53`).
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::raft::stream_append::StreamAppendResult;
use crate::ports::openraft::type_config::alias::OneshotSenderOf;

pub(crate) type AppendEntriesTx<C> = OneshotSenderOf<C, StreamAppendResult<C>>;

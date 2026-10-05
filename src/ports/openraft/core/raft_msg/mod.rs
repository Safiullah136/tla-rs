//! [O1] Shim mod.rs for openraft `core/raft_msg/` (port's own; TO1 slice). The
//! original (185 code lines) is the runtime's message enum; the tier and the
//! lifted `raft_core` decisions name three aliases from it, copied verbatim
//! (`core/raft_msg/mod.rs:47,53,56`).
pub(crate) mod membership_payloads;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::errors::Infallible;
use crate::ports::openraft::errors::LinearizableReadError;
use crate::ports::openraft::raft::linearizable_read::Linearizer;
use crate::ports::openraft::raft::stream_append::StreamAppendResult;
use crate::ports::openraft::type_config::alias::OneshotSenderOf;

pub(crate) type AppendEntriesTx<C> = OneshotSenderOf<C, StreamAppendResult<C>>;

pub(crate) type ResultSender<C, T, E = Infallible> = OneshotSenderOf<C, Result<T, E>>;

pub(crate) type ClientReadTx<C> = ResultSender<C, Linearizer<C>, LinearizableReadError<C>>;

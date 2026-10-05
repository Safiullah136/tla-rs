//! [O1b] Shim for openraft `raft/linearizable_read/linearizer.rs` (port's own;
//! TO1 slice). The original (154 lines) is the client-side handle of a
//! linearizable read: the state below plus `try_await_ready` / `await_ready`,
//! which wait on the `Raft<C>` API handle's metrics watch (host code). The lifted
//! read admission constructs it (`Linearizer::new`) and the read queue completes
//! it (`with_applied`); those are copied verbatim from `linearizer.rs:33-70`
//! (`#[since]` attributes dropped).
use crate::ports::openraft::type_config_impl::C;
use std::ops::Deref;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::raft::linearizable_read::LinearizeState;
use crate::ports::openraft::raft::linearizable_read::ReadLogId;
use crate::ports::openraft::type_config::alias::LogIdOf;

#[must_use = "call `try_await_ready()` to ensure linearizability"]
#[derive(Debug, Clone)]
pub struct Linearizer
{
    state: LinearizeState,
}

impl Deref for Linearizer
{
    type Target = LinearizeState;

    fn deref(&self) -> &Self::Target {
        &self.state
    }
}

impl Linearizer
{
    pub fn new(node_id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, read_log_id: ReadLogId, applied: Option<LogIdOf>) -> Self {
        Self {
            state: LinearizeState::new(node_id, read_log_id, applied),
        }
    }

    pub(crate) fn with_applied(self, applied: Option<LogIdOf>) -> Self {
        let node_id = self.state.node_id().clone();
        let state = self.state.with_applied(node_id, applied);
        Self { state }
    }
}

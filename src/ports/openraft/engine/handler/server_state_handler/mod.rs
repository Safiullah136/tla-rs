//! Port of openraft `openraft/src/engine/handler/server_state_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::ServerState;
use crate::ports::openraft::engine::EngineConfig;

#[cfg(test)]
mod update_server_state_test;

/// Handle raft server-state related operations
pub(crate) struct ServerStateHandler<'st, C>
where C: RaftTypeConfig
{
    pub(crate) config: &'st EngineConfig<C>,
    pub(crate) state: &'st mut RaftState<C>,
}

impl<'st, C> ServerStateHandler<'st, C>
where C: RaftTypeConfig
{
    pub(crate) fn new(config: &'st EngineConfig<C>, state: &'st mut RaftState<C>) -> Self {
        Self { config, state }
    }

    /// Re-calculate the server-state if it changed, update the `server_state` field and dispatch
    /// commands to inform a runtime.
    pub(crate) fn update_server_state_if_changed(&mut self) {
        let server_state = self.state.calc_server_state(&self.config.id);

        crate::ports::openraft::shims::tracing::debug!(
            "check server state: id: {}, prev: {:?}, curr: {:?}",
            self.config.id,
            self.state.server_state,
            server_state
        );

        if self.state.server_state == server_state {
            return;
        }

        let was_leader = self.state.server_state == ServerState::Leader;
        let is_leader = server_state == ServerState::Leader;

        if !was_leader && is_leader {
            crate::ports::openraft::shims::tracing::info!("id={} becomes leader", &self.config.id);
        } else if was_leader && !is_leader {
            crate::ports::openraft::shims::tracing::info!("id={} steps down from leader", &self.config.id);
        } else {
            // nothing to do
        }

        self.state.server_state = server_state;
    }
}

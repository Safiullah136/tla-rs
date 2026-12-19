//! Port of openraft `openraft/src/engine/handler/server_state_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::ServerState;
use crate::ports::openraft::engine::EngineConfig;
use vstd::prelude::*;

verus! {

#[cfg(test)]
mod update_server_state_test;

/// Handle raft server-state related operations
pub struct ServerStateHandler<'st>
{
    pub config: &'st EngineConfig,
    pub state: &'st mut RaftState,
}

impl<'st> ServerStateHandler<'st>
{
    pub(crate) fn new(config: &'st EngineConfig, state: &'st mut RaftState) -> Self {
        Self { config, state }
    }

    /// Re-calculate the server-state if it changed, update the `server_state` field and dispatch
    /// commands to inform a runtime.
    pub(crate) fn update_server_state_if_changed(config: &EngineConfig, state: &mut RaftState)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.membership_state == old(state).membership_state, state.io_state == old(state).io_state, old(state).wf() ==> state.wf()
    {
        proof { reveal(RaftState::wf); }
        let server_state = state.calc_server_state(&config.id);

        crate::ports::openraft::shims::tracing::debug!(
            "check server state: id: {}, prev: {:?}, curr: {:?}",
            config.id,
            state.server_state,
            server_state
        );

        if state.server_state == server_state {
            return;
        }

        let was_leader = state.server_state == ServerState::Leader;
        let is_leader = server_state == ServerState::Leader;

        if !was_leader && is_leader {
            crate::ports::openraft::shims::tracing::info!("id={} becomes leader", &config.id);
        } else if was_leader && !is_leader {
            crate::ports::openraft::shims::tracing::info!("id={} steps down from leader", &config.id);
        } else {
            // nothing to do
        }

        state.server_state = server_state;
    }
}

} // verus!

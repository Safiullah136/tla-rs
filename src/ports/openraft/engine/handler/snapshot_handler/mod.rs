//! Port of openraft `openraft/src/engine/handler/snapshot_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! This mod handles state machine operations

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::core::sm;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::alias::SnapshotMetaOf;

#[cfg(test)]
mod trigger_snapshot_test;
#[cfg(test)]
mod update_snapshot_test;

/// Handle raft vote related operations
pub(crate) struct SnapshotHandler<'st, 'out, C, SM = ()>
where
    C: RaftTypeConfig,
    SM: RaftStateMachine<C>,
{
    pub(crate) state: &'st mut RaftState<C>,
    pub(crate) output: &'out mut EngineOutput<C, SM>,
}

impl<'st, 'out, C, SM> SnapshotHandler<'st, 'out, C, SM>
where
    C: RaftTypeConfig,
    SM: RaftStateMachine<C>,
{
    pub(crate) fn new(state: &'st mut RaftState<C>, output: &'out mut EngineOutput<C, SM>) -> Self {
        Self { state, output }
    }

    /// Trigger building a snapshot if there is no pending building job.
    pub(crate) fn trigger_snapshot(&mut self) -> bool {
        crate::ports::openraft::shims::tracing::debug!("{}", func_name!());

        if self.state.io_state_mut().building_snapshot() {
            crate::ports::openraft::shims::tracing::debug!("snapshot building is in progress, do not trigger snapshot");
            return false;
        }

        crate::ports::openraft::shims::tracing::info!("push snapshot building command");

        self.state.io_state.set_building_snapshot(true);

        self.output.push_command(Command::from(sm::Command::build_snapshot()));
        true
    }

    /// Update engine state when a new snapshot is built or installed.
    ///
    /// Engine records only the metadata of a snapshot. Snapshot data is stored by
    /// [`RaftStateMachine`] implementation.
    ///
    /// [`RaftStateMachine`]: crate::ports::openraft::storage::RaftStateMachine
    pub(crate) fn update_snapshot(&mut self, meta: SnapshotMetaOf<C>) -> bool {
        crate::ports::openraft::shims::tracing::info!("update_snapshot: {:?}", meta);

        if meta.last_log_id.as_ref() <= self.state.snapshot_last_log_id() {
            crate::ports::openraft::shims::tracing::info!(
                "No need to install a smaller snapshot: current snapshot last_log_id({}), new snapshot last_log_id({})",
                self.state.snapshot_last_log_id().display(),
                meta.last_log_id.display()
            );
            return false;
        }

        self.state.snapshot_meta = meta;

        true
    }
}

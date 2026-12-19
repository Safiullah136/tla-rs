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
use vstd::prelude::*;

verus! {

broadcast use crate::protocol::ghost_log_exec::group_grows; // [OCH-5] the storage record's growth through the output frame

#[cfg(test)]
mod trigger_snapshot_test;
#[cfg(test)]
mod update_snapshot_test;

/// Handle raft vote related operations
pub struct SnapshotHandler<'st, 'out>
{
    pub state: &'st mut RaftState,
    pub output: &'out mut EngineOutput,
}

impl<'st, 'out> SnapshotHandler<'st, 'out>
{
    pub(crate) fn new(state: &'st mut RaftState, output: &'out mut EngineOutput) -> Self {
        Self { state, output }
    }

    /// Trigger building a snapshot if there is no pending building job.
    pub(crate) fn trigger_snapshot(state: &mut RaftState, output: &mut EngineOutput) -> bool
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.membership_state == old(state).membership_state, state.io_state.log_progress == old(state).io_state.log_progress, state.io_state.apply_progress == old(state).io_state.apply_progress, state.io_state.snapshot == old(state).io_state.snapshot, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, old(state).wf() ==> state.wf()
    {
        proof { reveal(RaftState::wf); }
        crate::ports::openraft::shims::tracing::debug!("{}", func_name!());

        if state.io_state.building_snapshot() {   // [O3, T3] a `&mut` accessor has no contract: the field is named
            crate::ports::openraft::shims::tracing::debug!("snapshot building is in progress, do not trigger snapshot");
            return false;
        }

        crate::ports::openraft::shims::tracing::info!("push snapshot building command");

        state.io_state.set_building_snapshot(true);

        output.hand_store(&*state, Command::from(sm::Command::build_snapshot()), Ghost(*state));   // [port, OCH-2]
        true
    }

    /// Update engine state when a new snapshot is built or installed.
    ///
    /// Engine records only the metadata of a snapshot. Snapshot data is stored by
    /// [`RaftStateMachine`] implementation.
    ///
    /// [`RaftStateMachine`]: crate::ports::openraft::storage::RaftStateMachine
    pub(crate) fn update_snapshot(state: &mut RaftState, output: &mut EngineOutput, meta: SnapshotMetaOf) -> (r: bool)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.membership_state == old(state).membership_state, state.io_state == old(state).io_state, state.purge_upto == old(state).purge_upto, r ==> state.snapshot_meta == meta, !r ==> *state == *old(state), old(state).wf() ==> state.wf(),
            *state == (RaftState { snapshot_meta: state.snapshot_meta, ..*old(state) }),   // [O4-5]
            !r ==> !crate::ports::openraft::coupling::quorum::p_gt(meta.last_log_id, old(state).snapshot_meta.last_log_id),   // [O4-5] not above the current snapshot
            r ==> state.snapshot_meta.last_log_id is Some,   // [contract audit, B row 3] a newer snapshot is one (`None` is below every id)
    {
        proof { reveal(RaftState::wf); }
        crate::ports::openraft::shims::tracing::info!("update_snapshot: {:?}", meta);

        if meta.last_log_id.as_ref() <= state.snapshot_last_log_id() {
            proof { broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); if let (Some(a), Some(b)) = (meta.last_log_id, state.snapshot_meta.last_log_id) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(a, b); } }   // [O4-5]
            crate::ports::openraft::shims::tracing::info!(
                "No need to install a smaller snapshot: current snapshot last_log_id({}), new snapshot last_log_id({})",
                state.snapshot_last_log_id().display(),
                meta.last_log_id.display()
            );
            return false;
        }

        proof { broadcast use vstd::laws_cmp::group_laws_cmp; }   // [contract audit, B row 3] `None` is at most anything
        state.snapshot_meta = meta;

        true
    }
}

} // verus!

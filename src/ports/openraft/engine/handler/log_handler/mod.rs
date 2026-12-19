//! Port of openraft `openraft/src/engine/handler/log_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::LogIdOptionExt;
use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::log_id::option_ref_log_id_ext::OptionRefLogIdExt;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

broadcast use crate::protocol::ghost_log_exec::group_grows; // [OCH-5] the storage record's growth through the output frame

#[cfg(test)]
mod calc_purge_upto_test;
#[cfg(test)]
mod purge_log_test;

/// Handle raft-log related operations
pub struct LogHandler<'x>
{
    pub config: &'x mut EngineConfig,
    pub state: &'x mut RaftState,
    pub output: &'x mut EngineOutput,
}

impl<'x> LogHandler<'x>
{
    pub(crate) fn new(
        config: &'x mut EngineConfig,
        state: &'x mut RaftState,
        output: &'x mut EngineOutput,
    ) -> Self {
        Self { config, state, output }
    }

    /// Purge log entries up to `RaftState.purge_upto()`, inclusive.
    pub(crate) fn purge_log(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.membership_state == old(state).membership_state, state.io_state == old(state).io_state, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, *config == *old(config),
            (old(state).wf() && old(state).snap_in() && old(state).has_room()) ==> (state.log_ids == old(state).log_ids || (old(state).purge_upto matches Some(u) && crate::ports::openraft::coupling::view::purged_by(old(state).log_ids, state.log_ids, u))),   // [O4-5] a purge to the target, or nothing
            *state == (RaftState { log_ids: state.log_ids, ..*old(state) }),
            (old(state).purge_upto matches Some(u) && ((u.index as int) > old(state).log_ids.last_index_view() || old(state).log_ids.last_spec() is None)
                && (old(state).log_ids.purged matches Some(p) ==> <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&p, &u) == Some(core::cmp::Ordering::Less)))
                ==> (state.log_ids.purged == old(state).purge_upto && state.log_ids.key_log_ids@.len() == 0),   // [O4-5] the install purge past the last id
            (old(state).wf() && old(state).has_room() && (old(state).purge_upto matches Some(u) && old(state).log_ids.at_view(u.index as int) == Some(u)
                && (old(state).log_ids.purged matches Some(p) ==> <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&p, &u) == Some(core::cmp::Ordering::Less))))
                ==> crate::ports::openraft::coupling::view::purged_by(old(state).log_ids, state.log_ids, old(state).purge_upto.unwrap()),   // [O4-5] a held target above the purged id
    {
        let st = &mut *state;
        let purge_upto = st.purge_upto();

        crate::ports::openraft::shims::tracing::info!(
            "purge log, last_purged: {}, purge_upto: {}",
            st.last_purged_log_id().display(),
            purge_upto.display()
        );

        if purge_upto <= st.last_purged_log_id() {
            proof { broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); if let (Some(u), Some(p)) = (st.purge_upto, st.log_ids.purged) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(p, u); } }   // [O4-5]
            return;
        }
        proof { assert(purge_upto == match st.purge_upto { Some(x) => Some(&x), None => None }); }   // [O4-5]

        let upto = purge_upto.unwrap_glue().clone();

        let ghost st0 = *st;   // [O4-5]
        st.purge_log(&upto);
        proof {   // [O4-5] at or below the purged id nothing moves; above it the target is held (`snap_in`)
            if st0.wf() && st0.snap_in() && st0.has_room() {
                reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf); crate::ports::openraft::coupling::quorum::lemma_clone_clid();
                if !(st0.log_ids.purged matches Some(p) && upto.index <= p.index) {
                    assert(st0.log_ids.at_view(upto.index as int) == Some(upto));
                    crate::ports::openraft::coupling::view::lemma_at_view_beyond(st0.log_ids);
                }
            }
            if st0.wf() && st0.has_room() && st0.log_ids.at_view(upto.index as int) == Some(upto) {   // a held target above the purged id
                reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf); crate::ports::openraft::coupling::quorum::lemma_clone_clid();
                crate::ports::openraft::coupling::view::lemma_at_view_beyond(st0.log_ids);
                if let Some(p) = st0.log_ids.purged { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(p, upto); if upto.index == p.index { assert(st0.log_ids.at_view(p.index as int) == Some(p)); } }
            }
        }
        output.hand_store(&*st, Command::PurgeLog { upto }, Ghost(*st));   // [port, OCH-2]
    }

    /// Update the next log id to purge up to, if more logs can be purged, according to the
    /// configured policy.
    ///
    /// This method is called after building a snapshot because openraft only purges logs that are
    /// already included in the snapshot.
    pub(crate) fn schedule_policy_based_purge(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput)
        requires old(state).wf(), old(state).snap_in(), old(state).has_room(), old(state).snapshot_meta.last_log_id is Some,   // [contract audit, B row 3] the snapshot just built, held by the log or purged
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.membership_state == old(state).membership_state, state.io_state == old(state).io_state, state.snapshot_meta == old(state).snapshot_meta, *config == *old(config), old(state).wf() ==> state.wf(),
            *state == (RaftState { purge_upto: state.purge_upto, ..*old(state) }),
            (old(state).wf() && old(state).snap_in() && old(state).has_room()) ==> state.snap_in(),   // [O4-5] the target lies within the snapshot
    {
        proof { reveal(RaftState::wf); }
        if let Some(purge_upto) = Self::calc_purge_upto(config, state, output) {
            // [fix, B row 2: upstream d3e8d70e, after the pin] a purge that `trigger_purge_log()` scheduled may already
            // reach beyond this point while it waits for replication to release the logs; never move it back. At the
            // pin the target was updated unconditionally, which row 2 trusted to be at or above the scheduled one.
            if state.purge_upto() < Some(&purge_upto) {   // [T3] the let chain as a nested `if`
                Self::update_purge_upto(config, state, output, purge_upto);
            }
        }
    }

    /// Update the log id it expects to purge up to. It won't trigger the purge immediately.
    pub(crate) fn update_purge_upto(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, purge_upto: LogIdOf)
        requires <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&state.purge_upto, &Some(purge_upto)) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),   // [B row] the purge target never moves back (openraft's own check)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.membership_state == old(state).membership_state, state.io_state == old(state).io_state, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == Some(purge_upto), *config == *old(config), old(state).wf() ==> state.wf(),
            *state == (RaftState { purge_upto: Some(purge_upto), ..*old(state) }),   // [O4-5]
    {
        proof { reveal(RaftState::wf); }
        crate::ports::openraft::shims::verus_glue::debug_assert!(state.purge_upto() <= Some(&purge_upto));
        state.purge_upto = Some(purge_upto);
    }

    /// Calculate the log id up to which to purge, inclusive.
    ///
    /// Only logs included in the snapshot will be purged.
    /// It may return None if there is no log to purge.
    ///
    /// `max_keep` specifies the number of applied logs to keep.
    /// `max_keep==0` means every applied log can be purged.
    pub(crate) fn calc_purge_upto(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput) -> (r: Option<LogIdOf>)
        requires old(state).wf(), old(state).snap_in(), old(state).has_room(), old(state).snapshot_meta.last_log_id is Some,   // [contract audit, B row 3]
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *state == *old(state), *config == *old(config),
            (state.log_ids.wf() && state.log_ids.last_index_view() < u64::MAX) ==> (r matches Some(x) ==> state.log_ids.at_view(x.index as int) == Some(x)
                && (x.index == 0 || (state.snapshot_meta.last_log_id matches Some(sn) && x.index <= sn.index))),   // [O4-5] a held id within the snapshot
    {
        let st = &*state;
        let max_keep = config.max_in_snapshot_log_to_keep;
        let batch_size = config.purge_batch_size;

        let purge_end = state.snapshot_meta.last_log_id.next_index().saturating_sub(max_keep);

        crate::ports::openraft::shims::tracing::debug!(
            "calculate purge range: up to index {}, snapshot_last_log_id: {:?}, max_keep: {}",
            purge_end,
            state.snapshot_meta.last_log_id,
            max_keep
        );

        if crate::ports::openraft::shims::verus_glue::add_sat(st.last_purged_log_id().next_index(), batch_size) > purge_end {
            crate::ports::openraft::shims::tracing::debug!(
                "skip purge: batch not full, snapshot_last_log_id: {:?}, max_keep: {}, last_purged: {}, batch_size: {}, purge_end: {}",
                state.snapshot_meta.last_log_id,
                max_keep,
                st.last_purged_log_id().display(),
                batch_size,
                purge_end
            );
            return None;
        }

        let log_id = state.log_ids.ref_at(crate::ports::openraft::shims::verus_glue::sub_sat(purge_end, 1));
        proof {   // [O3, B row 3; contract audit, proved 2026-12-05] the index lies at or past the purged id (the batch check) and at
            // or below the snapshot, which the log holds or has purged (`snap_in`): the log has an id there
            reveal(RaftState::wf);
            let sn = st.snapshot_meta.last_log_id.unwrap();
            let i: int = if purge_end >= 1 { purge_end - 1 } else { 0 };
            assert(st.low_in(sn));
            assert(i <= sn.index);
            match st.log_ids.purged {
                Some(p) => {
                    reveal(crate::ports::openraft::engine::LogIdList::wf);
                    crate::ports::openraft::coupling::view::lemma_at_view_beyond(st.log_ids);
                    assert(st.log_ids.at_view(p.index as int) == Some(p));
                    assert(p.index as int <= st.log_ids.last_index_view());
                    assert(p.index < u64::MAX);   // `has_room`: the purged id's successor does not saturate
                    assert(p.index <= i);
                    if p.index < i { assert(st.log_ids.at_view(sn.index as int) == Some(sn)); }
                }
                None => { assert(st.log_ids.at_view(sn.index as int) == Some(sn)); }
            }
            assert(st.log_ids.at_view(i) is Some);
        }
        crate::ports::openraft::shims::verus_glue::debug_assert!(
            log_id.is_some(),
            "log id not found at {}, engine.state:{:?}",
            purge_end - 1,
            st
        );

        proof { crate::ports::openraft::coupling::quorum::lemma_clone_clid(); }   // [O4-5]
        log_id.to_log_id()
    }
}

} // verus!

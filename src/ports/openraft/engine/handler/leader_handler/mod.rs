//! Port of openraft `openraft/src/engine/handler/leader_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::time::Duration;

use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::engine::handler::replication_handler::ReplicationHandler;
use crate::ports::openraft::engine::leader_log_ids::LeaderLogIds;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::proposer::LeaderQuorumSet;
use crate::ports::openraft::raft::linearizable_read::ReadLogId;
use crate::ports::openraft::raft::message::TransferLeaderRequest;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::replication::ReplicationSessionId;
use crate::ports::openraft::rt::Instant;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::TypeConfigExt;
use crate::ports::openraft::type_config::alias::BatchOf;
use crate::ports::openraft::type_config::alias::CommittedLeaderIdOf;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::PayloadOf;
use vstd::prelude::*;

verus! {

broadcast use {crate::ports::openraft::coupling::grows::group_log_grows, crate::protocol::ghost_log_exec::group_grows}; // [O11] the step contract's growth, chained; [OCH-5] the storage record's growth through the output frame


#[cfg(test)]
mod append_entries_test;
#[cfg(test)]
mod get_read_log_id_test;
#[cfg(test)]
mod send_heartbeat_test;
#[cfg(test)]
mod transfer_leader_test;

/// Handle leader operations.
///
/// - Append new logs;
/// - Change membership;
/// - etc.
pub struct LeaderHandler<'x>
{
    pub config: &'x mut EngineConfig,
    pub leader: &'x mut Leader<LeaderQuorumSet>,
    pub state: &'x mut RaftState,
    pub output: &'x mut EngineOutput,
}

impl<'x> LeaderHandler<'x>
{
    pub(crate) fn new(
        config: &'x mut EngineConfig,
        leader: &'x mut Leader<LeaderQuorumSet>,
        state: &'x mut RaftState,
        output: &'x mut EngineOutput,
    ) -> Self {
        Self {
            config,
            leader,
            state,
            output,
        }
    }

    /// Return whether the leader's lease is valid.
    pub(crate) fn is_lease_valid(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput) -> bool
        requires leader.wf(),
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state), *output == *old(output),
    {
        leader.is_lease_valid(config.timer_config.leader_lease)
    }

    /// Append new log entries by a leader.
    ///
    /// Also Update effective membership if the payload contains
    /// membership config.
    ///
    /// If there is a membership config log entry, the caller has to guarantee the previous one is
    /// committed.
    ///
    /// TODO(xp): if vote indicates this node is not the leader, refuse append
    #[verifier::spinoff_prover]
    #[verifier::loop_isolation(false)]
    pub(crate) fn leader_append_entries(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, payloads: Vec<PayloadOf>) -> (r: Option<LeaderLogIds<CommittedLeaderIdOf>>)
        requires
            leader.wf(), leader.transfer_to is None,
            // [Engine invariant] the leader's next id continues the log; its vote is at least the accepted io's
            state.append_ok(crate::ports::openraft::log_id::LogId { leader_id: crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&leader.committed_vote.leader_id), index: <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id) }),
            state.accept_vote_ok(leader.committed_vote),
            state.wf(), leader.last_log_id == state.log_ids.last_spec(), leader.committed_vote.leader_id == state.vote.data.leader_id, state.vote.data.committed,
            <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id) as int + payloads.len() as int <= u64::MAX as int,   // [K row] the appended batch fits below u64::MAX
            state.probe_ok(),   // [contract audit, B row 15] (`initiate_replication`)
            // [O8-3d] a membership payload comes after `ensure_committed`: the effective membership is the committed one (the parent is known committed)
            crate::ports::openraft::coupling::member::batch_mem(payloads@) is Some ==> (*state.membership_state.effective).log_id == (*state.membership_state.committed).log_id,
            crate::ports::openraft::coupling::member::batch_mem(payloads@) matches Some(j) ==> crate::ports::openraft::coupling::member::refines_or_barrier(*state, <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&payloads@[j])), 
            // [contract audit, B row 10] with a membership payload: the effective membership lies at or below the last
            // log id, of a leader at most this one's (`mem_ids_in`; the caller states it)
            crate::ports::openraft::coupling::member::batch_mem(payloads@) is Some ==> crate::ports::openraft::coupling::member::eff_below_vote(*state),  // [O8-3d] S9's proposal guard, F-O4's clause: `append_membership`'s path proves it (the barrier), `change_membership`'s carries finding row 4
            // [K row 17, moved here 2026-12-05 from a `boundary_row` in the loop] a client batch holds at most one membership
            // payload (the callers build only normal payloads, or one membership payload: `change_membership`, `append_membership`)
            forall|k1: int, k2: int| #![trigger payloads@[k1], payloads@[k2]] 0 <= k1 < k2 < payloads@.len() && payloads@[k1] is Membership ==> !(payloads@[k2] is Membership),
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state), state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, *config == *old(config), state.wf(), leader.last_log_id == state.log_ids.last_spec(), leader.committed_vote == old(leader).committed_vote, leader.wf(), leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, state.io_state.apply_progress == old(state).io_state.apply_progress,
            // [O4] what was appended: the held indices keep their leaders, the batch's indices are the leader's
            r is None ==> payloads.len() == 0 && *state == *old(state),
            r is Some ==> payloads.len() > 0,
            r is Some ==> crate::ports::openraft::coupling::view::batch_stored(*old(output), *output, r.unwrap().committed_leader_id, r.unwrap().first, payloads@),   // [OCH-5] what went on the storage record
            r is Some ==> r.unwrap().first == <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(leader).last_log_id),   // [O8-3d] the batch starts past the leader's last log id (`assign_log_ids`)
            r is Some ==> r.unwrap().committed_leader_id == crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&old(leader).committed_vote.leader_id),   // [contract audit] at the leader's own id (`assign_log_ids`)
            forall|k1: int, k2: int| #![trigger payloads@[k1], payloads@[k2]] 0 <= k1 < k2 < payloads@.len() && payloads@[k1] is Membership ==> !(payloads@[k2] is Membership),   // [O8-3d] one membership entry per batch (B row 17)
            // [O8-3d] no membership payload: the membership and the progress stay; one: it is appended (the previous effective membership committed, the entry at its position in the batch effective), the progress rebuilt on it, and the proposal's guards hold
            crate::ports::openraft::coupling::member::batch_mem(payloads@) is None ==> state.membership_state == old(state).membership_state && leader.progress.same_values(old(leader).progress) && leader.clock_progress == old(leader).clock_progress,
            r is Some ==> (crate::ports::openraft::coupling::member::batch_mem(payloads@) matches Some(j) ==> ({
                let em = (*state.membership_state.effective).membership;
                &&& state.membership_state.committed == old(state).membership_state.effective
                &&& (*state.membership_state.effective).log_id == Some((crate::ports::openraft::log_id::LogId { leader_id: r.unwrap().committed_leader_id, index: (r.unwrap().first + j) as u64 }))
                &&& crate::ports::openraft::coupling::member::mem_same(em, <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&payloads@[j]))
                &&& crate::ports::openraft::coupling::member::conf_guards(*old(state), em)
                &&& crate::ports::openraft::coupling::member::mem_same(*leader.progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(*state))
                &&& crate::ports::openraft::coupling::member::mem_same(*leader.clock_progress.quorum_set, *leader.progress.quorum_set)
                &&& forall|t: int| #![trigger leader.progress.entries@[t]] 0 <= t < leader.progress.entries@.len() ==> crate::ports::openraft::coupling::member::kept_matching(old(leader).progress.entries@, leader.progress.entries@[t]) || leader.progress.entries@[t].matching is None
                &&& (forall|p: Option<crate::ports::openraft::type_config::alias::LogIdOf>| #[trigger] crate::ports::openraft::coupling::quorum::p_ge(p, leader.progress.quorum_accepted)) || leader.progress.qa_of_voter()   // [O8-3d] the accepted value after the rebuild: the bottom, or a voter's
                &&& forall|t: int| #![trigger leader.clock_progress.entries@[t]] 0 <= t < leader.clock_progress.entries@.len() ==> old(leader).clock_progress.entries@.contains(leader.clock_progress.entries@[t]) || (forall|p: Option<InstantOf>| #[trigger] crate::ports::openraft::coupling::quorum::p_ge(p, leader.clock_progress.entries@[t].val))
            })),
            state.io_state.cluster_committed == old(state).io_state.cluster_committed,   // [O4-4 (d)]
            r is Some ==> state.io_state.log_progress.accepted == (if <Option<IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: leader.committed_vote, log_id: state.log_ids.last_spec() })), &old(state).io_state.log_progress.accepted) == Some(core::cmp::Ordering::Greater) { Some(IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: leader.committed_vote, log_id: state.log_ids.last_spec() })) } else { old(state).io_state.log_progress.accepted }),   // [O4-4 (d)] the leader's io names its new last log id
            (old(state).log_ids.last_spec() is Some && r is Some) ==> (state.log_ids.purged == old(state).log_ids.purged
                && state.log_ids.last_index_view() == old(state).log_ids.last_index_view() + payloads.len()
                && state.log_ids.keeps_leaders(old(state).log_ids)
                && state.log_ids.at_view(0) == old(state).log_ids.at_view(0)   // [O4-4]
                && state.log_ids.new_range_at(old(state).log_ids.last_index_view(), state.log_ids.last_index_view(), leader.committed_vote.leader_id)
                && state.log_ids.last_spec() is Some && state.log_ids.last_spec().unwrap().leader_id == leader.committed_vote.leader_id),
    {
        proof { reveal(RaftState::wf); broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(leader.committed_vote.leader_id, true); }
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        let log_ids = leader.assign_log_ids(payloads.len())?;

        state.extend_log_ids_from_same_leader(log_ids.clone());
        proof {   // [contract audit, B row 15] the batch is at this leader's id, at least the log's last leader (`log_below_vote`)
            reveal(RaftState::wf);
            RaftState::lemma_probe_ok_append(*old(state), *state, crate::ports::openraft::log_id::LogId { leader_id: log_ids.committed_leader_id, index: log_ids.last });
        }

        let mut membership_entry: Option<(crate::ports::openraft::type_config::alias::LogIdOf, crate::ports::openraft::Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>)> = None;   // [O8-3d, T3] the type, named for the loop invariant
        let mut entries: BatchOf<<C as crate::ports::openraft::RaftTypeConfig>::Entry> = Vec::new();
        let ghost ps = payloads@;   // [O8-3d]
        let mut log_id_it = log_ids.clone().into_iter();
        proof { crate::ports::openraft::coupling::quorum::lemma_clone_clid(); }   // [O8-3d]
        for payload in it: payloads.into_iter()
            invariant state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), // [O8-3d] the membership entry, if any, is the batch's membership payload's, at its position
                it.history@.len() <= ps.len(),
                entries@.len() == it.history@.len(), forall|k: int| 0 <= k < entries@.len() ==> (#[trigger] entries@[k]).log_id == (crate::ports::openraft::log_id::LogId { leader_id: log_ids.committed_leader_id, index: (log_ids.first + k) as u64 }),   // [OCH-2] the entries' ids are the assigned ones, in order
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == ps[k],
                forall|k: int| 0 <= k < entries@.len() ==> (#[trigger] entries@[k]).payload == ps[k],   // [OCH-5] the entries carry the payloads
                output.gstore == old(output).gstore,   // [OCH-5] nothing stored yet
                log_id_it.committed_leader_id == log_ids.committed_leader_id, log_id_it.end == crate::ports::openraft::shims::verus_glue::succ_spec(log_ids.last),
                log_id_it.start as int == log_ids.first as int + it.history@.len(),
                forall|k1: int, k2: int| #![trigger ps[k1], ps[k2]] 0 <= k1 < k2 < it.history@.len() && ps[k1] is Membership ==> !(ps[k2] is Membership),   // one membership entry per batch (B row 17)
                membership_entry is None ==> forall|k: int| #![trigger ps[k]] 0 <= k < it.history@.len() ==> !(ps[k] is Membership),
                membership_entry matches Some(e) ==> exists|k: int| #![trigger ps[k]] 0 <= k < it.history@.len() && ps[k] is Membership && e.0 == (crate::ports::openraft::log_id::LogId { leader_id: log_ids.committed_leader_id, index: (log_ids.first + k) as u64 }) && crate::ports::openraft::coupling::member::mem_same(e.1, <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&ps[k])),
        {
            let log_id = match log_id_it.next() {
                Some(log_id) => log_id,
                None => { proof { assert(false); } break },   // [O8-3d] the ids cover the batch
            };
            crate::ports::openraft::shims::tracing::debug!("assign log id: {}", log_id);
            let entry = <C as crate::ports::openraft::RaftTypeConfig>::Entry::new(log_id, payload);
            if let Some(m) = entry.get_membership() {
                proof {   // [O3, K row 17] a second membership payload would break the caller's contract (`requires`)
                    if membership_entry is Some {
                        let k = choose|k: int| #![trigger ps[k]] 0 <= k < it.history@.len() && ps[k] is Membership;
                        assert(ps[it.history@.len() as int] is Membership);
                    }
                }
                crate::ports::openraft::shims::verus_glue::debug_assert!(
                    membership_entry.is_none(),
                    "only one membership entry is allowed in a batch"
                );
                membership_entry = Some((entry.log_id(), m));
            }
            entries.push(entry);
        }

        proof {   // [O8-3d] the membership entry is the batch's membership payload's
            assert(crate::ports::openraft::coupling::member::batch_mem(ps) is Some ==> membership_entry is Some);
            assert(membership_entry is Some ==> crate::ports::openraft::coupling::member::batch_mem(ps) is Some);
        }
        state.accept_log_io(IOId::new_log_io(
            leader.committed_vote.clone(),
            leader.last_log_id().cloned(),
        ));
        proof {   // [OCH-2] the batch ends at the log's last id
            assert(entries@.len() == ps.len());
            assert(state.log_ids.last_spec() == Some(crate::ports::openraft::log_id::LogId { leader_id: log_ids.committed_leader_id, index: log_ids.last }));
            assert(log_ids.last as int == log_ids.first as int + ps.len() - 1);
        }

        let ghost g0 = output.gstore@@;   // [OCH-5]
        let ghost ents = entries@;   // [OCH-5]
        output.hand_store(&*state, Command::AppendEntries {   // [port, OCH-2]
            // A leader should always use the leader's vote.
            // It is allowed to be different from local vote.
            committed_vote: leader.committed_vote.clone(),
            entries,
        }, Ghost(*state));
        let ghost g1 = output.gstore@@;   // [OCH-5] the record right after: the command at `g0.len()`
        proof {
            assert(g1[g0.len() as int] matches Command::AppendEntries { entries, .. } && entries@ == ents);
            assert(g0 == old(output).gstore@@);
        }

        // Since this entry, the condition to commit has been changed.
        // But we only need to commit in the new membership config.
        // Because any quorum in the new one intersects with one in the previous membership config.
        if let Some((log_id, m)) = membership_entry {
            proof {   // [O8-3d] the proposal's guards (S9 `LProposeConfChange`): the membership names nodes of the universe with non-empty configurations (row 55: K1, `ensure_quorum_defined`); its quorums meet the active configuration's (row 56: `bridge_to`); F-O4's clause is the caller's (`write_entries`)
                crate::ports::openraft::shims::verus_glue::boundary_row(55, crate::ports::openraft::coupling::member::mem_wf(state.universe(), m));
                crate::ports::openraft::shims::verus_glue::boundary_row(56, crate::protocol::RaftOR::raft::quorums_meet(crate::ports::openraft::coupling::member::mem_view(state.universe(), m).0, crate::ports::openraft::coupling::member::mem_view(state.universe(), m).1, state.active_conf().0, state.active_conf().1));
            }
            proof {   // [contract audit, B row 10] the entry is past the old last log id, at this leader's id
                assert(log_id == (crate::ports::openraft::log_id::LogId { leader_id: log_ids.committed_leader_id, index: log_id.index }));
                assert(log_ids.committed_leader_id == state.vote.data.leader_id);
                assert(log_ids.first as int == old(state).log_ids.last_index_view() + 1);
                assert(log_id.index >= log_ids.first);
            }
            ReplicationHandler::append_membership(config, leader, state, output, &log_id, &m);
            proof {   // [O8-3d] the entry appended is the batch's membership payload's, at its position; the guards, on the effective membership
                let j = choose|j: int| #![trigger ps[j]] 0 <= j < ps.len() && ps[j] is Membership;
                let k = choose|k: int| #![trigger ps[k]] 0 <= k < ps.len() && ps[k] is Membership && log_id == (crate::ports::openraft::log_id::LogId { leader_id: log_ids.committed_leader_id, index: (log_ids.first + k) as u64 }) && crate::ports::openraft::coupling::member::mem_same(m, <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&ps[k]));
                assert(j == k);
                crate::ports::openraft::coupling::member::lemma_mem_same(state.universe(), crate::ports::openraft::coupling::member::eff_mem(*state), m);
                crate::ports::openraft::coupling::member::lemma_mem_same_trans(crate::ports::openraft::coupling::member::eff_mem(*state), m, <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&ps[k]));
                crate::ports::openraft::coupling::member::lemma_mem_same(state.universe(), crate::ports::openraft::coupling::member::eff_mem(*state), <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&ps[k]));   // [O8-3d] the same view: F-O4's clause carries over
            }
        }

        let ghost p2 = leader.progress;   // [O8-3d]
        ReplicationHandler::initiate_replication(config, leader, state, output);
        proof {   // [O8-3d] the streams keep the progress values: the accepted value stays a voter's (or the bottom)
            if p2.qa_of_voter() {
                let t = choose|t: int| 0 <= t < p2.voter_count && t < p2.entries.len() && #[trigger] crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&p2.entries@[t]) == p2.quorum_accepted;
                assert(crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&leader.progress.entries@[t]) == crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&p2.entries@[t]));
            }
        }

        proof {   // [OCH-5] the command stays where it was put: the record only grew since
            let gf = output.gstore@@;
            let j = g0.len() as int;
            assert(gf == g1 || crate::protocol::ghost_log_exec::grows(g1, gf));
            if gf != g1 { assert(gf.take(g1.len() as int)[j] == g1[j]); }
            assert(gf[j] == g1[j]);
        }
        Some(log_ids)
    }

    pub(crate) fn send_heartbeat(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, bypass_min_interval: bool) -> bool
        requires leader.wf(),
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state),
    {
        if !Self::heartbeat_is_allowed(config, leader, state, output, crate::ports::openraft::shims::verus_glue::now()) {
            return false;
        }

        let membership_log_id = state.membership_state.effective().log_id();
        let session_id = ReplicationSessionId::new(leader.committed_vote.clone(), membership_log_id.clone());

        output.push_command(Command::BroadcastHeartbeat {
            session_id,
            bypass_min_interval,
        });
        true
    }

    fn heartbeat_is_allowed(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, now: InstantOf) -> bool
        requires leader.wf(),
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state), *output == *old(output),
    {
        let Some(period) = config.quorum_loss_probe_interval else {
            return true;
        };
        let Some(age) = Self::quorum_activity_age(config, leader, state, output, now) else {
            return true;
        };
        let leader_lease = config.timer_config.leader_lease;
        if age < leader_lease {
            return true;
        }

        crate::ports::openraft::shims::verus_glue::debug_assert_host!(!period.is_zero());   // [O3, K row 18] the probe interval is non-zero (configuration validation)
        let elapsed = crate::ports::openraft::shims::verus_glue::duration_sub(age, leader_lease);
        let slot = crate::ports::openraft::shims::verus_glue::nanos_div(elapsed, period);
        slot % 2 == 1
    }

    fn quorum_activity_age(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, now: InstantOf) -> Option<Duration>
        requires leader.wf(),
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state), *output == *old(output),
    {
        if leader.is_self_quorum() {
            return None;
        }

        let quorum_acked_at = leader.last_quorum_acked_time();
        let activity_at = quorum_acked_at.or(state.vote_last_modified())?;
        Some(crate::ports::openraft::shims::verus_glue::saturating_duration_since(now, activity_at))
    }

    /// Get the log id for a linearizable read.
    ///
    /// See: [Read Operation](crate::ports::openraft::docs::protocol::read)
    pub(crate) fn get_read_log_id(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput) -> (r: ReadLogId)
        requires match state.io_state.apply_progress.accepted { None => true, Some(c) => <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &leader.noop_log_id) == Some(core::cmp::Ordering::Greater) ==> c.leader_id == leader.noop_log_id.leader_id },
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state), *output == *old(output),
            r.log_id == crate::ports::openraft::coupling::read::read_lid(leader.noop_log_id, state.io_state.apply_progress.accepted),   // [O4-7]
    {
        ReadLogId::new(leader.noop_log_id.clone(), state.local_committed().cloned())
    }

    /// Disable proposing new logs for this Leader and transfer Leader to another node
    pub(crate) fn transfer_leader(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), leader.progress == old(leader).progress, leader.last_log_id == old(leader).last_log_id, leader.noop_log_id == old(leader).noop_log_id, leader.clock_progress == old(leader).clock_progress, leader.committed_vote == old(leader).committed_vote,
            old(leader).wf() ==> leader.wf(), *config == *old(config),
            *state == (RaftState { vote: state.vote, ..*old(state) }), state.vote.data == old(state).vote.data,   // [O4-7] the target and the lease only
    {
        leader.mark_transfer(to.clone());
        state.vote.disable_lease();

        output.push_command(Command::BroadcastTransferLeader {
            req: TransferLeaderRequest::new(
                leader.committed_vote.clone().into_vote(),
                to,
                leader.last_log_id().cloned(),
            ),
        });
    }

    /// Return a replication session id
    #[allow(dead_code)]
    pub(crate) fn replication_session_id(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput) -> ReplicationSessionId
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output),
    {
        let committed_vote = leader.committed_vote.clone();
        let membership_log_id = state.membership_state.effective().log_id();
        ReplicationSessionId::new(committed_vote, membership_log_id.clone())
    }

}

} // verus!

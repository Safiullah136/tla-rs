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
        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state), *output == *old(output),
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
        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, *config == *old(config), state.wf(), leader.last_log_id == state.log_ids.last_spec(), leader.committed_vote == old(leader).committed_vote, leader.wf(), leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, leader.clock_progress == old(leader).clock_progress, state.io_state.apply_progress == old(state).io_state.apply_progress,
            // [O4] what was appended: the held indices keep their leaders, the batch's indices are the leader's
            r is None ==> payloads.len() == 0 && *state == *old(state),
            r is Some ==> payloads.len() > 0,
            leader.progress.same_values(old(leader).progress),   // [O4-3] the static gate: no membership entry rebuilds the progress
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

        let mut membership_entry = None;
        let mut entries: BatchOf<<C as crate::ports::openraft::RaftTypeConfig>::Entry> = Vec::new();
        let mut log_id_it = log_ids.clone().into_iter();
        for payload in payloads.into_iter() {
            let log_id = match log_id_it.next() {
                Some(log_id) => log_id,
                None => break,
            };
            crate::ports::openraft::shims::tracing::debug!("assign log id: {}", log_id);
            let entry = <C as crate::ports::openraft::RaftTypeConfig>::Entry::new(log_id, payload);
            if let Some(m) = entry.get_membership() {
                proof { crate::ports::openraft::shims::verus_glue::boundary_row(17, membership_entry is None); }   // [O3, B row 17]
                crate::ports::openraft::shims::verus_glue::debug_assert!(
                    membership_entry.is_none(),
                    "only one membership entry is allowed in a batch"
                );
                membership_entry = Some((entry.log_id(), m));
            }
            entries.push(entry);
        }

        state.accept_log_io(IOId::new_log_io(
            leader.committed_vote.clone(),
            leader.last_log_id().cloned(),
        ));

        output.push_command(Command::AppendEntries {
            // A leader should always use the leader's vote.
            // It is allowed to be different from local vote.
            committed_vote: leader.committed_vote.clone(),
            entries,
        });

        // Since this entry, the condition to commit has been changed.
        // But we only need to commit in the new membership config.
        // Because any quorum in the new one intersects with one in the previous membership config.
        if let Some((log_id, m)) = membership_entry {
            proof { crate::ports::openraft::shims::verus_glue::boundary_row(33, false); }   // [O4, boundary row 33] static voters: a client batch holds no membership entry (outside the gate)
            ReplicationHandler::append_membership(config, leader, state, output, &log_id, &m);
        }

        ReplicationHandler::initiate_replication(config, leader, state, output);

        Some(log_ids)
    }

    pub(crate) fn send_heartbeat(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, bypass_min_interval: bool) -> bool
        requires leader.wf(),
        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state),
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
        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state), *output == *old(output),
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
        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state), *output == *old(output),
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
        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), *config == *old(config), *leader == *old(leader), *state == *old(state), *output == *old(output),
            r.log_id == crate::ports::openraft::coupling::read::read_lid(leader.noop_log_id, state.io_state.apply_progress.accepted),   // [O4-7]
    {
        ReadLogId::new(leader.noop_log_id.clone(), state.local_committed().cloned())
    }

    /// Disable proposing new logs for this Leader and transfer Leader to another node
    pub(crate) fn transfer_leader(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId)
        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), leader.progress == old(leader).progress, leader.last_log_id == old(leader).last_log_id, leader.noop_log_id == old(leader).noop_log_id, leader.clock_progress == old(leader).clock_progress, leader.committed_vote == old(leader).committed_vote,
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
        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output),
    {
        let committed_vote = leader.committed_vote.clone();
        let membership_log_id = state.membership_state.effective().log_id();
        ReplicationSessionId::new(committed_vote, membership_log_id.clone())
    }

}

} // verus!

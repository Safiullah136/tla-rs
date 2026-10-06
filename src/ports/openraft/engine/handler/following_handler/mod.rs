//! Port of openraft `openraft/src/engine/handler/following_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::sync::Arc;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::display_more::DisplaySliceExt;

use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::batch::Batch;
use crate::ports::openraft::core::sm;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::Condition;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::engine::handler::log_handler::LogHandler;
use crate::ports::openraft::engine::handler::server_state_handler::ServerStateHandler;
use crate::ports::openraft::engine::handler::snapshot_handler::SnapshotHandler;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::entry::raft_entry_ext::RaftEntryExt;
use crate::ports::openraft::errors::ConflictingLogId;
use crate::ports::openraft::errors::RejectAppendEntries;
use crate::ports::openraft::log_id::option_raft_log_id_ext::OptionRaftLogIdExt;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::alias::CommittedVoteOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::SmSnapshotOf;
use crate::ports::openraft::type_config::alias::StoredMembershipOf;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

#[cfg(test)]
mod append_entries_test;
#[cfg(test)]
mod do_append_entries_test;
#[cfg(test)]
mod install_snapshot_test;
#[cfg(test)]
mod truncate_logs_test;
#[cfg(test)]
mod update_committed_membership_test;

/// Receive replication request and deal with them.
///
/// It mainly implements the logic of a follower/learner
pub(crate) struct FollowingHandler<'x>
{
    /// The Leader this Acceptor (Follower/Leaner) currently following.
    pub(crate) leader_vote: CommittedVoteOf,

    pub(crate) config: &'x mut EngineConfig,
    pub(crate) state: &'x mut RaftState,
    pub(crate) output: &'x mut EngineOutput,
}

impl FollowingHandler<'_>
{
    /// Append entries to follower/learner.
    ///
    /// Also clean conflicting entries and update membership state.
    pub(crate) fn append_entries(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, prev_log_id: Option<LogIdOf>, mut entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>) {
        crate::ports::openraft::shims::tracing::debug!(
            "{}: local last_log_id: {}, request: prev_log_id: {}, entries: {}",
            func_name!(),
            state.last_log_id().display(),
            prev_log_id.display(),
            entries.display(),
        );

        if let Some(first_ent) = entries.first() {
            crate::ports::openraft::shims::verus_glue::debug_assert!(first_ent.index() == prev_log_id.next_index());
        }

        let last_log_id = entries.as_slice().last().map(|ent| ent.log_id());
        let last_log_id = std::cmp::max(prev_log_id, last_log_id);

        let prev_accepted = state.accept_log_io(IOId::new_log_io(leader_vote.clone(), last_log_id.clone()));

        let l = entries.len();
        let since = state.first_conflicting_index(&entries);
        if since < l {
            // Before appending, if an entry overrides a conflicting one,
            // the entries after it has to be deleted first.
            // Raft requires log ids are in total order by (term,index).
            // Otherwise, the log id with max index makes the committed entry invisible in election.
            Self::truncate_logs(leader_vote, config, state, output, entries[since].index());

            let entries = entries.split_off(since);
            Self::do_append_entries(leader_vote, config, state, output, entries);
        } else {
            // No actual IO is needed, but just need to update I/O state,
            // after all preceding IO flushed.

            let to_submit = IOId::new_log_io(leader_vote.clone(), last_log_id);

            if Some(&to_submit) <= prev_accepted.as_ref() {
                // No io state to update.
                return;
            }

            let condition = prev_accepted.map(|x| Condition::IOFlushed { io_id: x });

            output.push_command(Command::UpdateIOProgress {
                when: condition,
                io_id: to_submit,
            });
        }
    }

    /// Ensures the log to replicate is consecutive to the local log.
    ///
    /// If not, truncate the local log and return an error.
    pub(crate) fn ensure_log_consecutive(
        leader_vote: &CommittedVoteOf,
        config: &mut EngineConfig,
        state: &mut RaftState,
        output: &mut EngineOutput,
        prev_log_id: Option<&LogIdOf>,
    ) -> Result<(), RejectAppendEntries> {
        if let Some(prev) = prev_log_id {
        if !state.has_log_id(prev) {
            let local = state.get_log_id(prev.index());
            crate::ports::openraft::shims::tracing::debug!("prev_log_id mismatch, local: {}", local.display());

            Self::truncate_logs(leader_vote, config, state, output, prev.index());
            return Err(RejectAppendEntries::ConflictingLogId(ConflictingLogId {
                local,
                expect: prev.clone(),
            }));
        }
        }

        // else `prev_log_id.is_none()` means replicating logs from the very beginning.

        Ok(())
    }

    /// Follower/Learner appends `entries[since..]`.
    ///
    /// It assumes:
    /// - Previous entries all match the leader's.
    /// - conflicting entries are deleted.
    ///
    /// Membership config changes are also detected and applied here.
    #[verifier::loop_isolation(false)]
    pub(crate) fn do_append_entries(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>)
        requires entries.len() > 0,
    {
        crate::ports::openraft::shims::verus_glue::debug_assert!(!entries.is_empty());
        crate::ports::openraft::shims::verus_glue::debug_assert_eq!(entries[0].index(), state.log_ids.last().next_index(),);
        crate::ports::openraft::shims::verus_glue::debug_assert!(Some(entries[0].ref_log_id()) > state.log_ids.last_ref());

        let mut ref_log_ids = Vec::new();
        for ent in entries.iter() {
            ref_log_ids.push(ent.ref_log_id());
        }
        state.extend_log_ids(ref_log_ids);
        Self::append_membership(leader_vote, config, state, output, &entries);

        output.push_command(Command::AppendEntries {
            // A follower should always use the node's vote.
            committed_vote: leader_vote.clone(),
            entries,
        });
    }

    /// Delete log entries since log index `since`, inclusive, when the log at `since` is found
    /// conflict with the leader.
    ///
    /// And revert effective membership to the last committed if it is from the conflicting logs.
    fn truncate_logs(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, since: u64) {
        crate::ports::openraft::shims::tracing::debug!("truncate logs since index {}", since);

        crate::ports::openraft::shims::verus_glue::debug_assert!(since >= state.last_purged_log_id().next_index());

        if state.get_log_id(since).is_none() {
            crate::ports::openraft::shims::tracing::debug!("skip truncating absent log at index {}", since);
            return;
        }

        let after = state.prev_log_id(since);

        state.log_ids.truncate(since);
        output.push_command(Command::TruncateLog { after });

        let changed = state.membership_state.truncate(since);
        if let Some(_c) = changed {
            ServerStateHandler::update_server_state_if_changed(&*config, state);
        }
    }

    /// Append membership log if membership config entries are found, after appending entries to
    /// log.
    #[verifier::loop_isolation(false)]
    fn append_membership(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry]) {
        let memberships = Self::last_two_memberships(entries);
        if memberships.is_empty() {
            return;
        }

        // Update membership state with the last 2 membership configs found in new log entries.
        // Other membership log can be just ignored.
        for m in memberships.into_iter() {
            crate::ports::openraft::shims::tracing::debug!("apply membership config from leader: {}", m);
            state.membership_state.append(Arc::new(m));
        }

        crate::ports::openraft::shims::tracing::debug!("membership state updated: {}", state.membership_state);

        ServerStateHandler::update_server_state_if_changed(&*config, state);
    }

    /// Install into the membership state the membership config carried by a snapshot.
    fn membership_install_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, membership: StoredMembershipOf, snapshot_last_log_index: u64) {
        crate::ports::openraft::shims::tracing::debug!("install membership from snapshot: {}", membership);

        let m = Arc::new(membership);

        state.membership_state.install_membership_snapshot(m, snapshot_last_log_index);

        ServerStateHandler::update_server_state_if_changed(&*config, state);
    }

    /// Installs a full snapshot on a follower or learner node.
    ///
    /// Refer to [`snapshot_replication`](crate::ports::openraft::docs::protocol::replication::snapshot_replication)
    /// for the reason the following workflow is needed.
    ///
    /// The method processes the given `snapshot` and updates the internal state of the node based
    /// on the snapshot's metadata. It checks if the `snapshot` is newer than the currently
    /// committed snapshot. If not, it does nothing.
    ///
    /// It returns the condition about when the snapshot is installed and can proceed with the
    /// commands that depend on the state of the snapshot.
    ///
    /// It returns an `Option<Condition<C>>` indicating the next action:
    /// - `Some(Condition::Snapshot { log_id })` if the snapshot will be installed. Further commands
    ///   that depend on the snapshot state should use this condition so that these commands block
    ///   until the condition is satisfied (`RaftCore` receives a `Notification`).
    /// - Otherwise `None` if the snapshot will not be installed (e.g., if it is not newer than the
    ///   current state).
    pub(crate) fn install_full_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, snapshot: SmSnapshotOf) -> Option<Condition> {
        let meta = &snapshot.meta;
        crate::ports::openraft::shims::tracing::info!("install full snapshot, meta: {:?}", meta);

        let snap_last_log_id = meta.last_log_id.clone();

        if snap_last_log_id.as_ref() <= state.local_committed() {
            crate::ports::openraft::shims::tracing::info!(
                "No need to install snapshot; snapshot last_log_id({}) <= committed({})",
                snap_last_log_id.display(),
                state.local_committed().display()
            );
            return None;
        }

        // snapshot_last_log_id cannot be None
        let snap_last_log_id = snap_last_log_id.unwrap_glue();

        // A snapshot never contains a log id beyond its leader's vote: such a pair cannot be
        // produced by a protocol-following cluster and would corrupt the log id order.
        crate::ports::openraft::shims::verus_glue::assert!(
            snap_last_log_id.committed_leader_id() <= &leader_vote.committed_leader_id(),
            "snapshot last log id {} can not be owned by the installing leader with vote {}: \
             a snapshot never contains a log id beyond its leader's vote; \
             the snapshot or the vote is corrupted, e.g., the snapshot was built by a previous incarnation of the cluster",
            snap_last_log_id,
            leader_vote,
        );

        // The snapshot is greater than local committed (checked above), so it must also be at a
        // strictly greater index. An equal index means two different committed entries occupy the
        // same slot; a smaller index contradicts a committed suffix.
        if let Some(committed) = state.local_committed() {
            crate::ports::openraft::shims::verus_glue::assert!(
                snap_last_log_id.index() > committed.index(),
                "snapshot last log id {} is greater than the locally committed log id {} but not at a greater index: \
                 the snapshot contradicts locally committed logs; \
                 the snapshot or the local store is corrupted",
                snap_last_log_id,
                committed,
            );
        }

        // 1. Truncate all logs if conflict.
        // 2. Install snapshot.
        // 3. Purge logs the snapshot covers.
        let updated = SnapshotHandler::update_snapshot(state, output, meta.clone());
        if !updated {
            return None;
        }

        let local = state.get_log_id(snap_last_log_id.index());
        if let Some(local) = local {
        if local != snap_last_log_id {
            // Conflict, delete all non-committed logs.
            Self::truncate_logs(leader_vote, config, state, output, state.local_committed().next_index());
        }
        }

        let log_io_id = LogIOId::new(leader_vote.to_committed(), Some(snap_last_log_id.clone()));
        state.accept_log_io(log_io_id.to_io_id());

        state.apply_progress_mut().accept(snap_last_log_id.clone());
        state.snapshot_progress_mut().accept(snap_last_log_id.clone());

        Self::membership_install_snapshot(leader_vote, config, state, output, meta.last_membership.clone(), snap_last_log_id.index());

        output.push_command(Command::from(sm::Command::install_full_snapshot(snapshot, log_io_id)));

        state.purge_upto = Some(snap_last_log_id.clone());
        LogHandler::purge_log(config, state, output);

        Some(Condition::Snapshot {
            log_id: snap_last_log_id,
        })
    }

    /// Find the last 2 membership entries in a list of entries.
    ///
    /// A follower/learner reverts the effective membership to the previous one
    /// when conflicting logs are found.
    #[verifier::loop_isolation(false)]
    fn last_two_memberships(entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry]) -> Vec<StoredMembershipOf> {
        let mut memberships = vec![];

        // Find the last 2 membership config entries: the committed and the effective.
        let mut i = entries.len();
        while i > 0
            invariant i <= entries.len(),
            decreases i,
        {
            i -= 1;
            let ent = &entries[i];
            if let Some(m) = ent.get_membership() {
                memberships.insert(0, StoredMembershipOf::new(Some(ent.log_id()), m));
                if memberships.len() == 2 {
                    break;
                }
            }
        }

        memberships
    }

}

} // verus!

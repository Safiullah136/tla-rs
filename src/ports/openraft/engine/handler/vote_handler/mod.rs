//! Port of openraft `openraft/src/engine/handler/vote_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::fmt::Debug;
use std::time::Duration;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::OptionalSend;
use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::display_ext::display_instant::DisplayInstantExt;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::Condition;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::engine::Respond;
use crate::ports::openraft::engine::ValueSender;
use crate::ports::openraft::engine::handler::leader_handler::LeaderHandler;
use crate::ports::openraft::engine::handler::replication_handler::ReplicationHandler;
use crate::ports::openraft::engine::handler::server_state_handler::ServerStateHandler;
use crate::ports::openraft::entry::RaftPayload;
use crate::ports::openraft::errors::RejectVote;
use crate::ports::openraft::proposer::CandidateState;
use crate::ports::openraft::proposer::LeaderState;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::TypeConfigExt;
use crate::ports::openraft::type_config::alias::OneshotSenderOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

#[cfg(test)]
mod accept_vote_test;
#[cfg(test)]
mod become_leader_test;
#[cfg(test)]
mod handle_message_vote_test;

/// Handle raft vote-related operations
///
/// A `vote` defines the state of an openraft node.
/// See [`RaftState::calc_server_state`].
pub(crate) struct VoteHandler<'st>
{
    pub(crate) config: &'st mut EngineConfig,
    pub(crate) state: &'st mut RaftState,
    pub(crate) output: &'st mut EngineOutput,
    pub(crate) leader: &'st mut LeaderState,
    pub(crate) candidate: &'st mut CandidateState,
    pub(crate) pre_candidate: &'st mut CandidateState,
}

impl VoteHandler<'_>
{
    /// Validate and accept the input `vote` and send the result via `tx`.
    ///
    /// If the vote is not GE the local vote, it sends a caller-defined response via `tx` and
    /// returns `None` to inform the caller about the invalid vote.
    ///
    /// Otherwise, it returns `Some(tx)`.
    ///
    /// The `f` is used to create the error response.
    pub(crate) fn accept_vote<T, F>(
        &mut self,
        vote: &VoteOf,
        tx: OneshotSenderOf<T>,
        f: F,
    ) -> Option<OneshotSenderOf<T>>
    where
        T: Debug + Eq + OptionalSend,
        Respond: From<ValueSender<T>>,
        F: Fn(&RaftState, RejectVote) -> T,
        requires forall|s: &RaftState, e: RejectVote| f.requires((s, e)),
    {
        let vote_res = self.update_vote(vote);

        if let Err(e) = vote_res {
            let res = f(self.state, e);

            let condition = Some(Condition::IOFlushed {
                io_id: IOId::new(self.state.vote_ref()),
            });

            self.output.push_command(Command::Respond {
                when: condition,
                resp: Respond::new(res, tx),
            });

            return None;
        }
        Some(tx)
    }

    /// Check and update the local vote and related state for every message received.
    ///
    /// This is used by all incoming events, such as the three RPC append-entries, vote,
    /// install-snapshot to check the `vote` field.
    ///
    /// It grants the input vote and persists it if `input_vote >= my_vote`.
    ///
    /// Note: This method does not check last-log-id. handle-vote-request has to deal with
    /// last-log-id itself.
    pub(crate) fn update_vote(&mut self, vote: &VoteOf) -> Result<(), RejectVote> {
        // Partial ord compare:
        // Vote does not have to be total ord.
        // `!(a >= b)` does not imply `a < b`.
        if vote.as_ref_vote() >= self.state.vote_ref().as_ref_vote() {
            // Ok
        } else {
            crate::ports::openraft::shims::tracing::info!("vote {} is rejected by local vote: {}", vote, self.state.vote_ref());
            return Err(RejectVote {
                higher: self.state.vote_ref().clone(),
            });
        }
        crate::ports::openraft::shims::tracing::debug!(%vote, "vote is changing to" );

        // Grant the vote

        // TODO: Leader decide the lease.

        // If the vote is committed, it's an established Leader.
        // Otherwise, it's a Candidate and does not have Leader lease.
        let leader_lease = if vote.is_committed() {
            self.config.timer_config.leader_lease
        } else {
            Duration::default()
        };

        if vote.as_ref_vote() > self.state.vote_ref().as_ref_vote() {
            crate::ports::openraft::shims::tracing::info!("vote is changing from {} to {}", self.state.vote_ref(), vote);

            self.state.vote.update(crate::ports::openraft::shims::verus_glue::now(), leader_lease, vote.clone());
            self.state.accept_log_io(IOId::new(vote));
            self.output.push_command(Command::SaveVote { vote: vote.clone() });
        } else {
            let now = crate::ports::openraft::shims::verus_glue::now();
            self.state.vote.touch(now, leader_lease);
            crate::ports::openraft::shims::tracing::debug!(
                "vote does not change, just update lease, updated: {}; now: {}",
                self.state.vote,
                now.display()
            );
        }

        self.update_internal_server_state();

        Ok(())
    }

    /// Update to Leader or following state depending on `Engine.state.vote`.
    pub(crate) fn update_internal_server_state(&mut self) {
        if self.state.is_leader(&self.config.id) {
            self.become_leader();
        } else if self.state.is_leading(&self.config.id) {
            // candidate, nothing to do
        } else {
            self.become_following();
        }
    }

    /// Enter Leader state(vote.node_id == self.id && vote.committed == true).
    ///
    /// Note that this is called when the Leader state changes caused by
    /// the change of vote in the **Acceptor** part `engine.state.vote`.
    /// This is **NOT** called when a node is elected as a leader.
    ///
    /// An example use of this mechanism is when node-a electing for node-b,
    /// which can be used for Leader-a to transfer leadership to Follower-b.
    pub(crate) fn become_leader(&mut self) {
        crate::ports::openraft::shims::tracing::debug!(
            "become leader: node-{}, my vote: {}, last-log-id: {}",
            self.config.id,
            self.state.vote_ref(),
            self.state.last_log_id().display()
        );

        if let Some(l) = self.leader.as_mut() {
            crate::ports::openraft::shims::tracing::debug!("leading vote: {}", l.committed_vote,);

            if l.committed_vote.leader_id() == self.state.vote_ref().leader_id() {
                crate::ports::openraft::shims::tracing::debug!(
                    "vote still belongs to the same leader. Just updating vote is enough: node-{}, {}",
                    self.config.id,
                    self.state.vote_ref()
                );
                // TODO: this is not gonna happen,
                //       because `self.leader`(previous `internal_server_state`)
                //       does not include Candidate any more.
                l.committed_vote = self.state.vote_ref().to_committed();
                self.server_state_handler().update_server_state_if_changed();
                return;
            }
        }

        // It's a different leader that creates this vote.
        // Re-create a new Leader instance.

        let leader = self.state.new_leader();
        let leader_vote = leader.committed_vote_ref().clone();
        *self.leader = Some(Box::new(leader));

        let (last_log_id, noop_log_id) = {
            let leader = self.leader.as_ref().unwrap_glue();
            (leader.last_log_id().cloned(), leader.noop_log_id().clone())
        };

        let prev_accepted = self.state.accept_log_io(IOId::new_log_io(leader_vote.clone(), last_log_id.clone()));
        // SaveVote currently finishes its I/O before the next command runs.
        // Keep this dependency explicit if vote persistence becomes non-blocking.
        let condition = prev_accepted.map(|io_id| Condition::IOFlushed { io_id });

        self.output.push_command(Command::UpdateIOProgress {
            when: condition,
            io_id: IOId::new_log_io(leader_vote, last_log_id.clone()),
        });

        self.server_state_handler().update_server_state_if_changed();

        let mut rh = self.replication_handler();
        rh.rebuild_replication_streams(true);

        // If the leader has not yet proposed any log, propose a blank log and initiate replication;
        // Otherwise, just initiate replication.
        if last_log_id.as_ref() < Some(&noop_log_id) {
            self.leader_handler().leader_append_entries(vec![<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);
        } else {
            self.replication_handler().initiate_replication();
        }
    }

    /// Enter following state (vote.node_id != self.id or self is not a voter).
    ///
    /// This node then becomes raft-follower or raft-learner.
    pub(crate) fn become_following(&mut self) {
        crate::ports::openraft::shims::verus_glue::debug_assert!(
            self.state.vote_ref().to_leader_id().node_id() != &self.config.id
                || !self.state.membership_state.effective().membership().is_voter(&self.config.id),
            "It must hold: vote is not mine, or I am not a voter(leader just left the cluster)"
        );

        let had_leading_state = self.leader.is_some() || self.candidate.is_some() || self.pre_candidate.is_some();

        *self.leader = None;
        *self.candidate = None;
        *self.pre_candidate = None;

        self.output.prepend_command(Command::FailPendingReads);
        if had_leading_state {
            self.output.push_command(Command::CloseReplicationStreams);
        }

        self.server_state_handler().update_server_state_if_changed();
    }

    pub(crate) fn server_state_handler(&mut self) -> ServerStateHandler<'_> {
        ServerStateHandler::new(self.config, self.state)
    }

    pub(crate) fn replication_handler(&mut self) -> ReplicationHandler<'_> {
        let leader = self.leader.as_mut().unwrap_glue();

        ReplicationHandler::new(self.config, leader, self.state, self.output)
    }

    pub(crate) fn leader_handler(&mut self) -> LeaderHandler<'_> {
        let leader = self.leader.as_mut().unwrap_glue();

        LeaderHandler::new(self.config, leader, self.state, self.output)
    }
}

} // verus!

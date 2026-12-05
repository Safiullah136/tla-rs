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

broadcast use {crate::ports::openraft::coupling::grows::group_log_grows, crate::protocol::ghost_log_exec::group_grows}; // [O11] the step contract's growth, chained; [OCH-5] the storage record's growth through the output frame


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
pub struct VoteHandler<'st>
{
    pub config: &'st mut EngineConfig,
    pub state: &'st mut RaftState,
    pub output: &'st mut EngineOutput,
    pub leader: &'st mut LeaderState,
    pub candidate: &'st mut CandidateState,
    pub pre_candidate: &'st mut CandidateState,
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
        config: &mut EngineConfig,
        state: &mut RaftState,
        output: &mut EngineOutput,
        leader: &mut LeaderState,
        candidate: &mut CandidateState,
        pre_candidate: &mut CandidateState,
        vote: &VoteOf,
        tx: OneshotSenderOf<T>,
        f: F,
        Ghost(rm): Ghost<crate::protocol::RaftOR::types::LRaftMessage>,   // [port, O14] the refusal's message, recorded by the caller before the call
        Ghost(rd): Ghost<int>,   // [port, A24] and the node it goes to
    ) -> (r: Option<OneshotSenderOf<T>>)   // [O3] the result named for the contract
    where
        T: Debug + Eq + OptionalSend + crate::ports::openraft::engine::command::RespondOf,   // [O10-13] the reply's variant, for its binding
        Respond: From<ValueSender<T>>,
        F: Fn(&RaftState, RejectVote) -> T,
        requires
            // [O14] a refusal is handed out here: its message is certified at the caller's state (recorded before the call)
            !crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed))
                ==> forall|vs: ValueSender<T>| crate::ports::openraft::coupling::view::msg_cert(*old(state), Command::Respond { when: Some(Condition::IOFlushed { io_id: crate::ports::openraft::raft_state::IOId::of_vote_spec(old(state).vote.data) }), resp: #[trigger] T::respond_of(vs) }, rm),
            forall|s: &RaftState, e: RejectVote| f.requires((s, e)), state.wf(), state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),   // [O3 contract]
            state.probe_ok(),   // [contract audit, B row 15] (`initiate_replication`, on becoming leader)
            state.voter_noded(config.id),   // [contract audit, B row 23] (`become_following`'s check, in `update_internal_server_state`)
            crate::ports::openraft::coupling::member::voters_noded(crate::ports::openraft::coupling::member::eff_mem(*state)),   // [contract audit, B row 13] (`rebuild_replication_streams`, on becoming leader)
        ensures output.grecvd == old(output).grecvd,   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state), state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, *config == *old(config),
            // [O10-13] the output: unchanged but for the refusal, queued last on the vote's io
            r is Some ==> crate::ports::openraft::coupling::view::out_frame(*old(output), *output),
            r is None ==> crate::protocol::ghost_log_io::sent_gains(old(output).gsent@@, output.gsent@@, crate::ports::openraft::coupling::wire::tg(seq![(rd, rm)], crate::ports::openraft::coupling::wire::cmd_pmsg(output.commands@.last()))),   // [A24] the refusal handed out
            r is None ==> crate::ports::openraft::coupling::wire::closed(state.universe(), state.gc().my_id, crate::ports::openraft::coupling::wire::tg(seq![(rd, rm)], crate::ports::openraft::coupling::wire::cmd_pmsg(output.commands@.last()))),   // [A24, phase 2, step 3] with every payload reading of the reply
            r is None ==> crate::ports::openraft::coupling::view::out_frame_but_last(*old(output), *output)
                && (output.commands@.last() matches Command::Respond { when, resp }
                    && when == Some(Condition::IOFlushed { io_id: crate::ports::openraft::raft_state::IOId::of_vote_spec(state.vote.data) })
                    && exists|vs: ValueSender<T>| resp == T::respond_of(vs)), r is Some ==> (state.vote.data == *vote && state.wf()), (r is Some && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id) ==> ((*leader) is None && state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state && state.io_state.apply_progress == old(state).io_state.apply_progress && state.io_state.snapshot == old(state).io_state.snapshot),   // [O3 contract]
            (r is Some) == crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed)),   // [O4-5] `update_vote`'s outcome
            r is None ==> (*state == *old(state) && *leader == *old(leader) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)),
            (r is Some && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id) ==> ((*candidate) is None && (*pre_candidate) is None
                && state.io_state.cluster_committed == old(state).io_state.cluster_committed
                && state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(*vote)) } else { old(state).io_state.log_progress.accepted })),
    {
        let vote_res = Self::update_vote(config, state, output, leader, candidate, pre_candidate, vote);

        if let Err(e) = vote_res {
            let res = f(state, e);

            let condition = Some(Condition::IOFlushed {
                io_id: IOId::new(state.vote_ref()),
            });

            let ghost out0 = *output;   // [O10-13]
            let resp = Respond::new(res, tx);
            let ghost ds = seq![rd];   // [A24]
            output.hand_out(state, Command::Respond {   // [port, O14] `push_command`
                when: condition,
                resp,
            }, Ghost(rm), Ghost(ds));
            proof { assert(crate::ports::openraft::coupling::view::to_each(seq![rd], rm) =~= seq![(rd, rm)]); }   // [A24]
            proof { crate::ports::openraft::engine::Engine::lemma_out_frame_push_last(out0, *output); }   // [O10-13]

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
    #[verifier::spinoff_prover]
    pub(crate) fn update_vote(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState, vote: &VoteOf) -> (r: Result<(), RejectVote>)
        requires state.wf(), state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),   // [K row] the log index does not saturate
            state.probe_ok(),   // [contract audit, B row 15] (`initiate_replication`, on becoming leader)
            state.voter_noded(config.id),   // [contract audit, B row 23] (`become_following`'s check, in `update_internal_server_state`)
            crate::ports::openraft::coupling::member::voters_noded(crate::ports::openraft::coupling::member::eff_mem(*state)),   // [contract audit, B row 13] (`rebuild_replication_streams`, on becoming leader)
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state), state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output),
            (r is Ok && vote.committed && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) == config.id && (old(state).membership_state.contains_spec(config.id) || (*old(state).membership_state.committed).membership.is_voter_spec(config.id)) && (*old(leader) matches Some(l) && l.committed_vote.leader_id == vote.leader_id)) ==> ((*leader) matches Some(nl) && nl.progress == (*old(leader)).unwrap().progress && nl.noop_log_id == (*old(leader)).unwrap().noop_log_id && nl.clock_progress == (*old(leader)).unwrap().clock_progress),   // [O4-3] the same leader keeps its progress
            (r is Ok && (crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id || !vote.committed)) ==> state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(IOId::of_vote_spec(*vote)) } else { old(state).io_state.log_progress.accepted }),   // [O4-4] a greater vote resets the accepted io
            (r is Ok && (crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id || !vote.committed)) ==> state.io_state.cluster_committed == old(state).io_state.cluster_committed,   // [O4-4]
            r is Ok ==> state.vote.data == *vote,
            r is Err ==> *state == *old(state), r matches Err(e) ==> e.higher == old(state).vote.data,   // [O10-10] the refusal names this node's vote
            r is Ok == crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed)),
            r is Ok && !vote.committed ==> state.log_ids == old(state).log_ids,
            r is Ok && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id ==> (*leader) is None && (*candidate) is None && (*pre_candidate) is None, *config == *old(config), r is Ok && state.is_leader_spec(config.id) ==> (*leader) is Some, r is Ok ==> state.wf(), r is Ok && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id ==> state.log_ids == old(state).log_ids, r is Ok && (state.is_leader_spec(config.id) || !state.is_leading_spec(config.id)) ==> crate::ports::openraft::engine::Engine::leader_wf(*leader, *state) && ((*leader) matches Some(l) ==> ((*l).transfer_to is None || (*old(leader) matches Some(o) && (*l).transfer_to == (*o).transfer_to))), r is Err ==> *leader == *old(leader), r is Err ==> (*candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)), (r is Ok && !vote.committed && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) == config.id && (old(state).membership_state.contains_spec(config.id) || (*old(state).membership_state.committed).membership.is_voter_spec(config.id))) ==> (*leader == *old(leader) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate) && state.membership_state == old(state).membership_state && state.log_ids == old(state).log_ids && state.io_state.apply_progress == old(state).io_state.apply_progress), (r is Ok && vote.committed && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) == config.id && (old(state).membership_state.contains_spec(config.id) || (*old(state).membership_state.committed).membership.is_voter_spec(config.id)) && (*old(leader) matches Some(l) && l.committed_vote.leader_id == vote.leader_id)) ==> ((*leader) is Some && state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state && state.io_state.apply_progress == old(state).io_state.apply_progress && state.io_state.cluster_committed == old(state).io_state.cluster_committed && state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(IOId::of_vote_spec(*vote)) } else { old(state).io_state.log_progress.accepted }) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate) && crate::ports::openraft::engine::Engine::leader_wf(*leader, *state)), (r is Ok && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id) ==> (state.membership_state == old(state).membership_state && state.io_state.apply_progress == old(state).io_state.apply_progress && state.io_state.snapshot == old(state).io_state.snapshot),
    {
        proof { reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(vote.leader_id, vote.committed, state.vote.data.leader_id, state.vote.data.committed); }
        // Partial ord compare:
        // Vote does not have to be total ord.
        // `!(a >= b)` does not imply `a < b`.
        if vote.as_ref_vote() >= state.vote_ref().as_ref_vote() {
            // Ok
        } else {
            crate::ports::openraft::shims::tracing::info!("vote {} is rejected by local vote: {}", vote, state.vote_ref());
            return Err(RejectVote {
                higher: state.vote_ref().clone(),
            });
        }
        crate::ports::openraft::shims::tracing::debug!(%vote, "vote is changing to" );

        // Grant the vote

        // TODO: Leader decide the lease.

        // If the vote is committed, it's an established Leader.
        // Otherwise, it's a Candidate and does not have Leader lease.
        let leader_lease = if vote.is_committed() {
            config.timer_config.leader_lease
        } else {
            Duration::default()
        };

        if vote.as_ref_vote() > state.vote_ref().as_ref_vote() {
            crate::ports::openraft::shims::tracing::info!("vote is changing from {} to {}", state.vote_ref(), vote);

            state.vote.update(crate::ports::openraft::shims::verus_glue::now(), leader_lease, vote.clone());
            proof {   // [O3] the accepted IO's vote stays at most the (greater) new vote
                assert(crate::ports::openraft::shims::verus_glue::io_vote_le(state.io_state.log_progress.accepted, IOId::of_vote_spec(*vote))) by {
                    reveal(RaftState::wf);
                    if crate::ports::openraft::shims::verus_glue::io_demoted(old(state).io_state.log_progress.accepted, old(state).vote.data) {   // [fix, F-O2] above the demoted vote is at or above the stored one
                        crate::ports::openraft::shims::verus_glue::lemma_io_demoted_le(old(state).io_state.log_progress.accepted, old(state).vote.data, vote.leader_id, vote.committed);
                    } else if let Some(acc) = state.io_state.log_progress.accepted { crate::ports::openraft::shims::verus_glue::lemma_ref_vote_le_trans(acc.io_vote_parts().0, acc.io_vote_parts().1, old(state).vote.data.leader_id, old(state).vote.data.committed, vote.leader_id, vote.committed); }
                }
            }
            proof { if crate::ports::openraft::shims::verus_glue::io_demoted(old(state).io_state.log_progress.accepted, old(state).vote.data) { crate::ports::openraft::shims::verus_glue::lemma_io_demoted_accept(old(state).io_state.log_progress.accepted, old(state).vote.data, *vote); } else if let Some(acc) = state.io_state.log_progress.accepted { assert(crate::ports::openraft::shims::verus_glue::io_vote_le(state.io_state.log_progress.accepted, IOId::of_vote_spec(old(state).vote.data))) by { reveal(RaftState::wf); } crate::ports::openraft::shims::verus_glue::lemma_ref_vote_gt_trans(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed, acc.io_vote_parts().0, acc.io_vote_parts().1); } }   // [O4-4] the new vote's io is the greater
            state.accept_log_io(IOId::new(vote));
            output.hand_store(&*state, Command::SaveVote { vote: vote.clone() }, Ghost(*state));   // [port, OCH-2]
        } else {
            let now = crate::ports::openraft::shims::verus_glue::now();
            state.vote.touch(now, leader_lease);
            crate::ports::openraft::shims::tracing::debug!(
                "vote does not change, just update lease, updated: {}; now: {}",
                state.vote,
                now.display()
            );
        }

        proof {   // [O3] the invariant after the vote update: the accepted IO at most the vote (reflexive or carried), the log's last leader at most the vote (transitive)
            assert(state.wf()) by {
                reveal(RaftState::wf);
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(vote.leader_id, vote.committed);
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed);
                if let Some(l) = state.log_ids.last_spec() { crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(vote.leader_id, old(state).vote.data.leader_id, l.leader_id); }
            }
        }
        Self::update_internal_server_state(config, state, output, leader, candidate, pre_candidate);

        Ok(())
    }

    /// Update to Leader or following state depending on `Engine.state.vote`.
    pub(crate) fn update_internal_server_state(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState)
        requires state.wf(), state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),
            state.probe_ok(),   // [contract audit, B row 15] (`initiate_replication`, on becoming leader)
            state.voter_noded(config.id),   // [contract audit, B row 23] (`become_following`'s check, in `update_internal_server_state`)
            crate::ports::openraft::coupling::member::voters_noded(crate::ports::openraft::coupling::member::eff_mem(*state)),   // [contract audit, B row 13] (`rebuild_replication_streams`, on becoming leader)
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state), state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output),
            (old(state).is_leader_spec(config.id) && (*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id)) ==> ((*leader) matches Some(nl) && nl.progress == (*old(leader)).unwrap().progress && nl.noop_log_id == (*old(leader)).unwrap().noop_log_id && nl.clock_progress == (*old(leader)).unwrap().clock_progress),   // [O4-3] the same leader keeps its progress
            state.vote == old(state).vote,
            !state.vote.data.committed ==> state.log_ids == old(state).log_ids,
            !state.vote.data.committed ==> state.io_state == old(state).io_state,   // [O4-4] an uncommitted vote makes no leader
            crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&state.vote.data.leader_id) != config.id ==> (*leader) is None && (*candidate) is None && (*pre_candidate) is None, *config == *old(config), state.is_leader_spec(config.id) ==> (*leader) is Some, state.wf(), (state.is_leader_spec(config.id) || !state.is_leading_spec(config.id)) ==> crate::ports::openraft::engine::Engine::leader_wf(*leader, *state), ((*leader) matches Some(l) ==> ((*l).transfer_to is None || (*old(leader) matches Some(o) && (*l).transfer_to == (*o).transfer_to))), crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&state.vote.data.leader_id) != config.id ==> state.log_ids == old(state).log_ids, old(state).is_leading_spec(config.id) && !old(state).is_leader_spec(config.id) ==> (*leader == *old(leader) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate) && *state == *old(state)), (old(state).is_leader_spec(config.id) && (*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id)) ==> ((*leader) is Some && state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state && state.io_state.apply_progress == old(state).io_state.apply_progress && state.io_state.cluster_committed == old(state).io_state.cluster_committed && state.io_state.log_progress == old(state).io_state.log_progress && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)), crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&old(state).vote.data.leader_id) != config.id ==> (state.membership_state == old(state).membership_state && state.io_state == old(state).io_state),
            (old(state).is_leader_spec(config.id) && (*old(leader)) is None) ==> (crate::ports::openraft::coupling::restart::fresh_lead(*old(state), *state, *leader) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate) && crate::ports::openraft::engine::Engine::leader_wf(*leader, *state)),   // [O4-6] startup's restore
            ((*candidate) is None || *candidate == *old(candidate)) && ((*pre_candidate) is None || *pre_candidate == *old(pre_candidate)),   // [O4-7] a role is dropped or kept
            (!old(state).is_leader_spec(config.id) && !old(state).is_leading_spec(config.id)) ==> ((*leader) is None && (*candidate) is None && (*pre_candidate) is None && state.log_ids == old(state).log_ids && state.io_state == old(state).io_state),   // [O4-7] the following path drops every role
    {
        proof { reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }
        if state.is_leader(&config.id) {
            Self::become_leader(config, state, output, leader, candidate, pre_candidate);
        } else if state.is_leading(&config.id) {
            // candidate, nothing to do
        } else {
            // [contract audit, B row 23] proved: neither leader nor leading, so the vote is not this node's or this node is no
            // node of the effective membership, and then no voter of it (`voter_noded`)
            Self::become_following(config, state, output, leader, candidate, pre_candidate);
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
    pub(crate) fn become_leader(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState)
        requires state.wf(), state.has_room(), state.vote.data.committed, crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),
            state.probe_ok(),   // [contract audit, B row 15] (`initiate_replication`, on becoming leader)
            crate::ports::openraft::coupling::member::voters_noded(crate::ports::openraft::coupling::member::eff_mem(*state)),   // [contract audit, B row 13] (`rebuild_replication_streams`)
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state), state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), (*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id) ==> ((*leader) matches Some(nl) && nl.progress == (*old(leader)).unwrap().progress && nl.noop_log_id == (*old(leader)).unwrap().noop_log_id && nl.clock_progress == (*old(leader)).unwrap().clock_progress),   // [O4-3] the same leader keeps its progress
            state.vote == old(state).vote, *config == *old(config), (*leader) is Some, state.wf(), crate::ports::openraft::engine::Engine::leader_wf(*leader, *state), ((*leader) matches Some(l) ==> ((*l).transfer_to is None || (*old(leader) matches Some(o) && (*l).transfer_to == (*o).transfer_to))), (*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id) ==> (state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state && state.io_state.apply_progress == old(state).io_state.apply_progress && state.io_state.cluster_committed == old(state).io_state.cluster_committed && state.io_state.log_progress == old(state).io_state.log_progress && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)),
            !(*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id) ==> (crate::ports::openraft::coupling::restart::fresh_lead(*old(state), *state, *leader) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)),   // [O4-6] a new leader (startup's restore)
    {
        proof { reveal(RaftState::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(state.vote.data.leader_id, state.vote.data.committed); }
        proof { reveal(RaftState::wf); }
        crate::ports::openraft::shims::tracing::debug!(
            "become leader: node-{}, my vote: {}, last-log-id: {}",
            config.id,
            state.vote_ref(),
            state.last_log_id().display()
        );

        if let Some(l) = leader.as_mut() {
            crate::ports::openraft::shims::tracing::debug!("leading vote: {}", l.committed_vote,);

            if l.committed_vote.leader_id() == state.vote_ref().leader_id() {
                crate::ports::openraft::shims::tracing::debug!(
                    "vote still belongs to the same leader. Just updating vote is enough: node-{}, {}",
                    config.id,
                    state.vote_ref()
                );
                // TODO: this is not gonna happen,
                //       because `leader`(previous `internal_server_state`)
                //       does not include Candidate any more.
                l.committed_vote = state.vote_ref().to_committed();
                ServerStateHandler::update_server_state_if_changed(&*config, state);
                return;
            }
        }

        // It's a different leader that creates this vote.
        // Re-create a new Leader instance.

        proof { reveal(crate::ports::openraft::shims::verus_glue::io_demoted); }   // [fix, F-O2] a leader's vote is committed, so not demoted
        let new_leader = state.new_leader();
        let ghost p0 = new_leader.progress;   // [O4-6]
        let ghost em0 = crate::ports::openraft::coupling::member::eff_mem(*state);   // [contract audit, B row 13] the leader's entries are its nodes
        let leader_vote = new_leader.committed_vote_ref().clone();
        *leader = Some(Box::new(new_leader));

        let (last_log_id, noop_log_id) = {
            let leader = leader.as_ref().unwrap_glue();
            (leader.last_log_id().cloned(), leader.noop_log_id().clone())
        };

        let prev_accepted = state.accept_log_io(IOId::new_log_io(leader_vote.clone(), last_log_id.clone()));
        let ghost st_a = *state;   // [O4-6]
        // SaveVote currently finishes its I/O before the next command runs.
        // Keep this dependency explicit if vote persistence becomes non-blocking.
        let condition = prev_accepted.map(|io_id| Condition::IOFlushed { io_id });

        output.push_command(Command::UpdateIOProgress {
            when: condition,
            io_id: IOId::new_log_io(leader_vote, last_log_id.clone()),
        });

        ServerStateHandler::update_server_state_if_changed(&*config, state);
        proof { assert(crate::ports::openraft::coupling::member::eff_mem(*state) == em0); assert(crate::ports::openraft::coupling::member::entries_noded((*leader).unwrap().progress.entries@, em0)); }   // [contract audit, B row 13] the membership stays
        ReplicationHandler::rebuild_replication_streams(config, (match leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }), state, output, true);
        let ghost p1 = (*leader).unwrap().progress;   // [O4-6]

        // If the leader has not yet proposed any log, propose a blank log and initiate replication;
        // Otherwise, just initiate replication.
        if last_log_id.as_ref() < Some(&noop_log_id) {
            LeaderHandler::leader_append_entries(config, (match leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }), state, output, vec![<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);
        } else {
            proof { if let Some(x) = last_log_id { if noop_log_id.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index) { crate::ports::openraft::coupling::read::lemma_noop_past(x, noop_log_id); } } }   // [O4-7] no blank appended: the blank entry is held
            ReplicationHandler::initiate_replication(config, (match leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }), state, output);
        }
        proof {   // [O4-6] the new leader stays fresh; its io names its last log id
            crate::ports::openraft::coupling::restart::lemma_fresh_kept(p0, p1);
            crate::ports::openraft::coupling::restart::lemma_fresh_kept(p1, (*leader).unwrap().progress);
            if st_a.lead_io_ok() && st_a.log_ids.last_spec() is Some && state.log_ids != st_a.log_ids {
                crate::ports::openraft::coupling::leader::lemma_leader_io_append(st_a, *state, st_a.vote.data.leader_id);
            }
        }
    }

    /// Enter following state (vote.node_id != self.id or self is not a voter).
    ///
    /// This node then becomes raft-follower or raft-learner.
    pub(crate) fn become_following(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState)
        requires
            state.wf(),
            // [B row] the vote is not this node's, or this node is not a voter (openraft's own check)
            crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&state.vote.data.leader_id) != config.id || !(*state.membership_state.effective).membership.is_voter_spec(config.id),
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.membership_state == old(state).membership_state, (*leader) is None, (*candidate) is None, (*pre_candidate) is None, *config == *old(config), state.wf(), state.io_state == old(state).io_state,
    {
        proof { reveal(RaftState::wf); broadcast use vstd::laws_cmp::group_laws_cmp; }
        crate::ports::openraft::shims::verus_glue::debug_assert!(
            state.vote_ref().to_leader_id().node_id() != &config.id
                || !state.membership_state.effective().membership().is_voter(&config.id),
            "It must hold: vote is not mine, or I am not a voter(leader just left the cluster)"
        );

        let had_leading_state = leader.is_some() || candidate.is_some() || pre_candidate.is_some();

        *leader = None;
        *candidate = None;
        *pre_candidate = None;

        output.prepend_command(Command::FailPendingReads);
        if had_leading_state {
            output.push_command(Command::CloseReplicationStreams);
        }

        ServerStateHandler::update_server_state_if_changed(&*config, state);
    }

}

} // verus!

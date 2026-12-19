// Frame facts for one distributed step, derived from `step_ok`: how the
// stepping server's state and the history variables move for each StepKind.
// The invariant inductions in log_induction.rs consume these instead of
// unfolding ghost_step / the action predicates themselves.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::election_eager::{lemma_transfer_inv_e_of, lemma_no_second_election_e}; // [S9]
use crate::protocol::RaftOR::refinement_proof::log_induction_agree::lemma_agree_durable_to_log; // [S8-2]
use crate::protocol::RaftOR::refinement_proof::log_induction::{term_records_ext, term_logs_extend};
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::common::collections::sets::*;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*, set_lib::*};

verus! {

    pub open spec fn st_s(ds: RaftDistributedState, st: Step) -> LState { ds.server_states[st.server_id] }
    pub open spec fn st_c(ds: RaftDistributedState, st: Step) -> LConstants { ds.server_constants[st.server_id] }

    /// [S11] The install step is a stale refusal: nothing changes, one failure reply at the receiver's term.
    #[verifier::opaque]
    pub open spec fn stale_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        &&& st.kind is InstallSnapshot
        &&& install_stale(st_s(ds, st), ds_.server_states[st.server_id], st_c(ds, st), st.kind->InstallSnapshot_term, st.sent)
    }

    /// The granted-vote classification of the step's sends.
    pub proof fn lemma_granted_vote_term(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st)
        ensures
            match st.kind {
                StepKind::GrantVote { term, .. } => granted_vote_term(st.sent) == Some(term),
                _ => granted_vote_term(st.sent) is None,
            }
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        match st.kind {
            StepKind::GrantVote { term, .. } => {
                assert(st.sent.len() == 1);
                assert(st.sent[0] is VoteResponse);
            },
            StepKind::RejectVote { .. } => {
                assert(st.sent.len() == 1);
                assert(!st.sent[0]->VoteResponse_granted);
            },
            StepKind::Timeout => { assert(st.sent.len() == 1); assert(st.sent[0] is RequestVote); },
            StepKind::SendAppend { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendEntries); },
            StepKind::FollowerHeartbeat { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },
            StepKind::FollowerAppend { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },
            StepKind::RejectAppend { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },
            StepKind::StaleAppend { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },
            StepKind::ShareCommit { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is CommitInfo); },
            // [A10] a snapshot send carries the snapshot; an install answers with an AppendResponse
            StepKind::SendSnapshot { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is Snapshot); },
            StepKind::InstallSnapshot { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },
            // [A8] the read kinds send read messages only
            StepKind::ReadRequest { ctx, tag, read_index, has_origin, origin } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_request_sends(s, s_, c, ctx, tag, read_index, has_origin, origin, st.sent, i);
                }
            },
            StepKind::ReadRecvAck { term, ctx, voter, lo, .. } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, lo, st.sent, i);
                }
            },
            StepKind::ReadAnswer { ctx } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_answer_sends(s, s_, c, ctx, st.sent, i);
                }
            },
            _ => { assert(st.sent.len() == 0); },
        }
    }

    /// Which kinds leave the stepping server a Leader, and how its state moved.
    pub proof fn lemma_leader_frame(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            ds_.server_states[st.server_id].role is Leader,
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                ||| (st.kind is BecomeLeader && became_leader(s, s_) && s.role is Candidate
                     && s_.current_term == s.current_term && s_.log == s.log
                     && s_.commit_index == s.commit_index && s_.votes_granted == s.votes_granted)
                ||| (s.role is Leader && !became_leader(s, s_)
                     && s_.current_term == s.current_term
                     && s_.commit_index >= s.commit_index
                     && s_.log.len() >= s.log.len()
                     && prefix_eq(s_.log, s.log, s.log.len() as int)
                     && (s_.log == s.log
                         || (st.kind is ClientRequest
                             && s_.log == s.log.push(LLogEntry { term: s.current_term, value: st.kind->ClientRequest_value, change: LConfChange::NoChange }))
                         // [A9] a proposed membership change is one entry of the leader's term too
                         || (st.kind is ProposeConfChange
                             && s_.log == s.log.push(LLogEntry { term: s.current_term, value: 0int, change: st.kind->ProposeConfChange_change })))
                     && (s_.commit_index == s.commit_index
                         || (st.kind is AdvanceCommit && s_.commit_index == st.kind->AdvanceCommit_nci
                             && leader_committed(s, s_))
                         // [S10] a leader learns an earlier term's commit position
                         || (st.kind is LearnCommit && s_.commit_index == st.kind->LearnCommit_commit
                             && !leader_committed(s, s_) && s_.log == s.log))
                     && (s_.log == s.log || s_.commit_index == s.commit_index)
                     && s_.has_voted == s.has_voted && s_.voted_for == s.voted_for
                     && s_.votes_granted == s.votes_granted)
                // [S8-2] a resume: the durable prefix of the log, the same commit
                ||| (st.kind is Restart && s.role is Leader && !became_leader(s, s_)
                     && s_.current_term == s.current_term
                     && s_.commit_index == s.commit_index
                     && s_.log == s.log.take(s.durable_len)
                     && 0 <= s.durable_len <= s.log.len()
                     && s.sent_len <= s.durable_len && s.commit_index <= s.durable_len
                     && s_.has_voted == s.has_voted && s_.voted_for == s.voted_for
                     && s_.votes_granted == s.votes_granted)
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        match st.kind {
            StepKind::BecomeLeader => {},
            StepKind::ClientRequest { value } => {
                assert(prefix_eq(s_.log, s.log, s.log.len() as int));
            },
            StepKind::SendAppend { .. } => {
                assert(s_.log == s.log);
                assert(prefix_eq(s_.log, s.log, s.log.len() as int));
            },
            StepKind::AdvanceCommit { nci } => {
                assert(prefix_eq(s_.log, s.log, s.log.len() as int));
            },
            StepKind::HandleAppendResponse { .. } => { assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::HandleAppendReject { .. } => { assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::RejectAppend { .. } => { assert(s_ == s); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::RejectVote { .. } => { assert(s_ == s); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::ShareCommit { .. } => { assert(s_ == s); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            // [A10] a snapshot send changes nothing; an install is a follower's step
            StepKind::SendSnapshot { .. } => { assert(s_.log == s.log); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); }, // [S8] the sent prefix moves
            StepKind::InstallSnapshot { .. } => { assert(s_ == s); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },   // [S11] only a stale refusal at a leader
            StepKind::LearnCommit { .. } => { assert(s_.log == s.log); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },   // [S10]
            StepKind::Timeout => { assert(false); },
            StepKind::StepAside => { assert(false); },
            StepKind::StepDown { .. } => { assert(false); },
            StepKind::GrantVote { .. } => { assert(false); },
            StepKind::ReceiveVoteGranted { .. } => { assert(false); },
            StepKind::FollowerHeartbeat { .. } => { assert(false); },
            StepKind::FollowerAppend { .. } => { assert(false); },
            StepKind::StaleAppend { .. } => { assert(false); },
            // [A8] the read kinds move only the read queue and the retired contexts
            StepKind::ReadRequest { .. } => { assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::ReadRecvAck { .. } => { assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::ReadAnswer { .. } => { assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::TakeReadAnswer { .. } => { assert(s_ == s); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); }, // [A13] no change
            // [A9] a load / an apply moves the configuration only; a proposal appends one entry
            StepKind::LoadConfig => { assert(s_.log == s.log); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::ApplyConfChange { .. } => { assert(s_.log == s.log); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::ProposeConfChange { .. } => { assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            // [S8] a flush moves the durable prefix only
            StepKind::Flush { .. } => { assert(s_.log == s.log); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            // [S8-2] a resume
            StepKind::Restart { resume, new_commit, new_applied } => {
                assert(LRestart(s, s_, c, resume, new_commit, new_applied, st.sent));
                assert(resume && s.role is Leader);
            },
        }
    }

    /// The history variables when the stepping server does not end as Leader:
    /// only the vote records can move.
    pub proof fn lemma_ghost_frame_non_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            !(ds_.server_states[st.server_id].role is Leader),
        ensures
            // [S8] a leader leaving its term publishes the rest of its log into the term log
            ds_.term_log == (if st_s(ds, st).role is Leader { ds.term_log.insert(st_s(ds, st).current_term, st_s(ds, st).log) } else { ds.term_log }),
            ds_.term_leader == ds.term_leader,
            ds_.term_voters == ds.term_voters,
            ds_.term_commit == ds.term_commit,
            ds_.term_commit_quorum == ds.term_commit_quorum,
            ds_.term_vouched == ds.term_vouched,
            ds_.commit_log == ds.commit_log,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(!became_leader(s, s_));
        assert(!leader_committed(s, s_));
    }

    /// The term records of a step that leaves the server a non-leader, as
    /// `term_records_ext` states them: nothing moved (2026-09-24: proved here,
    /// step by step, after the dispatcher in log_induction.rs stopped
    /// converging on it once the kind analysis changed shape).
    pub proof fn lemma_term_records_ext_non_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds), // [S8] a leader leaving its term publishes the rest of its log
            !(ds_.server_states[st.server_id].role is Leader),
        ensures
            term_records_ext(ds, ds_, st),
    {
        lemma_ghost_frame_non_leader(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        if st.kind is BecomeLeader {
            assert(LBecomeLeader(s, s_, c, st.sent));
            assert(false);
        }
        let t0 = s.current_term;
        if s.role is Leader {
            assert(ds.server_states[sid] == s);
            assert(ds.term_log.dom().contains(t0) && ds.term_leader[t0] == sid);
            assert(prefix_eq(s.log, ds.term_log[t0], ds.term_log[t0].len() as int));
            assert(ds_.term_log == ds.term_log.insert(t0, s.log));
        }
        assert forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) implies {
            &&& ds_.term_log.dom().contains(t)
            &&& prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int)
            &&& ds_.term_leader[t] == ds.term_leader[t]
            &&& ds_.term_voters[t] == ds.term_voters[t]
            &&& ds_.term_commit[t] >= ds.term_commit[t]
            &&& ds_.term_leader.dom().contains(t) && ds_.term_voters.dom().contains(t)
            &&& ds_.term_commit.dom().contains(t) && ds_.term_commit_quorum.dom().contains(t)
            &&& ds_.term_commit[t] == ds.term_commit[t]
            &&& (ds_.term_log[t] != ds.term_log[t] ==>
                    ds.term_leader[t] == sid && t == t0 && s.role is Leader
                    && ds.term_log[t].len() < ds_.term_log[t].len()
                    && (forall |k: int| #![trigger ds_.term_log[t][k]] ds.term_log[t].len() <= k < ds_.term_log[t].len() ==> ds_.term_log[t][k].term == t)
                    && ds_.term_log[t] == s.log)
        } by {
            let tl = ds.term_log[t];
            assert(ds.term_leader.dom().contains(t));
            assert(ds.term_voters.dom().contains(t));
            assert(ds.term_commit.dom().contains(t));
            assert(ds.term_commit_quorum.dom().contains(t));
            if s.role is Leader && t == t0 {
                assert(ds_.term_log[t] == s.log);
                assert(prefix_eq(s.log, tl, tl.len() as int));
                if s.log != tl {
                    assert(tl.len() < s.log.len()) by {
                        if tl.len() == s.log.len() {
                            assert(s.log =~= tl);
                        }
                    }
                    assert forall |k: int| #![trigger s.log[k]] tl.len() <= k < s.log.len() implies s.log[k].term == t by {}
                }
            } else {
                assert(ds_.term_log[t] == tl);
                assert(prefix_eq(tl, tl, tl.len() as int));
            }
        }
        assert(term_logs_extend(ds, ds_));
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
            ds_.term_log.dom().contains(t) && !ds.term_log.dom().contains(t) implies false by {
            if s.role is Leader {
                assert(ds_.term_log.dom() == ds.term_log.dom().insert(t0));
                assert(ds.term_log.dom().contains(t0));
            } else {
                assert(ds_.term_log.dom() == ds.term_log.dom());
            }
        }
    }

    /// The vote records: unchanged except by a GrantVote or an election.
    pub proof fn lemma_vote_records_frame(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st)
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                let sid = st.server_id;
                match st.kind {
                    StepKind::GrantVote { term, .. } => {
                        &&& ds_.vote_log == (if ds.vote_log.dom().contains((sid, term)) { ds.vote_log } else { ds.vote_log.insert((sid, term), s.log) })
                        &&& ds_.pre_election_votes == (if ds.term_log.dom().contains(term) { ds.pre_election_votes } else { ds.pre_election_votes.insert((sid, term)) })
                        &&& s_.current_term == term
                        &&& s_.log == s.log
                    },
                    StepKind::BecomeLeader => {
                        &&& ds_.vote_log == (if ds.vote_log.dom().contains((sid, s_.current_term)) { ds.vote_log } else { ds.vote_log.insert((sid, s_.current_term), s.log) })
                        &&& ds_.pre_election_votes == ds.pre_election_votes.insert((sid, s_.current_term))
                        &&& s_.log == s.log
                    },
                    _ => {
                        &&& ds_.vote_log == ds.vote_log
                        &&& ds_.pre_election_votes == ds.pre_election_votes
                    },
                }
            }),
            // Old records are never modified.
            forall |v: int, t: int| #![trigger ds.vote_log.dom().contains((v, t))]
                ds.vote_log.dom().contains((v, t)) ==>
                    ds_.vote_log.dom().contains((v, t)) && ds_.vote_log[(v, t)] == ds.vote_log[(v, t)],
            forall |v: int, t: int| #![trigger ds.pre_election_votes.contains((v, t))]
                ds.pre_election_votes.contains((v, t)) ==> ds_.pre_election_votes.contains((v, t)),
            // New records come from the stepping server at its new term.
            forall |v: int, t: int| #![trigger ds_.vote_log.dom().contains((v, t))]
                ds_.vote_log.dom().contains((v, t)) && !ds.vote_log.dom().contains((v, t)) ==>
                    v == st.server_id && t == ds_.server_states[st.server_id].current_term
                    && ds_.vote_log[(v, t)] == st_s(ds, st).log
                    && (st.kind is GrantVote || st.kind is BecomeLeader),
            forall |v: int, t: int| #![trigger ds_.pre_election_votes.contains((v, t))]
                ds_.pre_election_votes.contains((v, t)) && !ds.pre_election_votes.contains((v, t)) ==>
                    v == st.server_id && t == ds_.server_states[st.server_id].current_term
                    && (st.kind is GrantVote ==> !ds.term_log.dom().contains(t))
                    && (st.kind is GrantVote || st.kind is BecomeLeader),
    {
        lemma_granted_vote_term(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        match st.kind {
            StepKind::GrantVote { term, .. } => {
                assert(st.sent[0]->VoteResponse_term == term);
                assert(!became_leader(s, s_));
            },
            StepKind::BecomeLeader => {
                assert(became_leader(s, s_));
            },
            _ => {
                assert(!became_leader(s, s_));
            },
        }
    }

    /// An election at term t is the only one: when a Candidate reaches a
    /// quorum at t, no leader of t has been recorded. [A9] With changing
    /// configurations: when the candidate's applied configuration is adjacent
    /// to the recorded election's, the two majorities share a voter whose
    /// single vote at t went to two destinations; when the candidate is two
    /// or more configuration entries behind, the certificate of the second
    /// entry past its point meets its voters and carries both entries into
    /// its log, against its lag (lemma_candidate_behind_election); when it is
    /// ahead, the recorded election log holds both entries, against the
    /// recorded lag (the entries have terms below t: the candidate's log has,
    /// and they were committed by an earlier term or by t itself).
    pub proof fn lemma_no_second_election(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            election_inv(ds), // [A9] the invariants the argument reads, folded
            st.kind is BecomeLeader,
        ensures
            !ds.term_log.dom().contains(ds_.server_states[st.server_id].current_term),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        assert(s.role is Candidate);
        assert(s_.current_term == t);
        if ds.term_log.dom().contains(t) {
            assert(LBecomeLeader(s, s_, c, st.sent));
            assert(election_quorum_ok(s));
            lemma_no_second_election_cases(ds, st);
        }
    }

    pub proof fn lemma_transfer_inv_from_election_inv(ds: RaftDistributedState)
        requires election_inv(ds),
        ensures transfer_inv(ds),
    {
        reveal(election_inv);
    }

    /// The folded bundle from the safety invariant.
    pub proof fn lemma_election_inv_from_safety(ds: RaftDistributedState)
        requires RaftSafetyInvariant(ds),
        ensures election_inv(ds),
    {
        reveal(election_inv);
        reveal(transfer_inv);
    }

    /// The case analysis of lemma_no_second_election, over the folded
    /// invariant bundle.
    proof fn lemma_no_second_election_cases(ds: RaftDistributedState, st: Step)
        requires
            election_inv(ds),
            0 <= st.server_id < ds.num_servers,
            st_s(ds, st).role is Candidate,
            election_quorum_ok(st_s(ds, st)),
            ds.term_log.dom().contains(st_s(ds, st).current_term),
        ensures false,
    {
        let s = st_s(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        lemma_no_second_election_leader(ds, st);
        if conf_eager_of(ds) {
            // [S9] the eager argument (election_eager.rs)
            lemma_transfer_inv_e_of(ds);
            assert(ds.server_states[sid] == s);
            lemma_no_second_election_e(ds, sid);
            return;
        }
        let ka = s.conf_index;
        let ku = ds.term_conf_index[t];
        if chain_adjacent(ds, ka, ku) {
            lemma_no_second_election_adjacent(ds, st);
        } else if ka < ku {
            lemma_candidate_behind_election(ds, st);
        } else {
            lemma_candidate_ahead_of_election(ds, st);
        }
    }

    /// The recorded leader of the candidate's term is another server.
    proof fn lemma_no_second_election_leader(ds: RaftDistributedState, st: Step)
        requires
            election_inv(ds),
            0 <= st.server_id < ds.num_servers,
            st_s(ds, st).role is Candidate,
            ds.term_log.dom().contains(st_s(ds, st).current_term),
        ensures ds.term_leader[st_s(ds, st).current_term] != st.server_id,
    {
        reveal(election_inv);
        reveal(transfer_inv);
        let s = st_s(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let l = ds.term_leader[t];
        assert(ds.server_states[l].current_term >= t);
        if l == sid {
            assert(ds.server_states[l].current_term == t);
            assert(!(ds.server_states[l].role is Candidate));
        }
    }

    /// [A9] The invariants the second-election lemmas read (opaque, as
    /// commit_transfer::transfer_inv).
    #[verifier::opaque]
    pub open spec fn election_inv(ds: RaftDistributedState) -> bool {
        &&& WellFormedRaftDistributed(ds)
        &&& transfer_inv(ds)
        &&& LogTermsMonotonic(ds)
        &&& AllVotesAgree(ds)
        &&& ResponsesAgree(ds)
        &&& LeaderSelfAgrees(ds)
        &&& ServerLogsFromLeaders(ds)
        &&& CandidatesFrozen(ds)
        &&& VotesUpToDate(ds)
        &&& GrantedVotesRecorded(ds)
        &&& ServerCommitPrefix(ds)
        &&& CommitLogOk(ds)
        &&& ConfIndexOk(ds)
        &&& ConfLag(ds)
        &&& ConfigsInUniverse(ds)
        &&& ConfCommitted(ds)   // [S9] the eager discipline's committed parents
        &&& EagerOk(ds)
        &&& ConfEntriesInUniverse(ds)
        &&& LeadersOwnTermLogs(ds)
        &&& VotersVotedForCandidate(ds)
        &&& VoteResponseHasRequestVote(ds)
        &&& OneVotePerTermInNetwork(ds)
        &&& VoteResponseIntegrity(ds)
        &&& CandidateOrLeaderVotedForSelfId(ds)
        // what the record and term-log inductions read
        &&& VotesGrantedAreServers(ds)
        &&& MatchIndexFromResponses(ds)
        &&& LeaderCompletenessGhost(ds)
        &&& CurrentTermGeLogTerms(ds)
        &&& TermsNonNegative(ds)
        &&& PublishedBound(ds) // [S8-2] what a resume's record step reads
        &&& DurableOk(ds) // [S8-2] the durable prefix lies within the log (ResponsesAgree reads it)
    }

    /// The per-term log facts, unfolded from the bundle.
    pub proof fn lemma_election_inv_log_facts(ds: RaftDistributedState)
        requires election_inv(ds),
        ensures
            TermLogsWellFormed(ds), LeadersOwnTermLogs(ds), ServerLogsFromLeaders(ds),
            CurrentTermGeLogTerms(ds), TermsNonNegative(ds), LogTermsMonotonic(ds),
    {
        reveal(election_inv);
        reveal(transfer_inv);
    }

    /// [S8-2] The published-prefix bound of the bundle, unfolded (what a resume's
    /// record step reads).
    pub proof fn lemma_election_inv_published_bound(ds: RaftDistributedState)
        requires election_inv(ds),
        ensures PublishedBound(ds),
    {
        reveal(election_inv);
    }

    /// [S8] The response-agreement fact of the bundle, unfolded (what the
    /// published-records extension reads).
    pub proof fn lemma_election_inv_responses_agree(ds: RaftDistributedState)
        requires election_inv(ds),
        ensures ResponsesAgree(ds),
    {
        reveal(election_inv);
    }

    /// [A9] The configuration facts of the bundle, unfolded (what
    /// `lemma_leader_applied_point` reads; unpacked here instead of revealing
    /// the whole bundle there, 2026-09-24: the reveal stopped fitting any
    /// rlimit once the kind analysis changed shape).
    pub proof fn lemma_election_inv_conf_facts(ds: RaftDistributedState)
        requires election_inv(ds),
        ensures
            ServerCommitPrefix(ds), ConfIndexOk(ds), ConfLag(ds), ConfigsInUniverse(ds),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds),
    {
        reveal(election_inv);
        reveal(transfer_inv);
    }

    /// A candidate's votes are a majority of its applied configuration, a
    /// point of the chain.
    pub proof fn lemma_candidate_quorum(ds: RaftDistributedState, i: int)
        requires !conf_eager_of(ds),
            election_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Candidate,
            election_quorum_ok(ds.server_states[i]),
        ensures ({
            let s = ds.server_states[i];
            &&& loaded(s)
            &&& 0 <= s.conf_index <= s.commit_index <= ds.commit_log.len()
            &&& s.config == chain(ds, s.conf_index)
            &&& s.outgoing == chain_out(ds, s.conf_index)
            &&& is_quorum_of(s.votes_granted.intersect(voters_of(s)), s.config, s.outgoing)
            &&& conf_lag_log(s.log, s.conf_index)
        }),
    {
        lemma_election_inv_conf_facts(ds);
        let s = ds.server_states[i];
        lemma_quorum_of_votes(s.votes_granted, s.config, s.outgoing);
        assert(conf_srv_ok(init_config_of(ds), false, s));
        lemma_quorum_config_nonempty(s.votes_granted, s.config, s.outgoing);
        assert(loaded(s));
        lemma_conf_chain_point(ds, false, s);
    }

    /// The election record of a term, unfolded from the bundle.
    proof fn lemma_election_quorum_facts(ds: RaftDistributedState, t: int)
        requires !conf_eager_of(ds), election_inv(ds), ds.term_log.dom().contains(t),
        ensures
            0 <= ds.term_conf_index[t] <= ds.commit_log.len(),
            ds.term_config[t] == chain(ds, ds.term_conf_index[t]),
            ds.term_outgoing[t] == chain_out(ds, ds.term_conf_index[t]),
            is_quorum_of(term_voters_q(ds, t), ds.term_config[t], ds.term_outgoing[t]),
    {
        reveal(election_inv);
        reveal(transfer_inv);
        assert(term_config_rec(ds, t));
    }

    /// A voter shared by a candidate at t and the recorded election of t
    /// cast its one vote at t for two destinations.
    pub proof fn lemma_shared_voter_contra(ds: RaftDistributedState, sid: int, w: int)
        requires
            election_inv(ds),
            0 <= sid < ds.num_servers,
            ds.server_states[sid].role is Candidate,
            ds.term_log.dom().contains(ds.server_states[sid].current_term),
            ds.term_leader[ds.server_states[sid].current_term] != sid,
            ds.server_states[sid].votes_granted.contains(w),
            ds.term_voters[ds.server_states[sid].current_term].contains(w),
        ensures false,
    {
        reveal(election_inv);
        reveal(transfer_inv);
        let s = ds.server_states[sid];
        let t = s.current_term;
        let l = ds.term_leader[t];
        assert(s.has_voted && s.voted_for == sid);
        assert(0 <= w < ds.num_servers);
        if w == sid {
            // The candidate itself voted for l (w != l), but a Candidate at
            // t has voted for itself at t.
            assert(w != l);
            let vr = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                &&& ds.network.contains(p)
                &&& p.dst == l
                &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                &&& term == t && granted && voter == w
            };
            assert(ds.server_states[sid].current_term > t
                || (ds.server_states[sid].current_term == t
                    && ds.server_states[sid].voted_for == vr.dst));
        } else {
            // w voted for the candidate (VotersVotedForCandidate) ...
            let vr_c = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                &&& ds.network.contains(p)
                &&& p.dst == sid
                &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                &&& term == t
                &&& granted
                &&& voter == w
            };
            if w == l {
                // ... but the leader of t only voted for itself at t.
                assert(vr_c.dst == l);
            } else {
                // ... and also for l (TermVotersOk): one vote, two destinations.
                let vr_l = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.dst == l
                    &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                    &&& term == t && granted && voter == w
                };
                assert(ds.network.contains(vr_c) && ds.network.contains(vr_l));
                assert(vr_c.dst == vr_l.dst);
            }
        }
    }

    /// Adjacent configurations: a shared voter cast its one vote at t for
    /// both the candidate and the recorded leader.
    proof fn lemma_no_second_election_adjacent(ds: RaftDistributedState, st: Step)
        requires !conf_eager_of(ds),
            election_inv(ds),
            0 <= st.server_id < ds.num_servers,
            st_s(ds, st).role is Candidate,
            election_quorum_ok(st_s(ds, st)),
            ds.term_log.dom().contains(st_s(ds, st).current_term),
            ds.term_leader[st_s(ds, st).current_term] != st.server_id,
            chain_adjacent(ds, st_s(ds, st).conf_index, ds.term_conf_index[st_s(ds, st).current_term]),
        ensures false,
    {
        let s = st_s(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let vs = ds.term_voters[t];
        let cv = s.votes_granted;
        let cq = cv.intersect(voters_of(s));
        let ka = s.conf_index;
        let ca = s.config;
        let ku = ds.term_conf_index[t];
        let cu = ds.term_config[t];
        let vq = term_voters_q(ds, t);
        lemma_candidate_quorum(ds, sid);
        lemma_election_quorum_facts(ds, t);
        lemma_transfer_inv_from_election_inv(ds);
        lemma_commit_log_legal_of(ds);
        assert(exists |w: int| #![auto] cq.contains(w) && vq.contains(w)) by {
            if ka <= ku {
                lemma_chain_adjacent_configs(ds, ka, ku);
                lemma_adjacent_quorums_meet(chain(ds, ka), chain_out(ds, ka), chain(ds, ku), chain_out(ds, ku), cq, vq);
            } else {
                lemma_chain_adjacent_configs(ds, ku, ka);
                lemma_adjacent_quorums_meet(chain(ds, ku), chain_out(ds, ku), chain(ds, ka), chain_out(ds, ka), vq, cq);
            }
        }
        let w = choose |w: int| #![auto] cq.contains(w) && vq.contains(w);
        assert(cv.contains(w) && vs.contains(w));
        lemma_shared_voter_contra(ds, sid, w);
    }

    /// The candidate's committed prefix was committed by a term at or below
    /// its own (over the folded invariants).
    proof fn lemma_candidate_commit_term(ds: RaftDistributedState, i: int)
        requires
            election_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].commit_index > 0,
        ensures exists |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= ds.server_states[i].current_term
            && ds.server_states[i].commit_index <= ds.term_commit[tc],
    {
        reveal(election_inv);
    }

    /// A candidate whose committed prefix (holding the two configuration
    /// entries past the recorded election point) was committed by its own
    /// term: the recorded election log holds both entries (their terms are
    /// below the candidate's), against the recorded lag.
    proof fn lemma_candidate_entries_in_election_log(ds: RaftDistributedState, i: int, j1: int, j2: int)
        requires !conf_eager_of(ds),
            election_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Candidate,
            ds.term_log.dom().contains(ds.server_states[i].current_term),
            ds.term_conf_index[ds.server_states[i].current_term] < j1 < j2 <= ds.server_states[i].commit_index,
            is_conf_entry(ds.commit_log, j1), is_conf_entry(ds.commit_log, j2),
            ds.server_states[i].commit_index <= ds.term_commit[ds.server_states[i].current_term],
        ensures false,
    {
        reveal(election_inv);
        reveal(transfer_inv);
        let s = ds.server_states[i];
        let t = s.current_term;
        let ku = ds.term_conf_index[t];
        let e_log = ds.vote_log[(ds.term_leader[t], t)];
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        assert(prefix_eq(ds.commit_log, ds.term_log[t], ds.term_commit[t]));
        assert(last_term(s.log) < t);
        assert forall |j: int| #![trigger ds.term_log[t][j - 1]] 0 < j <= s.commit_index implies
            ds.term_log[t][j - 1] == s.log[j - 1] && s.log[j - 1].term < t by {
            assert(ds.commit_log[j - 1] == s.log[j - 1]);
            assert(ds.term_log[t][j - 1] == ds.commit_log[j - 1]);
            assert(s.log[j - 1].term <= s.log[s.log.len() - 1].term);
        }
        lemma_election_log_has_entry(ds, t, j1);
        lemma_election_log_has_entry(ds, t, j2);
        assert(is_conf_entry(e_log, j1) && is_conf_entry(e_log, j2));
        assert(term_config_rec(ds, t));
        assert(conf_lag_log(e_log, ku));
        assert(ku >= j1);
    }

    /// A candidate two or more configuration entries ahead of the recorded
    /// election of its term: the recorded election log would hold the two
    /// entries past the election point, against the recorded lag.
    proof fn lemma_candidate_ahead_of_election(ds: RaftDistributedState, st: Step)
        requires !conf_eager_of(ds),
            election_inv(ds),
            0 <= st.server_id < ds.num_servers,
            st_s(ds, st).role is Candidate,
            election_quorum_ok(st_s(ds, st)),
            ds.term_log.dom().contains(st_s(ds, st).current_term),
            !chain_adjacent(ds, st_s(ds, st).conf_index, ds.term_conf_index[st_s(ds, st).current_term]),
            st_s(ds, st).conf_index > ds.term_conf_index[st_s(ds, st).current_term],
        ensures false,
    {
        let s = st_s(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let ka = s.conf_index;
        let ku = ds.term_conf_index[t];
        lemma_candidate_quorum(ds, sid);
        assert(transfer_inv(ds)) by { reveal(election_inv); }
        lemma_election_point_bounds(ds, t);
        assert(0 <= ku < ka <= ds.commit_log.len());
        assert(!chain_adjacent(ds, ku, ka));
        lemma_not_adjacent_two_entries(ds, ku, ka);
        lemma_first_two_conf_entries(ds, ku, ka);
        let j1 = first_conf_entry_after(ds.commit_log, ku, ka);
        let j2 = first_conf_entry_after(ds.commit_log, j1, ka);
        // the candidate's committed prefix was committed by a term at or below t
        assert(s.commit_index > 0);
        lemma_candidate_commit_term(ds, sid);
        let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= s.current_term && s.commit_index <= ds.term_commit[tc];
        if tc < t {
            lemma_term_nonneg(ds, t);
            lemma_election_behind_commit(ds, tc, j1, j2, t);
        } else {
            lemma_candidate_entries_in_election_log(ds, sid, j1, j2);
        }
    }

    /// A candidate two or more configuration entries behind the recorded
    /// election of its term: the second entry past its point was certified
    /// by an earlier term with a majority of the configuration adjacent to
    /// the candidate's; a shared voter carried both entries into the
    /// candidate's log, against its lag.
    proof fn lemma_candidate_behind_election(ds: RaftDistributedState, st: Step)
        requires !conf_eager_of(ds),
            election_inv(ds),
            0 <= st.server_id < ds.num_servers,
            st_s(ds, st).role is Candidate,
            election_quorum_ok(st_s(ds, st)),
            ds.term_log.dom().contains(st_s(ds, st).current_term),
            !chain_adjacent(ds, st_s(ds, st).conf_index, ds.term_conf_index[st_s(ds, st).current_term]),
            st_s(ds, st).conf_index < ds.term_conf_index[st_s(ds, st).current_term],
        ensures false,
    {
        let s = st_s(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let ka = s.conf_index;
        let ca = s.config;
        let cv = s.votes_granted;
        let ku = ds.term_conf_index[t];
        lemma_candidate_quorum(ds, sid);
        assert(transfer_inv(ds)) by { reveal(election_inv); }
        lemma_election_point_bounds(ds, t);
        assert(0 <= ka < ku <= ds.commit_log.len());
        lemma_not_adjacent_two_entries(ds, ka, ku);
        lemma_first_two_conf_entries(ds, ka, ku);
        let j1 = first_conf_entry_after(ds.commit_log, ka, ku);
        let j2 = first_conf_entry_after(ds.commit_log, j1, ku);
        // the election point of t was committed by an earlier term, which
        // certified j2 (or an even earlier one did), at a chain point adjacent
        // to the candidate's
        lemma_election_commit_term(ds, t);
        let tp = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t2 < t && ku <= ds.term_commit[t2];
        lemma_second_entry_cert_inv(ds, tp, j1, j2, ka);
        let ts = choose |ts: int| #![trigger ds.term_conf_certs.dom().contains((ts, j2))]
            ts <= tp && ds.term_conf_certs.dom().contains((ts, j2))
            && ds.term_conf_certs[(ts, j2)].conf_index >= j1
            && chain_adjacent(ds, ka, ds.term_conf_certs[(ts, j2)].conf_index);
        let cert = ds.term_conf_certs[(ts, j2)];
        assert(ts < t);
        let kc = cert.conf_index;
        let nc = cert.commit;
        lemma_term_cert_entries(ds, ts, j2, j1);
        assert(0 <= ka <= kc <= ds.commit_log.len());
        lemma_transfer_inv_from_election_inv(ds);
        lemma_commit_log_legal_of(ds);
        lemma_chain_adjacent_configs(ds, ka, kc);
        let cq = cv.intersect(voters_of(s));
        lemma_adjacent_quorums_meet(chain(ds, ka), chain_out(ds, ka), chain(ds, kc), chain_out(ds, kc), cq, cert.quorum);
        let w = choose |w: int| #![auto] cq.contains(w) && cert.quorum.contains(w);
        assert(cv.contains(w) && cert.quorum.contains(w));
        // every term in (ts, t] carries term_log[ts]'s prefix up to nc
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && ts < t2 && t2 <= t
            implies prefix_eq(ds.term_log[t2], ds.term_log[ts], nc) by
        {
            lemma_cert_transfer_pre(ds, ts, j2, t2);
            lemma_term_nonneg(ds, t2);
            lemma_commit_transfer(ds, ts, nc, cert.quorum, kc, t2);
        }
        // the candidate's log holds term_log[ts]'s prefix up to nc
        lemma_candidate_holds_cert_prefix(ds, sid, ts, nc, w);
        assert(prefix_eq(s.log, ds.term_log[ts], nc));
        assert(s.log[j1 - 1] == ds.term_log[ts][j1 - 1]);
        assert(s.log[j2 - 1] == ds.term_log[ts][j2 - 1]);
        assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
        assert(conf_lag_log(s.log, ka));
        assert(ka >= j1);
    }

    /// A candidate at t one of whose voters replicated term_log[ts] up to
    /// `nc` (ts < t, every term in (ts, t] agreeing with it there) holds
    /// that prefix: the voter's log at its vote held it (its agreement was
    /// not truncated by any term up to t), and the candidate's log is at
    /// least as up to date.
    pub proof fn lemma_candidate_holds_cert_prefix(ds: RaftDistributedState, i: int, ts: int, nc: int, w: int)
        requires
            election_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Candidate,
            ds.term_log.dom().contains(ts),
            ts < ds.server_states[i].current_term,
            0 < nc <= ds.term_log[ts].len(),
            ds.term_log[ts][nc - 1].term == ts,
            0 <= w < ds.num_servers,
            ds.server_states[i].votes_granted.contains(w),
            replicated(ds, ts, nc, w),
            forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && ts < t2 && t2 <= ds.server_states[i].current_term
                ==> prefix_eq(ds.term_log[t2], ds.term_log[ts], nc),
        ensures prefix_eq(ds.server_states[i].log, ds.term_log[ts], nc),
    {
        reveal(election_inv);
        reveal(transfer_inv);
        let s = ds.server_states[i];
        let t = s.current_term;
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && ts < t2 && t2 <= t implies !conflict_below(ds, ts, t2, nc) by {
            lemma_prefix_eq_no_conflict(ds, ts, t2, nc);
        }
        assert(last_term(s.log) < t);
        if w == i {
            // the candidate itself replicated the prefix, and it is a leader
            // log agreement or a response agreement bounded by its term
            // [S8] a candidate is not leading; the leader's own record agrees up to
            // the position it vouched for
            if w == ds.term_leader[ts]
                && !(exists |m: int| #![trigger success_response(ds, ts, m, w)] m >= nc && success_response(ds, ts, m, w)) {
                assert(nc <= ds.term_vouched[ts]);
                assert(agrees_or_conflicted(ds, s.log, ts, ds.term_vouched[ts], t, false));
                lemma_agree_at(ds, s.log, ts, ds.term_vouched[ts], t, false, nc);
            } else {
                let m = choose |m: int| #![trigger success_response(ds, ts, m, w)] m >= nc && success_response(ds, ts, m, w);
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                    &&& success && term == ts && follower == w && match_index == m
                };
                // [S8-2] the response agrees on the durable prefix, hence on the log
                assert(agrees_or_conflicted(ds, durable_log(s), ts, m, t, false));
                assert(0 <= s.durable_len <= s.log.len());
                lemma_agree_durable_to_log(ds, s, ts, m, t, false);
                assert(agrees_or_conflicted(ds, s.log, ts, m, t, false));
                lemma_agree_at(ds, s.log, ts, m, t, false, nc);
            }
        } else {
            // w's granted vote to the candidate, recorded with w's log then
            let vr = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                &&& ds.network.contains(p)
                &&& p.dst == i
                &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                &&& term == t && granted && voter == w
            };
            assert(ds.vote_log.dom().contains((w, t)));
            let vlog = ds.vote_log[(w, t)];
            assert(prefix_eq(vlog, ds.term_log[ts], nc)) by {
                // [S8] w reached t > ts, so it is not leading ts; the leader's own
                // record agrees up to the position it vouched for
                if w == ds.term_leader[ts]
                    && !(exists |m: int| #![trigger success_response(ds, ts, m, w)] m >= nc && success_response(ds, ts, m, w)) {
                    assert(ds.server_states[w].current_term >= t);
                    assert(nc <= ds.term_vouched[ts]);
                    assert(agrees_or_conflicted(ds, vlog, ts, ds.term_vouched[ts], t, false));
                    lemma_agree_at(ds, vlog, ts, ds.term_vouched[ts], t, false, nc);
                } else {
                    let m = choose |m: int| #![trigger success_response(ds, ts, m, w)] m >= nc && success_response(ds, ts, m, w);
                    let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                        &&& ds.network.contains(p)
                        &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                        &&& success && term == ts && follower == w && match_index == m
                    };
                    assert(agrees_or_conflicted(ds, vlog, ts, m, t, false));
                    lemma_agree_at(ds, vlog, ts, m, t, false, nc);
                }
            }
            // the vote answered the candidate's RequestVote, which carries its
            // frozen log summary
            let rq = choose |rq: LRaftPacket| #![trigger ds.network.contains(rq)] {
                &&& ds.network.contains(rq)
                &&& rq.src == vr.dst
                &&& rq.dst == w
                &&& rq.msg matches LRaftMessage::RequestVote { term, candidate, .. }
                &&& term == t
                &&& candidate == vr.dst
            };
            assert(rq.msg->RequestVote_last_log_index == s.log.len()
                && rq.msg->RequestVote_last_log_term == last_term(s.log));
            assert(log_up_to_date_seq(vlog, last_term(s.log), s.log.len() as int));
            assert(terms_monotone(vlog));
            assert(log_from_leaders(ds, s.log));
            assert(intermediate_prefixes(ds, ts, nc, t));
            lemma_prefix_via_up_to_date(ds, ts, nc, vlog, s.log, t);
        }
    }
}

// Frame facts for one distributed step, derived from `step_ok`: how the
// stepping server's state and the history variables move for each StepKind.
// The invariant inductions in log_induction.rs consume these instead of
// unfolding ghost_step / the action predicates themselves.

use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::raft_refinement::LNextAtomic;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use crate::protocol::Raft::refinement_proof::message_invariants::*;
use crate::protocol::Raft::refinement_proof::invariants::*;
use crate::protocol::Raft::refinement_proof::log_invariants::*;
use crate::protocol::Raft::refinement_proof::step_kinds::*;
use crate::protocol::Raft::refinement_proof::commit_transfer::*;
use crate::common::collections::sets::*;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*, set_lib::*};

verus! {

    pub open spec fn st_s(ds: RaftDistributedState, st: Step) -> LState { ds.server_states[st.server_id] }
    pub open spec fn st_c(ds: RaftDistributedState, st: Step) -> LConstants { ds.server_constants[st.server_id] }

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
            StepKind::PreVote => { assert(st.sent.len() == 1); assert(st.sent[0] is PreVote); },
            StepKind::GrantPreVote { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is PreVoteResponse); },
            StepKind::RejectPreVote { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is PreVoteResponse); },
            // [A8] the read kinds send read messages only
            StepKind::SendReadProbe { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is ReadProbe); },
            StepKind::ReadAck { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is ReadAck); },
            StepKind::ReadRequest { ctx, has_origin, origin } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_request_sends(s, s_, c, ctx, has_origin, origin, st.sent, i);
                }
            },
            StepKind::ReadRecvAck { term, ctx, voter, .. } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, st.sent, i);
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
                             && leader_committed(s, s_)))
                     && (s_.log == s.log || s_.commit_index == s.commit_index)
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
            StepKind::GrantPreVote { .. } => { assert(s_ == s); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::RejectPreVote { .. } => { assert(s_ == s); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::PreVote => { assert(false); },
            StepKind::CommitByVote { .. } => { assert(false); },
            StepKind::Timeout => { assert(false); },
            StepKind::LoseElection => { assert(false); },
            StepKind::Abdicate => { assert(false); },
            StepKind::StepDown { .. } => { assert(false); },
            StepKind::GrantVote { .. } => { assert(false); },
            StepKind::ReceiveVoteGranted { .. } => { assert(false); },
            StepKind::FollowerHeartbeat { .. } => { assert(false); },
            StepKind::FollowerAppend { .. } => { assert(false); },
            StepKind::StaleAppend { .. } => { assert(false); },
            // [A8] the read kinds move only the read queue and the retired contexts
            StepKind::ReadRequest { .. } => { assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::SendReadProbe { .. } => { assert(s_ == s); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::ReadAck { .. } => { assert(s_ == s); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::ReadRecvAck { .. } => { assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            // [A9] a load / an apply moves the configuration only; a proposal appends one entry
            StepKind::LoadConfig => { assert(s_.log == s.log); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::ApplyConfChange { .. } => { assert(s_.log == s.log); assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
            StepKind::ProposeConfChange { .. } => { assert(prefix_eq(s_.log, s.log, s.log.len() as int)); },
        }
    }

    /// The history variables when the stepping server does not end as Leader:
    /// only the vote records can move.
    pub proof fn lemma_ghost_frame_non_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            !(ds_.server_states[st.server_id].role is Leader),
        ensures
            ds_.term_log == ds.term_log,
            ds_.term_leader == ds.term_leader,
            ds_.term_voters == ds.term_voters,
            ds_.term_commit == ds.term_commit,
            ds_.term_commit_quorum == ds.term_commit_quorum,
            ds_.commit_log == ds.commit_log,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(!became_leader(s, s_));
        assert(!leader_committed(s, s_));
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
    /// quorum at t, no leader of t has been recorded. Otherwise the recorded
    /// election's voters and the candidate's voters would share a member,
    /// and that member's single vote at t went to two destinations.
    pub proof fn lemma_no_second_election(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            TermVotersOk(ds),
            LeadersOwnTermLogs(ds),
            VotesGrantedAreServers(ds),
            VotersVotedForCandidate(ds),
            OneVotePerTermInNetwork(ds),
            VoteResponseIntegrity(ds),
            CandidateOrLeaderVotedForSelfId(ds),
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
            let l = ds.term_leader[t];
            let vs = ds.term_voters[t];
            // The leader of t is not campaigning at t.
            assert(ds.server_states[l].current_term >= t);
            assert(l != sid) by {
                if l == sid {
                    assert(ds.server_states[l].current_term == t);
                    assert(!(ds.server_states[l].role is Candidate));
                }
            }
            // The candidate's votes are a quorum of servers.
            let cv = s.votes_granted;
            assert(cv.len() >= majority(c.init_config) /* [A9 TODO] */);
            assert(majority(c.init_config) /* [A9 TODO] */ == ds.num_servers / 2 + 1);
            assert forall |w: int| #[trigger] cv.contains(w) implies 0 <= w < ds.num_servers by {
                assert(VotesGrantedAreServers(ds));
            }
            assert forall |w: int| #[trigger] vs.contains(w) implies 0 <= w < ds.num_servers by {}
            let universe = Set::<int>::range(0, ds.num_servers);
            vstd::set_lib::range_set_properties::<int>(0, ds.num_servers);
            assert(cv.subset_of(universe)) by {
                assert forall |w: int| cv.contains(w) implies universe.contains(w) by {}
            }
            assert(vs.subset_of(universe)) by {
                assert forall |w: int| vs.contains(w) implies universe.contains(w) by {}
            }
            lemma_quorum_intersection(cv, vs, universe);
            let w = choose |w: int| cv.contains(w) && vs.contains(w);
            assert(s.has_voted && s.voted_for == sid);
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
                assert(VoteResponseIntegrity(ds));
                assert(ds.server_states[sid].current_term > t
                    || (ds.server_states[sid].current_term == t
                        && ds.server_states[sid].voted_for == vr.dst));
                assert(false);
            } else {
                // w voted for the candidate (VotersVotedForCandidate) ...
                assert(VotersVotedForCandidate(ds));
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
                    assert(false);
                } else {
                    // ... and also for l (TermVotersOk): one vote, two destinations.
                    let vr_l = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                        &&& ds.network.contains(p)
                        &&& p.dst == l
                        &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                        &&& term == t && granted && voter == w
                    };
                    assert(OneVotePerTermInNetwork(ds));
                    assert(ds.network.contains(vr_c) && ds.network.contains(vr_l));
                    assert(vr_c.dst == vr_l.dst);
                    assert(false);
                }
            }
        }
    }
}

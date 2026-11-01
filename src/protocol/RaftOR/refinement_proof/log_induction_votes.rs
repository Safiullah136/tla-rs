// Induction of the vote-record invariants: VoteLogsOk, RecordUpToDate,
// VotedForHasRequest, GrantedVotesRecorded, VotesUpToDate, CandidatesFrozen,
// CandidateVotesPreElection, TermVotersOk.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_terms::*;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*};

verus! {

    /// The sends of a step, by kind, as the facts the vote-record proofs use.
    pub proof fn lemma_sent_shape(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st), WellFormedRaftDistributed(ds)
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                let c = st_c(ds, st);
                &&& c.my_id == st.server_id
                &&& (forall |i: int| 0 <= i < st.sent.len() && #[trigger] st.sent[i] is RequestVote ==>
                        st.kind is Timeout
                        && st.sent[i]->RequestVote_term == s_.current_term
                        && st.sent[i]->RequestVote_candidate == st.server_id
                        && st.sent[i]->RequestVote_last_log_index == s.log.len()
                        && st.sent[i]->RequestVote_last_log_term == last_term(s.log))
                &&& (forall |i: int| 0 <= i < st.sent.len() && #[trigger] st.sent[i] is VoteResponse && st.sent[i]->VoteResponse_granted ==>
                        st.kind is GrantVote
                        && st.sent[i]->VoteResponse_term == s_.current_term
                        && st.sent[i]->VoteResponse_voter == st.server_id)
                &&& (st.kind is Timeout ==> s_.current_term > s.current_term && s_.log == s.log && s_.role is Candidate
                        && s_.has_voted && s_.voted_for == st.server_id)
                &&& (st.kind is GrantVote ==> s_.role is Follower && s_.log == s.log && s_.has_voted
                        && s_.voted_for == st.kind->GrantVote_cand && s_.current_term == st.kind->GrantVote_term
                        && s.current_term <= s_.current_term
                        && (!s.has_voted || s.voted_for == st.kind->GrantVote_cand)
                        && log_up_to_date_seq(s.log, st.kind->GrantVote_llt, st.kind->GrantVote_lli))
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(c.my_id == st.server_id);
        match st.kind {
            StepKind::Timeout => {
                assert(st.sent.len() == 1);
                assert(st.sent[0] is RequestVote);
                assert(st.sent[0]->RequestVote_last_log_term == last_term(s.log));
            },
            StepKind::GrantVote { pkt, term, cand, lli, llt } => {
                assert(st.sent.len() == 1);
                assert(candidate_log_ok(s, llt, lli));
                assert(log_up_to_date_seq(s.log, llt, lli));
            },
            StepKind::RejectVote { .. } => { assert(st.sent.len() == 1); assert(!st.sent[0]->VoteResponse_granted); },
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

    /// Vote-related state of the stepping server: has_voted / voted_for move
    /// only by a term change, a grant, or a timeout.
    pub proof fn lemma_vote_state_frame(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st)
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                &&& s_.current_term >= s.current_term
                &&& (s_.current_term == s.current_term && s.has_voted ==> s_.has_voted && s_.voted_for == s.voted_for)
                &&& (s_.current_term == s.current_term && !s.has_voted && s_.has_voted ==> st.kind is GrantVote)
                &&& (s_.current_term > s.current_term && s_.has_voted ==> st.kind is GrantVote || st.kind is Timeout)
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        lemma_lnext_term_monotone(s, s_, c);
        if s_.current_term == s.current_term && s.has_voted {
            lemma_lnext_voted_for_stable(s, s_, c);
        }
        match st.kind {
            StepKind::GrantVote { .. } => {},
            StepKind::Timeout => {},
            StepKind::StepDown { .. } => { assert(!s_.has_voted); },
            StepKind::FollowerHeartbeat { .. } => {
                if s_.current_term > s.current_term { assert(!s_.has_voted); }
            },
            StepKind::FollowerAppend { .. } => {
                if s_.current_term > s.current_term { assert(!s_.has_voted); }
            },
            StepKind::StaleAppend { .. } => {
                if s_.current_term > s.current_term { assert(!s_.has_voted); }
            },
            _ => { assert(s_.current_term == s.current_term); assert(s_.has_voted == s.has_voted); },
        }
    }

    // =========================================================================
    // VoteLogsOk
    // =========================================================================

    pub proof fn lemma_vote_logs_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), // [S8] the stepping leader's log is published when it leaves
            TermLogsWellFormed(ds), TermLogsWellFormed(ds_), LeadersOwnTermLogs(ds),
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            term_logs_extend(ds, ds_),
            VoteLogsOk(ds),
            ServerLogsFromLeaders(ds),
            LogTermsMonotonic(ds),
            CandidateOrLeaderVotedForSelfId(ds),
        ensures VoteLogsOk(ds_)
    {
        lemma_vote_records_frame(ds, ds_, st);
        lemma_vote_state_frame(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        assert forall |v: int, t: int| #![trigger ds_.vote_log.dom().contains((v, t))]
            ds_.vote_log.dom().contains((v, t)) implies {
                &&& 0 <= v < ds_.num_servers
                &&& ds_.server_states[v].current_term >= t
                &&& log_from_leaders(ds_, ds_.vote_log[(v, t)])
                &&& terms_monotone(ds_.vote_log[(v, t)])
                &&& (ds_.server_states[v].current_term == t ==> ds_.server_states[v].has_voted)
                &&& (!ds_.term_log.dom().contains(t) ==> ds_.pre_election_votes.contains((v, t)))
            } by {
            if ds.vote_log.dom().contains((v, t)) {
                assert(ds_.vote_log[(v, t)] == ds.vote_log[(v, t)]);
                lemma_lfl_transfer(ds, ds_, ds.vote_log[(v, t)]);
                if v == sid {
                    if s_.current_term == t {
                        assert(s.current_term == t);
                        assert(s.has_voted);
                    }
                } else {
                    assert(ds_.server_states[v] == ds.server_states[v]);
                }
                if !ds_.term_log.dom().contains(t) {
                    assert(!ds.term_log.dom().contains(t));
                }
            } else {
                // New record: the stepping server at its new term, with its log.
                assert(v == sid && t == s_.current_term);
                assert(ds_.vote_log[(v, t)] == s.log);
                // [S8] a leader stepping down publishes its log; a non-leader's log is from leaders
                assert(!(s_.role is Leader && s.role is Leader)) by {
                    if s_.role is Leader && s.role is Leader {
                        lemma_vote_records_frame(ds, ds_, st);
                        match st.kind {
                            StepKind::GrantVote { .. } => { assert(s_.role is Follower); },
                            StepKind::BecomeLeader => { assert(s.role is Candidate); },
                            _ => { assert(ds_.vote_log == ds.vote_log); },
                        }
                    }
                }
                lemma_leader_left_log_from_leaders(ds, ds_, st);
                assert(log_from_leaders(ds_, s.log));
                assert(terms_monotone(s.log)) by {
                    assert forall |j: int, k: int| #![trigger s.log[j], s.log[k]] 0 <= j <= k < s.log.len()
                        implies s.log[j].term <= s.log[k].term by {
                        assert(ds.server_states[sid].log[j].term <= ds.server_states[sid].log[k].term);
                    }
                }
                if st.kind is GrantVote {
                    assert(s_.has_voted);
                } else {
                    assert(st.kind is BecomeLeader);
                    assert(s.role is Candidate);
                    assert(s.has_voted);
                    assert(s_.has_voted == s.has_voted);
                    assert(ds_.term_log.dom().contains(t));
                }
            }
        }
        assert forall |v: int, t: int| #![trigger ds_.pre_election_votes.contains((v, t))]
            ds_.pre_election_votes.contains((v, t)) implies ds_.vote_log.dom().contains((v, t)) by {
            if ds.pre_election_votes.contains((v, t)) {
                assert(ds.vote_log.dom().contains((v, t)));
            } else {
                assert(v == sid && t == s_.current_term);
                match st.kind {
                    StepKind::GrantVote { term, .. } => {
                        assert(ds_.vote_log.dom().contains((sid, term)));
                    },
                    StepKind::BecomeLeader => {
                        assert(ds_.vote_log.dom().contains((sid, s_.current_term)));
                    },
                    _ => { assert(false); },
                }
            }
        }
    }

    // =========================================================================
    // VotedForHasRequest
    // =========================================================================

    pub proof fn lemma_voted_for_has_request_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            VotedForHasRequest(ds),
        ensures VotedForHasRequest(ds_)
    {
        lemma_vote_state_frame(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        assert forall |v: int| #![trigger ds_.server_states[v]]
            0 <= v < ds_.num_servers
            && ds_.server_states[v].has_voted
            && ds_.server_states[v].voted_for != v
            implies exists |p: LRaftPacket| #![trigger ds_.network.contains(p)] {
                &&& ds_.network.contains(p)
                &&& p.msg is RequestVote
                &&& p.msg->RequestVote_term == ds_.server_states[v].current_term
                &&& p.msg->RequestVote_candidate == ds_.server_states[v].voted_for
            } by {
            if v != sid {
                assert(ds_.server_states[v] == ds.server_states[v]);
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.msg is RequestVote
                    &&& p.msg->RequestVote_term == ds.server_states[v].current_term
                    &&& p.msg->RequestVote_candidate == ds.server_states[v].voted_for
                };
                assert(ds_.network.contains(p));
            } else {
                match st.kind {
                    StepKind::GrantVote { pkt, term, cand, .. } => {
                        assert(ds.network.contains(pkt));
                        assert(ds_.network.contains(pkt));
                        assert(pkt.msg->RequestVote_term == term && pkt.msg->RequestVote_candidate == cand);
                    },
                    StepKind::Timeout => { assert(s_.voted_for == sid); },
                    _ => {
                        // Same term and vote state, or a term change that cleared the vote.
                        if s_.current_term == s.current_term {
                            assert(s.has_voted && s.voted_for == s_.voted_for);
                            let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                                &&& ds.network.contains(p)
                                &&& p.msg is RequestVote
                                &&& p.msg->RequestVote_term == ds.server_states[sid].current_term
                                &&& p.msg->RequestVote_candidate == ds.server_states[sid].voted_for
                            };
                            assert(ds_.network.contains(p));
                        } else {
                            assert(false);
                        }
                    },
                }
            }
        }
    }

    // =========================================================================
    // GrantedVotesRecorded
    // =========================================================================

    pub proof fn lemma_granted_votes_recorded_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            GrantedVotesRecorded(ds),
        ensures GrantedVotesRecorded(ds_)
    {
        lemma_vote_records_frame(ds, ds_, st);
        lemma_sent_shape(ds, ds_, st);
        let s_ = ds_.server_states[st.server_id];
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
            match p.msg {
                LRaftMessage::VoteResponse { term, granted, voter, .. } =>
                    granted ==> ds_.vote_log.dom().contains((voter, term)),
                _ => true,
            } by {
            if ds.network.contains(p) {
            } else {
                if p.msg is VoteResponse && p.msg->VoteResponse_granted {
                    let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
                    assert(st.kind is GrantVote);
                    assert(p.msg->VoteResponse_voter == st.server_id);
                    assert(p.msg->VoteResponse_term == s_.current_term);
                    let term = st.kind->GrantVote_term;
                    assert(ds_.vote_log.dom().contains((st.server_id, term)));
                }
            }
        }
    }

    // =========================================================================
    // RecordUpToDate
    // =========================================================================

    pub proof fn lemma_record_up_to_date_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            RecordUpToDate(ds),
            VoteLogsOk(ds),
            CandidatesFrozen(ds),
            CandidateOrLeaderVotedForSelfId(ds),
            RequestVoteLogParamsConsistent(ds),
            RequestVoteSenderState(ds),
            VotedForHasRequest(ds),
        ensures RecordUpToDate(ds_)
    {
        lemma_vote_records_frame(ds, ds_, st);
        lemma_vote_state_frame(ds, ds_, st);
        lemma_sent_shape(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        assert forall |v: int, t: int, p: LRaftPacket|
            #![trigger ds_.vote_log.dom().contains((v, t)), ds_.network.contains(p)]
            ds_.vote_log.dom().contains((v, t))
            && ds_.network.contains(p)
            && p.msg is RequestVote
            && p.msg->RequestVote_term == t
            && ds_.server_states[v].current_term == t
            && ds_.server_states[v].has_voted
            && ds_.server_states[v].voted_for == p.msg->RequestVote_candidate
            implies log_up_to_date_seq(ds_.vote_log[(v, t)], p.msg->RequestVote_last_log_term, p.msg->RequestVote_last_log_index) by
        {
            let d = p.msg->RequestVote_candidate;
            if !ds.network.contains(p) {
                // A new RequestVote: the stepping server's Timeout to t.
                assert(st.kind is Timeout && d == sid && t == s_.current_term && t > s.current_term);
                if v == sid {
                    // No record of sid at a term above its old one.
                    assert(ds_.vote_log.dom().contains((sid, t)) ==> ds.vote_log.dom().contains((sid, t)));
                    assert(ds.server_states[sid].current_term >= t);
                    assert(false);
                } else {
                    // v voted for sid at t before sid campaigned at t: impossible.
                    assert(ds_.server_states[v] == ds.server_states[v]);
                    let q = choose |q: LRaftPacket| #![trigger ds.network.contains(q)] {
                        &&& ds.network.contains(q)
                        &&& q.msg is RequestVote
                        &&& q.msg->RequestVote_term == ds.server_states[v].current_term
                        &&& q.msg->RequestVote_candidate == ds.server_states[v].voted_for
                    };
                    assert(ds.server_states[sid].current_term >= t);
                    assert(false);
                }
            } else if v != sid {
                assert(ds_.server_states[v] == ds.server_states[v]);
                assert(ds.vote_log.dom().contains((v, t)));
                assert(ds_.vote_log[(v, t)] == ds.vote_log[(v, t)]);
            } else {
                // The stepping server.
                match st.kind {
                    StepKind::GrantVote { pkt, term, cand, lli, llt } => {
                        assert(term == t && d == cand);
                        assert(p.msg->RequestVote_last_log_index == lli && p.msg->RequestVote_last_log_term == llt) by {
                            assert(ds.network.contains(pkt) && ds.network.contains(p));
                            assert(pkt.msg->RequestVote_term == t && pkt.msg->RequestVote_candidate == cand);
                        }
                        if ds.vote_log.dom().contains((sid, t)) {
                            assert(ds_.vote_log[(sid, t)] == ds.vote_log[(sid, t)]);
                            assert(ds.server_states[sid].current_term >= t);
                            assert(s.current_term == t);
                            assert(s.has_voted);
                            assert(s.voted_for == cand);
                        } else {
                            assert(ds_.vote_log[(sid, t)] == s.log);
                        }
                    },
                    StepKind::BecomeLeader => {
                        assert(s.role is Candidate);
                        assert(s.has_voted && s.voted_for == sid);
                        assert(s_.voted_for == s.voted_for);
                        assert(t == s.current_term && d == sid);
                        assert(ds_.vote_log[(sid, t)] == s.log);
                        assert(s.role is Candidate);
                        assert(p.msg->RequestVote_last_log_index == s.log.len()
                            && p.msg->RequestVote_last_log_term == last_term(s.log));
                    },
                    _ => {
                        assert(ds.vote_log.dom().contains((sid, t)));
                        assert(ds.server_states[sid].current_term >= t);
                        assert(s.current_term == t);
                        assert(s_.current_term == s.current_term);
                        assert(s.has_voted);
                        assert(s.voted_for == d);
                        assert(ds_.vote_log[(sid, t)] == ds.vote_log[(sid, t)]);
                    },
                }
            }
        }
    }

    // =========================================================================
    // VotesUpToDate
    // =========================================================================

    pub proof fn lemma_votes_up_to_date_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            VotesUpToDate(ds),
            GrantedVotesRecorded(ds),
            RecordUpToDate(ds),
            VoteLogsOk(ds),
            RequestVoteLogParamsConsistent(ds),
            VoteResponseHasRequestVote(ds),
            RequestVoteSenderState(ds),
            SenderIntegrity(ds),
        ensures VotesUpToDate(ds_)
    {
        lemma_vote_records_frame(ds, ds_, st);
        lemma_vote_state_frame(ds, ds_, st);
        lemma_sent_shape(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        assert forall |vote_pkt: LRaftPacket, req: LRaftPacket|
            #![trigger ds_.network.contains(vote_pkt), ds_.network.contains(req)]
            ds_.network.contains(vote_pkt) && ds_.network.contains(req)
            && (vote_pkt.msg is VoteResponse)
            && vote_pkt.msg->VoteResponse_granted
            && (req.msg is RequestVote)
            && vote_pkt.msg->VoteResponse_term == req.msg->RequestVote_term
            && vote_pkt.dst == req.msg->RequestVote_candidate
            && ds_.vote_log.dom().contains((vote_pkt.msg->VoteResponse_voter, vote_pkt.msg->VoteResponse_term))
        implies log_up_to_date_seq(
                ds_.vote_log[(vote_pkt.msg->VoteResponse_voter, vote_pkt.msg->VoteResponse_term)],
                req.msg->RequestVote_last_log_term,
                req.msg->RequestVote_last_log_index) by
        {
            let v = vote_pkt.msg->VoteResponse_voter;
            let t = vote_pkt.msg->VoteResponse_term;
            let d = req.msg->RequestVote_candidate;
            if ds.network.contains(vote_pkt) {
                assert(ds.vote_log.dom().contains((v, t)));
                assert(ds_.vote_log[(v, t)] == ds.vote_log[(v, t)]);
                if ds.network.contains(req) {
                } else {
                    // New RequestVote: sid's Timeout to t; but v's granted vote at t
                    // for sid implies sid's RequestVote at t already existed.
                    assert(st.kind is Timeout && d == sid && t == s_.current_term && t > s.current_term);
                    let rq = choose |rq: LRaftPacket| #![trigger ds.network.contains(rq)] {
                        &&& ds.network.contains(rq)
                        &&& rq.src == vote_pkt.dst
                        &&& rq.dst == v
                        &&& rq.msg matches LRaftMessage::RequestVote { term, candidate, .. }
                        &&& term == t
                        &&& candidate == vote_pkt.dst
                    };
                    assert(ds.server_states[sid].current_term >= t);
                    assert(false);
                }
            } else {
                // New granted VoteResponse: sid's grant at t to d.
                assert(st.kind is GrantVote);
                let pkt = kind_pkt(st.kind).unwrap();
                let term = st.kind->GrantVote_term;
                let cand = st.kind->GrantVote_cand;
                let lli = st.kind->GrantVote_lli;
                let llt = st.kind->GrantVote_llt;
                assert(v == sid && t == term);
                // Routing: the response went back to the RequestVote's sender, the candidate.
                assert(vote_pkt.dst == pkt.src);
                assert(pkt.src == cand);
                assert(d == cand);
                assert(ds.network.contains(req));
                assert(req.msg->RequestVote_last_log_index == lli && req.msg->RequestVote_last_log_term == llt) by {
                    assert(ds.network.contains(pkt));
                    assert(pkt.msg->RequestVote_term == t && pkt.msg->RequestVote_candidate == cand);
                }
                if ds.vote_log.dom().contains((sid, t)) {
                    assert(ds_.vote_log[(sid, t)] == ds.vote_log[(sid, t)]);
                    assert(ds.server_states[sid].current_term >= t);
                    assert(s.current_term == t);
                    assert(s.has_voted);
                    assert(s.voted_for == cand);
                } else {
                    assert(ds_.vote_log[(sid, t)] == s.log);
                }
            }
        }
    }

    // =========================================================================
    // CandidatesFrozen
    // =========================================================================

    pub proof fn lemma_candidates_frozen_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            CandidatesFrozen(ds),
            VoteLogsOk(ds),
            RequestVoteSenderState(ds),
            TermsNonNegative(ds),
            CurrentTermGeLogTerms(ds),
        ensures CandidatesFrozen(ds_)
    {
        lemma_vote_records_frame(ds, ds_, st);
        lemma_sent_shape(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        assert forall |i: int| #![trigger ds_.server_states[i]]
            0 <= i < ds_.num_servers && ds_.server_states[i].role is Candidate implies {
                let cs = ds_.server_states[i];
                &&& cs.current_term >= 1
                &&& last_term(cs.log) < cs.current_term
                &&& (ds_.vote_log.dom().contains((i, cs.current_term)) ==> ds_.vote_log[(i, cs.current_term)] == cs.log)
                &&& (forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
                        ds_.network.contains(p)
                        && p.msg is RequestVote
                        && p.msg->RequestVote_term == cs.current_term
                        && p.msg->RequestVote_candidate == i
                        ==> p.msg->RequestVote_last_log_index == cs.log.len()
                            && p.msg->RequestVote_last_log_term == last_term(cs.log))
            } by {
            let cs = ds_.server_states[i];
            if i != sid {
                assert(cs == ds.server_states[i]);
                assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
                    ds_.network.contains(p)
                    && p.msg is RequestVote
                    && p.msg->RequestVote_term == cs.current_term
                    && p.msg->RequestVote_candidate == i
                    implies p.msg->RequestVote_last_log_index == cs.log.len()
                        && p.msg->RequestVote_last_log_term == last_term(cs.log) by {
                    if !ds.network.contains(p) {
                        assert(p.msg->RequestVote_candidate == sid);
                        assert(false);
                    }
                }
                if ds_.vote_log.dom().contains((i, cs.current_term)) {
                    assert(ds.vote_log.dom().contains((i, cs.current_term)));
                }
            } else {
                match st.kind {
                    StepKind::Timeout => {
                        assert(s_.current_term > s.current_term);
                        assert(s.current_term >= 0);
                        assert(s_.log == s.log);
                        assert(last_term(s.log) <= s.current_term) by {
                            if s.log.len() > 0 { assert(ds.server_states[sid].log[s.log.len() - 1].term <= s.current_term); }
                            else { assert(last_term(s.log) == 0); }
                        }
                        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
                            ds_.network.contains(p)
                            && p.msg is RequestVote
                            && p.msg->RequestVote_term == s_.current_term
                            && p.msg->RequestVote_candidate == sid
                            implies p.msg->RequestVote_last_log_index == s_.log.len()
                                && p.msg->RequestVote_last_log_term == last_term(s_.log) by {
                            if ds.network.contains(p) {
                                // RequestVoteSenderState: sid.current_term >= s.current_term + 1.
                                assert(ds.server_states[sid].current_term >= p.msg->RequestVote_term);
                                assert(false);
                            }
                        }
                        if ds_.vote_log.dom().contains((sid, s_.current_term)) {
                            assert(ds.vote_log.dom().contains((sid, s_.current_term)));
                            assert(ds.server_states[sid].current_term >= s_.current_term);
                            assert(false);
                        }
                    },
                    _ => {
                        // Still a Candidate at the same term with the same log; no new
                        // RequestVote and no new record.
                        assert(s.role is Candidate);
                        assert(s_.current_term == s.current_term);
                        assert(s_.log == s.log);
                        assert(ds_.vote_log == ds.vote_log);
                        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
                            ds_.network.contains(p)
                            && p.msg is RequestVote
                            && p.msg->RequestVote_term == cs.current_term
                            && p.msg->RequestVote_candidate == sid
                            implies p.msg->RequestVote_last_log_index == cs.log.len()
                                && p.msg->RequestVote_last_log_term == last_term(cs.log) by {
                            if !ds.network.contains(p) {
                                assert(st.kind is Timeout);
                                assert(false);
                            }
                        }
                    },
                }
            }
        }
    }

    // =========================================================================
    // CandidateVotesPreElection
    // =========================================================================

    pub proof fn lemma_candidate_votes_pre_election_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            term_logs_extend(ds, ds_),
            CandidateVotesPreElection(ds),
            GrantedVotesRecorded(ds),
            VoteLogsOk(ds),
        ensures CandidateVotesPreElection(ds_)
    {
        lemma_vote_records_frame(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        assert forall |i: int, w: int| #![trigger ds_.server_states[i].votes_granted.contains(w)]
            0 <= i < ds_.num_servers
            && ds_.server_states[i].role is Candidate
            && ds_.server_states[i].votes_granted.contains(w)
            && w != i
            implies ds_.pre_election_votes.contains((w, ds_.server_states[i].current_term))
                || ds_.term_log.dom().contains(ds_.server_states[i].current_term) by
        {
            let t = ds_.server_states[i].current_term;
            if i != sid {
                assert(ds_.server_states[i] == ds.server_states[i]);
                assert(ds.server_states[i].votes_granted.contains(w));
                assert(ds.pre_election_votes.contains((w, t)) || ds.term_log.dom().contains(t));
                if ds.pre_election_votes.contains((w, t)) {
                    assert(ds_.pre_election_votes.contains((w, t)));
                } else {
                    assert(ds_.term_log.dom().contains(t));
                }
            } else {
                lemma_candidate_votes_pre_election_stepping(ds, ds_, st, w);
                assert(ds_.pre_election_votes.contains((w, t)) || ds_.term_log.dom().contains(t));
            }
        }
    }

    /// The stepping server's votes (split out for the rolling release's
    /// resource limit, 2026-10-05).
    proof fn lemma_candidate_votes_pre_election_stepping(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, w: int)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            term_logs_extend(ds, ds_),
            CandidateVotesPreElection(ds),
            GrantedVotesRecorded(ds),
            VoteLogsOk(ds),
            ds_.server_states[st.server_id].role is Candidate,
            ds_.server_states[st.server_id].votes_granted.contains(w),
            w != st.server_id,
        ensures
            ds_.pre_election_votes.contains((w, ds_.server_states[st.server_id].current_term))
            || ds_.term_log.dom().contains(ds_.server_states[st.server_id].current_term),
    {
        lemma_vote_records_frame(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let t = s_.current_term;
        match st.kind {
            StepKind::Timeout => {
                assert(s_.votes_granted == Set::<int>::empty().insert(sid));
                assert(false);
            },
            StepKind::ReceiveVoteGranted { pkt, term, voter } => {
                assert(s_.votes_granted == s.votes_granted.insert(voter));
                assert(t == s.current_term);
                if s.votes_granted.contains(w) {
                    assert(s.role is Candidate);
                    if ds.term_log.dom().contains(t) { assert(ds_.term_log.dom().contains(t)); }
                } else {
                    assert(w == voter);
                    assert(ds.network.contains(pkt));
                    assert(pkt.msg->VoteResponse_granted && pkt.msg->VoteResponse_term == t
                        && pkt.msg->VoteResponse_voter == w);
                    assert(ds.vote_log.dom().contains((w, t)));
                    if !ds_.term_log.dom().contains(t) {
                        assert(!ds.term_log.dom().contains(t));
                        assert(ds.pre_election_votes.contains((w, t)));
                    }
                }
            },
            _ => {
                assert(s.role is Candidate);
                assert(s_.votes_granted == s.votes_granted);
                assert(s_.current_term == s.current_term);
                if ds.term_log.dom().contains(t) { assert(ds_.term_log.dom().contains(t)); }
            },
        }
    }

    // =========================================================================
    // TermVotersOk
    // =========================================================================

    /// TermVotersOk's body for one term.
    pub open spec fn term_voters_ok_at(ds: RaftDistributedState, t: int) -> bool {
        let l = ds.term_leader[t];
        let vs = ds.term_voters[t];
        &&& ds.vote_log.dom().contains((l, t))
        &&& ds.pre_election_votes.contains((l, t))
        &&& prefix_eq(ds.term_log[t], ds.vote_log[(l, t)], ds.vote_log[(l, t)].len() as int)
        &&& last_term(ds.vote_log[(l, t)]) < t
        &&& (forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
                ds.network.contains(p)
                && p.msg is VoteResponse
                && p.msg->VoteResponse_granted
                && p.msg->VoteResponse_term == t
                && p.msg->VoteResponse_voter == l
                ==> p.dst == l)
        &&& (forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
                ds.network.contains(p)
                && p.msg is RequestVote
                && p.msg->RequestVote_term == t
                && p.msg->RequestVote_candidate == l
                ==> p.msg->RequestVote_last_log_index == ds.vote_log[(l, t)].len()
                    && p.msg->RequestVote_last_log_term == last_term(ds.vote_log[(l, t)]))
        &&& (forall |w: int| #![trigger vs.contains(w)] vs.contains(w) ==> {
            &&& 0 <= w < ds.num_servers
            &&& ds.pre_election_votes.contains((w, t))
            &&& ds.vote_log.dom().contains((w, t))
            &&& log_up_to_date_seq(ds.vote_log[(w, t)],
                    last_term(ds.vote_log[(l, t)]), ds.vote_log[(l, t)].len() as int)
            &&& (w != l ==> exists |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.dst == l
                    &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                    &&& term == t && granted && voter == w
                })
        })
    }

    pub proof fn lemma_term_voters_ok_unfold(ds: RaftDistributedState)
        requires TermVotersOk(ds)
        ensures forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> term_voters_ok_at(ds, t)
    {
    }

    pub proof fn lemma_term_voters_ok_fold(ds: RaftDistributedState)
        requires forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> term_voters_ok_at(ds, t)
        ensures TermVotersOk(ds)
    {
    }

    /// An old term's record is preserved.
    proof fn lemma_term_voters_old(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            term_logs_extend(ds, ds_),
            ds.term_log.dom().contains(t),
            ds_.term_log.dom().contains(t),
            ds_.term_leader[t] == ds.term_leader[t],
            ds_.term_voters[t] == ds.term_voters[t],
            term_voters_ok_at(ds, t),
            0 <= ds.term_leader[t] < ds.num_servers,
            ds.server_states[ds.term_leader[t]].current_term >= t,
            ds.server_states[ds.term_leader[t]].current_term == t ==>
                ds.server_states[ds.term_leader[t]].has_voted && ds.server_states[ds.term_leader[t]].voted_for == ds.term_leader[t],
            SenderIntegrity(ds),
            // vote records frame
            forall |v: int, t2: int| #![trigger ds.vote_log.dom().contains((v, t2))]
                ds.vote_log.dom().contains((v, t2)) ==>
                    ds_.vote_log.dom().contains((v, t2)) && ds_.vote_log[(v, t2)] == ds.vote_log[(v, t2)],
            forall |v: int, t2: int| #![trigger ds.pre_election_votes.contains((v, t2))]
                ds.pre_election_votes.contains((v, t2)) ==> ds_.pre_election_votes.contains((v, t2)),
        ensures term_voters_ok_at(ds_, t)
    {
        lemma_sent_shape(ds, ds_, st);
        lemma_vote_state_frame(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let l = ds.term_leader[t];
        let vs = ds.term_voters[t];
        let e = ds.vote_log[(l, t)];
        assert(ds_.vote_log[(l, t)] == e);
        // term_log[t] only grew.
        assert(prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int));
        lemma_prefix_eq_sym(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int);
        lemma_prefix_eq_shrink(ds.term_log[t], ds_.term_log[t], ds.term_log[t].len() as int, e.len() as int);
        lemma_prefix_eq_sym(ds.term_log[t], ds_.term_log[t], e.len() as int);
        lemma_prefix_eq_trans(ds_.term_log[t], ds.term_log[t], e, e.len() as int);
        // New packets.
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p)
            && p.msg is VoteResponse
            && p.msg->VoteResponse_granted
            && p.msg->VoteResponse_term == t
            && p.msg->VoteResponse_voter == l
            implies p.dst == l by {
            if !ds.network.contains(p) {
                // sid == l granted at t: the leader of t votes only for itself.
                assert(st.kind is GrantVote);
                assert(l == sid);
                assert(s_.current_term == t);
                assert(s.current_term == t);
                assert(s.has_voted && s.voted_for == l);
                let cand = st.kind->GrantVote_cand;
                assert(cand == l);
                let pkt = kind_pkt(st.kind).unwrap();
                assert(p.dst == pkt.src);
                assert(pkt.src == pkt.msg->RequestVote_candidate);
                assert(pkt.msg->RequestVote_candidate == cand);
            }
        }
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p)
            && p.msg is RequestVote
            && p.msg->RequestVote_term == t
            && p.msg->RequestVote_candidate == l
            implies p.msg->RequestVote_last_log_index == e.len()
                && p.msg->RequestVote_last_log_term == last_term(e) by {
            if !ds.network.contains(p) {
                assert(st.kind is Timeout && l == sid && t == s_.current_term && t > s.current_term);
                assert(false);
            }
        }
        assert forall |w: int| #![trigger vs.contains(w)] vs.contains(w) implies {
            &&& 0 <= w < ds_.num_servers
            &&& ds_.pre_election_votes.contains((w, t))
            &&& ds_.vote_log.dom().contains((w, t))
            &&& log_up_to_date_seq(ds_.vote_log[(w, t)], last_term(e), e.len() as int)
            &&& (w != l ==> exists |p: LRaftPacket| #![trigger ds_.network.contains(p)] {
                    &&& ds_.network.contains(p)
                    &&& p.dst == l
                    &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                    &&& term == t && granted && voter == w
                })
        } by {
            assert(ds_.vote_log[(w, t)] == ds.vote_log[(w, t)]);
            if w != l {
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.dst == l
                    &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                    &&& term == t && granted && voter == w
                };
                assert(ds_.network.contains(p));
            }
        }
    }

    /// The new term's record at an election.
    proof fn lemma_term_voters_new(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            st.kind is BecomeLeader,
            !ds.term_log.dom().contains(t),
            ds_.term_log.dom().contains(t),
            t == ds_.server_states[st.server_id].current_term,
            ds_.term_log[t] == st_s(ds, st).log,
            ds_.term_leader[t] == st.server_id,
            ds_.term_voters[t] == ds_.server_states[st.server_id].votes_granted,
            ds_.vote_log == (if ds.vote_log.dom().contains((st.server_id, t)) { ds.vote_log } else { ds.vote_log.insert((st.server_id, t), st_s(ds, st).log) }),
            ds_.pre_election_votes == ds.pre_election_votes.insert((st.server_id, t)),
            CandidatesFrozen(ds),
            CandidateVotesPreElection(ds),
            VoteLogsOk(ds),
            VotesUpToDate(ds),
            VotersVotedForCandidate(ds),
            VotesGrantedAreServers(ds),
            CandidateOrLeaderVotedForSelfId(ds),
            VoteResponseIntegrity(ds),
            VoteResponseHasRequestVote(ds),
            ServerLogsFromLeaders(ds),
            CurrentTermGeLogTerms(ds),
        ensures term_voters_ok_at(ds_, t)
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let vs = ds_.term_voters[t];
        assert(s.role is Candidate);
        assert(t == s.current_term);
        assert(vs == s.votes_granted);
        // The election log is sid's log.
        let e = ds_.vote_log[(sid, t)];
        assert(e == s.log) by {
            if ds.vote_log.dom().contains((sid, t)) {
                assert(ds.vote_log[(sid, t)] == s.log);
            }
        }
        assert(ds_.term_log[t] == s.log);
        assert(prefix_eq(s.log, e, e.len() as int));
        // last_term(e) < t: an entry of term t would come from a leader of t.
        assert(last_term(e) < t) by {
            if s.log.len() == 0 {
                assert(s.current_term >= 1);
            } else {
                let k = s.log.len() - 1;
                assert(ds.server_states[sid].log[k].term <= s.current_term);
                if s.log[k].term == t {
                    assert(log_from_leaders(ds, s.log));
                    assert(ds.term_log.dom().contains(s.log[k].term));
                    assert(false);
                }
            }
        }
        assert(s.has_voted && s.voted_for == sid);
        // No new packets in an election step.
        assert(st.sent.len() == 0);
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p)
            implies ds.network.contains(p) by {
            if !ds.network.contains(p) {
                let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
                assert(false);
            }
        }
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p)
            && p.msg is VoteResponse
            && p.msg->VoteResponse_granted
            && p.msg->VoteResponse_term == t
            && p.msg->VoteResponse_voter == sid
            implies p.dst == sid by {
            assert(ds.network.contains(p));
            assert(ds.server_states[sid].current_term > t
                || (ds.server_states[sid].current_term == t
                    && ds.server_states[sid].has_voted
                    && ds.server_states[sid].voted_for == p.dst));
        }
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p)
            && p.msg is RequestVote
            && p.msg->RequestVote_term == t
            && p.msg->RequestVote_candidate == sid
            implies p.msg->RequestVote_last_log_index == e.len()
                && p.msg->RequestVote_last_log_term == last_term(e) by {
            assert(ds.network.contains(p));
        }
        assert forall |w: int| #![trigger vs.contains(w)] vs.contains(w) implies {
            &&& 0 <= w < ds_.num_servers
            &&& ds_.pre_election_votes.contains((w, t))
            &&& ds_.vote_log.dom().contains((w, t))
            &&& log_up_to_date_seq(ds_.vote_log[(w, t)], last_term(e), e.len() as int)
            &&& (w != sid ==> exists |p: LRaftPacket| #![trigger ds_.network.contains(p)] {
                    &&& ds_.network.contains(p)
                    &&& p.dst == sid
                    &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                    &&& term == t && granted && voter == w
                })
        } by {
            assert(0 <= w < ds.num_servers);
            if w == sid {
                assert(ds_.pre_election_votes.contains((sid, t)));
                assert(log_up_to_date_seq(e, last_term(e), e.len() as int));
            } else {
                // The vote was cast before this election ...
                assert(ds.pre_election_votes.contains((w, t)) || ds.term_log.dom().contains(t));
                assert(ds.pre_election_votes.contains((w, t)));
                assert(ds.vote_log.dom().contains((w, t)));
                assert(ds_.vote_log[(w, t)] == ds.vote_log[(w, t)]);
                // ... with a granted VoteResponse to sid in the network ...
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.dst == sid
                    &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                    &&& term == t
                    &&& granted
                    &&& voter == w
                };
                assert(ds_.network.contains(p));
                // ... answering sid's RequestVote, whose summary is sid's frozen log.
                let rq = choose |rq: LRaftPacket| #![trigger ds.network.contains(rq)] {
                    &&& ds.network.contains(rq)
                    &&& rq.src == p.dst
                    &&& rq.dst == w
                    &&& rq.msg matches LRaftMessage::RequestVote { term, candidate, .. }
                    &&& term == t
                    &&& candidate == p.dst
                };
                assert(rq.msg->RequestVote_last_log_index == s.log.len()
                    && rq.msg->RequestVote_last_log_term == last_term(s.log));
                assert(log_up_to_date_seq(ds.vote_log[(w, t)], rq.msg->RequestVote_last_log_term, rq.msg->RequestVote_last_log_index));
            }
        }
    }

    pub proof fn lemma_term_voters_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), // [A9] lemma_no_second_election
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            TermLogsWellFormed(ds),
            TermVotersOk(ds),
            LeadersOwnTermLogs(ds),
            CandidatesFrozen(ds),
            CandidateVotesPreElection(ds),
            VoteLogsOk(ds),
            VotesUpToDate(ds),
            VotersVotedForCandidate(ds),
            VotesGrantedAreServers(ds),
            CandidateOrLeaderVotedForSelfId(ds),
            VoteResponseIntegrity(ds),
            VoteResponseHasRequestVote(ds),
            SenderIntegrity(ds),
            OneVotePerTermInNetwork(ds),
            ServerLogsFromLeaders(ds),
            CurrentTermGeLogTerms(ds),
        ensures TermVotersOk(ds_)
    {
        lemma_term_records_extend(ds, ds_, st);
        lemma_vote_records_frame(ds, ds_, st);
        lemma_term_voters_ok_unfold(ds);
        let sid = st.server_id;
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t)
            implies term_voters_ok_at(ds_, t) by {
            if ds.term_log.dom().contains(t) {
                lemma_term_voters_old(ds, ds_, st, t);
            } else {
                assert(st.kind is BecomeLeader);
                lemma_term_voters_new(ds, ds_, st, t);
            }
        }
        lemma_term_voters_ok_fold(ds_);
    }
}

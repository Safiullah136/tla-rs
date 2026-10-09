//! [S8, RaftOR] Persistence: the durable prefix, the sent prefix, and what a
//! lossy resume may drop. `DurableOk`, `LeaderTailOwnTerm` and `SentPrefixOk`
//! (log_invariants.rs) and their inductions.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::*;
use vstd::prelude::*;

verus! {

    // =====================================================================
    // DurableOk
    // =====================================================================

    pub open spec fn durable_goal(ds_: RaftDistributedState, i: int) -> bool {
        let s = ds_.server_states[i];
        &&& 0 <= s.durable_len <= s.log.len()
        &&& (s.role is Candidate ==> s.durable_len == s.log.len())
        &&& (!(s.role is Leader) ==> s.sent_len == 0)
        &&& 0 <= s.sent_len <= s.log.len()
    }

    pub proof fn lemma_durable_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            DurableOk(ds),
            ServerCommitPrefix(ds), // [S8-2] a reply's position (within the commit index) is made durable
        ensures DurableOk(ds_),
    {
        let sid = st.server_id;
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies durable_goal(ds_, i) by {
            if i != sid {
                assert(ds_.server_states[i] == ds.server_states[i]);
            } else {
                lemma_durable_ok_stepping(ds, ds_, st);
            }
        }
    }

    proof fn lemma_durable_ok_stepping(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            DurableOk(ds),
            ServerCommitPrefix(ds), // [S8-2]
        ensures durable_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(ds.server_states[st.server_id] == s);
        assert(0 <= s.durable_len <= s.log.len());
        assert(0 <= s.sent_len <= s.log.len());
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        assert(s.commit_index <= s.log.len());
        match st.kind {
            StepKind::Timeout => {},
            StepKind::ClientRequest { .. } => {},
            StepKind::ProposeConfChange { .. } => {},
            StepKind::SendAppend { .. } => {},
            StepKind::SendSnapshot { .. } => {},
            StepKind::AdvanceCommit { .. } => {},
            StepKind::BecomeLeader => {},
            StepKind::StepAside => {},
            StepKind::StepDown { .. } => {},
            StepKind::GrantVote { .. } => {},
            StepKind::RejectVote { .. } => {},
            StepKind::LearnCommit { .. } => {},
            StepKind::ReceiveVoteGranted { .. } => {},
            StepKind::FollowerHeartbeat { .. } => {},
            StepKind::FollowerAppend { .. } => {},
            StepKind::RejectAppend { .. } => {},
            StepKind::StaleAppend { .. } => {},
            StepKind::HandleAppendResponse { .. } => {},
            StepKind::HandleAppendReject { .. } => {},
            StepKind::ShareCommit { .. } => {},
            StepKind::ReadRequest { .. } => {},
            StepKind::ReadRecvAck { .. } => {},
            StepKind::ReadAnswer { .. } => {},
            StepKind::TakeReadAnswer { .. } => {},
            StepKind::LoadConfig => {},
            StepKind::ApplyConfChange { .. } => {},
            StepKind::InstallSnapshot { .. } => {},
            StepKind::Flush { .. } => {},
            StepKind::Restart { .. } => {}, // [S8-2] the durable prefix is kept
        }
    }

    // =====================================================================
    // LeaderTailOwnTerm
    // =====================================================================

    pub proof fn lemma_leader_tail_own_term_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            LeaderTailOwnTerm(ds),
            TermVotersOk(ds),
            CandidatesFrozen(ds),
        ensures LeaderTailOwnTerm(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        lemma_vote_records_frame(ds, ds_, st);
        assert forall |t: int, k: int| #![trigger ds_.term_log[t][k]]
            ds_.term_log.dom().contains(t)
            && ds_.vote_log[(ds_.term_leader[t], t)].len() <= k < ds_.term_log[t].len()
            implies ds_.term_log[t][k].term == t by {
            if ds.term_log.dom().contains(t) {
                let li = ds.term_leader[t];
                assert(ds.vote_log.dom().contains((li, t)));
                assert(ds_.vote_log[(li, t)] == ds.vote_log[(li, t)]);
                assert(ds_.term_leader[t] == li);
                if ds_.term_log[t] == ds.term_log[t] {
                    assert(ds.term_log[t][k].term == t);
                } else {
                    // [S8] the published prefix grew by entries of the term
                    assert(prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int));
                    if k < ds.term_log[t].len() {
                        assert(ds_.term_log[t][k] == ds.term_log[t][k]);
                        assert(ds.term_log[t][k].term == t);
                    } else {
                        assert(ds_.term_log[t][k].term == t);
                    }
                }
            } else {
                // a new term: its leader log is the election log, recorded now (or
                // before, as the candidate's frozen log)
                assert(st.kind is BecomeLeader);
                assert(t == s_.current_term && ds_.term_log[t] == s.log && ds_.term_leader[t] == sid);
                if ds.vote_log.dom().contains((sid, t)) {
                    assert(ds.server_states[sid] == s);
                    assert(s.role is Candidate);
                    assert(ds.vote_log[(sid, t)] == s.log);
                    assert(ds_.vote_log[(sid, t)] == s.log);
                } else {
                    assert(ds_.vote_log[(sid, t)] == s.log);
                }
                assert(false);
            }
        }
    }

    // =====================================================================
    // PublishedBound
    // =====================================================================

    /// The term's leader still leads it after the step: it led it before (the
    /// only new leadership, BecomeLeader, is of a new term), and the step was
    /// its own or another server's.
    proof fn lemma_still_leading(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            ds.term_log.dom().contains(t),
            ds_.server_states[ds_.term_leader[t]].current_term == t,
            ds_.server_states[ds_.term_leader[t]].role is Leader,
        ensures
            ds_.term_leader[t] == ds.term_leader[t],
            ds.server_states[ds.term_leader[t]].current_term == t,
            ds.server_states[ds.term_leader[t]].role is Leader,
            0 <= ds.term_leader[t] < ds.num_servers,
            ds.term_leader[t] == st.server_id ==> !(st.kind is BecomeLeader),
    {
        let li = ds.term_leader[t];
        assert(ds_.term_leader[t] == li);
        assert(0 <= li < ds.num_servers);
        if li != st.server_id {
            assert(ds_.server_states[li] == ds.server_states[li]);
        } else {
            let s = st_s(ds, st);
            let s_ = ds_.server_states[li];
            assert(s.current_term >= t);
            assert(s.current_term <= s_.current_term);
            assert(s.current_term == t);
            assert(!(s.role is Candidate));
            if !(s.role is Leader) {
                assert(s.role is Follower);
                lemma_leader_frame(ds, ds_, st);
                assert(false);
            }
            if st.kind is BecomeLeader {
                assert(s.role is Candidate);
                assert(false);
            }
        }
    }

    pub proof fn lemma_published_bound_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            PublishedBound(ds),
            DurableOk(ds),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            TermVotersOk(ds),
            CandidatesFrozen(ds),
        ensures PublishedBound(ds_),
    {
        lemma_vote_records_frame(ds, ds_, st);
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
            ds_.term_log.dom().contains(t)
            && ds_.server_states[ds_.term_leader[t]].current_term == t
            && ds_.server_states[ds_.term_leader[t]].role is Leader
            implies published_bound_at(ds_, t) by {
            if ds.term_log.dom().contains(t) {
                lemma_still_leading(ds, ds_, st, t);
                lemma_published_bound_old(ds, ds_, st, t);
            } else {
                lemma_published_bound_new(ds, ds_, st, t);
            }
        }
    }

    /// A term led before the step: its leader's election log, sent prefix,
    /// commit index and durable prefix do not shrink; its term log grows only
    /// to the commit index or to a sent position.
    proof fn lemma_published_bound_old(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            PublishedBound(ds),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            ds.term_log.dom().contains(t),
            ds_.term_leader[t] == ds.term_leader[t],
            ds.server_states[ds.term_leader[t]].current_term == t,
            ds.server_states[ds.term_leader[t]].role is Leader,
            ds_.server_states[ds.term_leader[t]].current_term == t,
            ds_.server_states[ds.term_leader[t]].role is Leader,
            ds.term_leader[t] == st.server_id ==> !(st.kind is BecomeLeader),
        ensures published_bound_at(ds_, t),
    {
        lemma_vote_records_frame(ds, ds_, st);
        let li = ds.term_leader[t];
        let l = ds.server_states[li];
        let l_ = ds_.server_states[li];
        assert(published_bound_at(ds, t));
        assert(ds_.vote_log[(li, t)] == ds.vote_log[(li, t)]);
        let e = ds.vote_log[(li, t)].len() as int;
        if li != st.server_id {
            assert(l_ == l);
            assert(ds_.term_log[t] == ds.term_log[t]);
        } else {
            let s = st_s(ds, st);
            let s_ = ds_.server_states[li];
            lemma_leader_frame(ds, ds_, st);
            // the prefixes grow or stay
            assert(s_.durable_len >= s.durable_len && s_.sent_len >= s.sent_len && s_.commit_index >= s.commit_index) by {
                match st.kind {
                    StepKind::ClientRequest { .. } => {},
                    StepKind::ProposeConfChange { .. } => {},
                    StepKind::SendAppend { .. } => {},
                    StepKind::SendSnapshot { .. } => {},
                    StepKind::AdvanceCommit { .. } => {},
                    StepKind::HandleAppendResponse { .. } => {},
                    StepKind::HandleAppendReject { .. } => {},
                    StepKind::RejectAppend { .. } => {},
                    StepKind::RejectVote { .. } => {},
                    StepKind::ShareCommit { .. } => {},
                    StepKind::ReadRequest { .. } => {},
                    StepKind::ReadRecvAck { .. } => {},
                    StepKind::ReadAnswer { .. } => {},
                    StepKind::TakeReadAnswer { .. } => {},
                    StepKind::LoadConfig => {},
                    StepKind::ApplyConfChange { .. } => {},
                    StepKind::Flush { .. } => {},
                    StepKind::Restart { .. } => {}, // [S8-2] a resume keeps all three
                    StepKind::LearnCommit { .. } => {}, // [S10] a leader learns a commit position
                    StepKind::InstallSnapshot { .. } => { assert(s_ == s); }, // [S11] a stale refusal
                    _ => { assert(false); },
                }
            }
            if ds_.term_log[t] == ds.term_log[t] {
            } else {
                // the term log grew, to the commit index or to a sent position
                assert(st.kind is SendAppend || st.kind is SendSnapshot || st.kind is AdvanceCommit);
                lemma_published_grew_to(ds, ds_, st, t);
            }
        }
    }

    /// When the term log grows, its new length is the commit index or the end of
    /// the payload sent, which the sent prefix covers.
    proof fn lemma_published_grew_to(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            ds.term_log.dom().contains(t),
            ds.term_leader[t] == st.server_id,
            t == ds_.server_states[st.server_id].current_term,
            ds_.server_states[st.server_id].role is Leader,
            ds_.term_log[t] != ds.term_log[t],
            st.kind is SendAppend || st.kind is SendSnapshot || st.kind is AdvanceCommit,
        ensures
            ds_.term_log[t].len() <= ds_.server_states[st.server_id].commit_index
            || ds_.term_log[t].len() <= ds_.server_states[st.server_id].sent_len
            || ds_.term_log[t].len() <= ds.term_log[t].len(),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(ghost_step(ds, ds_, st.server_id, s, s_, c, st.sent));
        assert(ds_.term_log[t] == s_.log.take(published_len(ds, s_, st.sent)));
        let n = published_len(ds, s_, st.sent);
        assert(ds_.term_log[t].len() <= n);
        match st.kind {
            StepKind::SendAppend { prev, has_entry, .. } => {
                assert(st.sent.len() == 1);
                assert(sent_end(st.sent) == prev + ae_entry_count(has_entry));
                assert(s_.sent_len == sent_after(s, prev + ae_entry_count(has_entry)));
            },
            StepKind::SendSnapshot { follower, snap_index } => {
                assert(LSendSnapshot(s, s_, c, follower, snap_index, st.sent));
                assert(st.sent.len() == 1);
                assert(sent_end(st.sent) == snap_index);
            },
            StepKind::AdvanceCommit { nci } => {
                assert(LAdvanceCommitIndex(s, s_, c, nci, st.sent));
                assert(st.sent.len() == 0);
                assert(sent_end(st.sent) == 0);
            },
            _ => { assert(false); },
        }
    }

    /// A term led for the first time: its term log is the election log, durable
    /// at the candidate.
    proof fn lemma_published_bound_new(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            DurableOk(ds),
            CandidatesFrozen(ds),
            !ds.term_log.dom().contains(t),
            ds_.term_log.dom().contains(t),
        ensures published_bound_at(ds_, t),
    {
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        assert(st.kind is BecomeLeader);
        assert(t == s_.current_term && ds_.term_log[t] == s.log && ds_.term_leader[t] == sid);
        assert(ds.server_states[sid] == s);
        assert(s.role is Candidate);
        assert(s.durable_len == s.log.len());
        lemma_vote_records_frame(ds, ds_, st);
        if ds.vote_log.dom().contains((sid, t)) {
            assert(ds.vote_log[(sid, t)] == s.log);
        }
        assert(ds_.vote_log.dom().contains((sid, t)) && ds_.vote_log[(sid, t)] == s.log);
        assert(s_.durable_len == s.durable_len);
    }

    // =====================================================================
    // VouchedDurable
    // =====================================================================

    /// Below the position the leader of `t` vouched for, its log is the term's
    /// leader log, which is the committed log: the agreement clause
    /// (LeaderSelfAgrees) cannot be conflicted there, every later term's log
    /// holding the committed prefix (leader completeness).
    pub proof fn lemma_leader_holds_vouched(ds: RaftDistributedState, t: int, k: int)
        requires
            TermLogsWellFormed(ds),
            LeaderSelfAgrees(ds),
            LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            ds.term_log.dom().contains(t),
            0 <= k < ds.term_vouched[t],
        ensures
            k < ds.server_states[ds.term_leader[t]].log.len(),
            k < ds.commit_log.len(),
            ds.server_states[ds.term_leader[t]].log[k] == ds.term_log[t][k],
            ds.term_log[t][k] == ds.commit_log[k],
            forall |u: int| #![trigger ds.term_log.dom().contains(u)]
                ds.term_log.dom().contains(u) && u > t ==> k < ds.term_log[u].len() && ds.term_log[u][k] == ds.term_log[t][k],
    {
        let l = ds.server_states[ds.term_leader[t]];
        let v = ds.term_vouched[t];
        let tc = ds.term_commit[t];
        assert(0 <= v <= tc <= ds.term_log[t].len());
        assert(prefix_eq(ds.commit_log, ds.term_log[t], tc));
        assert(agrees_or_conflicted(ds, l.log, t, v, l.current_term, false));
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t < t2 && t2 <= l.current_term implies !conflict_below(ds, t, t2, k + 1) by {
            assert(prefix_eq(ds.term_log[t2], ds.term_log[t], tc));
            lemma_prefix_eq_shrink(ds.term_log[t2], ds.term_log[t], tc, k + 1);
            lemma_prefix_eq_no_conflict(ds, t, t2, k + 1);
        }
        lemma_agree_at(ds, l.log, t, v, l.current_term, false, k + 1);
        assert(prefix_eq(l.log, ds.term_log[t], k + 1));
        assert forall |u: int| #![trigger ds.term_log.dom().contains(u)]
            ds.term_log.dom().contains(u) && u > t implies k < ds.term_log[u].len() && ds.term_log[u][k] == ds.term_log[t][k] by {
            assert(prefix_eq(ds.term_log[u], ds.term_log[t], tc));
        }
    }

    pub proof fn lemma_vouched_durable_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            VouchedDurable(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            LeaderSelfAgrees(ds),
            LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            AppendEntriesFromTermLog(ds),
            SnapshotPrefixOk(ds),
            DurableOk(ds),
            MatchIndexFromResponses(ds), ResponsesAgree(ds), // [S8, T1] no self-response of the leader
        ensures VouchedDurable(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t) implies
            ds_.term_vouched[t] <= ds_.server_states[ds_.term_leader[t]].durable_len by {
            if !ds.term_log.dom().contains(t) {
                assert(ds_.term_vouched[t] == 0);
                assert(ds_.term_leader[t] == sid);
                assert(0 <= s_.durable_len);
            } else {
                let li = ds.term_leader[t];
                assert(ds_.term_leader[t] == li);
                if li != sid {
                    assert(ds_.server_states[li] == ds.server_states[li]);
                    assert(ds_.term_vouched[t] == ds.term_vouched[t]);
                } else {
                    lemma_vouched_durable_stepping(ds, ds_, st, t);
                }
            }
        }
    }

    /// The leader of `t` steps: a commit it counts itself in vouches within its
    /// durable prefix; nothing else lowers the durable prefix below the vouched
    /// position (a cut or an install there would conflict with an entry every
    /// leader holds).
    proof fn lemma_vouched_durable_stepping(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            VouchedDurable(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            LeaderSelfAgrees(ds),
            LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            AppendEntriesFromTermLog(ds),
            SnapshotPrefixOk(ds),
            DurableOk(ds),
            MatchIndexFromResponses(ds), ResponsesAgree(ds), // [S8, T1]
            ds.term_log.dom().contains(t),
            ds.term_leader[t] == st.server_id,
            ds_.term_leader[t] == st.server_id,
        ensures ds_.term_vouched[t] <= ds_.server_states[st.server_id].durable_len,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let v = ds.term_vouched[t];
        assert(ds.server_states[sid] == s);
        assert(v <= s.durable_len);
        assert(0 <= s.durable_len <= s.log.len());
        assert(0 <= v <= ds.term_commit[t]);
        // the vouched position after the step
        if st.kind is AdvanceCommit && t == s_.current_term && replicators(s, c, s_.commit_index).contains(c.my_id) {
            assert(ds_.term_vouched[t] == s_.commit_index);
            lemma_replicators(s, c, s_.commit_index);
            // [S8, T1] the leader is in its own replicator set through its durable prefix
            // only: no success response of its own at its term exists
            lemma_leader_self_count_durable(ds, st.server_id, s_.commit_index);
            assert(s_.commit_index <= s.durable_len);
            assert(s_.durable_len == s.durable_len);
        } else {
            assert(ds_.term_vouched[t] == v) by {
                if became_leader(s, s_) { assert(!ds.term_log.dom().contains(s_.current_term)); assert(t != s_.current_term); }
            }
            match st.kind {
                StepKind::FollowerAppend { .. } => { lemma_vouched_kept_by_accept(ds, ds_, st, t); },
                StepKind::RejectAppend { .. } => { lemma_vouched_kept_by_reject(ds, ds_, st, t); },
                StepKind::InstallSnapshot { .. } if !stale_install(ds, ds_, st) => { lemma_vouched_kept_by_install(ds, ds_, st, t); },
                _ => {
                    // every other kind keeps the durable prefix or lets it grow
                    assert(s_.durable_len >= s.durable_len) by {
                        match st.kind {
                            StepKind::Timeout => {},
                            StepKind::ClientRequest { .. } => {},
                            StepKind::ProposeConfChange { .. } => {},
                            StepKind::SendAppend { .. } => {},
                            StepKind::SendSnapshot { .. } => {},
                            StepKind::AdvanceCommit { .. } => {},
                            StepKind::BecomeLeader => {},
                            StepKind::StepAside => {},
                            StepKind::StepDown { .. } => {},
                            StepKind::GrantVote { .. } => {},
                            StepKind::RejectVote { .. } => {},
                            StepKind::LearnCommit { .. } => {},
                            StepKind::ReceiveVoteGranted { .. } => {},
                            StepKind::FollowerHeartbeat { .. } => {},
                            StepKind::StaleAppend { .. } => {},
                            StepKind::HandleAppendResponse { .. } => {},
                            StepKind::HandleAppendReject { .. } => {},
                            StepKind::ShareCommit { .. } => {},
                            StepKind::ReadRequest { .. } => {},
                            StepKind::ReadRecvAck { .. } => {},
                            StepKind::ReadAnswer { .. } => {},
                            StepKind::TakeReadAnswer { .. } => {},
                            StepKind::LoadConfig => {},
                            StepKind::ApplyConfChange { .. } => {},
                            StepKind::Flush { .. } => {},
                            StepKind::Restart { .. } => {}, // [S8-2]
                            StepKind::InstallSnapshot { .. } => { reveal(stale_install); assert(s_ == s); }, // [S11] a stale refusal
                            _ => { assert(false); },
                        }
                    }
                },
            }
        }
    }

    /// An accept at the term's leader (as a follower of a later term, or of a
    /// self-delivered append): the appended entry is the sender's term log's,
    /// which agrees with the vouched prefix, so no truncation reaches it.
    pub proof fn lemma_vouched_kept_by_accept(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            VouchedDurable(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds), DurableOk(ds), // [S8]
            LeaderSelfAgrees(ds),
            LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            AppendEntriesFromTermLog(ds),
            ds.term_log.dom().contains(t),
            ds.term_leader[t] == st.server_id,
            st.kind is FollowerAppend,
        ensures
            ds.term_vouched[t] <= ds_.server_states[st.server_id].durable_len,
            prefix_eq(ds_.server_states[st.server_id].log, st_s(ds, st).log, ds.term_vouched[t]),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let v = ds.term_vouched[t];
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        assert(ds.network.contains(pkt));
        lemma_accept_core(ds, ds_, st); // [S8] the accept's facts on the pre-state's records
        assert(accept_post_core(ds, s, s_, c, m, st.sent, false));
        lemma_ae_packet_facts(ds, pkt);
        let prev = m->AppendEntries_prev_index;
        let u = m->AppendEntries_term;
        assert(ds.server_states[st.server_id] == s);
        assert(v <= s.durable_len <= s.log.len());
        assert(s_.durable_len == s_.log.len());
        let et = m->AppendEntries_entry_term;
        let truncated = m->AppendEntries_has_entry && prev < s.log.len() && s.log[prev].term != et;
        if truncated {
            // a rewrite at prev: the carried entry conflicted there
            let e = LLogEntry { term: et, value: m->AppendEntries_value, change: m->AppendEntries_entry_change };
            assert(s_.log == s.log.take(prev).push(e));
            assert(s_.log.len() == prev + 1);
            if prev < v {
                lemma_leader_holds_vouched(ds, t, prev);
                assert(s.log[prev] == ds.term_log[t][prev]);
                assert(ds.term_log[u][prev] == LLogEntry { term: m->AppendEntries_entry_term, value: m->AppendEntries_value, change: m->AppendEntries_entry_change });
                if u == t {
                    assert(ds.term_log[u][prev] == s.log[prev]);
                } else {
                    assert(u >= s.current_term >= t);
                    assert(ds.term_log[u][prev] == ds.term_log[t][prev]);
                }
                assert(false);
            }
            // the kept prefix runs past the vouched position
            assert forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < v implies s_.log[k] == s.log[k] by {
                assert(s_.log[k] == s.log.take(prev)[k]);
            }
        } else {
            // the new log extends the old one (the same log, or a push at its end)
            assert(s_.log == s.log || (s_.log.len() == s.log.len() + 1 && prev == s.log.len()));
            assert forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < v implies s_.log[k] == s.log[k] by {}
        }
    }

    /// A refusal's cut at the term's leader: the cut conflicts with the current
    /// leader at the cut position, which lies beyond the vouched prefix.
    pub proof fn lemma_vouched_kept_by_reject(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            VouchedDurable(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds), DurableOk(ds), // [S8]
            LeaderSelfAgrees(ds),
            LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            AppendEntriesFromTermLog(ds),
            ds.term_log.dom().contains(t),
            ds.term_leader[t] == st.server_id,
            st.kind is RejectAppend,
        ensures
            ds.term_vouched[t] <= ds_.server_states[st.server_id].durable_len,
            prefix_eq(ds_.server_states[st.server_id].log, st_s(ds, st).log, ds.term_vouched[t]),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let v = ds.term_vouched[t];
        assert(ds.server_states[st.server_id] == s);
        assert(v <= s.durable_len <= s.log.len());
        if s_.log == s.log {
            assert(s_.durable_len == s.durable_len);
        } else {
            lemma_reject_truncation_facts(ds, ds_, st);
            assert(s_.log.len() >= v) by { if s_.log.len() < v { lemma_vouched_cut_impossible(ds, ds_, st, t); } }
            assert forall |j: int| #![trigger s_.log[j]] #![trigger s.log[j]] 0 <= j < v implies s_.log[j] == s.log[j] by {
                assert(s_.log[j] == s.log[j]);
            }
            let pkt = kind_pkt(st.kind).unwrap();
            let m = pkt.msg;
            lemma_ae_packet_facts(ds, pkt);
            let k = m->AppendEntries_prev_index - 1;
            let u = m->AppendEntries_term;
            assert(u == s.current_term);
            assert(s_.durable_len == durable_after_cut(s, k));
            if k < v {
                lemma_leader_holds_vouched(ds, t, k);
                assert(s.log[k] == ds.term_log[t][k]);
                assert(ds.term_log[u][k].term == m->AppendEntries_prev_term);
                if u == t {
                } else {
                    assert(u > t);
                    assert(ds.term_log[u][k] == ds.term_log[t][k]);
                }
                assert(false);
            }
        }
    }

    /// An install at the term's leader: a snapshot within the vouched prefix
    /// matches the log (both are the committed log), so it does not replace it.
    pub proof fn lemma_vouched_kept_by_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            !stale_install(ds, ds_, st),   // [S11]
            step_facts(ds, ds_, st),
            VouchedDurable(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds), DurableOk(ds), // [S8]
            LeaderSelfAgrees(ds),
            LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            SnapshotPrefixOk(ds),
            ds.term_log.dom().contains(t),
            ds.term_leader[t] == st.server_id,
            st.kind is InstallSnapshot,
        ensures
            ds.term_vouched[t] <= ds_.server_states[st.server_id].durable_len,
            prefix_eq(ds_.server_states[st.server_id].log, st_s(ds, st).log, ds.term_vouched[t]),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        lemma_vouched_install_outcome(ds, ds_, st);
        if s_.log != s.log {
            lemma_vouched_install_replaced(ds, ds_, st, t);
        }
    }

    /// [S9] The install's outcome on the log and the durable prefix (split out for the rolling release's limit:
    /// the install's configuration update grew the step context).
    #[verifier::spinoff_prover]
    proof fn lemma_vouched_install_outcome(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            !stale_install(ds, ds_, st),   // [S11]
            step_facts(ds, ds_, st),
            st.kind is InstallSnapshot,
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let index = st.kind->InstallSnapshot_index;
            let snap_term = st.kind->InstallSnapshot_snap_term;
            &&& s_.log == s.log ==> s_.durable_len >= s.durable_len
            &&& s_.log != s.log ==> s_.durable_len == index && s_.log == st.kind->InstallSnapshot_prefix
                    && !(index <= s.log.len() && s.log[index - 1].term == snap_term)
            &&& ds.network.contains(kind_pkt(st.kind).unwrap())
            &&& kind_pkt(st.kind).unwrap().msg == LRaftMessage::Snapshot { term: st.kind->InstallSnapshot_term, index, snap_term, prefix: st.kind->InstallSnapshot_prefix }
        }),
    {
        reveal(stale_install);   // [S11] the install at the receiver's term
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        assert(ds.network.contains(pkt));
        assert(pkt.msg == LRaftMessage::Snapshot { term: st.kind->InstallSnapshot_term, index, snap_term, prefix: st.kind->InstallSnapshot_prefix });
        assert(install_at_term(s, s_, c, st.kind->InstallSnapshot_term, index, snap_term, st.kind->InstallSnapshot_prefix, st.sent));
    }

    /// The replaced case: a snapshot within the vouched prefix would match the log.
    #[verifier::spinoff_prover]
    proof fn lemma_vouched_install_replaced(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            !stale_install(ds, ds_, st),   // [S11]
            step_facts(ds, ds_, st),
            VouchedDurable(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds), DurableOk(ds), // [S8]
            LeaderSelfAgrees(ds),
            LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            SnapshotPrefixOk(ds),
            ds.term_log.dom().contains(t),
            ds.term_leader[t] == st.server_id,
            st.kind is InstallSnapshot,
            ds_.server_states[st.server_id].log != st_s(ds, st).log,
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                let index = st.kind->InstallSnapshot_index;
                let snap_term = st.kind->InstallSnapshot_snap_term;
                &&& s_.durable_len == index && s_.log == st.kind->InstallSnapshot_prefix
                &&& !(index <= s.log.len() && s.log[index - 1].term == snap_term)
                &&& ds.network.contains(kind_pkt(st.kind).unwrap())
                &&& kind_pkt(st.kind).unwrap().msg == LRaftMessage::Snapshot { term: st.kind->InstallSnapshot_term, index, snap_term, prefix: st.kind->InstallSnapshot_prefix }
            }),
        ensures
            ds.term_vouched[t] <= ds_.server_states[st.server_id].durable_len,
            prefix_eq(ds_.server_states[st.server_id].log, st_s(ds, st).log, ds.term_vouched[t]),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let v = ds.term_vouched[t];
        let pkt = kind_pkt(st.kind).unwrap();
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        assert(ds.server_states[st.server_id] == s);
        assert(v <= s.durable_len <= s.log.len());
        if index < v {
            lemma_leader_holds_vouched(ds, t, index - 1);
            assert(s.log[index - 1] == ds.commit_log[index - 1]);
            assert(snap_term == ds.commit_log[index - 1].term);
            assert(false);
        }
        // the installed prefix is the committed log's, which the vouched prefix is too
        assert(s_.log == ds.commit_log.take(index));
        assert forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < v implies s_.log[k] == s.log[k] by {
            lemma_leader_holds_vouched(ds, t, k);
            assert(s_.log[k] == ds.commit_log[k]);
        }
    }

    /// [S8, RaftOR] A refusal's cut at the term's leader never falls below the
    /// vouched position (the cut position disagrees with the current leader, and
    /// the vouched prefix is committed, hence held by every later leader).
    proof fn lemma_vouched_cut_impossible(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            LeaderSelfAgrees(ds),
            LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            AppendEntriesFromTermLog(ds),
            ds.term_log.dom().contains(t),
            ds.term_leader[t] == st.server_id,
            st.kind is RejectAppend,
            ds_.server_states[st.server_id].log != st_s(ds, st).log,
            ds_.server_states[st.server_id].log.len() < ds.term_vouched[t],
        ensures false,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let v = ds.term_vouched[t];
        lemma_reject_truncation_facts(ds, ds_, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        lemma_ae_packet_facts(ds, pkt);
        let k = m->AppendEntries_prev_index - 1;
        let u = m->AppendEntries_term;
        assert(u == s.current_term);
        assert(s_.log.len() == k);
        assert(k < v);
        lemma_leader_holds_vouched(ds, t, k);
        assert(s.log[k] == ds.term_log[t][k]);
        assert(ds.term_log[u][k].term == m->AppendEntries_prev_term);
        if u != t {
            assert(ds.server_states[st.server_id] == s);
            assert(u > t);
            assert(ds.term_log[u][k] == ds.term_log[t][k]);
        }
    }

    /// [S8-2] A step that keeps the log (and is no restart) keeps or grows the
    /// durable prefix, within the log.
    pub proof fn lemma_durable_kept_or_grown(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            DurableOk(ds),
            ServerCommitPrefix(ds),
            ds_.server_states[st.server_id].log == st_s(ds, st).log,
            !(st.kind is Restart),
        ensures
            st_s(ds, st).durable_len <= ds_.server_states[st.server_id].durable_len,
            ds_.server_states[st.server_id].durable_len <= ds_.server_states[st.server_id].log.len(),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(ds.server_states[st.server_id] == s);
        assert(0 <= s.durable_len <= s.log.len());
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        assert(s.commit_index <= s.log.len());
        match st.kind {
            StepKind::Timeout => {},
            StepKind::ClientRequest { .. } => {},
            StepKind::ProposeConfChange { .. } => {},
            StepKind::SendAppend { .. } => {},
            StepKind::SendSnapshot { .. } => {},
            StepKind::AdvanceCommit { .. } => {},
            StepKind::BecomeLeader => {},
            StepKind::StepAside => {},
            StepKind::StepDown { .. } => {},
            StepKind::GrantVote { .. } => {},
            StepKind::RejectVote { .. } => {},
            StepKind::LearnCommit { .. } => {},
            StepKind::ReceiveVoteGranted { .. } => {},
            StepKind::FollowerHeartbeat { .. } => {},
            StepKind::FollowerAppend { .. } => {},
            StepKind::RejectAppend { .. } => {},
            StepKind::StaleAppend { .. } => {},
            StepKind::HandleAppendResponse { .. } => {},
            StepKind::HandleAppendReject { .. } => {},
            StepKind::ShareCommit { .. } => {},
            StepKind::ReadRequest { .. } => {},
            StepKind::ReadRecvAck { .. } => {},
            StepKind::ReadAnswer { .. } => {},
            StepKind::TakeReadAnswer { .. } => {},
            StepKind::LoadConfig => {},
            StepKind::ApplyConfChange { .. } => {},
            StepKind::InstallSnapshot { .. } => {},
            StepKind::Flush { .. } => {},
            StepKind::Restart { .. } => { assert(false); },
        }
    }

    /// [S8, RaftOR; T1] A leader counts itself in a replicator set only through its
    /// durable prefix: no success response of its own at its term exists.
    pub proof fn lemma_leader_self_count_durable(ds: RaftDistributedState, i: int, n_: int)
        requires
            WellFormedRaftDistributed(ds),
            LeadersOwnTermLogs(ds),
            MatchIndexFromResponses(ds),
            ResponsesAgree(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            replicators(ds.server_states[i], ds.server_constants[i], n_).contains(i),
        ensures n_ <= ds.server_states[i].durable_len,
    {
        let s = ds.server_states[i];
        let c = ds.server_constants[i];
        let t = s.current_term;
        lemma_replicators(s, c, n_);
        assert(c.my_id == i);
        if !(n_ <= s.durable_len) {
            assert(s.match_index.contains_key(i as u64) && s.match_index[i as u64] as int >= n_);
            assert(success_response(ds, t, s.match_index[i as u64] as int, i));
            let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                &&& ds.network.contains(p)
                &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                &&& success && term == t && follower == i && match_index == s.match_index[i as u64] as int
            };
            assert(ds.term_log.dom().contains(t) && ds.term_leader[t] == i);
            assert(p.msg->AppendResponse_follower != ds.term_leader[t]);
            assert(false);
        }
    }

    /// [S8, RaftOR] The leader of `t` keeps its vouched prefix across any step: the
    /// positions a step may cut (an accepted append's conflict, a refusal's cut,
    /// a snapshot that does not match) lie beyond it.
    pub proof fn lemma_leader_keeps_vouched_prefix(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            VouchedDurable(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            DurableOk(ds),
            LeaderSelfAgrees(ds),
            LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            AppendEntriesFromTermLog(ds),
            SnapshotPrefixOk(ds),
            ds.term_log.dom().contains(t),
            ds.term_leader[t] == st.server_id,
        ensures prefix_eq(ds_.server_states[st.server_id].log, st_s(ds, st).log, ds.term_vouched[t]),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let v = ds.term_vouched[t];
        assert(ds.server_states[st.server_id] == s);
        assert(0 <= v <= s.durable_len <= s.log.len());
        match st.kind {
            StepKind::FollowerAppend { .. } => { lemma_vouched_kept_by_accept(ds, ds_, st, t); },
            StepKind::RejectAppend { .. } => { lemma_vouched_kept_by_reject(ds, ds_, st, t); },
            StepKind::InstallSnapshot { .. } if !stale_install(ds, ds_, st) => { lemma_vouched_kept_by_install(ds, ds_, st, t); },
            StepKind::Restart { .. } => {
                // [S8-2] the durable prefix holds the vouched one
                assert(s_.log == s.log.take(s.durable_len));
                assert forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < v implies s_.log[k] == s.log[k] by {}
            },
            _ => {
                // every other kind keeps the log or appends to it
                assert(prefix_eq(s_.log, s.log, s.log.len() as int)) by {
                    if st.kind is ClientRequest || st.kind is ProposeConfChange {
                        assert(s_.log.len() == s.log.len() + 1);
                        assert forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < s.log.len() implies s_.log[k] == s.log[k] by {}
                    } else {
                        if st.kind is InstallSnapshot { reveal(stale_install); }   // [S11] a stale refusal
                        assert(s_.log == s.log);
                    }
                }
                lemma_prefix_eq_shrink(s_.log, s.log, s.log.len() as int, v);
            },
        }
    }
}

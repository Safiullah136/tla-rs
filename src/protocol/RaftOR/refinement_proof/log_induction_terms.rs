// Induction of the term-record and server-log invariants:
// TermLogsWellFormed, LeadersOwnTermLogs, ServerLogsFromLeaders,
// CurrentTermGeLogTerms, TermsNonNegative. Each lemma takes only the
// conjuncts and step facts it uses.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::lemma_lfl_take; // [A10]
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*};

verus! {

    /// A log from leaders stays one when the leader logs only grow.
    pub proof fn lemma_lfl_transfer(ds: RaftDistributedState, ds_: RaftDistributedState, log: Seq<LLogEntry>)
        requires
            term_logs_extend(ds, ds_),
            log_from_leaders(ds, log),
        ensures
            log_from_leaders(ds_, log),
    {
        assert forall |k: int| #![trigger log[k]] 0 <= k < log.len() implies {
            let t = log[k].term;
            &&& ds_.term_log.dom().contains(t)
            &&& ds_.term_log[t].len() > k
            &&& prefix_eq(log, ds_.term_log[t], k + 1)
        } by {
            let t = log[k].term;
            assert(ds.term_log.dom().contains(t));
            assert(prefix_eq(log, ds.term_log[t], k + 1));
            assert(prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int));
            lemma_prefix_eq_sym(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int);
            lemma_prefix_eq_shrink(ds.term_log[t], ds_.term_log[t], ds.term_log[t].len() as int, k + 1);
            lemma_prefix_eq_trans(log, ds.term_log[t], ds_.term_log[t], k + 1);
        }
    }

    /// Pushing an entry of term t onto a log from leaders that IS term_log[t]
    /// (the leader's own append).
    pub proof fn lemma_lfl_leader_push(ds_: RaftDistributedState, log: Seq<LLogEntry>, t: int)
        requires
            ds_.term_log.dom().contains(t),
            ds_.term_log[t] == log,
            log.len() > 0,
            log[log.len() - 1].term == t,
            forall |k: int| #![trigger log[k]] 0 <= k < log.len() - 1 ==> {
                let tk = log[k].term;
                &&& ds_.term_log.dom().contains(tk)
                &&& ds_.term_log[tk].len() > k
                &&& prefix_eq(log, ds_.term_log[tk], k + 1)
            },
        ensures
            log_from_leaders(ds_, log),
    {
        assert forall |k: int| #![trigger log[k]] 0 <= k < log.len() implies {
            let tk = log[k].term;
            &&& ds_.term_log.dom().contains(tk)
            &&& ds_.term_log[tk].len() > k
            &&& prefix_eq(log, ds_.term_log[tk], k + 1)
        } by {
            if k == log.len() - 1 {
                assert(prefix_eq(log, log, k + 1));
            }
        }
    }

    /// The pushed log of a leader append is a log from leaders in the post state.
    pub proof fn lemma_lfl_after_push(ds: RaftDistributedState, ds_: RaftDistributedState, old: Seq<LLogEntry>, t: int, e: LLogEntry)
        requires
            term_logs_extend(ds, ds_),
            log_from_leaders(ds, old),
            ds_.term_log.dom().contains(t),
            e.term == t,
            ds_.term_log[t] == old.push(e),
        ensures
            log_from_leaders(ds_, old.push(e)),
    {
        let nl = old.push(e);
        lemma_lfl_transfer(ds, ds_, old);
        assert forall |k: int| #![trigger nl[k]] 0 <= k < nl.len() - 1 implies {
            let tk = nl[k].term;
            &&& ds_.term_log.dom().contains(tk)
            &&& ds_.term_log[tk].len() > k
            &&& prefix_eq(nl, ds_.term_log[tk], k + 1)
        } by {
            assert(nl[k] == old[k]);
            let tk = old[k].term;
            assert(prefix_eq(old, ds_.term_log[tk], k + 1));
        }
        lemma_lfl_leader_push(ds_, nl, t);
    }

    // =========================================================================
    // TermLogsWellFormed
    // =========================================================================

    // [A8] the kind analysis behind `step_ok` grew by the four read kinds
    #[verifier::rlimit(30)]
    pub proof fn lemma_term_logs_well_formed_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            WellFormedRaftDistributed(ds_),
            others_unchanged(ds, ds_, st.server_id),
            election_inv(ds), // [A9] the invariants the term induction reads, folded
        ensures TermLogsWellFormed(ds_)
    {
        lemma_step_records_inv(ds, ds_, st);
        lemma_election_inv_log_facts(ds);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        if st.kind is AdvanceCommit || st.kind is BecomeLeader {
            lemma_leader_step_term(ds, ds_, st);
        }
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t) implies
            term_log_well_formed_at(ds_, t) by {
            lemma_term_log_well_formed_at(ds, ds_, st, t);
        }
    }

    /// A leader step (an election or a commit) keeps the term.
    proof fn lemma_leader_step_term(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st), st.kind is AdvanceCommit || st.kind is BecomeLeader,
        ensures ds_.server_states[st.server_id].current_term == st_s(ds, st).current_term,
            ds_.server_states[st.server_id].role is Leader,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent));
        if st.kind is AdvanceCommit {
            assert(LAdvanceCommitIndex(s, s_, c, st.kind->AdvanceCommit_nci, st.sent));
        } else {
            assert(LBecomeLeader(s, s_, c, st.sent));
        }
    }

    /// TermLogsWellFormed's body for one term.
    pub open spec fn term_log_well_formed_at(ds: RaftDistributedState, t: int) -> bool {
        let tl = ds.term_log[t];
        &&& log_from_leaders(ds, tl)
        &&& (forall |k: int| #![trigger tl[k]] 0 <= k < tl.len() ==> 0 <= tl[k].term <= t)
        &&& terms_monotone(tl)
        &&& t >= 0
        &&& ds.term_leader.dom().contains(t)
        &&& 0 <= ds.term_leader[t] < ds.num_servers
        &&& ds.term_voters.dom().contains(t)
        &&& ds.term_commit.dom().contains(t)
        &&& ds.term_commit_quorum.dom().contains(t)
        &&& 0 <= ds.term_commit[t] <= tl.len()
        &&& (ds.term_commit[t] > 0 ==> tl[ds.term_commit[t] - 1].term == t)
    }

    /// One term of the post state, from the step's record facts.
    #[verifier::spinoff_prover]   // [S9] isolated: the step context grew (the campaign guard)
    proof fn lemma_term_log_well_formed_at(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            others_unchanged(ds, ds_, st.server_id),
            term_records_ext(ds, ds_, st),
            advance_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            ServerLogsFromLeaders(ds),
            CurrentTermGeLogTerms(ds),
            TermsNonNegative(ds),
            LogTermsMonotonic(ds),
            (st.kind is AdvanceCommit || st.kind is BecomeLeader)
                ==> ds_.server_states[st.server_id].current_term == st_s(ds, st).current_term,
            ds_.term_log.dom().contains(t),
        ensures term_log_well_formed_at(ds_, t),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tl = ds_.term_log[t];
        if ds.term_log.dom().contains(t) {
            let old = ds.term_log[t];
            if tl == old {
                lemma_lfl_transfer(ds, ds_, tl);
            } else {
                // [S8] the leader of t published more of its log: the old prefix, then
                // entries of term t
                assert(prefix_eq(tl, old, old.len() as int));
                assert(forall |k: int| #![trigger tl[k]] old.len() <= k < tl.len() ==> tl[k].term == t);
                lemma_lfl_transfer(ds, ds_, old);
                assert forall |k: int| #![trigger tl[k]] 0 <= k < tl.len() implies {
                    let tk = tl[k].term;
                    &&& ds_.term_log.dom().contains(tk)
                    &&& ds_.term_log[tk].len() > k
                    &&& prefix_eq(tl, ds_.term_log[tk], k + 1)
                } by {
                    if k < old.len() {
                        assert(tl[k] == old[k]);
                        let tk = old[k].term;
                        assert(prefix_eq(old, ds_.term_log[tk], k + 1));
                        assert forall |j: int| #![trigger tl[j]] #![trigger ds_.term_log[tk][j]] 0 <= j < k + 1 implies tl[j] == ds_.term_log[tk][j] by {
                            assert(tl[j] == old[j]);
                        }
                    } else {
                        assert(tl[k].term == t);
                        assert(ds_.term_log[t] == tl);
                        assert(prefix_eq(tl, tl, k + 1));
                    }
                }
                assert forall |k: int| #![trigger tl[k]] 0 <= k < tl.len() implies 0 <= tl[k].term <= t by {
                    if k < old.len() { assert(tl[k] == old[k]); }
                }
                assert forall |j: int, k: int| #![trigger tl[j], tl[k]] 0 <= j <= k < tl.len() implies tl[j].term <= tl[k].term by {
                    if k < old.len() { assert(tl[j] == old[j] && tl[k] == old[k]); }
                    else { assert(tl[k].term == t); if j < old.len() { assert(tl[j] == old[j]); } }
                }
            }
            if ds_.term_commit[t] != ds.term_commit[t] {
                assert(st.kind is AdvanceCommit);
                assert(t == ds_.server_states[st.server_id].current_term);
                assert(t == s.current_term);
                // [S8] the term log is published past the commit, a prefix of the leader's log
                let nci = st.kind->AdvanceCommit_nci;
                assert(ds_.term_commit[t] == nci);
                assert(0 < nci <= s.log.len());
                assert(tl.len() >= nci && tl == s.log.take(tl.len() as int));
                assert(0 <= nci - 1 < tl.len());
                assert(s.log.take(tl.len() as int)[nci - 1] == s.log[nci - 1]);
                assert(tl[nci - 1] == s.log[nci - 1]);
                assert(s.log[nci - 1].term == t);
            }
        } else {
            // New term: the new leader's log.
            assert(tl == s.log);
            assert(t == s.current_term);
            lemma_lfl_transfer(ds, ds_, s.log);
            assert forall |k: int| #![trigger tl[k]] 0 <= k < tl.len() implies 0 <= tl[k].term <= t by {
                assert(ds.server_states[st.server_id].log[k].term <= s.current_term);
                assert(ds.server_states[st.server_id].log[k].term >= 0);
            }
            assert forall |j: int, k: int| #![trigger tl[j], tl[k]] 0 <= j <= k < tl.len() implies tl[j].term <= tl[k].term by {
                assert(ds.server_states[st.server_id].log[j].term <= ds.server_states[st.server_id].log[k].term);
            }
            assert(ds.server_states[st.server_id].current_term >= 0);
        }
    }

    // =========================================================================
    // LeadersOwnTermLogs
    // =========================================================================

    /// The stepping server, when it leads after the step: its term log is a
    /// published prefix of its log, the rest is of its term, and its commit lies
    /// within the prefix ([S8-2] a resume cuts the log to its durable prefix, which
    /// holds the published one).
    proof fn lemma_lotl_stepping_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            ServerCommitPrefix(ds),
            term_records_ext(ds, ds_, st),
            ds_.server_states[st.server_id].role is Leader,
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            let t = s_.current_term;
            &&& ds_.term_log.dom().contains(t)
            &&& prefix_eq(s_.log, ds_.term_log[t], ds_.term_log[t].len() as int)
            &&& (forall |k: int| #![trigger s_.log[k]] ds_.term_log[t].len() <= k < s_.log.len() ==> s_.log[k].term == t)
            &&& ds_.term_leader[t] == st.server_id
            &&& ds_.term_commit[t] <= s_.commit_index
            &&& s_.commit_index <= ds_.term_log[t].len()
        }),
    {
        if st.kind is BecomeLeader {
            lemma_lotl_new_leader(ds, ds_, st);
        } else {
            lemma_lotl_same_leader(ds, ds_, st);
        }
    }

    /// The published prefix of the stepping leader's log is its term log (shared by
    /// the two cases below).
    proof fn lemma_lotl_published_prefix(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            term_records_ext(ds, ds_, st),
            ds_.server_states[st.server_id].role is Leader,
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            let t = s_.current_term;
            let tl = ds_.term_log[t];
            &&& ds_.term_log.dom().contains(t)
            &&& ds_.term_log == ds.term_log.insert(t, tl)
            &&& tl == s_.log.take(tl.len() as int) && tl.len() <= s_.log.len()
            &&& s_.commit_index <= tl.len()
            &&& prefix_eq(s_.log, tl, tl.len() as int)
        }),
    {
        let s_ = ds_.server_states[st.server_id];
        let t = s_.current_term;
        let tl = ds_.term_log[t];
        assert(ds_.term_log == ds.term_log.insert(t, tl));
        assert(tl == s_.log.take(tl.len() as int) && tl.len() <= s_.log.len());
        assert forall |k: int| #![trigger s_.log[k]] #![trigger tl[k]] 0 <= k < tl.len() implies s_.log[k] == tl[k] by {}
    }

    /// A fresh leader: its whole log is its term log.
    proof fn lemma_lotl_new_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            ServerCommitPrefix(ds),
            term_records_ext(ds, ds_, st),
            ds_.server_states[st.server_id].role is Leader,
            st.kind is BecomeLeader,
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            let t = s_.current_term;
            &&& ds_.term_log.dom().contains(t)
            &&& prefix_eq(s_.log, ds_.term_log[t], ds_.term_log[t].len() as int)
            &&& (forall |k: int| #![trigger s_.log[k]] ds_.term_log[t].len() <= k < s_.log.len() ==> s_.log[k].term == t)
            &&& ds_.term_leader[t] == st.server_id
            &&& ds_.term_commit[t] <= s_.commit_index
            &&& s_.commit_index <= ds_.term_log[t].len()
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let t = s_.current_term;
        lemma_lotl_published_prefix(ds, ds_, st);
        lemma_leader_frame(ds, ds_, st);
        let tl = ds_.term_log[t];
        assert(!ds.term_log.dom().contains(t));
        assert(ds_.term_leader[t] == sid);
        assert(tl == s.log && s_.log == s.log);
        assert(ds_.term_commit[t] == 0);
        assert(ds.server_states[sid] == s);
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        assert(0 <= s.commit_index);
        assert(s_.commit_index == s.commit_index);
    }

    /// A continuing leader: the term log grows within its log; the tail is of its
    /// term ([S8-2] a resume cuts the log to its durable prefix, which holds the
    /// published one); its commit lies within the prefix.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(120)]   // at the default limit's edge after main's F9 (`LReadReq.tag`) met K54's widened restart
    proof fn lemma_lotl_same_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            term_records_ext(ds, ds_, st),
            ds_.server_states[st.server_id].role is Leader,
            !(st.kind is BecomeLeader),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            let t = s_.current_term;
            &&& ds_.term_log.dom().contains(t)
            &&& prefix_eq(s_.log, ds_.term_log[t], ds_.term_log[t].len() as int)
            &&& (forall |k: int| #![trigger s_.log[k]] ds_.term_log[t].len() <= k < s_.log.len() ==> s_.log[k].term == t)
            &&& ds_.term_leader[t] == st.server_id
            &&& ds_.term_commit[t] <= s_.commit_index
            &&& s_.commit_index <= ds_.term_log[t].len()
        }),
    {
        hide(accepted_after_step_aside);   // [O9] the step-aside rule is not read here; its unfolding tips the rolling release over its limit
        hide(restart_conf_committed);   // [S9 §4f] nor the restart's known-committed entry (widened 2026-10-31)
        hide(restart_accepted_ok);   // [B45, M1b] nor the restart's accepted prefix
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let t = s_.current_term;
        lemma_lotl_published_prefix(ds, ds_, st);
        lemma_leader_frame(ds, ds_, st);
        let tl = ds_.term_log[t];
        assert(s.role is Leader && s.current_term == t);
        assert(ds.server_states[sid] == s);
        assert(ds.term_log.dom().contains(t));
        assert(ds_.term_leader[t] == ds.term_leader[t] && ds.term_leader[t] == sid);
        let old = ds.term_log[t];
        assert(prefix_eq(tl, old, old.len() as int));
        // the old entries are kept where both logs are defined (a resume cuts, the others grow)
        assert forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < s_.log.len() && k < s.log.len() implies s_.log[k] == s.log[k] by {
            if st.kind is Restart {
                assert(s_.log == s.log.take(s.durable_len));
            } else {
                assert(prefix_eq(s_.log, s.log, s.log.len() as int));
            }
        }
        // the tail: entries of the old tail (of term t), or the leader's own append
        assert forall |k: int| #![trigger s_.log[k]] tl.len() <= k < s_.log.len() implies s_.log[k].term == t by {
            if k < s.log.len() {
                assert(s_.log[k] == s.log[k]);
                assert(old.len() <= k);
                assert(s.log[k].term == t);
            } else {
                assert(k == s.log.len());
                assert(st.kind is ClientRequest || st.kind is ProposeConfChange);
            }
        }
        if leader_committed(s, s_) {
            assert(ds_.term_commit[t] == s_.commit_index);
        } else {
            assert(ds_.term_commit[t] == ds.term_commit[t]);
            assert(ds.term_commit[t] <= s.commit_index);
            assert(s_.commit_index >= s.commit_index);
        }
    }

    pub proof fn lemma_leaders_own_term_logs_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), // [A9] lemma_no_second_election
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            ds_.num_servers == ds.num_servers,
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            ServerCommitPrefix(ds),
            TermVotersOk(ds),
            CandidatesFrozen(ds),
            VotesGrantedAreServers(ds),
            VotersVotedForCandidate(ds),
            OneVotePerTermInNetwork(ds),
            VoteResponseIntegrity(ds),
            CandidateOrLeaderVotedForSelfId(ds),
            CandidateOrLeaderVotedForSelfId(ds_),
        ensures LeadersOwnTermLogs(ds_)
    {
        lemma_term_records_extend(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_lnext_term_monotone(s, s_, c);
        // (1) every leader owns its term log: [S8] the term log is a published prefix
        // of its log, the rest is of its term, and its commit lies within the prefix
        assert forall |i: int| #![trigger ds_.server_states[i]]
            0 <= i < ds_.num_servers && ds_.server_states[i].role is Leader implies {
                let l = ds_.server_states[i];
                let t = l.current_term;
                &&& ds_.term_log.dom().contains(t)
                &&& prefix_eq(l.log, ds_.term_log[t], ds_.term_log[t].len() as int)
                &&& (forall |k: int| #![trigger l.log[k]] ds_.term_log[t].len() <= k < l.log.len() ==> l.log[k].term == t)
                &&& ds_.term_leader[t] == i
                &&& ds_.term_commit[t] <= l.commit_index
                &&& l.commit_index <= ds_.term_log[t].len()
            } by {
            let t = ds_.server_states[i].current_term;
            if i == sid {
                lemma_lotl_stepping_leader(ds, ds_, st);
            } else {
                let l = ds.server_states[i];
                assert(ds_.server_states[i] == l);
                assert(ds.term_log.dom().contains(t));
                assert(ds.term_leader[t] == i);
                // t's log does not move: only its leader (i, not the stepping server) can move it
                assert(ds_.term_log[t] == ds.term_log[t]) by {
                    if ds_.term_log[t] != ds.term_log[t] { assert(ds.term_leader[t] == sid); }
                }
                assert(ds_.term_commit[t] == ds.term_commit[t]) by {
                    if ds_.term_commit[t] != ds.term_commit[t] { assert(ds.term_leader[t] == sid); }
                }
                assert(ds_.term_leader[t] == ds.term_leader[t]);
            }
        }
        // (2) the recorded leader never falls below its term / campaigns again
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t) implies {
            let l = ds_.server_states[ds_.term_leader[t]];
            &&& l.current_term >= t
            &&& (l.current_term == t ==> !(l.role is Candidate))
            &&& (l.current_term == t ==> l.has_voted && l.voted_for == ds_.term_leader[t])
            &&& (l.current_term == t && l.role is Leader ==> prefix_eq(l.log, ds_.term_log[t], ds_.term_log[t].len() as int))
        } by {
            let lid = ds_.term_leader[t];
            if ds.term_log.dom().contains(t) {
                assert(lid == ds.term_leader[t]);
                if lid == sid {
                    assert(s.current_term >= t);
                    if s_.current_term == t {
                        assert(s.current_term == t);
                        assert(!(s.role is Candidate));
                        assert(s.has_voted && s.voted_for == sid);
                        lemma_lnext_voted_for_stable(s, s_, c);
                        if s_.role is Candidate {
                            // A Candidate only arises by Timeout (which raises the
                            // term) or from a Candidate.
                            match st.kind {
                                StepKind::Timeout => { assert(s_.current_term > s.current_term); },
                                _ => { assert(s.role is Candidate); },
                            }
                            assert(false);
                        }
                        if s_.role is Leader {
                            // part (1) at the stepping server
                            assert(ds_.server_states[sid].role is Leader);
                        }
                    }
                } else {
                    assert(0 <= lid < ds.num_servers);
                    assert(ds_.server_states[lid] == ds.server_states[lid]);
                    if ds_.term_log[t] != ds.term_log[t] {
                        assert(ds.term_leader[t] == sid);
                        assert(false);
                    }
                }
            } else {
                assert(lid == sid);
                assert(ds_.term_log[t] == s.log);
                assert(s_.log == s.log);
                assert(s_.role is Leader && s_.current_term == t);
                assert(prefix_eq(s_.log, ds_.term_log[t], ds_.term_log[t].len() as int));
            }
        }
    }

    // =========================================================================
    // ServerLogsFromLeaders, CurrentTermGeLogTerms, TermsNonNegative
    // =========================================================================

    pub proof fn lemma_server_logs_from_leaders_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerLogsFromLeaders(ds),
            LeadersOwnTermLogs(ds), // [S8]
            TermLogsWellFormed(ds), TermLogsWellFormed(ds_), // [S8] a leader's visible log is its term log
            AppendEntriesFromTermLog(ds), // [S8] lemma_accept_core
            CommitLogOk(ds), SnapshotPrefixOk(ds), // [A10] an installed prefix is the committed log's
        ensures ServerLogsFromLeaders(ds_)
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        assert(ds.server_states[sid] == s);
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies
            log_from_leaders(ds_, visible_log(ds_, i)) by
        {
            if i != sid {
                let x = ds.server_states[i];
                assert(ds_.server_states[i] == x);
                // another server's visible log does not move: the term log of a leader
                // other than the stepping server is untouched
                assert(visible_log(ds_, i) == visible_log(ds, i)) by {
                    if x.role is Leader {
                        let tx = x.current_term;
                        assert(ds.term_log.dom().contains(tx) && ds.term_leader[tx] == i);
                        assert(ds_.term_log[tx] == ds.term_log[tx]) by {
                            if ds_.term_log[tx] != ds.term_log[tx] { assert(ds.term_leader[tx] == sid); }
                        }
                        assert(ds_.term_log.dom().contains(tx));
                    }
                }
                lemma_lfl_transfer(ds, ds_, visible_log(ds, i));
            } else if s_.role is Leader {
                // [S8] a leader's visible log is its published prefix: the term log itself
                let t = s_.current_term;
                assert(ds_.term_log == ds.term_log.insert(t, ds_.term_log[t]));
                assert(ds_.term_log.dom().contains(t));
                assert(ds_.term_log[t] == s_.log.take(ds_.term_log[t].len() as int));
                assert(visible_log(ds_, sid) == ds_.term_log[t]);
                assert(log_from_leaders(ds_, ds_.term_log[t]));
            } else {
                assert(visible_log(ds_, sid) == s_.log);
                if st.kind is FollowerHeartbeat || st.kind is FollowerAppend {
                    lemma_accept_core(ds, ds_, st);
                } else if st.kind is InstallSnapshot && s_.log != s.log {
                    // [A10] the installed log is a prefix of the committed log, a leaders' log
                    let pkt = kind_pkt(st.kind).unwrap();
                    let index = pkt.msg->Snapshot_index;
                    assert(ds.network.contains(pkt));
                    assert(pkt.msg->Snapshot_prefix == s_.log && index == s_.log.len());
                    assert(s_.log == ds.commit_log.take(index));
                    lemma_lfl_take(ds, ds.commit_log, index);
                    lemma_lfl_transfer(ds, ds_, s_.log);
                } else if st.kind is RejectAppend && s_.log != s.log {
                    // [S3] the kept prefix of a leaders' log is a leaders' log ([S8] the
                    // refusing server's log is one in the post-state's records)
                    lemma_reject_truncation_facts(ds, ds_, st);
                    lemma_leader_left_log_from_leaders(ds, ds_, st);
                    lemma_lfl_take(ds_, s.log, s_.log.len() as int);
                } else if st.kind is Restart {
                    // [S8-2] the durable prefix of a leaders' log (the old log is one in the
                    // post-state's records: this server does not lead after the step)
                    assert(s_.log == s.log.take(s.durable_len));
                    lemma_leader_left_log_from_leaders(ds, ds_, st);
                    lemma_lfl_take(ds_, s.log, s.durable_len);
                } else {
                    assert(s_.log == s.log);
                    lemma_leader_left_log_from_leaders(ds, ds_, st);
                }
            }
        }
    }

    pub proof fn lemma_current_term_ge_log_terms_inductive2(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            others_unchanged(ds, ds_, st.server_id),
            log_change(ds, ds_, st),
            TermLogsWellFormed(ds),
            CurrentTermGeLogTerms(ds),
            CommitLogOk(ds), SnapshotPrefixOk(ds), // [A10]
        ensures CurrentTermGeLogTerms(ds_)
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        assert forall |i: int, k: int| #![trigger ds_.server_states[i].log[k]]
            0 <= i < ds_.num_servers && 0 <= k < ds_.server_states[i].log.len()
            implies ds_.server_states[i].log[k].term <= ds_.server_states[i].current_term by
        {
            if i != sid {
                assert(ds_.server_states[i] == ds.server_states[i]);
            } else if st.kind is ClientRequest || st.kind is ProposeConfChange {
                if k < s.log.len() { assert(s_.log[k] == s.log[k]); }
            } else if st.kind is FollowerHeartbeat || st.kind is FollowerAppend {
                let m = kind_pkt(st.kind).unwrap().msg;
                let t = m->AppendEntries_term;
                let prev = m->AppendEntries_prev_index;
                let last_new = prev + ae_entry_count(m->AppendEntries_has_entry);
                if k < last_new {
                    // [S8] on the published records: the sender's term log, or the accepting
                    // leader's own log (whose entries its term bounds)
                    let dsP = pre_published(ds, s);
                    assert(accept_post(dsP, s, s_, st_c(ds, st), m, st.sent, st.kind is FollowerHeartbeat));
                    assert(prefix_eq(s_.log, dsP.term_log[t], last_new));
                    assert(s_.log[k] == dsP.term_log[t][k]);
                    if s.role is Leader && t == s.current_term {
                        assert(dsP.term_log[t] == s.log);
                        assert(last_new <= dsP.term_log[t].len());
                        assert(k < s.log.len());
                        assert(ds.server_states[sid].log[k].term <= ds.server_states[sid].current_term);
                    } else {
                        assert(dsP.term_log[t] == ds.term_log[t]);
                        assert(ds.term_log[t][k].term <= t);
                    }
                } else if !m->AppendEntries_has_entry {
                    assert(s_.log == s.log);
                } else {
                    assert(k >= prev + 1);
                    assert(k < s.log.len()) by {
                        if s_.log.len() > s.log.len() { assert(s_.log.len() == prev + 1); }
                    }
                    assert(s_.log[k] == s.log[k]);
                }
            } else if st.kind is InstallSnapshot && s_.log != s.log {
                // [A10] the entries of the installed prefix are the committing term's, at or below it
                let pkt = kind_pkt(st.kind).unwrap();
                let index = pkt.msg->Snapshot_index;
                let term = pkt.msg->Snapshot_term;
                assert(ds.network.contains(pkt));
                assert(pkt.msg->Snapshot_prefix == s_.log && index == s_.log.len() && term == s.current_term);
                assert(s_.log == ds.commit_log.take(index) && s_.current_term == term);
                assert(k < index);
                let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
                    ds.term_log.dom().contains(ti) && ti <= term && index <= ds.term_commit[ti];
                assert(prefix_eq(ds.commit_log, ds.term_log[ti], ds.term_commit[ti]));
                assert(s_.log[k] == ds.commit_log[k]);
                assert(ds.commit_log[k] == ds.term_log[ti][k]);
                assert(ds.term_log[ti][k].term <= ti);
            } else if st.kind is RejectAppend && s_.log != s.log {
                lemma_reject_truncation_facts(ds, ds_, st); // [S3]
                assert(s_.log[k] == s.log[k]);
            } else if st.kind is Restart {
                // [S8-2] the durable prefix of the old log
                assert(s_.log == s.log.take(s.durable_len));
                assert(s_.log[k] == s.log[k]);
            } else {
                assert(s_.log == s.log);
            }
        }
    }

    pub proof fn lemma_terms_non_negative_inductive2(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            others_unchanged(ds, ds_, st.server_id),
            log_change(ds, ds_, st),
            TermLogsWellFormed(ds),
            TermsNonNegative(ds),
            CommitLogOk(ds), SnapshotPrefixOk(ds), // [A10]
        ensures TermsNonNegative(ds_)
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        assert forall |i: int| #![trigger ds_.server_states[i].current_term]
            0 <= i < ds_.num_servers implies ds_.server_states[i].current_term >= 0 by
        {
            if i != sid { assert(ds_.server_states[i] == ds.server_states[i]); }
        }
        assert forall |i: int, k: int| #![trigger ds_.server_states[i].log[k]]
            0 <= i < ds_.num_servers && 0 <= k < ds_.server_states[i].log.len()
            implies ds_.server_states[i].log[k].term >= 0 by
        {
            if i != sid {
                assert(ds_.server_states[i] == ds.server_states[i]);
                assert(ds.server_states[i].log[k].term >= 0);
            } else if st.kind is ClientRequest || st.kind is ProposeConfChange {
                if k < s.log.len() { assert(s_.log[k] == s.log[k]); assert(ds.server_states[sid].log[k].term >= 0); }
                else { assert(s_.log[k].term == s.current_term); assert(ds.server_states[sid].current_term >= 0); }
            } else if st.kind is FollowerHeartbeat || st.kind is FollowerAppend {
                let m = kind_pkt(st.kind).unwrap().msg;
                let t = m->AppendEntries_term;
                let prev = m->AppendEntries_prev_index;
                let last_new = prev + ae_entry_count(m->AppendEntries_has_entry);
                if k < last_new {
                    // [S8] on the published records
                    let dsP = pre_published(ds, s);
                    assert(accept_post(dsP, s, s_, st_c(ds, st), m, st.sent, st.kind is FollowerHeartbeat));
                    assert(prefix_eq(s_.log, dsP.term_log[t], last_new));
                    assert(s_.log[k] == dsP.term_log[t][k]);
                    if s.role is Leader && t == s.current_term {
                        assert(dsP.term_log[t] == s.log);
                        assert(last_new <= dsP.term_log[t].len());
                        assert(k < s.log.len());
                        assert(ds.server_states[sid].log[k].term >= 0);
                    } else {
                        assert(dsP.term_log[t] == ds.term_log[t]);
                        assert(ds.term_log[t][k].term >= 0);
                    }
                } else if !m->AppendEntries_has_entry {
                    assert(s_.log == s.log);
                } else {
                    assert(k >= prev + 1);
                    assert(k < s.log.len()) by {
                        if s_.log.len() > s.log.len() { assert(s_.log.len() == prev + 1); }
                    }
                    assert(s_.log[k] == s.log[k]);
                }
            } else if st.kind is InstallSnapshot && s_.log != s.log {
                // [A10] the installed prefix's entries are a term log's
                let pkt = kind_pkt(st.kind).unwrap();
                let index = pkt.msg->Snapshot_index;
                let term = pkt.msg->Snapshot_term;
                assert(ds.network.contains(pkt));
                assert(pkt.msg->Snapshot_prefix == s_.log && index == s_.log.len());
                assert(s_.log == ds.commit_log.take(index));
                assert(k < index);
                let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
                    ds.term_log.dom().contains(ti) && ti <= term && index <= ds.term_commit[ti];
                assert(prefix_eq(ds.commit_log, ds.term_log[ti], ds.term_commit[ti]));
                assert(s_.log[k] == ds.commit_log[k]);
                assert(ds.commit_log[k] == ds.term_log[ti][k]);
                assert(ds.term_log[ti][k].term >= 0);
            } else if st.kind is RejectAppend && s_.log != s.log {
                lemma_reject_truncation_facts(ds, ds_, st); // [S3]
                assert(s_.log[k] == s.log[k]);
            } else if st.kind is Restart {
                // [S8-2] the durable prefix of the old log
                assert(s_.log == s.log.take(s.durable_len));
                assert(s_.log[k] == s.log[k]);
            } else {
                assert(s_.log == s.log);
            }
        }
    }
}

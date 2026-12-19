// Inductive proofs of the log-side invariants (log_invariants.rs) over one
// distributed step, by StepKind. Shared step facts come from
// log_induction_frame.rs; the term induction from commit_transfer.rs.
//
// Proof hygiene: no lemma here takes RaftSafetyInvariant or LogInvariants
// wholesale. Each takes exactly the conjuncts it uses, and the step is
// summarized first (`log_change`, `lemma_term_records_extend`,
// `lemma_commit_log_extends`) so the invariant inductions reason about a
// small set of facts rather than re-deriving the branch every time.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::raft_composite::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::election_eager::lemma_advance_commit_transfer_e; // [S9]
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::term_log_extension::*; // [S8]
use crate::protocol::RaftOR::refinement_proof::log_induction_terms::lemma_lfl_transfer; // [S8]
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::lemma_prefix_eq_extend_both; // [S8]
use crate::common::collections::sets::*;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*, set_lib::*};

verus! {

    /// Only the stepping server changes.
    pub open spec fn others_unchanged(ds: RaftDistributedState, ds_: RaftDistributedState, sid: int) -> bool {
        &&& ds_.num_servers == ds.num_servers
        &&& ds_.server_constants == ds.server_constants
        &&& 0 <= sid < ds.num_servers
        &&& forall |j: int| #![trigger ds_.server_states[j]]
            0 <= j < ds.num_servers && j != sid ==> ds_.server_states[j] == ds.server_states[j]
    }

    /// The term-log extension facts of a step, as a predicate.
    pub open spec fn term_logs_extend(ds: RaftDistributedState, ds_: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
            ds_.term_log.dom().contains(t)
            && prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int)
    }

    // =========================================================================
    // How the term records move
    // =========================================================================

    /// term_log/term_leader across a step: old terms keep their leader and
    /// their log only grows (by the leader's one appended entry); a new term
    /// appears only on election, with the new leader's log.
    /// The term-record extension facts of a step (the conclusions of
    /// lemma_term_records_extend).
    pub open spec fn term_records_ext(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        &&& (term_logs_extend(ds, ds_))
        &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> {
                &&& ds_.term_log.dom().contains(t)
                &&& prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int)
                &&& ds_.term_leader[t] == ds.term_leader[t]
                &&& ds_.term_voters[t] == ds.term_voters[t]
                &&& ds_.term_commit[t] >= ds.term_commit[t]
                &&& ds_.term_leader.dom().contains(t) && ds_.term_voters.dom().contains(t)
                &&& ds_.term_commit.dom().contains(t) && ds_.term_commit_quorum.dom().contains(t)
                // [S8, RaftOR] a term log grows (by entries of its term, a slice of the
                // leader's log) at a send or a commit of its leader: the published prefix
                &&& (ds_.term_log[t] != ds.term_log[t] ==>
                        ds.term_leader[t] == st.server_id
                        && t == st_s(ds, st).current_term
                        && st_s(ds, st).role is Leader
                        && ds.term_log[t].len() < ds_.term_log[t].len()
                        && (forall |k: int| #![trigger ds_.term_log[t][k]] ds.term_log[t].len() <= k < ds_.term_log[t].len() ==> ds_.term_log[t][k].term == t)
                        && ({
                            // while leading: grown to a sent or committed position
                            ||| ((st.kind is SendAppend || st.kind is SendSnapshot || st.kind is AdvanceCommit)
                                && ds_.server_states[st.server_id].role is Leader
                                && t == ds_.server_states[st.server_id].current_term
                                && ds_.term_log[t].len() <= ds_.server_states[st.server_id].log.len()
                                && ds_.term_log[t] == ds_.server_states[st.server_id].log.take(ds_.term_log[t].len() as int))
                            // leaving the term: the rest of the leader's log is published
                            ||| (!(ds_.server_states[st.server_id].role is Leader)
                                && ds_.term_log[t] == st_s(ds, st).log)
                        }))
                &&& (ds_.term_commit[t] != ds.term_commit[t] ==>
                        st.kind is AdvanceCommit
                        && t == ds_.server_states[st.server_id].current_term
                        && ds.term_leader[t] == st.server_id
                        && ds_.term_commit[t] == st.kind->AdvanceCommit_nci
                        && ds_.term_commit_quorum[t] == replicators(st_s(ds, st), st_c(ds, st), st.kind->AdvanceCommit_nci))
                &&& (ds_.term_commit[t] == ds.term_commit[t] ==> ds_.term_commit_quorum[t] == ds.term_commit_quorum[t])
                // [S8, RaftOR] the vouched position only grows: set to the commit the
                // leader counted itself in, kept otherwise
                &&& ds_.term_vouched.dom().contains(t)
                &&& ds_.term_vouched[t] >= ds.term_vouched[t]
                &&& (ds_.term_vouched[t] != ds.term_vouched[t] ==>
                        st.kind is AdvanceCommit
                        && st_s(ds, st).role is Leader
                        && t == st_s(ds, st).current_term
                        && ds.term_leader[t] == st.server_id
                        && ds_.term_vouched[t] == st.kind->AdvanceCommit_nci
                        && replicators(st_s(ds, st), st_c(ds, st), st.kind->AdvanceCommit_nci).contains(st.server_id))
            })
        &&& (forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
                ds_.term_log.dom().contains(t) && !ds.term_log.dom().contains(t) ==> {
                    &&& st.kind is BecomeLeader
                    &&& t == ds_.server_states[st.server_id].current_term
                    &&& ds_.term_log[t] == st_s(ds, st).log
                    &&& ds_.term_leader[t] == st.server_id
                    &&& ds_.term_voters[t] == ds_.server_states[st.server_id].votes_granted
                    &&& ds_.term_commit[t] == 0
                    &&& ds_.term_vouched[t] == 0
                    &&& ds_.term_commit_quorum[t] == voters_of(ds_.server_states[st.server_id])
                    &&& ds_.term_leader.dom().contains(t) && ds_.term_voters.dom().contains(t)
                    &&& ds_.term_commit.dom().contains(t) && ds_.term_commit_quorum.dom().contains(t)
                })
        &&& (st.kind is BecomeLeader ==> !ds.term_log.dom().contains(ds_.server_states[st.server_id].current_term))
        &&& (!(ds_.server_states[st.server_id].role is Leader) && !(st_s(ds, st).role is Leader) ==> ds_.term_log == ds.term_log)
        &&& (!(ds_.server_states[st.server_id].role is Leader) && st_s(ds, st).role is Leader ==>
                ds_.term_log == ds.term_log.insert(st_s(ds, st).current_term, st_s(ds, st).log))
        &&& (ds_.server_states[st.server_id].role is Leader ==> {
                let s_ = ds_.server_states[st.server_id];
                let t = s_.current_term;
                &&& ds_.term_log == ds.term_log.insert(t, ds_.term_log[t])
                &&& ds_.term_log[t] == s_.log.take(ds_.term_log[t].len() as int)
                &&& ds_.term_log[t].len() <= s_.log.len()
                &&& s_.commit_index <= ds_.term_log[t].len() // [S8] the commit lies within the published prefix
            })
    }

    #[verifier::rlimit(40)] // a dispatcher, yet past the default on the pinned release with the CommitInfo kinds (2026-09-24)
    pub proof fn lemma_term_records_extend(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), // [A9] lemma_no_second_election
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            TermVotersOk(ds),
            CandidatesFrozen(ds),
            VotesGrantedAreServers(ds),
            VotersVotedForCandidate(ds),
            OneVotePerTermInNetwork(ds),
            VoteResponseIntegrity(ds),
            CandidateOrLeaderVotedForSelfId(ds),
        ensures
            term_records_ext(ds, ds_, st),
    {
        let s_ = ds_.server_states[st.server_id];
        if s_.role is Leader {
            if st.kind is BecomeLeader {
                lemma_term_records_extend_become_leader(ds, ds_, st);
            } else {
                lemma_election_inv_published_bound(ds); // [S8-2]
                lemma_term_records_extend_same_leader(ds, ds_, st);
            }
        } else {
            lemma_term_records_ext_non_leader(ds, ds_, st);
        }
    }

    /// The election case of `lemma_term_records_extend`, on its own (a
    /// pinned-release rlimit cliff once the kind analysis changed shape with
    /// the CommitInfo actions, 2026-09-24).
    #[verifier::spinoff_prover]   // [S9] isolated: the step context grew (rolling)
    proof fn lemma_term_records_extend_become_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), // [A9] lemma_no_second_election
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            TermVotersOk(ds),
            CandidatesFrozen(ds),
            VotesGrantedAreServers(ds),
            VotersVotedForCandidate(ds),
            OneVotePerTermInNetwork(ds),
            VoteResponseIntegrity(ds),
            CandidateOrLeaderVotedForSelfId(ds),
            st.kind is BecomeLeader,
            ds_.server_states[st.server_id].role is Leader,
        ensures
            term_records_ext(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_leader_frame(ds, ds_, st);
        let t = s_.current_term;
        lemma_no_second_election(ds, ds_, st);
        // [S8] the published prefix of a fresh leader is its whole log
        assert(published_len(ds, s_, st.sent) == s_.log.len());
        assert(s_.log.take(s_.log.len() as int) =~= s_.log);
        assert(ds_.term_log == ds.term_log.insert(t, s_.log));
        assert(ds_.term_vouched == ds.term_vouched.insert(t, 0int));
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)] ds.term_log.dom().contains(t2) implies
            ds_.term_log[t2] == ds.term_log[t2] && ds_.term_leader[t2] == ds.term_leader[t2]
            && ds_.term_voters[t2] == ds.term_voters[t2] && ds_.term_commit[t2] == ds.term_commit[t2]
            && ds_.term_commit_quorum[t2] == ds.term_commit_quorum[t2]
            && ds_.term_vouched[t2] == ds.term_vouched[t2]
            && prefix_eq(ds_.term_log[t2], ds.term_log[t2], ds.term_log[t2].len() as int)
        by {
            assert(t2 != t);
        }
        // [S8] the commit lies within the whole log, the published prefix of a fresh leader
        lemma_election_inv_conf_facts(ds);
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        assert(s_.commit_index <= s_.log.len());
    }

    /// [S9] A leader's step other than a send or a commit sends no AppendEntries, snapshot or commit share
    /// (split out of `lemma_term_records_extend_same_leader`).
    #[verifier::spinoff_prover]
    proof fn lemma_leader_quiet_sends(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            st_s(ds, st).role is Leader,
            ds_.server_states[st.server_id].role is Leader,
            !(st.kind is BecomeLeader),
            !(st.kind is SendAppend || st.kind is SendSnapshot || st.kind is AdvanceCommit),
        ensures sent_end(st.sent) == 0,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        lemma_leader_frame(ds, ds_, st);
                match st.kind {
                    StepKind::ClientRequest { .. } => { assert(st.sent.len() == 0); },
                    StepKind::ProposeConfChange { .. } => { assert(st.sent.len() == 0); },
                    StepKind::HandleAppendResponse { .. } => { assert(st.sent.len() == 0); },
                    StepKind::HandleAppendReject { .. } => { assert(st.sent.len() == 0); },
                    StepKind::RejectAppend { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },
                    StepKind::RejectVote { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is VoteResponse); },
                    StepKind::ShareCommit { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is CommitInfo); },
                    StepKind::ReadRequest { .. } => { assert(st.sent.len() == 0); },
                    StepKind::ReadRecvAck { .. } => { assert(st.sent.len() == 0); },
                    StepKind::ReadAnswer { ctx } => {
                        assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                            lemma_read_answer_sends(s, s_, c, ctx, st.sent, i);
                        }
                    },
                    StepKind::TakeReadAnswer { .. } => { assert(st.sent.len() == 0); },
                    StepKind::LoadConfig => { assert(st.sent.len() == 0); },
                    StepKind::ApplyConfChange { .. } => { assert(st.sent.len() == 0); },
                    StepKind::Flush { .. } => { assert(st.sent.len() == 0); },
                    StepKind::Restart { .. } => { assert(st.sent.len() == 0); }, // [S8-2]
                    StepKind::LearnCommit { .. } => { assert(st.sent.len() == 0); }, // [S10]
                    StepKind::StaleAppend { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },
                    StepKind::GrantVote { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is VoteResponse); },
                    StepKind::ReceiveVoteGranted { .. } => { assert(st.sent.len() == 0); },
                    StepKind::StepDown { .. } => { assert(st.sent.len() == 0); },
                    StepKind::StepAside => { assert(st.sent.len() == 0); },
                    StepKind::Timeout => { assert(false); },
                    StepKind::FollowerHeartbeat { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },
                    StepKind::FollowerAppend { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },
                    StepKind::InstallSnapshot { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is AppendResponse); },   // [S11] a stale snapshot's refusal
                    _ => { assert(false); },
                }
    }

    /// The same-leader case of `lemma_term_records_extend`, on its own with
    /// only the invariants it reads ([A9] a pinned-release rlimit cliff once
    /// the apply action's frame grew: the election invariants of the
    /// BecomeLeader case are not in this context).
    #[verifier::spinoff_prover]   // [S9] isolated: the step context grew (eager knowledge rule)
    proof fn lemma_term_records_extend_same_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            PublishedBound(ds), // [S8-2] a resume keeps the published prefix
            ds_.server_states[st.server_id].role is Leader,
            !(st.kind is BecomeLeader),
        ensures
            term_records_ext(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        lemma_leader_frame(ds, ds_, st);
        let t = s_.current_term;
        let c = st_c(ds, st);
        assert(s.role is Leader && s.current_term == t);
        assert(ds.term_log.dom().contains(t));
        assert(ds.server_states[sid] == s);
        let tl = ds.term_log[t];
        let old = tl.len() as int;
        assert(prefix_eq(s.log, tl, old));
        assert(s.commit_index <= old);
        assert(ds.term_leader[t] == sid);
        let n = published_len(ds, s_, st.sent);
        assert(ds_.term_log == ds.term_log.insert(t, s_.log.take(n)));
        assert(ds_.term_leader == ds.term_leader.insert(t, sid));
        assert(ds.term_leader.dom().contains(t));
        // the published prefix grows or stays, within the leader's log ([S8-2] a resume
        // cuts the log to its durable prefix, which holds the published one)
        let lo = if s_.log.len() < s.log.len() { s_.log.len() as int } else { s.log.len() as int };
        assert forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < lo implies s_.log[k] == s.log[k] by {
            if st.kind is Restart { assert(s_.log == s.log.take(s.durable_len)); }
        }
        assert(old <= s_.log.len()) by {
            if st.kind is Restart {
                assert(published_bound_at(ds, t));
                assert(s_.log == s.log.take(s.durable_len));
                assert(ds.vote_log[(sid, t)].len() <= s.durable_len);
                assert(s.sent_len <= s.durable_len && s.commit_index <= s.durable_len);
            }
        }
        assert(old <= n <= s_.log.len());
        let tl_ = s_.log.take(n);
        assert(tl_.len() == n);
        assert(prefix_eq(tl_, tl, old)) by {
            assert forall |k: int| #![trigger tl_[k]] #![trigger tl[k]] 0 <= k < old implies tl_[k] == tl[k] by {
                assert(tl_[k] == s_.log[k]);
                assert(k < lo);
                assert(s_.log[k] == s.log[k]);
                assert(s.log[k] == tl[k]);
            }
        }
        assert(ds_.term_log[t] == tl_.take(n));
        assert(tl_.take(n) =~= tl_);
        // the new entries have the leader's term
        assert forall |k: int| #![trigger tl_[k]] old <= k < n implies tl_[k].term == t by {
            assert(tl_[k] == s_.log[k]);
            if k < s.log.len() {
                assert(k < lo);
                assert(s_.log[k] == s.log[k]);
            } else {
                // the leader's own append, of its term
                assert(st.kind is ClientRequest || st.kind is ProposeConfChange);
                assert(s_.log[k].term == t);
            }
        }
        // a change is a send or a commit: the leader's append leaves the prefix where it was
        if tl_ != tl {
            assert(n > old) by {
                if n == old { assert(tl_ =~= tl); }
            }
            assert(st.kind is SendAppend || st.kind is SendSnapshot || st.kind is AdvanceCommit) by {
                if !(st.kind is SendAppend || st.kind is SendSnapshot || st.kind is AdvanceCommit) {
                    lemma_leader_quiet_sends(ds, ds_, st);   // [S9] split out for the rolling release's limit
                    assert(s_.commit_index == s.commit_index);
                    assert(n == old);
                    assert(false);
                }
            }
        }
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)] ds.term_log.dom().contains(t2) implies
            ds_.term_log.dom().contains(t2)
            && prefix_eq(ds_.term_log[t2], ds.term_log[t2], ds.term_log[t2].len() as int)
            && ds_.term_commit[t2] >= ds.term_commit[t2]
        by {
            if t2 == t {
                if leader_committed(s, s_) {
                    assert(ds_.term_commit[t] == s_.commit_index);
                    assert(ds.term_commit[t] <= s.commit_index);
                }
            } else {
                assert(ds_.term_log[t2] == ds.term_log[t2]);
            }
        }
        // [S8] the vouched position: set to the commit the leader counted itself in,
        // kept otherwise; the commit lies within the published prefix
        assert(s_.commit_index <= n);
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)] ds.term_log.dom().contains(t2) implies
            ds_.term_vouched.dom().contains(t2)
            && ds_.term_vouched[t2] >= ds.term_vouched[t2]
            && (ds_.term_vouched[t2] != ds.term_vouched[t2] ==>
                    st.kind is AdvanceCommit && s.role is Leader && t2 == s.current_term
                    && ds.term_leader[t2] == sid && ds_.term_vouched[t2] == st.kind->AdvanceCommit_nci
                    && replicators(s, c, st.kind->AdvanceCommit_nci).contains(sid))
        by {
            assert(ds.term_vouched.dom().contains(t2));
            if leader_committed(s, s_) && replicators(s, c, s_.commit_index).contains(c.my_id) {
                assert(ds_.term_vouched == ds.term_vouched.insert(t, s_.commit_index));
                if t2 == t {
                    assert(st.kind is AdvanceCommit && s_.commit_index == st.kind->AdvanceCommit_nci);
                    assert(ds.term_vouched[t] <= ds.term_commit[t]);
                    assert(ds.term_commit[t] <= s.commit_index);
                    assert(s.commit_index < s_.commit_index);
                    assert(c.my_id == sid);
                } else {
                    assert(ds_.term_vouched[t2] == ds.term_vouched[t2]);
                }
            } else {
                assert(ds_.term_vouched == ds.term_vouched);
            }
        }
    }

    // =========================================================================
    // The replicator set of a commit
    // =========================================================================

    pub proof fn lemma_replicators(s: LState, c: LConstants, n_: int)
        ensures
            replicators(s, c, n_).len() == replicator_count(s, c, n_),
            replicators(s, c, n_).subset_of(voters_of(s)),
            replicators(s, c, n_) == replicator_set(s, c, n_),
            forall |w: int| #[trigger] replicators(s, c, n_).contains(w) ==>
                voters_of(s).contains(w)
                && ((w == c.my_id && n_ <= s.durable_len) || (s.match_index.contains_key(w as u64) && s.match_index[w as u64] as int >= n_)), // [S8]
    {
        let r = replicators(s, c, n_);
        assert(r =~= replicator_set(s, c, n_));
    }

    /// At an AdvanceCommit step the leader's log agrees with commit_log on
    /// the whole overlap, and the term record's quorum replicated it.
    /// The facts of an AdvanceCommit step.
    pub open spec fn advance_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        st.kind is AdvanceCommit ==> ({
                let s = st_s(ds, st);
                let c = st_c(ds, st);
                let nci = st.kind->AdvanceCommit_nci;
                let t = s.current_term;
                let q = replicators(s, c, nci);
                &&& s.role is Leader
                &&& ds.term_log.dom().contains(t) && ds.term_leader[t] == st.server_id
                &&& prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int) // [S8] the published prefix
                &&& s.commit_index < nci <= s.log.len()
                &&& s.log[nci - 1].term == t
                // [S8] after the commit the term log covers the committed position
                &&& ds_.term_log.dom().contains(t) && nci <= ds_.term_log[t].len() <= s.log.len()
                &&& ds_.term_log[t] == s.log.take(ds_.term_log[t].len() as int)
                // [A9] the replicators are a quorum of the leader's applied configuration
                &&& is_quorum_of(q, s.config, s.outgoing)
                &&& (forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, nci, w))
                &&& (forall |u: int| #![trigger ds.term_log.dom().contains(u)]
                        ds.term_log.dom().contains(u) && u > t ==> prefix_eq(ds.term_log[u], s.log, nci))
                &&& prefix_eq(s.log, ds.commit_log, if nci <= ds.commit_log.len() { nci } else { ds.commit_log.len() as int })
            })
    }

    pub proof fn lemma_advance_commit_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            election_inv(ds), // [A9] the applied configuration and the certificates, folded
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            MatchIndexFromResponses(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            st.kind is AdvanceCommit,
        ensures
            advance_facts(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let c = st_c(ds, st);
        let sid = st.server_id;
        let nci = st.kind->AdvanceCommit_nci;
        let t = s.current_term;
        let s_ = ds_.server_states[sid];
        assert(LAdvanceCommitIndex(s, s_, c, nci, st.sent));
        assert(ds.server_states[sid] == s);
        assert(prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int));
        // [S8] the term log after the commit covers the committed position
        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
        assert(s_.log == s.log && s_.commit_index == nci && st.sent.len() == 0);
        let n = published_len(ds, s_, st.sent);
        assert(sent_end(st.sent) == 0);
        assert(n >= nci);
        assert(ds_.term_log == ds.term_log.insert(t, s_.log.take(n)));
        assert(n <= s_.log.len());
        assert(ds_.term_log[t].len() == n);
        assert(ds_.term_log[t] == s.log.take(ds_.term_log[t].len() as int));
        lemma_replicators(s, c, nci);
        let q = replicators(s, c, nci);
        assert(commit_quorum_ok(s, c, nci));
        lemma_quorum_of_replicators(s, c, nci);
        assert(is_quorum_of(q, s.config, s.outgoing));
        lemma_leader_applied_point(ds, sid);
        assert forall |w: int| #[trigger] q.contains(w) implies 0 <= w < ds.num_servers && replicated(ds, t, nci, w) by {
            assert(voters_of(s).contains(w));
            assert(s.config.subset_of(Set::<int>::range(0, ds.num_servers)));
            assert(s.outgoing.subset_of(Set::<int>::range(0, ds.num_servers)));
            if w == c.my_id && nci <= s.durable_len {
                assert(w == sid);
                assert(ds.term_leader[t] == w);
                // [S8] the leader vouches for itself up to its durable prefix
                assert(ds.server_states[w] == s && s.role is Leader && s.current_term == t);
            } else {
                let f: u64 = w as u64;
                assert(s.match_index.contains_key(f));
                assert(success_response(ds, t, s.match_index[f] as int, f as int));
                assert(f as int == w);
                let m = s.match_index[f] as int;
                assert(m >= nci && success_response(ds, t, m, w));
            }
        }
        // [A9] the transfer goes through the leader's applied configuration ([S8] on
        // the records with the committed position published)
        assert forall |k: int| #![trigger s.log[k]] ds.term_log[t].len() <= k < s.log.len() implies s.log[k].term == t by {}
        lemma_advance_commit_transfer(ds, ds_, st);
        // Agreement with commit_log on the overlap.
        let len = ds.commit_log.len() as int;
        let ov = if nci <= len { nci } else { len };
        if len == 0 {
            assert(prefix_eq(s.log, ds.commit_log, 0));
        } else {
            let ts = choose |ts: int| #![trigger ds.term_log.dom().contains(ts)]
                ds.term_log.dom().contains(ts)
                && ds.term_commit[ts] == ds.commit_log.len()
                && prefix_eq(ds.commit_log, ds.term_log[ts], ds.commit_log.len() as int);
            if ts == t {
                assert(prefix_eq(ds.commit_log, s.log, len));
                lemma_prefix_eq_sym(ds.commit_log, s.log, len);
                assert(ds.term_commit[t] <= s.commit_index);
                assert(len <= s.commit_index < nci);
                assert(ov == len);
            } else if ts < t {
                assert(prefix_eq(ds.term_log[t], ds.term_log[ts], ds.term_commit[ts]));
                assert(prefix_eq(s.log, ds.term_log[ts], len));
                lemma_prefix_eq_sym(ds.commit_log, ds.term_log[ts], len);
                lemma_prefix_eq_trans(s.log, ds.term_log[ts], ds.commit_log, len);
                lemma_prefix_eq_shrink(s.log, ds.commit_log, len, ov);
            } else {
                assert(prefix_eq(ds.term_log[ts], s.log, nci));
                lemma_prefix_eq_sym(ds.term_log[ts], s.log, nci);
                lemma_prefix_eq_shrink(s.log, ds.term_log[ts], nci, ov);
                lemma_prefix_eq_sym(ds.commit_log, ds.term_log[ts], len);
                lemma_prefix_eq_shrink(ds.term_log[ts], ds.commit_log, len, ov);
                lemma_prefix_eq_trans(s.log, ds.term_log[ts], ds.commit_log, ov);
            }
        }
    }

    /// The record facts and the AdvanceCommit facts of a step, over the folded
    /// bundle (for callers whose context must stay small).
    pub proof fn lemma_step_records_inv(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st), WellFormedRaftDistributed(ds), election_inv(ds),
        ensures term_records_ext(ds, ds_, st), advance_facts(ds, ds_, st),
    {
        reveal(election_inv);
        reveal(transfer_inv);
        lemma_term_records_extend(ds, ds_, st);
        if st.kind is AdvanceCommit { lemma_advance_commit_facts(ds, ds_, st); }
    }

    /// [A9] The transfer part of advance_facts: every later term's log holds
    /// the newly committed prefix. [S8] Read on the records with the leader's log
    /// published up to the committed position (the ghost step publishes it; the
    /// pre-state's term log may stop short of it), which the transfer bundle
    /// survives (term_log_extension.rs).
    proof fn lemma_advance_commit_transfer(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            election_inv(ds),
            st.kind is AdvanceCommit,
            ({
                let s = st_s(ds, st);
                let c = st_c(ds, st);
                let nci = st.kind->AdvanceCommit_nci;
                let t = s.current_term;
                let q = replicators(s, c, nci);
                &&& s.role is Leader
                &&& ds.term_log.dom().contains(t) && ds.term_leader[t] == st.server_id
                &&& prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int)
                &&& (forall |k: int| #![trigger s.log[k]] ds.term_log[t].len() <= k < s.log.len() ==> s.log[k].term == t)
                &&& s.commit_index < nci <= s.log.len()
                &&& s.log[nci - 1].term == t
                &&& is_quorum_of(q, s.config, s.outgoing)
                &&& (forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, nci, w))
            }),
        ensures ({
            let s = st_s(ds, st);
            let nci = st.kind->AdvanceCommit_nci;
            forall |u: int| #![trigger ds.term_log.dom().contains(u)]
                ds.term_log.dom().contains(u) && u > s.current_term ==> prefix_eq(ds.term_log[u], s.log, nci)
        }),
    {
        let s = st_s(ds, st);
        let c = st_c(ds, st);
        let nci = st.kind->AdvanceCommit_nci;
        let t = s.current_term;
        let q = replicators(s, c, nci);
        let kq = s.conf_index;
        if conf_eager_of(ds) {
            // [S9] the eager transfer: the commit step is a commit event
            lemma_election_inv_responses_agree(ds);
            assert(ds.server_states[st.server_id] == s);
            lemma_advance_commit_transfer_e(ds, st.server_id, nci, q);
            return;
        }
        lemma_leader_applied_point(ds, st.server_id);
        assert(is_quorum_of(q, chain(ds, kq), chain_out(ds, kq)));
        assert(conf_lag_log(s.log, kq));
        lemma_transfer_inv_from_election_inv(ds);
        lemma_election_inv_responses_agree(ds);
        let pub_log = commit_published_log(ds, s, t, nci);
        lemma_commit_published_log(ds, s, t, nci, kq);
        let dsE = ext_state(ds, t, pub_log);
        lemma_ext_fields(ds, t, pub_log);
        lemma_ext_transfer_inv(ds, t, pub_log);
        assert forall |u: int| #![trigger ds.term_log.dom().contains(u)]
            ds.term_log.dom().contains(u) && u > t implies prefix_eq(ds.term_log[u], s.log, nci) by
        {
            lemma_advance_commit_transfer_at(ds, dsE, s, t, nci, q, kq, u);
        }
    }

    /// The leader's log published up to the committed position.
    pub open spec fn commit_published_log(ds: RaftDistributedState, s: LState, t: int, nci: int) -> Seq<LLogEntry> {
        let old = ds.term_log[t].len() as int;
        s.log.take(if nci > old { nci } else { old })
    }

    /// It extends the term log by entries of the term, holds the committed entry,
    /// and keeps the leader's configuration lag.
    proof fn lemma_commit_published_log(ds: RaftDistributedState, s: LState, t: int, nci: int, kq: int)
        requires
            ds.term_log.dom().contains(t),
            prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int),
            forall |k: int| #![trigger s.log[k]] ds.term_log[t].len() <= k < s.log.len() ==> s.log[k].term == t,
            0 < nci <= s.log.len(),
            conf_lag_log(s.log, kq),
        ensures ({
            let pub_log = commit_published_log(ds, s, t, nci);
            &&& ext_pre(ds, t, pub_log)
            &&& nci <= pub_log.len() <= s.log.len()
            &&& prefix_eq(pub_log, s.log, pub_log.len() as int)
            &&& pub_log[nci - 1] == s.log[nci - 1]
            &&& conf_lag_upto(pub_log, kq, nci)
        }),
    {
        let old = ds.term_log[t].len() as int;
        let pub_log = commit_published_log(ds, s, t, nci);
        assert forall |k: int| #![trigger pub_log[k]] #![trigger ds.term_log[t][k]] 0 <= k < old implies pub_log[k] == ds.term_log[t][k] by {
            assert(pub_log[k] == s.log[k]);
        }
        assert forall |k: int| #![trigger pub_log[k]] old <= k < pub_log.len() implies pub_log[k].term == t by {
            assert(pub_log[k] == s.log[k]);
        }
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(pub_log, j1), is_conf_entry(pub_log, j2)]
            is_conf_entry(pub_log, j1) && is_conf_entry(pub_log, j2) && j1 < j2 <= nci implies kq >= j1 by {
            assert(pub_log[j1 - 1] == s.log[j1 - 1] && pub_log[j2 - 1] == s.log[j2 - 1]);
            assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
        }
    }

    /// The transfer to one later term, on the published records.
    proof fn lemma_advance_commit_transfer_at(
        ds: RaftDistributedState, dsE: RaftDistributedState, s: LState, t: int, nci: int, q: Set<int>, kq: int, u: int,
    )
        requires
            dsE == ext_state(ds, t, commit_published_log(ds, s, t, nci)),
            transfer_inv(dsE),
            ds.term_log.dom().contains(t),
            ds.term_log.dom().contains(u),
            t < u,
            0 < nci <= s.log.len(),
            s.log[nci - 1].term == t,
            ({
                let pub_log = commit_published_log(ds, s, t, nci);
                &&& nci <= pub_log.len()
                &&& prefix_eq(pub_log, s.log, pub_log.len() as int)
                &&& conf_lag_upto(pub_log, kq, nci)
            }),
            0 <= kq <= ds.commit_log.len(),
            kq < nci,
            !conf_eager_of(ds),   // [S9] the at-commit transfer
            commit_point_recorded(ds, t, kq),
            is_quorum_of(q, chain(ds, kq), chain_out(ds, kq)),
            forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, nci, w),
        ensures prefix_eq(ds.term_log[u], s.log, nci),
    {
        let pub_log = commit_published_log(ds, s, t, nci);
        lemma_ext_fields(ds, t, pub_log);
        assert(dsE.term_log[t] == pub_log);
        assert(dsE.term_log[u] == ds.term_log[u]);
        assert(pub_log[nci - 1] == s.log[nci - 1]);
        assert(dsE.term_log[t][nci - 1] == s.log[nci - 1]);
        assert(chain(dsE, kq) == chain(ds, kq) && chain_out(dsE, kq) == chain_out(ds, kq));
        assert(commit_point_recorded(dsE, t, kq)) by {
            let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                ds.term_log.dom().contains(tc) && tc <= t && kq <= ds.term_commit[tc];
            assert(dsE.term_log.dom().contains(tc) && kq <= dsE.term_commit[tc]);
        }
        assert forall |w: int| #[trigger] q.contains(w) implies 0 <= w < dsE.num_servers && replicated(dsE, t, nci, w) by {
            assert(replicated(ds, t, nci, w));
            if exists |m: int| #![trigger success_response(ds, t, m, w)] m >= nci && success_response(ds, t, m, w) {
                let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= nci && success_response(ds, t, m, w);
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                    &&& success && term == t && follower == w && match_index == m
                };
                assert(dsE.network.contains(p));
                assert(success_response(dsE, t, m, w));
            }
        }
        assert(!conf_eager_of(dsE));
        assert(voter_pre(dsE, t, nci, q, u));
        assert(transfer_pre(dsE, t, nci, q, kq, u));
        lemma_commit_transfer(dsE, t, nci, q, kq, u);
        assert(prefix_eq(ds.term_log[u], pub_log, nci));
        assert forall |k: int| #![trigger ds.term_log[u][k]] #![trigger s.log[k]] 0 <= k < nci implies ds.term_log[u][k] == s.log[k] by {
            assert(ds.term_log[u][k] == pub_log[k]);
        }
    }

    /// [A9] A leader's applied configuration is a point of the chain that its
    /// committed prefix reaches, with its lag fact; and its commit point is
    /// recorded by itself or by the term that made its inherited commit.
    // [A9] a pinned-release cliff after the apply action's frame grew, and past any
    // rlimit once the kind analysis changed shape (2026-09-24): reads the six
    // invariants it needs instead of revealing the bundle
    #[verifier::rlimit(50)]
    proof fn lemma_leader_applied_point(ds: RaftDistributedState, i: int)
        requires
            election_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.server_states[i].config.len() > 0,
        ensures ({
            let s = ds.server_states[i];
            &&& loaded(s)
            &&& s.config.subset_of(Set::<int>::range(0, ds.num_servers))
            &&& s.outgoing.subset_of(Set::<int>::range(0, ds.num_servers))
            &&& ds.term_log.dom().contains(s.current_term)
            // [S9] at commit: the applied configuration is a chain point
            &&& (!conf_eager_of(ds) ==> {
                &&& s.config == chain(ds, s.conf_index)
                &&& s.outgoing == chain_out(ds, s.conf_index)
                &&& 0 <= s.conf_index <= s.commit_index <= ds.commit_log.len()
                &&& conf_lag_log(s.log, s.conf_index)
                &&& commit_point_recorded(ds, s.current_term, s.conf_index)
            })
        }),
    {
        lemma_election_inv_conf_facts(ds);
        let s = ds.server_states[i];
        let t = s.current_term;
        assert(loaded(s)) by {
            assert(conf_srv_ok(init_config_of(ds), conf_eager_of(ds), s));
            if !loaded(s) { assert(s.config == Set::<int>::empty()); }
        }
        assert(ds.term_log.dom().contains(t));
        if conf_eager_of(ds) { return; }
        assert(s.conf_index <= s.commit_index);
        lemma_conf_chain_point(ds, false, s);
        assert(commit_point_recorded(ds, t, s.conf_index)) by {
            if s.commit_index > 0 {
                let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                    ds.term_log.dom().contains(tc) && tc <= s.current_term && s.commit_index <= ds.term_commit[tc];
                assert(ds.term_log.dom().contains(tc) && tc <= t && s.conf_index <= ds.term_commit[tc]);
            } else {
                assert(s.conf_index == 0);
                assert(ds.term_log.dom().contains(t) && t <= t && s.conf_index <= ds.term_commit[t]);
            }
        }
    }

    /// commit_log only grows, and only by an AdvanceCommit.
    /// The commit_log extension facts of a step.
    pub open spec fn commit_log_ext(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        &&& (prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int))
        &&& (ds_.commit_log != ds.commit_log ==> {
                let s = st_s(ds, st);
                &&& st.kind is AdvanceCommit
                &&& ds_.commit_log == s.log.take(st.kind->AdvanceCommit_nci)
                &&& ds_.commit_log.len() == st.kind->AdvanceCommit_nci
                &&& ds.commit_log.len() < st.kind->AdvanceCommit_nci
            })
    }

    pub proof fn lemma_commit_log_extends(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            election_inv(ds), // [A9]
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            TermVotersOk(ds),
            VoteLogsOk(ds),
            VotesAgree(ds),
            MatchIndexFromResponses(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
        ensures
            commit_log_ext(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        if s_.role is Leader {
            lemma_leader_frame(ds, ds_, st);
            if leader_committed(s, s_) {
                assert(st.kind is AdvanceCommit);
                lemma_advance_commit_facts(ds, ds_, st);
                let nci = st.kind->AdvanceCommit_nci;
                let len = ds.commit_log.len() as int;
                if nci > len {
                    assert(ds_.commit_log == s.log.take(nci));
                    assert(prefix_eq(s.log, ds.commit_log, len));
                    assert forall |k: int| #![trigger ds_.commit_log[k]] #![trigger ds.commit_log[k]]
                        0 <= k < len implies ds_.commit_log[k] == ds.commit_log[k] by
                    {
                        assert(ds_.commit_log[k] == s.log[k]);
                    }
                } else {
                    assert(ds_.commit_log == ds.commit_log);
                }
            } else {
                assert(ds_.commit_log == ds.commit_log);
            }
        } else {
            lemma_ghost_frame_non_leader(ds, ds_, st);
        }
    }

    // =========================================================================
    // What a follower accept does to its log
    // =========================================================================

    /// The accepted AppendEntries' content, from the packet record.
    pub proof fn lemma_ae_packet_facts(ds: RaftDistributedState, pkt: LRaftPacket)
        requires
            AppendEntriesFromTermLog(ds),
            ds.network.contains(pkt),
            pkt.msg is AppendEntries,
        ensures
            ({
                let m = pkt.msg;
                let t = m->AppendEntries_term;
                let tl = ds.term_log[t];
                let prev = m->AppendEntries_prev_index;
                &&& ds.term_log.dom().contains(t)
                &&& ds.term_leader[t] == m->AppendEntries_leader
                &&& pkt.dst != m->AppendEntries_leader // [S8, T1]
                &&& prev >= 0
                &&& tl.len() >= prev + ae_entry_count(m->AppendEntries_has_entry)
                &&& (prev > 0 ==> tl[prev - 1].term == m->AppendEntries_prev_term)
                &&& (m->AppendEntries_has_entry ==> tl[prev] == LLogEntry { term: m->AppendEntries_entry_term, value: m->AppendEntries_value, change: m->AppendEntries_entry_change })
                &&& 0 <= m->AppendEntries_leader_commit <= ds.commit_log.len()
                &&& prefix_eq(tl, ds.commit_log, m->AppendEntries_leader_commit)
                &&& (m->AppendEntries_leader_commit > 0 ==> exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                        ds.term_log.dom().contains(t2) && t2 <= t && m->AppendEntries_leader_commit <= ds.term_commit[t2])
            }),
    {
        assert(AppendEntriesFromTermLog(ds));
    }

    /// A log from leaders whose entry at prev-1 has term_log[t]'s term there
    /// agrees with term_log[t] up to prev.
    pub proof fn lemma_prev_agrees(ds: RaftDistributedState, log: Seq<LLogEntry>, t: int, prev: int, prev_term: int)
        requires
            TermLogsWellFormed(ds),
            log_from_leaders(ds, log),
            ds.term_log.dom().contains(t),
            prev >= 0,
            ds.term_log[t].len() >= prev,
            prev > 0 ==> prev <= log.len() && log[prev - 1].term == prev_term,
            prev > 0 ==> ds.term_log[t][prev - 1].term == prev_term,
        ensures
            prefix_eq(log, ds.term_log[t], prev),
    {
        if prev > 0 {
            let pt = prev_term;
            assert(prefix_eq(log, ds.term_log[pt], prev));
            assert(prefix_eq(ds.term_log[t], ds.term_log[pt], prev));
            lemma_prefix_eq_sym(ds.term_log[t], ds.term_log[pt], prev);
            lemma_prefix_eq_trans(log, ds.term_log[pt], ds.term_log[t], prev);
        }
    }

    /// Extending a log-from-leaders by one entry that agrees with term_log[t]
    /// keeps it a log from leaders.
    pub proof fn lemma_lfl_extend(ds: RaftDistributedState, log: Seq<LLogEntry>, t: int, prev: int, e: LLogEntry)
        requires
            TermLogsWellFormed(ds),
            ds.term_log.dom().contains(t),
            0 <= prev < ds.term_log[t].len(),
            ds.term_log[t][prev] == e,
            log.len() == prev + 1,
            log[prev] == e,
            prefix_eq(log, ds.term_log[t], prev + 1),
        ensures
            log_from_leaders(ds, log),
    {
        assert forall |k: int| #![trigger log[k]] 0 <= k < log.len() implies {
            let tk = log[k].term;
            &&& ds.term_log.dom().contains(tk)
            &&& ds.term_log[tk].len() > k
            &&& prefix_eq(log, ds.term_log[tk], k + 1)
        } by {
            let tk = log[k].term;
            assert(log[k] == ds.term_log[t][k]);
            assert(prefix_eq(ds.term_log[t], ds.term_log[tk], k + 1));
            lemma_prefix_eq_shrink(log, ds.term_log[t], prev + 1, k + 1);
            lemma_prefix_eq_trans(log, ds.term_log[t], ds.term_log[tk], k + 1);
        }
    }

    /// [S8, RaftOR] The records as a leader's accept of a higher term's append sees
    /// them: its term log holds its whole log (the step publishes it, since the
    /// leader leaves its term), so that the log it keeps as a follower is a
    /// leaders' log. For anyone else the records are unchanged.
    pub open spec fn pre_published(ds: RaftDistributedState, s: LState) -> RaftDistributedState {
        if s.role is Leader {
            RaftDistributedState { term_log: ds.term_log.insert(s.current_term, s.log), ..ds }
        } else {
            ds
        }
    }

    /// [S8, RaftOR] An AppendEntries never reaches the leader of its term (T1),
    /// so a leader that handles one is leaving its term.
    pub proof fn lemma_accept_not_own_term(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds),
            st.kind is FollowerAppend || st.kind is FollowerHeartbeat || st.kind is RejectAppend,
        ensures
            kind_pkt(st.kind) is Some,
            ds.network.contains(kind_pkt(st.kind).unwrap()),
            kind_pkt(st.kind).unwrap().msg is AppendEntries,
            st_s(ds, st).role is Leader ==> kind_pkt(st.kind).unwrap().msg->AppendEntries_term != st_s(ds, st).current_term,
    {
        let s = st_s(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        assert(ds.network.contains(pkt) && pkt.dst == st.server_id);
        lemma_ae_packet_facts(ds, pkt);
        if s.role is Leader && pkt.msg->AppendEntries_term == s.current_term {
            assert(ds.server_states[st.server_id] == s);
            assert(ds.term_leader[s.current_term] == st.server_id);
            assert(pkt.msg->AppendEntries_leader == st.server_id);
            assert(false);
        }
    }

    /// [S8, RaftOR] The accept's facts, on the records with the accepting
    /// server's log published (the identity when it is no leader): what
    /// log_change's accept disjunct states.
    pub proof fn lemma_accept_published(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            st.kind is FollowerAppend || st.kind is FollowerHeartbeat,
        ensures ({
            let s = st_s(ds, st);
            let dsP = pre_published(ds, s);
            &&& kind_pkt(st.kind) is Some
            &&& ds.network.contains(kind_pkt(st.kind).unwrap())
            &&& kind_pkt(st.kind).unwrap().msg is AppendEntries
            &&& ds_.term_log == dsP.term_log
            &&& accept_post(dsP, s, ds_.server_states[st.server_id], st_c(ds, st), kind_pkt(st.kind).unwrap().msg, st.sent, st.kind is FollowerHeartbeat)
            &&& (!(s.role is Leader) ==> dsP == ds)
            &&& (s.role is Leader ==> dsP.term_log == ds.term_log.insert(s.current_term, s.log))
            &&& dsP.server_states == ds.server_states && dsP.network == ds.network && dsP.commit_log == ds.commit_log
            &&& dsP.term_commit == ds.term_commit && dsP.term_leader == ds.term_leader && dsP.num_servers == ds.num_servers
        }),
    {
    }

    /// [S8, RaftOR] The accept's core facts on the pre-state's records (the
    /// sender's term log is not the accepting leader's own, T1), and the new log
    /// is a leaders' log in the post-state's records.
    pub proof fn lemma_accept_core(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds),
            st.kind is FollowerAppend || st.kind is FollowerHeartbeat,
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let m = kind_pkt(st.kind).unwrap().msg;
            &&& kind_pkt(st.kind) is Some
            &&& ds.network.contains(kind_pkt(st.kind).unwrap())
            &&& m is AppendEntries
            &&& accept_post_core(ds, s, s_, st_c(ds, st), m, st.sent, st.kind is FollowerHeartbeat)
            &&& (s.role is Leader ==> m->AppendEntries_term > s.current_term)
            &&& ds_.term_log == pre_published(ds, s).term_log
            &&& ds_.term_log.dom().contains(m->AppendEntries_term)
            &&& ds_.term_log[m->AppendEntries_term] == ds.term_log[m->AppendEntries_term]
            &&& log_from_leaders(ds_, s_.log)
            &&& (st.kind is FollowerHeartbeat ==> !m->AppendEntries_has_entry)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        let t = m->AppendEntries_term;
        let hb = st.kind is FollowerHeartbeat;
        lemma_accept_published(ds, ds_, st);
        lemma_accept_not_own_term(ds, ds_, st);
        lemma_ae_packet_facts(ds, pkt);
        let dsP = pre_published(ds, s);
        assert(accept_post(dsP, s, s_, c, m, st.sent, hb));
        assert(t >= s.current_term);
        assert(dsP.term_log[t] == ds.term_log[t]);
        assert(dsP.term_log.dom().contains(t));
        assert(accept_post_core(ds, s, s_, c, m, st.sent, hb));
        assert(log_from_leaders(dsP, s_.log));
        assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s_.log.len() implies {
            let tk = s_.log[k].term;
            &&& ds_.term_log.dom().contains(tk)
            &&& ds_.term_log[tk].len() > k
            &&& prefix_eq(s_.log, ds_.term_log[tk], k + 1)
        } by {
            let tk = s_.log[k].term;
            assert(dsP.term_log.dom().contains(tk) && dsP.term_log[tk].len() > k && prefix_eq(s_.log, dsP.term_log[tk], k + 1));
        }
        if hb {
            assert(LFollowerHeartbeat(s, s_, c, t, m->AppendEntries_leader_commit, m->AppendEntries_read_ctx, st.sent));
        }
    }

    /// [S8, RaftOR] A server's log is a leaders' log in the post-state's records
    /// unless it leads before and after the step (then only its published prefix
    /// is): a non-leader's log is its visible log; a leader leaving its term
    /// publishes its whole log.
    pub proof fn lemma_leader_left_log_from_leaders(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            TermLogsWellFormed(ds_),
            ServerLogsFromLeaders(ds),
            LeadersOwnTermLogs(ds),
        ensures
            !(st_s(ds, st).role is Leader) ==> log_from_leaders(ds, st_s(ds, st).log),
            !(st_s(ds, st).role is Leader) || !(ds_.server_states[st.server_id].role is Leader)
                ==> log_from_leaders(ds_, st_s(ds, st).log),
            st_s(ds, st).role is Leader && !(ds_.server_states[st.server_id].role is Leader)
                ==> ds_.term_log.dom().contains(st_s(ds, st).current_term)
                    && ds_.term_log[st_s(ds, st).current_term] == st_s(ds, st).log,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        assert(ds.server_states[sid] == s);
        if !(s.role is Leader) {
            assert(visible_log(ds, sid) == s.log);
            assert(log_from_leaders(ds, s.log));
            lemma_lfl_transfer(ds, ds_, s.log);
        } else if !(s_.role is Leader) {
            assert(ds_.term_log == ds.term_log.insert(s.current_term, s.log));
            assert(ds_.term_log[s.current_term] == s.log);
            assert(log_from_leaders(ds_, ds_.term_log[s.current_term]));
        }
    }

    /// [S8, RaftOR] The term logs do not move at a step that neither elects, nor
    /// sends or commits as a leader, nor changes the leader role.
    pub proof fn lemma_term_log_unchanged_idle(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            term_records_ext(ds, ds_, st),
            TermLogsWellFormed(ds),
            (st_s(ds, st).role is Leader) == (ds_.server_states[st.server_id].role is Leader),
            !(st.kind is BecomeLeader), !(st.kind is SendAppend), !(st.kind is SendSnapshot), !(st.kind is AdvanceCommit),
        ensures ds_.term_log == ds.term_log,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        if s_.role is Leader {
            let t = s_.current_term;
            assert(ds_.term_log.dom().contains(t));
            assert(ds.term_log.dom().contains(t)) by {
                if !ds.term_log.dom().contains(t) { assert(st.kind is BecomeLeader); }
            }
            assert(ds_.term_log[t] == ds.term_log[t]);
            assert(ds_.term_log == ds.term_log.insert(t, ds_.term_log[t]));
            assert(ds_.term_log =~= ds.term_log);
        }
    }

    /// What an accept guarantees about the new state, stated on the values.
    /// [S8, RaftOR] Read on the records with the accepting server's log published
    /// (`pre_published`): the identity for a follower or candidate; for a leader
    /// leaving its term, its whole log enters its term log (so that the new log
    /// is a leaders' log). `accept_post_core` is the part that holds on the
    /// pre-state's records too (it reads the sender's term log only, which the
    /// publication does not touch: `lemma_accept_core`).
    pub open spec fn accept_post(
        ds: RaftDistributedState, s: LState, s_: LState, c: LConstants, m: LRaftMessage, sent: Seq<LRaftMessage>,
        heartbeat: bool,
    ) -> bool {
        &&& accept_post_core(ds, s, s_, c, m, sent, heartbeat)
        &&& log_from_leaders(ds, s_.log)
    }

    pub open spec fn accept_post_core(
        ds: RaftDistributedState, s: LState, s_: LState, c: LConstants, m: LRaftMessage, sent: Seq<LRaftMessage>,
        heartbeat: bool,
    ) -> bool {
        let t = m->AppendEntries_term;
        let prev = m->AppendEntries_prev_index;
        let last_new = prev + ae_entry_count(m->AppendEntries_has_entry);
        &&& ds.term_log.dom().contains(t)
        &&& t >= s.current_term
        &&& s_.current_term == t
        &&& s_.role is Follower
        &&& 0 <= prev <= s.log.len()
        &&& last_new <= ds.term_log[t].len()
        &&& prefix_eq(s_.log, ds.term_log[t], last_new)
        &&& s_.log.len() >= last_new
        &&& (forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < s.log.len() && k < s_.log.len() && k != prev ==> s_.log[k] == s.log[k])
        &&& (s_.log.len() < s.log.len() ==> prev >= s.commit_index && s_.log.len() == prev + 1)
        &&& (s_.log.len() > s.log.len() ==> s_.log.len() == s.log.len() + 1 && prev == s.log.len())
        &&& (s_.log.len() == s.log.len() ==> s_.log == s.log || (prev < s.log.len() && s_.log == s.log.take(prev).push(s_.log[prev])))
        &&& (!m->AppendEntries_has_entry ==> s_.log == s.log)
        &&& (m->AppendEntries_has_entry && prev < s.log.len() && s.log[prev].term == m->AppendEntries_entry_term ==> s_.log == s.log)
        &&& (m->AppendEntries_has_entry && prev < s.log.len() && s.log[prev].term != m->AppendEntries_entry_term ==>
                s_.log == s.log.take(prev).push(LLogEntry { term: m->AppendEntries_entry_term, value: m->AppendEntries_value, change: m->AppendEntries_entry_change })
                && prev >= s.commit_index)
        &&& s.commit_index <= s_.commit_index <= s_.log.len()
        &&& (s_.commit_index != s.commit_index ==> s_.commit_index <= m->AppendEntries_leader_commit)
        // [S6, RaftOR] the commit moves within the accepted prefix, which agrees
        // with the leader's log (so the new commit is a committed prefix)
        &&& (s_.commit_index != s.commit_index ==> s_.commit_index <= s_.accepted)
        &&& s_.accepted == (if heartbeat { accepted_after_step_down(s, t) } else { ae_accepted_after(s, t, last_new) })
        &&& 0 <= s_.accepted <= s_.log.len()
        &&& prefix_eq(s_.log, ds.term_log[t], s_.accepted)
        &&& (heartbeat ==> prev == 0 && s_.log == s.log)
        &&& s_.match_index == s.match_index && s_.next_index == s.next_index
        &&& (s_.current_term == s.current_term ==> s_.has_voted == s.has_voted && s_.voted_for == s.voted_for && s_.votes_granted == s.votes_granted)
        &&& (s_.current_term > s.current_term ==> !s_.has_voted && s_.voted_for == 0 && s_.votes_granted == Set::<int>::empty())
        &&& sent == seq![LRaftMessage::AppendResponse { term: t, success: true, match_index: last_new, follower: c.my_id, read_ctx: if heartbeat { m->AppendEntries_read_ctx } else { 0int } }]
    }

    /// The heartbeat accept: log untouched, commit moved to heartbeat_commit_after.
    pub proof fn lemma_accept_heartbeat(
        ds: RaftDistributedState, s: LState, s_: LState, c: LConstants, pkt: LRaftPacket, sent: Seq<LRaftMessage>,
    )
        requires
            TermLogsWellFormed(ds),
            AppendEntriesFromTermLog(ds),
            log_from_leaders(ds, s.log),
            0 <= s.commit_index <= s.log.len(),
            0 <= s.accepted <= s.log.len(), // [S6]
            s.accepted > 0 ==> ds.term_log.dom().contains(s.current_term) && prefix_eq(s.log, ds.term_log[s.current_term], s.accepted), // [S6]
            ds.network.contains(pkt),
            pkt.msg is AppendEntries,
            ({
                let m = pkt.msg;
                &&& !m->AppendEntries_has_entry
                &&& m->AppendEntries_prev_index == 0
                &&& LFollowerHeartbeat(s, s_, c, m->AppendEntries_term, m->AppendEntries_leader_commit, m->AppendEntries_read_ctx, sent)
            }),
        ensures
            accept_post(ds, s, s_, c, pkt.msg, sent, true),
    {
        lemma_ae_packet_facts(ds, pkt);
        let m = pkt.msg;
        let t = m->AppendEntries_term;
        let tl = ds.term_log[t];
        assert(s_.log == s.log);
        assert(prefix_eq(s_.log, tl, 0));
        if t > s.current_term {
            assert(step_down_if_needed(s, t).has_voted == false);
            assert(step_down_if_needed(s, t).voted_for == 0);
            assert(step_down_if_needed(s, t).votes_granted == Set::<int>::empty());
            assert(s_.accepted == 0);
        } else {
            assert(step_down_if_needed(s, t) == s);
            assert(s_.accepted == s.accepted);
            if s.accepted > 0 { assert(prefix_eq(s_.log, tl, s.accepted)); }
        }
        // [S6] the commit range
        assert(follower_commit_ok(s, s_.commit_index, m->AppendEntries_leader_commit, 0int, s_.accepted));
    }

    /// [S4, RaftOR] A prev below the follower's commit index matches the leader's
    /// log: the follower's committed prefix is the commit log's, and the leader's
    /// term log (the follower's term or later) contains it (`LeaderCompletenessGhost`
    /// through the term that committed it, or `CommitLogOk` when that is the
    /// leader's own term).
    pub proof fn lemma_prev_below_commit_ok(ds: RaftDistributedState, s: LState, t: int, prev: int, prev_term: int)
        requires
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            prefix_eq(s.log, ds.commit_log, s.commit_index),
            s.commit_index > 0 ==> exists |t0: int| #![trigger ds.term_log.dom().contains(t0)]
                ds.term_log.dom().contains(t0) && t0 <= s.current_term && s.commit_index <= ds.term_commit[t0],
            ds.term_log.dom().contains(t),
            t >= s.current_term,
            0 < prev < s.commit_index,
            ds.term_log[t].len() >= prev,
            ds.term_log[t][prev - 1].term == prev_term,
        ensures
            prev_log_ok(s, prev, prev_term),
    {
        let t0 = choose |t0: int| #![trigger ds.term_log.dom().contains(t0)]
            ds.term_log.dom().contains(t0) && t0 <= s.current_term && s.commit_index <= ds.term_commit[t0];
        let tl = ds.term_log[t];
        let j = prev - 1;
        assert(s.log[j] == ds.commit_log[j]);
        assert(prefix_eq(ds.commit_log, ds.term_log[t0], ds.term_commit[t0]));
        assert(ds.commit_log[j] == ds.term_log[t0][j]);
        if t0 < t {
            assert(prefix_eq(tl, ds.term_log[t0], ds.term_commit[t0]));
            assert(tl[j] == ds.term_log[t0][j]);
        } else {
            assert(t0 == t);
        }
        assert(tl[j] == s.log[j]);
    }

    /// The general accept (round 3).
    #[verifier::spinoff_prover]   // [S6'] isolated: the rolling release's limit, as the commit range changed
    pub proof fn lemma_accept_any(
        ds: RaftDistributedState, s: LState, s_: LState, c: LConstants, pkt: LRaftPacket, sent: Seq<LRaftMessage>,
    )
        requires
            TermLogsWellFormed(ds),
            AppendEntriesFromTermLog(ds),
            CommitLogOk(ds), // [S4]
            LeaderCompletenessGhost(ds), // [S4]
            prefix_eq(s.log, ds.commit_log, s.commit_index), // [S4]
            s.commit_index > 0 ==> exists |t0: int| #![trigger ds.term_log.dom().contains(t0)]
                ds.term_log.dom().contains(t0) && t0 <= s.current_term && s.commit_index <= ds.term_commit[t0], // [S4]
            log_from_leaders(ds, s.log),
            0 <= s.commit_index <= s.log.len(),
            0 <= s.accepted <= s.log.len(), // [S6]
            s.accepted > 0 ==> ds.term_log.dom().contains(s.current_term) && prefix_eq(s.log, ds.term_log[s.current_term], s.accepted), // [S6]
            ds.network.contains(pkt),
            pkt.msg is AppendEntries,
            ({
                let m = pkt.msg;
                LFollowerAppendEntries(s, s_, c, m->AppendEntries_term, m->AppendEntries_leader, m->AppendEntries_prev_index, m->AppendEntries_prev_term, m->AppendEntries_entry_term, m->AppendEntries_value, m->AppendEntries_entry_change, m->AppendEntries_has_entry, m->AppendEntries_leader_commit, sent)
            }),
        ensures
            accept_post(ds, s, s_, c, pkt.msg, sent, false),
    {
        lemma_ae_packet_facts(ds, pkt);
        let m = pkt.msg;
        let t = m->AppendEntries_term;
        let tl = ds.term_log[t];
        let prev = m->AppendEntries_prev_index;
        let has_e = m->AppendEntries_has_entry;
        let et = m->AppendEntries_entry_term;
        let val = m->AppendEntries_value;
        let ch = m->AppendEntries_entry_change;
        if !prev_log_ok(s, prev, m->AppendEntries_prev_term) {
            // [S4] prev < commit_index: the committed prefix matches the leader's log
            lemma_prev_below_commit_ok(ds, s, t, prev, m->AppendEntries_prev_term);
        }
        assert(prev_log_ok(s, prev, m->AppendEntries_prev_term));
        lemma_prev_agrees(ds, s.log, t, prev, m->AppendEntries_prev_term);
        assert(s_.log == ae_log_after(s, prev, et, val, ch, has_e));
        let e = LLogEntry { term: et, value: val, change: ch };
        if !has_e {
            assert(s_.log == s.log);
        } else if prev == s.log.len() {
            assert(s_.log == s.log.push(e));
            assert(tl[prev] == e);
            assert(prefix_eq(s_.log, tl, prev + 1));
            lemma_lfl_extend(ds, s_.log, t, prev, e);
        } else if s.log[prev].term == et {
            assert(s_.log == s.log);
            assert(prefix_eq(s.log, ds.term_log[et], prev + 1));
            assert(prefix_eq(tl, ds.term_log[et], prev + 1));
            lemma_prefix_eq_sym(tl, ds.term_log[et], prev + 1);
            lemma_prefix_eq_trans(s.log, ds.term_log[et], tl, prev + 1);
        } else {
            assert(truncate_ok(s, prev, et, has_e));
            assert(prev >= s.commit_index);
            assert(s_.log == s.log.take(prev).push(e));
            assert(s_.log.len() == prev + 1);
            assert forall |k: int| #![trigger s_.log[k]] 0 <= k < prev implies s_.log[k] == s.log[k] by {
                assert(s.log.take(prev)[k] == s.log[k]);
            }
            assert(s_.log[prev] == e);
            assert(prefix_eq(s_.log, tl, prev + 1));
            lemma_lfl_extend(ds, s_.log, t, prev, e);
        }
        if t > s.current_term {
            assert(step_down_if_needed(s, t).has_voted == false);
        } else {
            assert(step_down_if_needed(s, t) == s);
        }
        // [S6] the accepted prefix and the commit range ([S8 split, 2026-10-05]: its
        // own lemma, for the rolling release's limit)
        lemma_accept_any_accepted(ds, s, s_, c, pkt, sent);
    }

    /// [S6] The accepted prefix after an accept, from the log facts: the payload's
    /// end, or the old prefix when that is longer (then the payload sits inside it
    /// and the log is unchanged); the commit index moves within the range.
    proof fn lemma_accept_any_accepted(
        ds: RaftDistributedState, s: LState, s_: LState, c: LConstants, pkt: LRaftPacket, sent: Seq<LRaftMessage>,
    )
        requires
            AppendEntriesFromTermLog(ds),
            0 <= s.accepted <= s.log.len(),
            s.accepted > 0 ==> ds.term_log.dom().contains(s.current_term) && prefix_eq(s.log, ds.term_log[s.current_term], s.accepted),
            ds.network.contains(pkt),
            pkt.msg is AppendEntries,
            ({
                let m = pkt.msg;
                LFollowerAppendEntries(s, s_, c, m->AppendEntries_term, m->AppendEntries_leader, m->AppendEntries_prev_index, m->AppendEntries_prev_term, m->AppendEntries_entry_term, m->AppendEntries_value, m->AppendEntries_entry_change, m->AppendEntries_has_entry, m->AppendEntries_leader_commit, sent)
            }),
            ({
                let m = pkt.msg;
                let t = m->AppendEntries_term;
                let prev = m->AppendEntries_prev_index;
                let last_new = prev + ae_entry_count(m->AppendEntries_has_entry);
                &&& 0 <= prev <= s.log.len()
                &&& ds.term_log.dom().contains(t)
                &&& prefix_eq(s_.log, ds.term_log[t], last_new)
                &&& s_.log.len() >= last_new
                &&& (!m->AppendEntries_has_entry ==> s_.log == s.log)
                &&& (m->AppendEntries_has_entry && prev < s.log.len() && s.log[prev].term == m->AppendEntries_entry_term ==> s_.log == s.log)
            }),
        ensures
            ({
                let m = pkt.msg;
                let t = m->AppendEntries_term;
                let prev = m->AppendEntries_prev_index;
                let last_new = prev + ae_entry_count(m->AppendEntries_has_entry);
                &&& s_.accepted == ae_accepted_after(s, t, last_new)
                &&& 0 <= s_.accepted <= s_.log.len()
                &&& prefix_eq(s_.log, ds.term_log[t], s_.accepted)
                &&& follower_commit_ok(s, s_.commit_index, m->AppendEntries_leader_commit, commit_reach(c.conf_eager, m->AppendEntries_has_entry, m->AppendEntries_entry_change, last_new), s_.accepted)   // [S6']
            }),
    {
        lemma_ae_packet_facts(ds, pkt);
        let m = pkt.msg;
        let t = m->AppendEntries_term;
        let tl = ds.term_log[t];
        let prev = m->AppendEntries_prev_index;
        let has_e = m->AppendEntries_has_entry;
        let et = m->AppendEntries_entry_term;
        let last_new = prev + ae_entry_count(has_e);
        let a = accepted_after_step_down(s, t);
        assert(s_.accepted == ae_accepted_after(s, t, last_new));
        if last_new >= a {
            assert(s_.accepted == last_new);
            assert(prefix_eq(s_.log, tl, last_new));
        } else {
            assert(t == s.current_term);
            assert(s_.accepted == s.accepted);
            assert(s.accepted > last_new);
            assert(prefix_eq(s.log, tl, s.accepted));
            if has_e {
                assert(prev < s.accepted);
                assert(s.log[prev] == tl[prev]);
                assert(s.log[prev].term == et);
            }
            assert(s_.log == s.log);
        }
        assert(follower_commit_ok(s, s_.commit_index, m->AppendEntries_leader_commit, commit_reach(c.conf_eager, has_e, m->AppendEntries_entry_change, last_new), s_.accepted));
    }

    // =========================================================================
    // The step summary for the stepping server's log and term
    // =========================================================================

    /// How the stepping server's log changed: not at all, a leader append,
    /// or a follower accept (with accept_post).
    pub open spec fn log_change(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        &&& s_.current_term >= s.current_term
        &&& ({
            ||| (s_.log == s.log && !(st.kind is ClientRequest) && !(st.kind is ProposeConfChange) && !(st.kind is FollowerHeartbeat) && !(st.kind is FollowerAppend)
                 && !(st.kind is Restart))
            ||| (st.kind is ClientRequest && s.role is Leader && s_.role is Leader && s_.current_term == s.current_term
                 && s_.log == s.log.push(LLogEntry { term: s.current_term, value: st.kind->ClientRequest_value, change: LConfChange::NoChange })
                 && s_.commit_index == s.commit_index
                 && ds_.term_log == ds.term_log) // [S8] the term log is the published prefix: unchanged
            // [A9] a proposed membership change: one entry of the leader's term, like a command
            ||| (st.kind is ProposeConfChange && s.role is Leader && s_.role is Leader && s_.current_term == s.current_term
                 && s_.log == s.log.push(LLogEntry { term: s.current_term, value: 0int, change: st.kind->ProposeConfChange_change })
                 && s_.commit_index == s.commit_index
                 && ds_.term_log == ds.term_log) // [S8]
            ||| ((st.kind is FollowerHeartbeat || st.kind is FollowerAppend)
                 && kind_pkt(st.kind) is Some
                 && ds.network.contains(kind_pkt(st.kind).unwrap())
                 && kind_pkt(st.kind).unwrap().dst == st.server_id
                 && kind_pkt(st.kind).unwrap().msg is AppendEntries
                 && ds_.term_log == pre_published(ds, s).term_log // [S8] a leader's accept publishes its log
                 && accept_post(pre_published(ds, s), s, s_, c, kind_pkt(st.kind).unwrap().msg, st.sent, st.kind is FollowerHeartbeat))
            // [S3, RaftOR] a refused append that drops the suffix conflicting at prev:
            // the leader of the follower's own term disagrees there (a committed
            // prefix is never dropped)
            ||| (st.kind is RejectAppend && s_.log != s.log
                 && s.role is Follower && s_.role is Follower && s_.current_term == s.current_term
                 && kind_pkt(st.kind) is Some
                 && ds.network.contains(kind_pkt(st.kind).unwrap())
                 && kind_pkt(st.kind).unwrap().dst == st.server_id
                 && kind_pkt(st.kind).unwrap().msg is AppendEntries
                 && kind_pkt(st.kind).unwrap().msg->AppendEntries_term == s.current_term
                 && 1 <= kind_pkt(st.kind).unwrap().msg->AppendEntries_prev_index <= s.log.len()
                 && s.log[kind_pkt(st.kind).unwrap().msg->AppendEntries_prev_index - 1].term
                        != kind_pkt(st.kind).unwrap().msg->AppendEntries_prev_term
                 && kind_pkt(st.kind).unwrap().msg->AppendEntries_prev_index - 1 >= s.commit_index
                 && s_ == (LState { log: s.log.take(kind_pkt(st.kind).unwrap().msg->AppendEntries_prev_index - 1), durable_len: s_.durable_len,
                        // [S9] the cut may revert the active configuration
                        config: conf_after_cut(c, s, kind_pkt(st.kind).unwrap().msg->AppendEntries_prev_index - 1).0,
                        outgoing: conf_after_cut(c, s, kind_pkt(st.kind).unwrap().msg->AppendEntries_prev_index - 1).1,
                        conf_index: conf_after_cut(c, s, kind_pkt(st.kind).unwrap().msg->AppendEntries_prev_index - 1).2,
                        conf_committed: conf_committed_after_cut(c, s, kind_pkt(st.kind).unwrap().msg->AppendEntries_prev_index - 1),   // [S9 §4f]
                        ..s }))
            // [A10] an installed snapshot: the follower's log becomes the prefix the
            // packet carries (a committed prefix, SnapshotPrefixOk), committed whole
            ||| (st.kind is InstallSnapshot && s_.log != s.log
                 && s.role is Follower && s_.role is Follower && s_.current_term == s.current_term
                 && kind_pkt(st.kind) is Some
                 && ds.network.contains(kind_pkt(st.kind).unwrap())
                 && kind_pkt(st.kind).unwrap().dst == st.server_id
                 && kind_pkt(st.kind).unwrap().msg == LRaftMessage::Snapshot {
                        term: s.current_term, index: s_.log.len() as int,
                        snap_term: st.kind->InstallSnapshot_snap_term, prefix: s_.log }
                 && s_.commit_index == s_.log.len()
                 && s_ == (LState { log: s_.log, commit_index: s_.commit_index, config: s_.config,
                        outgoing: s_.outgoing, conf_index: s_.conf_index, conf_committed: s_.conf_committed, accepted: s_.accepted, durable_len: s_.durable_len, ..s }))
            // [S8-2, RaftOR] a restart: the durable prefix of the log, the saved committed
            // index (within it, at most the old one); a resumed leader keeps its commit
            ||| (st.kind is Restart
                 && s_.log == s.log.take(s.durable_len)
                 && 0 <= s.durable_len <= s.log.len()
                 && s_.current_term == s.current_term
                 && 0 <= s_.commit_index <= s.commit_index
                 && s_.commit_index <= s.durable_len
                 && s_.durable_len == s.durable_len
                 && (s_.role is Leader ==> s.role is Leader && s_.commit_index == s.commit_index
                        && s.sent_len <= s.durable_len && s_.sent_len == s.sent_len)
                 && (!(s_.role is Leader) ==> s_.role is Follower && s_.sent_len == 0))
        })
    }

    /// The three kinds that touch the log, one lemma each (split so that no
    /// single query carries the whole kind match: a cliff on rolling Verus).
    proof fn lemma_log_change_client_request(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            LeadersOwnTermLogs(ds), // [S8]
            st.kind is ClientRequest || st.kind is ProposeConfChange,
        ensures
            log_change(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        lemma_lnext_term_monotone(s, s_, c);
        lemma_leader_frame(ds, ds_, st);
        // [S8] the term log is the published prefix: an append leaves it where it was
        let t = s_.current_term;
        assert(ds.server_states[st.server_id] == s);
        assert(ds.term_log.dom().contains(t));
        let tl = ds.term_log[t];
        assert(prefix_eq(s.log, tl, tl.len() as int));
        assert(s.commit_index <= tl.len());
        let n = published_len(ds, s_, st.sent);
        assert(st.sent.len() == 0 && sent_end(st.sent) == 0);
        assert(s_.commit_index == s.commit_index);
        assert(n == tl.len());
        assert(prefix_eq(s_.log, s.log, s.log.len() as int));
        assert(s_.log.take(n) =~= tl) by {
            assert forall |k: int| #![trigger s_.log[k]] #![trigger tl[k]] 0 <= k < n implies s_.log[k] == tl[k] by {
                assert(s_.log[k] == s.log[k]);
            }
        }
        assert(ds_.term_log == ds.term_log.insert(t, tl));
        assert(ds_.term_log =~= ds.term_log);
    }

    proof fn lemma_log_change_accept(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            AppendEntriesFromTermLog(ds),
            ServerLogsFromLeaders(ds),
            ServerCommitPrefix(ds),
            CommitIndexBounded(ds),
            CommitLogOk(ds), // [S4]
            LeaderCompletenessGhost(ds), // [S4]
            AcceptedAgrees(ds), // [S6]
            LeadersOwnTermLogs(ds), // [S8]
            st.kind is FollowerHeartbeat || st.kind is FollowerAppend,
        ensures
            log_change(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_lnext_term_monotone(s, s_, c);
        assert(ds.server_states[sid] == s);
        assert(0 <= s.accepted <= s.log.len()); // [S6] AcceptedAgrees
        assert(0 <= s.commit_index <= s.log.len());
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index)); // [S4] from ServerCommitPrefix
        let pkt = kind_pkt(st.kind).unwrap();
        // [S8] a leader accepting a higher term's append leaves its term: its term log
        // first takes its whole log (the ghost step publishes it), and the accept is
        // read against those records
        let dsP = pre_published(ds, s);
        if s.role is Leader {
            lemma_publish_invariants(ds, sid);
            assert(!(s_.role is Leader));
            assert(ds_.term_log == ds.term_log.insert(s.current_term, s.log));
        } else {
            assert(dsP == ds);
            assert(log_from_leaders(ds, s.log));
            assert(ds_.term_log == ds.term_log);
        }
        assert(dsP.network == ds.network && dsP.commit_log == ds.commit_log && dsP.term_commit == ds.term_commit);
        assert(ds_.term_log == dsP.term_log);
        if st.kind is FollowerHeartbeat {
            lemma_accept_heartbeat(dsP, s, s_, c, pkt, st.sent);
        } else {
            lemma_accept_any(dsP, s, s_, c, pkt, st.sent);
        }
    }

    /// [S8, RaftOR] The records with a leader's whole log published into its term log
    /// (`pre_published`) satisfy the invariants the accept lemmas read: the term log
    /// grew by the leader's own entries, which are of its term and follow its
    /// published prefix (term_log_extension.rs).
    pub proof fn lemma_publish_invariants(ds: RaftDistributedState, sid: int)
        requires
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            ServerLogsFromLeaders(ds),
            AppendEntriesFromTermLog(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            AcceptedAgrees(ds),
            0 <= sid < ds.num_servers,
            ds.server_states[sid].role is Leader,
        ensures
            ({
                let s = ds.server_states[sid];
                let dsP = pre_published(ds, s);
                &&& dsP == ext_state(ds, s.current_term, s.log)
                &&& ext_pre(ds, s.current_term, s.log)
                &&& term_logs_extend(ds, dsP)
                &&& TermLogsWellFormed(dsP)
                &&& AppendEntriesFromTermLog(dsP)
                &&& CommitLogOk(dsP)
                &&& LeaderCompletenessGhost(dsP)
                &&& log_from_leaders(dsP, s.log)
                &&& dsP.term_log.dom().contains(s.current_term)
                &&& prefix_eq(s.log, dsP.term_log[s.current_term], s.accepted)
            }),
    {
        let s = ds.server_states[sid];
        let t0 = s.current_term;
        let dsP = pre_published(ds, s);
        assert(ds.term_log.dom().contains(t0) && ds.term_leader[t0] == sid);
        assert(prefix_eq(s.log, ds.term_log[t0], ds.term_log[t0].len() as int));
        assert(ext_pre(ds, t0, s.log));
        assert(dsP == ext_state(ds, t0, s.log));
        lemma_ext_extend(ds, t0, s.log);
        lemma_ext_term_logs_well_formed(ds, t0, s.log);
        lemma_ext_append_entries_from_term_log(ds, t0, s.log);
        lemma_ext_commit_log_ok(ds, t0, s.log);
        lemma_ext_leader_completeness(ds, t0, s.log);
        // the leader's whole log is its term log now
        assert(dsP.term_log[t0] == s.log);
        assert(TermLogsWellFormed(dsP));
        assert(log_from_leaders(dsP, dsP.term_log[t0]));
        assert(0 <= s.accepted <= s.log.len());
        assert(prefix_eq(s.log, s.log, s.accepted));
    }

    proof fn lemma_log_change_other(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            !(st.kind is ClientRequest),
            !(st.kind is ProposeConfChange),
            !(st.kind is FollowerHeartbeat),
            !(st.kind is FollowerAppend),
            st.kind is InstallSnapshot ==> stale_install(ds, ds_, st),   // [S11] only a stale refusal
            !(st.kind is RejectAppend),
            !(st.kind is Restart), // [S8-2]
        ensures
            log_change(ds, ds_, st),
    {
        reveal(stale_install);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        lemma_lnext_term_monotone(s, s_, c);
        assert(s_.log == s.log) by {
            match st.kind {
                StepKind::LoadConfig => {},
                StepKind::ApplyConfChange { .. } => {},
                StepKind::Timeout => {},
                StepKind::SendAppend { .. } => {},
                StepKind::AdvanceCommit { .. } => {},
                StepKind::BecomeLeader => {},
                StepKind::StepAside => {},
                StepKind::StepDown { .. } => {},
                StepKind::GrantVote { .. } => {},
                StepKind::RejectVote { .. } => {},
                StepKind::LearnCommit { .. } => {},
                StepKind::ReceiveVoteGranted { .. } => {},
                StepKind::StaleAppend { .. } => {},
                StepKind::HandleAppendResponse { .. } => {},
                StepKind::HandleAppendReject { .. } => {},
                StepKind::ShareCommit { .. } => {},
                StepKind::ReadRequest { .. } => {},
                StepKind::ReadRecvAck { .. } => {},
                StepKind::ReadAnswer { .. } => {},
                StepKind::TakeReadAnswer { .. } => {}, // [A13] no change
                StepKind::SendSnapshot { .. } => {},
                StepKind::Flush { .. } => {}, // [S8]
                StepKind::InstallSnapshot { .. } => { reveal(stale_install); assert(s_ == s); }, // [S11] a stale refusal
                _ => { assert(false); },
            }
        }
    }

    /// [S8-2, RaftOR] A restart: the durable prefix of the log, the saved committed index.
    proof fn lemma_log_change_restart(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            st.kind is Restart,
        ensures
            log_change(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(LRestart(s, s_, c, st.kind->Restart_resume, st.kind->Restart_new_commit, st.kind->Restart_new_applied, st.sent));
    }

    /// [S3, RaftOR] A refusal: the log is unchanged, or truncated at the conflicting prev.
    proof fn lemma_log_change_reject(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            st.kind is RejectAppend,
        ensures
            log_change(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        lemma_lnext_term_monotone(s, s_, c);
        let pkt = kind_pkt(st.kind).unwrap();
        assert(kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent));
        if s_.log == s.log {
        } else {
            assert(reject_truncates_ok(s, s_, pkt.msg->AppendEntries_term, pkt.msg->AppendEntries_prev_index, pkt.msg->AppendEntries_prev_term));
        }
    }

    /// [S3, RaftOR] What a truncating refusal did, read off `log_change`: the stepping
    /// server kept the prefix below the conflicting `prev`, everything else as it was.
    pub proof fn lemma_reject_truncation_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            log_change(ds, ds_, st),
            st.kind is RejectAppend,
            ds_.server_states[st.server_id].log != st_s(ds, st).log,
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let pkt = kind_pkt(st.kind).unwrap();
            let m = pkt.msg;
            let k = m->AppendEntries_prev_index - 1;
            &&& kind_pkt(st.kind) is Some
            &&& ds.network.contains(pkt)
            &&& m is AppendEntries
            &&& m->AppendEntries_term == s.current_term
            &&& 0 <= k < s.log.len()
            &&& s.log[k].term != m->AppendEntries_prev_term
            &&& k >= s.commit_index
            &&& s_ == (LState { log: s.log.take(k), durable_len: s_.durable_len,
                    config: conf_after_cut(st_c(ds, st), s, k).0, outgoing: conf_after_cut(st_c(ds, st), s, k).1,
                    conf_index: conf_after_cut(st_c(ds, st), s, k).2,
                    conf_committed: conf_committed_after_cut(st_c(ds, st), s, k),   // [S9 §4f]
                    ..s })   // [S9] the cut may revert the configuration
            &&& s_.log.len() == k
            &&& forall |j: int| #![trigger s_.log[j]] 0 <= j < s_.log.len() ==> s_.log[j] == s.log[j]
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let m = kind_pkt(st.kind).unwrap().msg;
        let k = m->AppendEntries_prev_index - 1;
        let cc = conf_after_cut(st_c(ds, st), s, k);
        assert(s_ == (LState { log: s.log.take(k), durable_len: s_.durable_len, config: cc.0, outgoing: cc.1, conf_index: cc.2,
            conf_committed: conf_committed_after_cut(st_c(ds, st), s, k), ..s }));
        assert forall |j: int| #![trigger s_.log[j]] 0 <= j < s_.log.len() implies s_.log[j] == s.log[j] by {
            assert(s_.log[j] == s.log.take(k)[j]);
        }
    }

    /// [A10] An install: the log is the packet's prefix, or (not installed) unchanged.
    proof fn lemma_log_change_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            !stale_install(ds, ds_, st),   // [S11]
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            st.kind is InstallSnapshot,
        ensures
            log_change(ds, ds_, st),
    {
        reveal(stale_install);   // [S11] the install at the receiver's term
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        lemma_lnext_term_monotone(s, s_, c);
        let pkt = kind_pkt(st.kind).unwrap();
        let index = st.kind->InstallSnapshot_index;
        if s_.log == s.log {
        } else {
            assert(s_.log == st.kind->InstallSnapshot_prefix);
        }
    }

    pub proof fn lemma_log_change(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            AppendEntriesFromTermLog(ds),
            ServerLogsFromLeaders(ds),
            ServerCommitPrefix(ds),
            CommitIndexBounded(ds),
            CommitLogOk(ds), // [S4]
            LeaderCompletenessGhost(ds), // [S4]
            AcceptedAgrees(ds), // [S6]
            ResponsesAgree(ds), // [S8]
        ensures
            log_change(ds, ds_, st),
    {
        if st.kind is ClientRequest || st.kind is ProposeConfChange {
            lemma_log_change_client_request(ds, ds_, st);
        } else if st.kind is FollowerHeartbeat || st.kind is FollowerAppend {
            lemma_log_change_accept(ds, ds_, st);
        } else if st.kind is InstallSnapshot && !stale_install(ds, ds_, st) {
            lemma_log_change_install(ds, ds_, st);
        } else if st.kind is RejectAppend {
            lemma_log_change_reject(ds, ds_, st);
        } else if st.kind is Restart {
            lemma_log_change_restart(ds, ds_, st); // [S8-2]
        } else {
            lemma_log_change_other(ds, ds_, st);
        }
    }

    /// Everything the invariant inductions need about a step, precomputed
    /// once (so no induction carries the whole invariant bundle in context).
    pub open spec fn step_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        &&& step_ok(ds, ds_, st)
        &&& WellFormedRaftDistributed(ds)
        &&& others_unchanged(ds, ds_, st.server_id)
        &&& term_records_ext(ds, ds_, st)
        &&& commit_log_ext(ds, ds_, st)
        &&& advance_facts(ds, ds_, st)
        &&& log_change(ds, ds_, st)
    }

    pub proof fn lemma_step_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), // [A9] lemma_no_second_election
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            MembershipInvariants(ds), // [A9]
            ServerCommitPrefix(ds), // [A9]
            ds_.num_servers == ds.num_servers,
            ds_.server_constants == ds.server_constants,
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            TermVotersOk(ds),
            CandidatesFrozen(ds),
            VotesGrantedAreServers(ds),
            VotersVotedForCandidate(ds),
            OneVotePerTermInNetwork(ds),
            VoteResponseIntegrity(ds),
            CandidateOrLeaderVotedForSelfId(ds),
            VoteLogsOk(ds),
            VotesAgree(ds),
            MatchIndexFromResponses(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            AppendEntriesFromTermLog(ds),
            ServerLogsFromLeaders(ds),
            ServerCommitPrefix(ds),
            CommitIndexBounded(ds),
            AcceptedAgrees(ds), // [S6]
            ResponsesAgree(ds), // [S8]
        ensures step_facts(ds, ds_, st)
    {
        lemma_term_records_extend(ds, ds_, st);
        lemma_commit_log_extends(ds, ds_, st);
        if st.kind is AdvanceCommit { lemma_advance_commit_facts(ds, ds_, st); }
        lemma_log_change(ds, ds_, st);
    }
}

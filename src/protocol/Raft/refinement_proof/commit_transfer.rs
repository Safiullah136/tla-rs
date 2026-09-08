// The commit-transfer lemma: the Raft paper's Leader Completeness argument,
// as a term induction over the history variables (round-3 hardening,
// docs/ghost-log/spec-hardening-r3.md §2).
//
//   If term t's log is replicated up to n_ on a quorum q, and its entry at
//   n_ - 1 has term t (the commit guard), then the log of EVERY later term
//   u > t agrees with term_log[t] on the first n_ entries.
//
// Proof sketch (decreases u): q meets u's election quorum in some w. w's
// vote log (its log when it voted at u, before u had a leader) agreed with
// term_log[t] up to n_ unless a leader of an intermediate term t2 in (t, u)
// truncated it -- but term_log[t2] would then CONFLICT with term_log[t]
// below n_, contradicting the induction hypothesis for t2. So w's vote log
// carried term_log[t]'s prefix; u's leader was at least as up to date as w,
// and its last entry has a term tx with t <= tx < u; by the induction
// hypothesis for tx (or directly when tx == t) the leader's election log
// carries the prefix too, and term_log[u] extends that election log.

use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use crate::protocol::Raft::refinement_proof::log_invariants::*;
use crate::common::collections::sets::*;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*, set_lib::*};

verus! {

    /// Prefix agreement composes: a ~ b on n and b ~ c on n gives a ~ c on n.
    pub proof fn lemma_prefix_eq_trans(a: Seq<LLogEntry>, b: Seq<LLogEntry>, c: Seq<LLogEntry>, n: int)
        requires prefix_eq(a, b, n), prefix_eq(b, c, n),
        ensures prefix_eq(a, c, n),
    {
        assert forall |k: int| #![trigger a[k]] #![trigger c[k]] 0 <= k < n implies a[k] == c[k] by {
            assert(a[k] == b[k]);
            assert(b[k] == c[k]);
        }
    }

    pub proof fn lemma_prefix_eq_sym(a: Seq<LLogEntry>, b: Seq<LLogEntry>, n: int)
        requires prefix_eq(a, b, n),
        ensures prefix_eq(b, a, n),
    {
    }

    /// A shorter prefix agreement follows from a longer one.
    pub proof fn lemma_prefix_eq_shrink(a: Seq<LLogEntry>, b: Seq<LLogEntry>, n: int, m: int)
        requires prefix_eq(a, b, n), 0 <= m <= n,
        ensures prefix_eq(a, b, m),
    {
    }

    /// The two quorums of a term record -- a commit quorum and the election
    /// voters -- meet.
    pub proof fn lemma_quorums_meet(ds: RaftDistributedState, q: Set<int>, vs: Set<int>)
        requires
            WellFormedRaftDistributed(ds),
            q.len() >= ds.num_servers / 2 + 1,
            vs.len() >= ds.num_servers / 2 + 1,
            forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers,
            forall |w: int| #[trigger] vs.contains(w) ==> 0 <= w < ds.num_servers,
        ensures
            exists |w: int| q.contains(w) && vs.contains(w),
    {
        let universe = Set::<int>::range(0, ds.num_servers);
        vstd::set_lib::range_set_properties::<int>(0, ds.num_servers);
        assert(universe.len() == ds.num_servers);
        assert(q.subset_of(universe)) by {
            assert forall |w: int| q.contains(w) implies universe.contains(w) by {}
        }
        assert(vs.subset_of(universe)) by {
            assert forall |w: int| vs.contains(w) implies universe.contains(w) by {}
        }
        lemma_quorum_intersection(q, vs, universe);
    }

    /// From `agrees_or_conflicted` at m, the prefix agreement at n_ <= m holds
    /// once every candidate conflicting term has been refuted.
    pub proof fn lemma_agree_at(
        ds: RaftDistributedState, log: Seq<LLogEntry>, t: int, m: int, bound: int, strict: bool, n_: int,
    )
        requires
            agrees_or_conflicted(ds, log, t, m, bound, strict),
            0 <= n_ <= m,
            forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && t < t2 && (if strict { t2 < bound } else { t2 <= bound })
                ==> !conflict_below(ds, t, t2, n_),
        ensures
            prefix_eq(log, ds.term_log[t], n_),
    {
        assert(prefix_eq(log, ds.term_log[t], n_)
            || exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && t < t2
                && (if strict { t2 < bound } else { t2 <= bound })
                && conflict_below(ds, t, t2, n_));
    }

    /// Two logs from leaders that agree on a prefix cannot conflict there.
    pub proof fn lemma_prefix_eq_no_conflict(ds: RaftDistributedState, t: int, t2: int, n_: int)
        requires
            prefix_eq(ds.term_log[t2], ds.term_log[t], n_),
        ensures
            !conflict_below(ds, t, t2, n_),
    {
        if conflict_below(ds, t, t2, n_) {
            let j = choose |j: int| #![trigger ds.term_log[t2][j], ds.term_log[t][j]]
                0 <= j < n_
                && j < ds.term_log[t2].len()
                && j < ds.term_log[t].len()
                && ds.term_log[t2][j].term != ds.term_log[t][j].term;
            assert(ds.term_log[t2][j] == ds.term_log[t][j]);
        }
    }

    /// The commit-transfer lemma (see the file header).
    pub proof fn lemma_commit_transfer(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, u: int,
    )
        requires
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            TermVotersOk(ds),
            VoteLogsOk(ds),
            VotesAgree(ds),
            ds.term_log.dom().contains(t),
            ds.term_log.dom().contains(u),
            t < u,
            0 <= n_ <= ds.term_log[t].len(),
            n_ > 0 ==> ds.term_log[t][n_ - 1].term == t,
            q.len() >= ds.num_servers / 2 + 1,
            forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, n_, w),
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
        decreases u,
    {
        if n_ == 0 {
            return;
        }
        let tl = ds.term_log[t];
        let l_u = ds.term_leader[u];
        let vs = ds.term_voters[u];

        // Every intermediate term's log carries the prefix (induction).
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t < t2 && t2 < u
            implies !conflict_below(ds, t, t2, n_) by
        {
            lemma_commit_transfer(ds, t, n_, q, t2);
            lemma_prefix_eq_no_conflict(ds, t, t2, n_);
        }

        // A voter of u that also replicated t's prefix.
        assert(forall |w: int| #[trigger] vs.contains(w) ==> 0 <= w < ds.num_servers);
        lemma_quorums_meet(ds, q, vs);
        let w = choose |w: int| q.contains(w) && vs.contains(w);
        let v_log = ds.vote_log[(w, u)];
        assert(ds.pre_election_votes.contains((w, u)));

        // w's vote log carries term_log[t]'s first n_ entries.
        assert(prefix_eq(v_log, tl, n_)) by {
            if w == ds.term_leader[t] {
                assert(agrees_or_conflicted(ds, v_log, t, tl.len() as int, u, true));
                lemma_agree_at(ds, v_log, t, tl.len() as int, u, true, n_);
            } else {
                assert(replicated(ds, t, n_, w));
                let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= n_ && success_response(ds, t, m, w);
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower }
                    &&& success && term == t && follower == w && match_index == m
                };
                assert(agrees_or_conflicted(ds, v_log, t, m, u, true));
                lemma_agree_at(ds, v_log, t, m, u, true, n_);
            }
        }

        // The election log of u is at least as up to date as w's vote log.
        let e_log = ds.vote_log[(l_u, u)];
        let lt = last_term(e_log);
        let li = e_log.len() as int;
        assert(log_up_to_date_seq(v_log, lt, li));
        assert(prefix_eq(ds.term_log[u], e_log, li));

        // v_log's last term is at least t (its entry n_-1 has term t; monotone).
        assert(v_log[n_ - 1].term == t);
        assert(terms_monotone(v_log));
        assert(v_log.len() >= n_ > 0);
        assert(last_term(v_log) >= t) by {
            assert(v_log[n_ - 1].term <= v_log[v_log.len() - 1].term);
        }
        assert(lt >= t);
        assert(li > 0);
        let tx = e_log[li - 1].term;
        assert(tx == lt);
        assert(log_from_leaders(ds, e_log));
        assert(ds.term_log.dom().contains(tx));
        assert(prefix_eq(e_log, ds.term_log[tx], li));

        assert(prefix_eq(e_log, tl, n_)) by {
            if tx == t {
                // e_log agrees with term_log[t] on li >= n_ entries.
                assert(lt == last_term(v_log));
                assert(li >= v_log.len() >= n_);
                lemma_prefix_eq_shrink(e_log, tl, li, n_);
            } else {
                assert(t < tx);
                assert(tx < u);
                lemma_commit_transfer(ds, t, n_, q, tx);
                assert(prefix_eq(ds.term_log[tx], tl, n_));
                // li - 1 >= n_: term_log[tx]'s first n_ entries have terms <= t < tx.
                assert(li - 1 >= n_) by {
                    if li - 1 < n_ {
                        assert(ds.term_log[tx][li - 1] == tl[li - 1]);
                        assert(tl[li - 1].term <= t);
                        assert(ds.term_log[tx][li - 1] == e_log[li - 1]);
                    }
                }
                lemma_prefix_eq_shrink(e_log, ds.term_log[tx], li, n_);
                lemma_prefix_eq_trans(e_log, ds.term_log[tx], tl, n_);
            }
        }
        lemma_prefix_eq_shrink(ds.term_log[u], e_log, li, n_);
        lemma_prefix_eq_trans(ds.term_log[u], e_log, tl, n_);
    }
}

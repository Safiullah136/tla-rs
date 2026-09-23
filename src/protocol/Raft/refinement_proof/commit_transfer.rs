// The commit-transfer lemma: the Raft paper's Leader Completeness argument,
// as a term induction over the history variables (round-3 hardening,
// docs/ghost-log/spec/raft-spec.md §4).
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
use crate::protocol::Raft::refinement_proof::membership_invariants::*;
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

    /// [A9] Two chain points are adjacent: equal, or one configuration entry
    /// apart (at most one configuration entry of `commit_log` lies in the
    /// interval between them).
    pub open spec fn chain_adjacent(ds: RaftDistributedState, k1: int, k2: int) -> bool {
        let lo = if k1 <= k2 { k1 } else { k2 };
        let hi = if k1 <= k2 { k2 } else { k1 };
        forall |j1: int, j2: int| #![trigger is_conf_entry(ds.commit_log, j1), is_conf_entry(ds.commit_log, j2)]
            lo < j1 < j2 <= hi ==> !(is_conf_entry(ds.commit_log, j1) && is_conf_entry(ds.commit_log, j2))
    }

    /// Adjacent chain points differ by at most one server.
    pub proof fn lemma_chain_adjacent_configs(ds: RaftDistributedState, k1: int, k2: int)
        requires
            0 <= k1 <= k2 <= ds.commit_log.len(),
            chain_adjacent(ds, k1, k2),
        ensures
            chain(ds, k2) == chain(ds, k1)
                || (exists |x: int| chain(ds, k2) == chain(ds, k1).insert(x))
                || (exists |x: int| chain(ds, k2) == chain(ds, k1).remove(x)),
    {
        if exists |j: int| k1 < j <= k2 && #[trigger] is_conf_entry(ds.commit_log, j) {
            let j = choose |j: int| k1 < j <= k2 && #[trigger] is_conf_entry(ds.commit_log, j);
            // j is the only configuration entry in (k1, k2]
            assert forall |j2: int| #![trigger is_conf_entry(ds.commit_log, j2)] k1 < j2 <= k2 && j2 != j implies !is_conf_entry(ds.commit_log, j2) by {
                if is_conf_entry(ds.commit_log, j2) {
                    if j < j2 { assert(!(is_conf_entry(ds.commit_log, j) && is_conf_entry(ds.commit_log, j2))); }
                    else { assert(!(is_conf_entry(ds.commit_log, j2) && is_conf_entry(ds.commit_log, j))); }
                }
            }
            lemma_chain_step(ds, k1, j);
            lemma_fold_config_flat(init_config_of(ds), ds.commit_log, j, k2);
        } else {
            lemma_fold_config_flat(init_config_of(ds), ds.commit_log, k1, k2);
        }
    }

    /// The commit-transfer lemma (see the file header). [A9] `q` is a majority
    /// of the chain point `kq` the committing leader had applied, and the lag
    /// facts of that leader hold for the committed prefix; the election of `u`
    /// was decided under `term_config[u]` (TermConfigOk). When the two chain
    /// points are adjacent the two majorities meet and the static argument
    /// applies; otherwise the chain itself yields the prefix or a contradiction
    /// (docs/ghost-log/spec/raft-spec.md section 7.3).
    pub proof fn lemma_commit_transfer(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int,
    )
        requires
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            TermVotersOk(ds),
            VoteLogsOk(ds),
            VotesAgree(ds),
            MembershipInvariants(ds),
            CommitLogOk(ds),
            ds.term_log.dom().contains(t),
            ds.term_log.dom().contains(u),
            t < u,
            0 <= n_ <= ds.term_log[t].len(),
            n_ > 0 ==> ds.term_log[t][n_ - 1].term == t,
            0 <= kq <= ds.commit_log.len(),
            kq <= n_,
            is_majority_of(q, chain(ds, kq)),
            forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, n_, w),
            // the lag at the commit: a configuration entry below another one at or
            // below n_ was applied
            forall |j1: int, j2: int| #![trigger is_conf_entry(ds.term_log[t], j1), is_conf_entry(ds.term_log[t], j2)]
                is_conf_entry(ds.term_log[t], j1) && is_conf_entry(ds.term_log[t], j2) && j1 < j2 <= n_ ==> kq >= j1,
            // the committing leader's log agrees with the committed prefix up to n_
            prefix_eq(ds.term_log[t], ds.commit_log, if n_ <= ds.commit_log.len() { n_ } else { ds.commit_log.len() as int }),
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
        decreases u, n_,
    {
        if n_ == 0 {
            return;
        }
        let tl = ds.term_log[t];
        let l_u = ds.term_leader[u];
        let vs = ds.term_voters[u];
        let ku = ds.term_conf_index[u];
        let cu = ds.term_config[u];
        let e_log = ds.vote_log[(l_u, u)];
        assert(cu == chain(ds, ku));
        assert(is_majority_of(vs.intersect(cu), cu));

        // Every intermediate term's log carries the prefix (induction).
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t < t2 && t2 < u
            implies !conflict_below(ds, t, t2, n_) by
        {
            lemma_commit_transfer(ds, t, n_, q, kq, t2);
            lemma_prefix_eq_no_conflict(ds, t, t2, n_);
        }

        if chain_adjacent(ds, kq, ku) {
            lemma_commit_transfer_adjacent(ds, t, n_, q, kq, u);
        } else if kq < ku {
            lemma_commit_transfer_ahead(ds, t, n_, q, kq, u);
        } else {
            lemma_commit_transfer_behind(ds, t, n_, q, kq, u);
        }
    }

    /// The commit point and the election point are adjacent: the two
    /// majorities meet, and the static argument applies.
    proof fn lemma_commit_transfer_adjacent(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int,
    )
        requires
            WellFormedRaftDistributed(ds), TermLogsWellFormed(ds), TermVotersOk(ds), VoteLogsOk(ds), VotesAgree(ds),
            MembershipInvariants(ds), CommitLogOk(ds),
            ds.term_log.dom().contains(t), ds.term_log.dom().contains(u), t < u,
            0 < n_ <= ds.term_log[t].len(),
            ds.term_log[t][n_ - 1].term == t,
            0 <= kq <= ds.commit_log.len(), kq <= n_,
            is_majority_of(q, chain(ds, kq)),
            forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, n_, w),
            forall |j1: int, j2: int| #![trigger is_conf_entry(ds.term_log[t], j1), is_conf_entry(ds.term_log[t], j2)]
                is_conf_entry(ds.term_log[t], j1) && is_conf_entry(ds.term_log[t], j2) && j1 < j2 <= n_ ==> kq >= j1,
            prefix_eq(ds.term_log[t], ds.commit_log, if n_ <= ds.commit_log.len() { n_ } else { ds.commit_log.len() as int }),
            forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && t < t2 && t2 < u ==> !conflict_below(ds, t, t2, n_),
            chain_adjacent(ds, kq, ds.term_conf_index[u]),
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
        decreases u, n_,
    {
        let vs = ds.term_voters[u];
        let ku = ds.term_conf_index[u];
        let cu = ds.term_config[u];
        assert(cu == chain(ds, ku));
        assert(is_majority_of(vs.intersect(cu), cu));
        assert(exists |w: int| q.contains(w) && vs.intersect(cu).contains(w)) by {
            if kq <= ku {
                lemma_chain_adjacent_configs(ds, kq, ku);
                lemma_adjacent_majorities_meet(chain(ds, kq), chain(ds, ku), q, vs.intersect(cu));
            } else {
                lemma_chain_adjacent_configs(ds, ku, kq);
                lemma_adjacent_majorities_meet(chain(ds, ku), chain(ds, kq), vs.intersect(cu), q);
            }
        }
        assert(exists |w: int| q.contains(w) && vs.contains(w));
        lemma_commit_transfer_via_voter(ds, t, n_, q, kq, u);
    }

    /// The election point is two or more configuration entries ahead of the
    /// commit point: the election log already holds the prefix, or the
    /// committing leader's lag is contradicted.
    proof fn lemma_commit_transfer_ahead(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int,
    )
        requires
            WellFormedRaftDistributed(ds), TermLogsWellFormed(ds), TermVotersOk(ds), VoteLogsOk(ds), VotesAgree(ds),
            MembershipInvariants(ds), CommitLogOk(ds),
            ds.term_log.dom().contains(t), ds.term_log.dom().contains(u), t < u,
            0 < n_ <= ds.term_log[t].len(),
            0 <= kq <= ds.commit_log.len(), kq <= n_,
            forall |j1: int, j2: int| #![trigger is_conf_entry(ds.term_log[t], j1), is_conf_entry(ds.term_log[t], j2)]
                is_conf_entry(ds.term_log[t], j1) && is_conf_entry(ds.term_log[t], j2) && j1 < j2 <= n_ ==> kq >= j1,
            prefix_eq(ds.term_log[t], ds.commit_log, if n_ <= ds.commit_log.len() { n_ } else { ds.commit_log.len() as int }),
            !chain_adjacent(ds, kq, ds.term_conf_index[u]),
            kq < ds.term_conf_index[u],
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
    {
        let tl = ds.term_log[t];
        let l_u = ds.term_leader[u];
        let ku = ds.term_conf_index[u];
        let e_log = ds.vote_log[(l_u, u)];
        assert(0 <= ku <= e_log.len());
        assert(prefix_eq(e_log, ds.commit_log, ku));
        assert(ku <= ds.commit_log.len());
        if n_ <= ku {
            assert(prefix_eq(tl, ds.commit_log, n_)) by {
                lemma_prefix_eq_shrink(tl, ds.commit_log, if n_ <= ds.commit_log.len() { n_ } else { ds.commit_log.len() as int }, n_);
            }
            lemma_prefix_eq_shrink(e_log, ds.commit_log, ku, n_);
            lemma_prefix_eq_sym(tl, ds.commit_log, n_);
            lemma_prefix_eq_trans(e_log, ds.commit_log, tl, n_);
            let li = e_log.len() as int;
            assert(prefix_eq(ds.term_log[u], e_log, li));
            lemma_prefix_eq_shrink(ds.term_log[u], e_log, li, n_);
            lemma_prefix_eq_trans(ds.term_log[u], e_log, tl, n_);
        } else {
            let (j1, j2) = choose |j1: int, j2: int| kq < j1 < j2 <= ku
                && #[trigger] is_conf_entry(ds.commit_log, j1) && #[trigger] is_conf_entry(ds.commit_log, j2);
            assert(prefix_eq(tl, ds.commit_log, ku)) by {
                lemma_prefix_eq_shrink(tl, ds.commit_log, if n_ <= ds.commit_log.len() { n_ } else { ds.commit_log.len() as int }, ku);
            }
            lemma_conf_entry_prefix(tl, ds.commit_log, ku, j1);
            lemma_conf_entry_prefix(tl, ds.commit_log, ku, j2);
            assert(is_conf_entry(tl, j1) && is_conf_entry(tl, j2));
            assert(kq >= j1);
            assert(false);
        }
    }

    /// The election point is two or more configuration entries behind the
    /// commit point: the election log would hold the next two configuration
    /// entries, against the candidate's lag.
    proof fn lemma_commit_transfer_behind(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int,
    )
        requires
            WellFormedRaftDistributed(ds), TermLogsWellFormed(ds), TermVotersOk(ds), VoteLogsOk(ds), VotesAgree(ds),
            MembershipInvariants(ds), CommitLogOk(ds),
            ds.term_log.dom().contains(t), ds.term_log.dom().contains(u), t < u,
            0 <= kq <= ds.commit_log.len(),
            !chain_adjacent(ds, kq, ds.term_conf_index[u]),
            kq >= ds.term_conf_index[u],
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
    {
        let l_u = ds.term_leader[u];
        let ku = ds.term_conf_index[u];
        let e_log = ds.vote_log[(l_u, u)];
        let (j1, j2) = choose |j1: int, j2: int| ku < j1 < j2 <= kq
            && #[trigger] is_conf_entry(ds.commit_log, j1) && #[trigger] is_conf_entry(ds.commit_log, j2);
        lemma_election_log_holds_conf_entry(ds, u, j1);
        lemma_election_log_holds_conf_entry(ds, u, j2);
        assert(is_conf_entry(e_log, j1) && is_conf_entry(e_log, j2));
        assert(conf_lag_log(e_log, ku));
        assert(ku >= j1);
        assert(false);
    }

    /// [A9] The static core of the transfer: some voter of `u` replicated the
    /// prefix; its vote log carries it, the election log is at least as up to
    /// date, and the leader's log extends the election log.
    proof fn lemma_commit_transfer_via_voter(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int,
    )
        requires
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            TermVotersOk(ds),
            VoteLogsOk(ds),
            VotesAgree(ds),
            MembershipInvariants(ds),
            CommitLogOk(ds),
            ds.term_log.dom().contains(t),
            ds.term_log.dom().contains(u),
            t < u,
            0 < n_ <= ds.term_log[t].len(),
            ds.term_log[t][n_ - 1].term == t,
            0 <= kq <= ds.commit_log.len(),
            kq <= n_,
            is_majority_of(q, chain(ds, kq)),
            forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, n_, w),
            forall |j1: int, j2: int| #![trigger is_conf_entry(ds.term_log[t], j1), is_conf_entry(ds.term_log[t], j2)]
                is_conf_entry(ds.term_log[t], j1) && is_conf_entry(ds.term_log[t], j2) && j1 < j2 <= n_ ==> kq >= j1,
            prefix_eq(ds.term_log[t], ds.commit_log, if n_ <= ds.commit_log.len() { n_ } else { ds.commit_log.len() as int }),
            forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && t < t2 && t2 < u ==> !conflict_below(ds, t, t2, n_),
            exists |w: int| q.contains(w) && ds.term_voters[u].contains(w),
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
        decreases u, n_,
    {
        let tl = ds.term_log[t];
        let l_u = ds.term_leader[u];
        let vs = ds.term_voters[u];
        // A voter of u that also replicated t's prefix.
        let w = choose |w: int| q.contains(w) && vs.contains(w);
        assert(q.contains(w) && vs.contains(w));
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
                lemma_commit_transfer(ds, t, n_, q, kq, tx);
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
    /// [A9] A committed configuration entry below the commit point of a term's
    /// election... (placeholder): the election log of `u` holds the committed
    /// configuration entry `j` when `j` lies between the election point and a
    /// commit point of an earlier term whose majority meets the election's.
    pub proof fn lemma_election_log_holds_conf_entry(ds: RaftDistributedState, u: int, j: int)
        requires
            WellFormedRaftDistributed(ds), TermLogsWellFormed(ds), TermVotersOk(ds), VoteLogsOk(ds), VotesAgree(ds),
            MembershipInvariants(ds), CommitLogOk(ds),
            ds.term_log.dom().contains(u),
            is_conf_entry(ds.commit_log, j),
            ds.term_conf_index[u] < j,
        ensures
            is_conf_entry(ds.vote_log[(ds.term_leader[u], u)], j),
    {
        assume(false); // TODO(A9-proof): the far case of the chain argument (certificates + term induction)
    }

}

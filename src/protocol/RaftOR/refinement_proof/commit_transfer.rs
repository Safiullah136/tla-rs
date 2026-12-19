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

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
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
            exists |w: int| #![auto] q.contains(w) && vs.contains(w),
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
            CommitLogLegal(ds),
            0 <= k1 <= k2 <= ds.commit_log.len(),
            chain_adjacent(ds, k1, k2),
        ensures phase_step(chain(ds, k1), chain_out(ds, k1), chain(ds, k2), chain_out(ds, k2)),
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

    /// [A9] The commit point `(kq, q)` of term `t` is recorded: the leader of
    /// `t` had committed up to `kq` (its own record, or the earlier term's
    /// that made its inherited commit) -- so every configuration entry up to
    /// `kq` is certified by a term at or below `t`.
    pub open spec fn commit_point_recorded(ds: RaftDistributedState, t: int, kq: int) -> bool {
        exists |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= t && kq <= ds.term_commit[tc]
    }

    /// The invariants the transfer lemmas read. Opaque: a lemma that only
    /// dispatches keeps them folded (their quantifiers over term logs and
    /// vote logs feed each other through log_from_leaders and prefix_eq).
    #[verifier::opaque]
    pub open spec fn transfer_inv(ds: RaftDistributedState) -> bool {
        &&& WellFormedRaftDistributed(ds)
        &&& TermLogsWellFormed(ds)
        &&& TermVotersOk(ds)
        &&& VoteLogsOk(ds)
        &&& VotesAgree(ds)
        &&& TermConfigOk(ds)
        &&& TermConfCertsOk(ds)
        // the commit records (the overlap of a commit event with commit_log is
        // derived from them inside the induction)
        &&& CommitQuorumsOk(ds)
        &&& TermCommitConfigOk(ds)
        &&& CommitLogOk(ds)
        &&& CommitLogLegal(ds)   // [S9] SetConfig's legality, for the chain steps
    }

    /// [S9] commit_log's legality, out of the folded bundle.
    pub proof fn lemma_commit_log_legal_of(ds: RaftDistributedState)
        requires transfer_inv(ds),
        ensures CommitLogLegal(ds),
    {
        reveal(transfer_inv);
    }

    /// The folded bundle from its conjuncts (so that callers with a large
    /// context need not reveal it).
    pub proof fn lemma_transfer_inv_of(ds: RaftDistributedState)
        requires
            WellFormedRaftDistributed(ds), TermLogsWellFormed(ds), TermVotersOk(ds), VoteLogsOk(ds), VotesAgree(ds),
            TermConfigOk(ds), TermConfCertsOk(ds), CommitQuorumsOk(ds), TermCommitConfigOk(ds), CommitLogOk(ds),
            CommitLogLegal(ds),
        ensures transfer_inv(ds),
    {
        reveal(transfer_inv);
    }

    /// The requires shared by the transfer lemmas: the invariants, the commit
    /// event `(t, n_, q, kq)`, and the later term `u`.
    pub open spec fn transfer_pre(ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int) -> bool {
        &&& !conf_eager_of(ds)   // [S9] the at-commit argument (A9); eager: commit_transfer_eager
        &&& voter_pre(ds, t, n_, q, u)
        &&& transfer_inv(ds)
        &&& ds.term_log.dom().contains(t)
        &&& ds.term_log.dom().contains(u)
        &&& t < u
        &&& 0 <= n_ <= ds.term_log[t].len()
        &&& (n_ > 0 ==> ds.term_log[t][n_ - 1].term == t)
        &&& 0 <= kq <= ds.commit_log.len()
        &&& (n_ > 0 ==> kq <= n_)
        &&& commit_point_recorded(ds, t, kq)
        &&& is_quorum_of(q, chain(ds, kq), chain_out(ds, kq))
        &&& (forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, n_, w))
        // the lag at the commit: a configuration entry below another one at or
        // below n_ was applied
        &&& conf_lag_upto(ds.term_log[t], kq, n_)
    }

    /// [S9] What the voter argument reads of a commit event `(t, n_, q)` and a later term `u`:
    /// either discipline's.
    pub open spec fn voter_pre(ds: RaftDistributedState, t: int, n_: int, q: Set<int>, u: int) -> bool {
        &&& transfer_inv(ds)
        &&& ds.term_log.dom().contains(t)
        &&& ds.term_log.dom().contains(u)
        &&& t < u
        &&& 0 <= n_ <= ds.term_log[t].len()
        &&& (n_ > 0 ==> ds.term_log[t][n_ - 1].term == t)
        &&& (forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, n_, w))
    }

    /// Every term strictly between t and u carries term_log[t]'s prefix.
    pub open spec fn intermediate_prefixes(ds: RaftDistributedState, t: int, n_: int, u: int) -> bool {
        forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t < t2 && t2 < u ==> prefix_eq(ds.term_log[t2], ds.term_log[t], n_)
    }

    /// The commit-transfer lemma (see the file header). [A9] `q` is a majority
    /// of the chain point `kq` the committing leader had applied, and the lag
    /// facts of that leader hold for the committed prefix; the election of `u`
    /// was decided under `term_config[u]` (TermConfigOk). When the two chain
    /// points are adjacent the two majorities meet and the static argument
    /// applies; when the election is ahead, its log holds the prefix or the
    /// leader's lag is contradicted; when the election is behind, the
    /// certificate of the second configuration entry past it meets its
    /// voters and its lag is contradicted
    /// (docs/ghost-log/spec/raft-spec.md section 7.3).
    pub proof fn lemma_commit_transfer(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int,
    )
        requires transfer_pre(ds, t, n_, q, kq, u),
        ensures prefix_eq(ds.term_log[u], ds.term_log[t], n_),
        decreases u, 3int,
    {
        if n_ == 0 {
            return;
        }
        let ku = ds.term_conf_index[u];

        // Every intermediate term's log carries the prefix (induction).
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t < t2 && t2 < u
            implies prefix_eq(ds.term_log[t2], ds.term_log[t], n_) by
        {
            lemma_term_nonneg(ds, t2);
            lemma_commit_transfer(ds, t, n_, q, kq, t2);
        }

        lemma_term_nonneg(ds, u);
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
            transfer_pre(ds, t, n_, q, kq, u),
            n_ > 0,
            intermediate_prefixes(ds, t, n_, u),
            chain_adjacent(ds, kq, ds.term_conf_index[u]),
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
        decreases u, 1int,
    {
        lemma_adjacent_quorum_meets_election(ds, q, kq, u);
        lemma_term_nonneg(ds, u);
        lemma_commit_transfer_via_voter(ds, t, n_, q, kq, u);
    }

    /// A majority of a chain point adjacent to the election point of `u`
    /// meets the voters of `u`.
    proof fn lemma_adjacent_quorum_meets_election(ds: RaftDistributedState, q: Set<int>, kq: int, u: int)
        requires !conf_eager_of(ds),
            transfer_inv(ds),
            ds.term_log.dom().contains(u),
            0 <= kq <= ds.commit_log.len(),
            is_quorum_of(q, chain(ds, kq), chain_out(ds, kq)),
            chain_adjacent(ds, kq, ds.term_conf_index[u]),
        ensures exists |w: int| #![auto] q.contains(w) && ds.term_voters[u].contains(w),
    {
        let vs = ds.term_voters[u];
        let ku = ds.term_conf_index[u];
        let cu = ds.term_config[u];
        let ou = ds.term_outgoing[u];
        let vq = term_voters_q(ds, u);
        reveal(transfer_inv);
        assert(term_config_rec(ds, u));
        assert(cu == chain(ds, ku) && ou == chain_out(ds, ku));
        assert(is_quorum_of(vq, cu, ou));
        assert(exists |w: int| #![auto] q.contains(w) && vq.contains(w)) by {
            if kq <= ku {
                lemma_chain_adjacent_configs(ds, kq, ku);
                lemma_adjacent_quorums_meet(chain(ds, kq), chain_out(ds, kq), chain(ds, ku), chain_out(ds, ku), q, vq);
            } else {
                lemma_chain_adjacent_configs(ds, ku, kq);
                lemma_adjacent_quorums_meet(chain(ds, ku), chain_out(ds, ku), chain(ds, kq), chain_out(ds, kq), vq, q);
            }
        }
        let w = choose |w: int| #![auto] q.contains(w) && vq.contains(w);
        assert(q.contains(w) && vs.contains(w));
    }

    /// The election point is two or more configuration entries ahead of the
    /// commit point: the election log already holds the prefix, or the
    /// committing leader's lag is contradicted.
    proof fn lemma_commit_transfer_ahead(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int,
    )
        requires
            transfer_pre(ds, t, n_, q, kq, u),
            n_ > 0,
            intermediate_prefixes(ds, t, n_, u),
            !chain_adjacent(ds, kq, ds.term_conf_index[u]),
            kq < ds.term_conf_index[u],
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
        decreases u, 2int,
    {
        let ku = ds.term_conf_index[u];
        let m = if n_ <= ku { n_ } else { ku };
        lemma_election_point_bounds(ds, u);
        lemma_overlap_from_election(ds, t, n_, u, m);
        reveal(transfer_inv);
        if n_ <= ku {
            lemma_election_log_covers_prefix(ds, t, n_, u);
        } else {
            lemma_commit_lag_contradiction(ds, t, n_, kq, u);
        }
    }

    /// [A9] The overlap of a commit event of `t` with the committed prefix,
    /// up to the election point of a later term `u` (and up to n_): the
    /// election point was committed by a term `t'` below `u`; `t'` is `t`
    /// itself, an earlier term (whose commit record transfers to `t` by the
    /// induction), or an intermediate term (which carries the prefix).
    proof fn lemma_overlap_from_election(ds: RaftDistributedState, t: int, n_: int, u: int, m: int)
        requires !conf_eager_of(ds),
            transfer_inv(ds),
            ds.term_log.dom().contains(t), ds.term_log.dom().contains(u), t < u,
            0 <= n_ <= ds.term_log[t].len(),
            intermediate_prefixes(ds, t, n_, u),
            0 <= m <= ds.term_conf_index[u], m <= n_,
        ensures prefix_eq(ds.term_log[t], ds.commit_log, m),
        decreases u, 1int,
    {
        let ku = ds.term_conf_index[u];
        if m == 0 {
            return;
        }
        lemma_election_point_bounds(ds, u);
        assert(ku > 0);
        lemma_election_commit_term(ds, u);
        let tp = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t2 < u && ku <= ds.term_commit[t2];
        lemma_commit_log_record(ds, tp);
        assert(prefix_eq(ds.term_log[tp], ds.commit_log, m)) by {
            lemma_prefix_eq_sym(ds.commit_log, ds.term_log[tp], ds.term_commit[tp]);
            lemma_prefix_eq_shrink(ds.term_log[tp], ds.commit_log, ds.term_commit[tp], m);
        }
        if tp == t {
        } else if tp < t {
            // the commit record of tp transfers to t
            let np = ds.term_commit[tp];
            let qp = ds.term_commit_quorum[tp];
            let kp = ds.term_commit_conf_index[tp];
            lemma_record_transfer_pre(ds, tp, t);
            lemma_commit_transfer(ds, tp, np, qp, kp, t);
            assert(prefix_eq(ds.term_log[t], ds.term_log[tp], np));
            lemma_prefix_eq_shrink(ds.term_log[t], ds.term_log[tp], np, m);
            lemma_prefix_eq_trans(ds.term_log[t], ds.term_log[tp], ds.commit_log, m);
        } else {
            // t < tp < u: tp carries t's prefix
            assert(t < tp && tp < u);
            assert(prefix_eq(ds.term_log[tp], ds.term_log[t], n_));
            lemma_prefix_eq_sym(ds.term_log[tp], ds.term_log[t], n_);
            lemma_prefix_eq_shrink(ds.term_log[t], ds.term_log[tp], n_, m);
            lemma_prefix_eq_trans(ds.term_log[t], ds.term_log[tp], ds.commit_log, m);
        }
    }

    /// commit_log agrees with a term's commit record (CommitLogOk, unfolded).
    pub proof fn lemma_commit_log_record(ds: RaftDistributedState, tp: int)
        requires transfer_inv(ds), ds.term_log.dom().contains(tp),
        ensures prefix_eq(ds.commit_log, ds.term_log[tp], ds.term_commit[tp]), ds.term_commit[tp] <= ds.commit_log.len(),
    {
        reveal(transfer_inv);
    }

    /// The commit records and the term logs' shape, unfolded from the bundle.
    pub proof fn lemma_transfer_inv_records(ds: RaftDistributedState)
        requires transfer_inv(ds),
        ensures TermCommitConfigOk(ds), CommitQuorumsOk(ds), TermLogsWellFormed(ds),
    {
        reveal(transfer_inv);
    }

    /// The commit record of `tp` is a commit event for a later term `t` (at commit).
    pub proof fn lemma_record_transfer_pre(ds: RaftDistributedState, tp: int, t: int)
        requires !conf_eager_of(ds), transfer_inv(ds), ds.term_log.dom().contains(tp), ds.term_log.dom().contains(t), tp < t,
            ds.term_commit[tp] > 0,
        ensures
            transfer_pre(ds, tp, ds.term_commit[tp], ds.term_commit_quorum[tp], ds.term_commit_conf_index[tp], t),
            t >= 0,
    {
        lemma_transfer_inv_records(ds);
        let np = ds.term_commit[tp];
        let qp = ds.term_commit_quorum[tp];
        let kp = ds.term_commit_conf_index[tp];
        assert(term_commit_config_rec(ds, tp));
        assert(forall |w: int| #[trigger] qp.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, tp, np, w));
        assert(commit_point_recorded(ds, tp, kp)) by {
            assert(ds.term_log.dom().contains(tp) && tp <= tp && kp <= ds.term_commit[tp]);
        }
    }

    /// The election log of `u` reaches the committed prefix up to n_.
    proof fn lemma_election_log_covers_prefix(ds: RaftDistributedState, t: int, n_: int, u: int)
        requires !conf_eager_of(ds),
            TermVotersOk(ds), TermConfigOk(ds),
            ds.term_log.dom().contains(t), ds.term_log.dom().contains(u),
            0 < n_ <= ds.term_conf_index[u],
            prefix_eq(ds.term_log[t], ds.commit_log, n_),
        ensures prefix_eq(ds.term_log[u], ds.term_log[t], n_),
    {
        let tl = ds.term_log[t];
        let ku = ds.term_conf_index[u];
        let e_log = ds.vote_log[(ds.term_leader[u], u)];
        assert(term_config_rec(ds, u));
        assert(prefix_eq(e_log, ds.commit_log, ku));
        assert(n_ <= ku <= ds.commit_log.len());
        lemma_prefix_eq_shrink(e_log, ds.commit_log, ku, n_);
        lemma_prefix_eq_sym(tl, ds.commit_log, n_);
        lemma_prefix_eq_trans(e_log, ds.commit_log, tl, n_);
        let li = e_log.len() as int;
        assert(prefix_eq(ds.term_log[u], e_log, li));
        lemma_prefix_eq_shrink(ds.term_log[u], e_log, li, n_);
        lemma_prefix_eq_trans(ds.term_log[u], e_log, tl, n_);
    }

    /// Two configuration entries of commit_log in (kq, ku], with ku < n_:
    /// both are in term_log[t] below n_, against the lag at kq.
    proof fn lemma_commit_lag_contradiction(ds: RaftDistributedState, t: int, n_: int, kq: int, u: int)
        requires !conf_eager_of(ds),
            TermConfigOk(ds),
            ds.term_log.dom().contains(t), ds.term_log.dom().contains(u),
            0 <= kq, ds.term_conf_index[u] < n_,
            !chain_adjacent(ds, kq, ds.term_conf_index[u]),
            kq < ds.term_conf_index[u],
            conf_lag_upto(ds.term_log[t], kq, n_),
            prefix_eq(ds.term_log[t], ds.commit_log, ds.term_conf_index[u]),
        ensures false,
    {
        let tl = ds.term_log[t];
        let ku = ds.term_conf_index[u];
        assert(term_config_rec(ds, u));
        assert(ku <= ds.commit_log.len());
        let (j1, j2) = choose |j1: int, j2: int| kq < j1 < j2 <= ku
            && #[trigger] is_conf_entry(ds.commit_log, j1) && #[trigger] is_conf_entry(ds.commit_log, j2);
        lemma_conf_entry_prefix(tl, ds.commit_log, ku, j1);
        lemma_conf_entry_prefix(tl, ds.commit_log, ku, j2);
        assert(is_conf_entry(tl, j1) && is_conf_entry(tl, j2));
        assert(kq >= j1);
    }

    /// A recorded term is non-negative (for the measures of the term induction).
    pub proof fn lemma_term_nonneg(ds: RaftDistributedState, t: int)
        requires transfer_inv(ds), ds.term_log.dom().contains(t),
        ensures t >= 0,
    {
        reveal(transfer_inv);
    }

    /// The first configuration entry of `log` past `lo` (up to `hi`).
    pub open spec fn first_conf_entry_after(log: Seq<LLogEntry>, lo: int, hi: int) -> int {
        choose |j: int| lo < j <= hi && #[trigger] is_conf_entry(log, j)
            && (forall |j2: int| lo < j2 < j ==> !(#[trigger] is_conf_entry(log, j2)))
    }

    pub proof fn lemma_first_conf_entry_after(log: Seq<LLogEntry>, lo: int, hi: int)
        requires
            lo < hi,
            exists |j: int| lo < j <= hi && #[trigger] is_conf_entry(log, j),
        ensures ({
            let j = first_conf_entry_after(log, lo, hi);
            &&& lo < j <= hi
            &&& is_conf_entry(log, j)
            &&& forall |j2: int| lo < j2 < j ==> !(#[trigger] is_conf_entry(log, j2))
        }),
    {
        lemma_least_conf_entry(log, lo, hi);
    }

    /// The first two configuration entries of commit_log past `lo`, when two
    /// lie in (lo, hi]: `first_conf_entry_after(lo)` and the first past it.
    pub proof fn lemma_first_two_conf_entries(ds: RaftDistributedState, lo: int, hi: int)
        requires
            lo < hi,
            exists |a: int, b: int| lo < a < b <= hi
                && #[trigger] is_conf_entry(ds.commit_log, a) && #[trigger] is_conf_entry(ds.commit_log, b),
        ensures ({
            let j1 = first_conf_entry_after(ds.commit_log, lo, hi);
            let j2 = first_conf_entry_after(ds.commit_log, j1, hi);
            &&& lo < j1 < j2 <= hi
            &&& is_conf_entry(ds.commit_log, j1) && is_conf_entry(ds.commit_log, j2)
            &&& (forall |j: int| lo < j < j1 ==> !(#[trigger] is_conf_entry(ds.commit_log, j)))
            &&& (forall |j: int| j1 < j < j2 ==> !(#[trigger] is_conf_entry(ds.commit_log, j)))
        }),
    {
        let (a, b) = choose |a: int, b: int| lo < a < b <= hi
            && #[trigger] is_conf_entry(ds.commit_log, a) && #[trigger] is_conf_entry(ds.commit_log, b);
        lemma_first_conf_entry_after(ds.commit_log, lo, hi);
        let j1 = first_conf_entry_after(ds.commit_log, lo, hi);
        assert(j1 <= a);
        assert(j1 < b <= hi && is_conf_entry(ds.commit_log, b));
        lemma_first_conf_entry_after(ds.commit_log, j1, hi);
    }

    /// The election point of a recorded term, when positive, was committed by
    /// an earlier term.
    pub proof fn lemma_election_commit_term(ds: RaftDistributedState, t: int)
        requires !conf_eager_of(ds), transfer_inv(ds), ds.term_log.dom().contains(t), ds.term_conf_index[t] > 0,
        ensures exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t2 < t && ds.term_conf_index[t] <= ds.term_commit[t2],
    {
        reveal(transfer_inv);
        assert(term_config_rec(ds, t));
    }

    /// The second configuration entry past an election point, within the
    /// commit record of a term, has a certificate (see lemma_second_entry_cert)
    /// -- over the folded invariants.
    pub proof fn lemma_second_entry_cert_inv(ds: RaftDistributedState, tc: int, j1: int, j2: int, ku: int)
        requires !conf_eager_of(ds),
            transfer_inv(ds),
            ds.term_log.dom().contains(tc),
            0 <= ku < j1 < j2,
            is_conf_entry(ds.commit_log, j1), is_conf_entry(ds.commit_log, j2),
            forall |j: int| ku < j < j1 ==> !(#[trigger] is_conf_entry(ds.commit_log, j)),
            forall |j: int| j1 < j < j2 ==> !(#[trigger] is_conf_entry(ds.commit_log, j)),
            j2 <= ds.term_commit[tc],
        ensures exists |ts: int| #![trigger ds.term_conf_certs.dom().contains((ts, j2))]
            ts <= tc && ds.term_conf_certs.dom().contains((ts, j2))
            && ds.term_conf_certs[(ts, j2)].conf_index >= j1
            && chain_adjacent(ds, ku, ds.term_conf_certs[(ts, j2)].conf_index),
    {
        assert(TermConfCertsOk(ds)) by { reveal(transfer_inv); }
        lemma_second_entry_cert(ds, tc, j1, j2, ku);
    }

    /// The clauses of a term certificate, over the folded invariants.
    pub proof fn lemma_term_cert_entries(ds: RaftDistributedState, ts: int, j2: int, j1: int)
        requires !conf_eager_of(ds),
            transfer_inv(ds),
            ds.term_conf_certs.dom().contains((ts, j2)),
            is_conf_entry(ds.commit_log, j1),
            0 < j1 < j2,
        ensures ({
            let cert = ds.term_conf_certs[(ts, j2)];
            &&& ds.term_log.dom().contains(ts)
            &&& cert.term == ts
            &&& is_conf_entry(ds.term_log[ts], j1) && is_conf_entry(ds.term_log[ts], j2)
            &&& j2 <= cert.commit <= ds.term_log[ts].len()
            &&& cert.commit <= ds.term_commit[ts]
            &&& 0 < cert.commit
            &&& ds.term_log[ts][cert.commit - 1].term == ts
            &&& j1 <= cert.conf_index < j2
            &&& cert.conf_index <= ds.commit_log.len()
            &&& cert.config == chain(ds, cert.conf_index)
            &&& cert.outgoing == chain_out(ds, cert.conf_index)
            &&& is_quorum_of(cert.quorum, cert.config, cert.outgoing)
            &&& (forall |w: int| #![trigger cert.quorum.contains(w)] cert.quorum.contains(w) ==>
                    0 <= w < ds.num_servers && replicated(ds, ts, cert.commit, w))
        }),
    {
        let cert = ds.term_conf_certs[(ts, j2)];
        assert(cert_ok(ds, ts, j2, cert)) by { reveal(transfer_inv); }
        lemma_cert_entries(ds, ts, j2, cert, j1);
    }

    /// The commit record of a recorded term lies within its log and ends
    /// with an entry of the term.
    pub proof fn lemma_term_commit_entry(ds: RaftDistributedState, t: int)
        requires transfer_inv(ds), ds.term_log.dom().contains(t),
        ensures
            0 <= ds.term_commit[t] <= ds.term_log[t].len(),
            ds.term_commit[t] > 0 ==> ds.term_log[t][ds.term_commit[t] - 1].term == t,
    {
        reveal(transfer_inv);
    }

    /// The election point of a recorded term is a point of the committed prefix.
    pub proof fn lemma_election_point_bounds(ds: RaftDistributedState, u: int)
        requires !conf_eager_of(ds), transfer_inv(ds), ds.term_log.dom().contains(u),
        ensures 0 <= ds.term_conf_index[u] <= ds.commit_log.len(),
    {
        reveal(transfer_inv);
        assert(term_config_rec(ds, u));
    }

    /// Two chain points that are not adjacent have two configuration entries
    /// between them.
    pub proof fn lemma_not_adjacent_two_entries(ds: RaftDistributedState, lo: int, hi: int)
        requires lo <= hi, !chain_adjacent(ds, lo, hi),
        ensures exists |a: int, b: int| lo < a < b <= hi
            && #[trigger] is_conf_entry(ds.commit_log, a) && #[trigger] is_conf_entry(ds.commit_log, b),
    {
    }

    /// The election point is two or more configuration entries behind the
    /// commit point: the two first configuration entries past it were
    /// committed by a term at or below t, and the election is contradicted.
    proof fn lemma_commit_transfer_behind(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int,
    )
        requires
            transfer_pre(ds, t, n_, q, kq, u),
            n_ > 0,
            !chain_adjacent(ds, kq, ds.term_conf_index[u]),
            kq >= ds.term_conf_index[u],
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
        decreases u, 2int,
    {
        let ku = ds.term_conf_index[u];
        lemma_election_point_bounds(ds, u);
        assert(!chain_adjacent(ds, ku, kq));
        lemma_not_adjacent_two_entries(ds, ku, kq);
        lemma_first_two_conf_entries(ds, ku, kq);
        let j1 = first_conf_entry_after(ds.commit_log, ku, kq);
        let j2 = first_conf_entry_after(ds.commit_log, j1, kq);
        let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= t && kq <= ds.term_commit[tc];
        lemma_term_nonneg(ds, u);
        lemma_election_behind_commit(ds, tc, j1, j2, u);
    }

    /// [A9] No election is two or more configuration entries behind a commit
    /// point of an earlier term: with `j1 < j2` the first two configuration
    /// entries past the election point `ku` of `u`, and `j2` within the
    /// commit record of a term `tc < u`, some term at or below `tc`
    /// certified `j2` with a majority of the chain point just below it, which
    /// is adjacent to `chain(ku)`; a voter of `u` in it carried both entries
    /// into the election log of `u`, against its lag.
    pub proof fn lemma_election_behind_commit(ds: RaftDistributedState, tc: int, j1: int, j2: int, u: int)
        requires !conf_eager_of(ds),
            transfer_inv(ds),
            ds.term_log.dom().contains(tc), ds.term_log.dom().contains(u), tc < u,
            ds.term_conf_index[u] < j1 < j2,
            is_conf_entry(ds.commit_log, j1), is_conf_entry(ds.commit_log, j2),
            forall |j: int| ds.term_conf_index[u] < j < j1 ==> !(#[trigger] is_conf_entry(ds.commit_log, j)),
            forall |j: int| j1 < j < j2 ==> !(#[trigger] is_conf_entry(ds.commit_log, j)),
            j2 <= ds.term_commit[tc],
        ensures false,
        decreases u, 1int,
    {
        let ku = ds.term_conf_index[u];
        lemma_election_point_bounds(ds, u);
        lemma_second_entry_cert_inv(ds, tc, j1, j2, ku);
        let ts = choose |ts: int| #![trigger ds.term_conf_certs.dom().contains((ts, j2))]
            ts <= tc && ds.term_conf_certs.dom().contains((ts, j2))
            && ds.term_conf_certs[(ts, j2)].conf_index >= j1
            && chain_adjacent(ds, ku, ds.term_conf_certs[(ts, j2)].conf_index);
        let cert = ds.term_conf_certs[(ts, j2)];
        assert(ts < u);
        let kc = cert.conf_index;
        let nc = cert.commit;
        lemma_term_cert_entries(ds, ts, j2, j1);
        lemma_cert_quorum_meets_election(ds, ts, j2, u);
        // the certified commit transfers to u through that voter
        lemma_cert_transfer_pre(ds, ts, j2, u);
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && ts < t2 && t2 < u
            implies prefix_eq(ds.term_log[t2], ds.term_log[ts], nc) by
        {
            lemma_cert_transfer_pre(ds, ts, j2, t2);
            lemma_term_nonneg(ds, t2);
            lemma_commit_transfer(ds, ts, nc, cert.quorum, kc, t2);
        }
        lemma_term_nonneg(ds, u);
        lemma_commit_transfer_via_voter(ds, ts, nc, cert.quorum, kc, u);
        assert(prefix_eq(ds.term_log[u], ds.term_log[ts], nc));
        lemma_election_log_two_entries_contra(ds, ts, nc, j1, j2, u);
    }

    /// The second configuration entry past an election point `ku` (with `j1`
    /// the first) within the commit record of `tc` is certified by a term at
    /// or below `tc`, at a chain point that carries `j1` and is adjacent to
    /// `chain(ku)`.
    pub proof fn lemma_second_entry_cert(ds: RaftDistributedState, tc: int, j1: int, j2: int, ku: int)
        requires !conf_eager_of(ds),
            TermConfCertsOk(ds),
            ds.term_log.dom().contains(tc),
            0 <= ku < j1 < j2,
            is_conf_entry(ds.commit_log, j1), is_conf_entry(ds.commit_log, j2),
            forall |j: int| ku < j < j1 ==> !(#[trigger] is_conf_entry(ds.commit_log, j)),
            forall |j: int| j1 < j < j2 ==> !(#[trigger] is_conf_entry(ds.commit_log, j)),
            j2 <= ds.term_commit[tc],
        ensures exists |ts: int| #![trigger ds.term_conf_certs.dom().contains((ts, j2))]
            ts <= tc && ds.term_conf_certs.dom().contains((ts, j2))
            && ds.term_conf_certs[(ts, j2)].conf_index >= j1
            && chain_adjacent(ds, ku, ds.term_conf_certs[(ts, j2)].conf_index),
    {
        assert(cert_before(ds, tc, j2));
        reveal(cert_before);
        let ts = choose |t2: int| #![trigger ds.term_conf_certs.dom().contains((t2, j2))]
            t2 <= tc && ds.term_conf_certs.dom().contains((t2, j2));
        let cert = ds.term_conf_certs[(ts, j2)];
        assert(cert_ok(ds, ts, j2, cert));
        let kc = cert.conf_index;
        // the certifying leader had applied j1 (its lag at cert.commit >= j2)
        lemma_cert_entries(ds, ts, j2, cert, j1);
        assert(kc >= j1);
        // chain(kc) is adjacent to chain(ku): only j1 lies in (ku, kc]
        assert(chain_adjacent(ds, ku, kc)) by {
            assert forall |a: int, b: int| #![trigger is_conf_entry(ds.commit_log, a), is_conf_entry(ds.commit_log, b)]
                ku < a < b <= kc implies !(is_conf_entry(ds.commit_log, a) && is_conf_entry(ds.commit_log, b)) by {
                if is_conf_entry(ds.commit_log, a) && is_conf_entry(ds.commit_log, b) {
                    assert(a == j1) by { if a < j1 { assert(!is_conf_entry(ds.commit_log, a)); } else if a > j1 { assert(a < j2); assert(!is_conf_entry(ds.commit_log, a)); } }
                    assert(b == j1) by { if b < j1 { assert(!is_conf_entry(ds.commit_log, b)); } else if b > j1 { assert(b < j2); assert(!is_conf_entry(ds.commit_log, b)); } }
                }
            }
        }
    }

    /// A certificate's quorum at a chain point adjacent to the election
    /// point of `u` meets the voters of `u`.
    proof fn lemma_cert_quorum_meets_election(ds: RaftDistributedState, ts: int, j: int, u: int)
        requires !conf_eager_of(ds),
            transfer_inv(ds),
            ds.term_log.dom().contains(u),
            ds.term_conf_certs.dom().contains((ts, j)),
            chain_adjacent(ds, ds.term_conf_index[u], ds.term_conf_certs[(ts, j)].conf_index),
            ds.term_conf_index[u] <= ds.term_conf_certs[(ts, j)].conf_index,
        ensures exists |w: int| #![auto] ds.term_conf_certs[(ts, j)].quorum.contains(w) && ds.term_voters[u].contains(w),
    {
        let ku = ds.term_conf_index[u];
        let vs = ds.term_voters[u];
        let cu = ds.term_config[u];
        let ou = ds.term_outgoing[u];
        let vq = term_voters_q(ds, u);
        let cert = ds.term_conf_certs[(ts, j)];
        let kc = cert.conf_index;
        reveal(transfer_inv);
        assert(term_config_rec(ds, u));
        assert(cert_ok(ds, ts, j, cert));
        reveal(cert_ok);
        assert(cu == chain(ds, ku) && ou == chain_out(ds, ku));
        assert(is_quorum_of(vq, cu, ou));
        assert(0 <= ku <= kc <= ds.commit_log.len());
        lemma_chain_adjacent_configs(ds, ku, kc);
        lemma_adjacent_quorums_meet(chain(ds, ku), chain_out(ds, ku), chain(ds, kc), chain_out(ds, kc), vq, cert.quorum);
        let w = choose |w: int| #![auto] vq.contains(w) && cert.quorum.contains(w);
        assert(cert.quorum.contains(w) && vs.contains(w));
    }

    /// A certificate is a commit event: the transfer's requires hold for it
    /// and any later recorded term.
    pub proof fn lemma_cert_transfer_pre(ds: RaftDistributedState, ts: int, j: int, u: int)
        requires !conf_eager_of(ds),
            transfer_inv(ds),
            ds.term_log.dom().contains(u),
            ds.term_conf_certs.dom().contains((ts, j)),
            ts < u,
        ensures ({
            let cert = ds.term_conf_certs[(ts, j)];
            transfer_pre(ds, ts, cert.commit, cert.quorum, cert.conf_index, u)
        }),
    {
        let cert = ds.term_conf_certs[(ts, j)];
        assert(cert_ok(ds, ts, j, cert)) by { reveal(transfer_inv); }
        lemma_cert_ok_transfer_pre(ds, ts, j, cert, u);
    }

    /// The same for any valid certificate.
    pub proof fn lemma_cert_ok_transfer_pre(ds: RaftDistributedState, ts: int, j: int, cert: LConfCert, u: int)
        requires !conf_eager_of(ds),
            transfer_inv(ds),
            ds.term_log.dom().contains(u),
            cert_ok(ds, ts, j, cert),
            ts < u,
        ensures transfer_pre(ds, ts, cert.commit, cert.quorum, cert.conf_index, u),
    {
        let kc = cert.conf_index;
        let nc = cert.commit;
        reveal(transfer_inv);
        reveal(cert_ok);
        assert(commit_point_recorded(ds, ts, kc)) by {
            assert(ds.term_log.dom().contains(ts) && ts <= ts && kc <= ds.term_commit[ts]);
        }
        assert(is_quorum_of(cert.quorum, chain(ds, kc), chain_out(ds, kc)));
    }

    /// Two configuration entries of term_log[ts] (ts < u) below `nc`, both
    /// past the election point of `u`, whose log carries term_log[ts]'s
    /// prefix up to `nc`: the election log of `u` holds both, against its lag.
    pub proof fn lemma_election_log_two_entries_contra(ds: RaftDistributedState, ts: int, nc: int, j1: int, j2: int, u: int)
        requires !conf_eager_of(ds),
            transfer_inv(ds),
            ds.term_log.dom().contains(ts), ds.term_log.dom().contains(u), ts < u,
            ds.term_conf_index[u] < j1 < j2 <= nc <= ds.term_log[ts].len(),
            is_conf_entry(ds.term_log[ts], j1), is_conf_entry(ds.term_log[ts], j2),
            prefix_eq(ds.term_log[u], ds.term_log[ts], nc),
        ensures false,
    {
        reveal(transfer_inv);
        let ku = ds.term_conf_index[u];
        let e_log = ds.vote_log[(ds.term_leader[u], u)];
        assert(term_config_rec(ds, u));
        assert(ds.term_log[u][j1 - 1] == ds.term_log[ts][j1 - 1]);
        assert(ds.term_log[u][j2 - 1] == ds.term_log[ts][j2 - 1]);
        assert(ds.term_log[ts][j1 - 1].term <= ts && ds.term_log[ts][j2 - 1].term <= ts);
        lemma_election_log_has_entry(ds, u, j1);
        lemma_election_log_has_entry(ds, u, j2);
        assert(is_conf_entry(e_log, j1) && is_conf_entry(e_log, j2));
        assert(conf_lag_log(e_log, ku));
        assert(ku >= j1);
    }

    /// [A9] The static core of the transfer: some voter of `u` replicated the
    /// prefix; its vote log carries it, the election log is at least as up to
    /// date, and the leader's log extends the election log.
    pub proof fn lemma_commit_transfer_via_voter(
        ds: RaftDistributedState, t: int, n_: int, q: Set<int>, kq: int, u: int,
    )
        requires
            voter_pre(ds, t, n_, q, u),
            n_ > 0,
            intermediate_prefixes(ds, t, n_, u),
            exists |w: int| #![auto] q.contains(w) && ds.term_voters[u].contains(w),
        ensures
            prefix_eq(ds.term_log[u], ds.term_log[t], n_),
        decreases u, 0int,
    {
        reveal(transfer_inv);
        let tl = ds.term_log[t];
        let l_u = ds.term_leader[u];
        let vs = ds.term_voters[u];
        // A voter of u that also replicated t's prefix.
        let w = choose |w: int| #![auto] q.contains(w) && vs.contains(w);
        assert(q.contains(w) && vs.contains(w));
        let v_log = ds.vote_log[(w, u)];
        assert(ds.pre_election_votes.contains((w, u)));
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t < t2 && t2 < u implies !conflict_below(ds, t, t2, n_) by {
            lemma_prefix_eq_no_conflict(ds, t, t2, n_);
        }

        // w's vote log carries term_log[t]'s first n_ entries.
        assert(prefix_eq(v_log, tl, n_)) by {
            assert(replicated(ds, t, n_, w));
            if w == ds.term_leader[t]
                && !(exists |m: int| #![trigger success_response(ds, t, m, w)] m >= n_ && success_response(ds, t, m, w)) {
                // [S8] the leader's record agrees up to the position it vouched for; a
                // leader still at t cast no vote at u > t
                assert(ds.vote_log.dom().contains((w, u)));
                assert(ds.server_states[w].current_term >= u);
                assert(n_ <= ds.term_vouched[t]);
                assert(agrees_or_conflicted(ds, v_log, t, ds.term_vouched[t], u, true));
                lemma_agree_at(ds, v_log, t, ds.term_vouched[t], u, true, n_);
            } else {
                let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= n_ && success_response(ds, t, m, w);
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                    &&& success && term == t && follower == w && match_index == m
                };
                assert(agrees_or_conflicted(ds, v_log, t, m, u, true));
                lemma_agree_at(ds, v_log, t, m, u, true, n_);
            }
        }

        // The election log of u is at least as up to date as w's vote log.
        let e_log = ds.vote_log[(l_u, u)];
        let li = e_log.len() as int;
        assert(log_up_to_date_seq(v_log, last_term(e_log), li));
        assert(prefix_eq(ds.term_log[u], e_log, li));
        assert(terms_monotone(v_log));
        assert(log_from_leaders(ds, e_log));
        assert(last_term(e_log) < u);
        lemma_prefix_via_up_to_date(ds, t, n_, v_log, e_log, u);
        lemma_prefix_eq_shrink(ds.term_log[u], e_log, li, n_);
        lemma_prefix_eq_trans(ds.term_log[u], e_log, tl, n_);
    }

    /// [A9] The static core, over logs: a log `alog` at least as up to date
    /// as a log `vlog` that holds term_log[t]'s first n entries (the last of
    /// them of term t) holds them too, when every term between t and `bound`
    /// carries them and `alog` has no entry of a term at or above `bound`.
    pub proof fn lemma_prefix_via_up_to_date(
        ds: RaftDistributedState, t: int, n: int, vlog: Seq<LLogEntry>, alog: Seq<LLogEntry>, bound: int,
    )
        requires
            TermLogsWellFormed(ds),
            ds.term_log.dom().contains(t),
            0 < n <= ds.term_log[t].len(),
            ds.term_log[t][n - 1].term == t,
            prefix_eq(vlog, ds.term_log[t], n),
            terms_monotone(vlog),
            log_up_to_date_seq(vlog, last_term(alog), alog.len() as int),
            log_from_leaders(ds, alog),
            last_term(alog) < bound,
            intermediate_prefixes(ds, t, n, bound),
        ensures prefix_eq(alog, ds.term_log[t], n),
    {
        let tl = ds.term_log[t];
        let lt = last_term(alog);
        let li = alog.len() as int;
        assert(vlog[n - 1].term == t);
        assert(vlog.len() >= n > 0);
        assert(last_term(vlog) >= t) by {
            assert(vlog[n - 1].term <= vlog[vlog.len() - 1].term);
        }
        assert(lt >= t);
        assert(t >= 0);
        assert(li > 0) by {
            if li == 0 {
                assert(lt == 0);
                assert(last_term(vlog) == 0 && li >= vlog.len());
            }
        }
        let tx = alog[li - 1].term;
        assert(tx == lt);
        assert(ds.term_log.dom().contains(tx));
        assert(prefix_eq(alog, ds.term_log[tx], li));
        if tx == t {
            assert(lt == last_term(vlog));
            assert(li >= vlog.len() >= n);
            lemma_prefix_eq_shrink(alog, tl, li, n);
        } else {
            assert(t < tx);
            assert(tx < bound);
            assert(prefix_eq(ds.term_log[tx], tl, n));
            // li - 1 >= n: term_log[tx]'s first n entries have terms <= t < tx.
            assert(li - 1 >= n) by {
                if li - 1 < n {
                    assert(ds.term_log[tx][li - 1] == tl[li - 1]);
                    assert(tl[li - 1].term <= t);
                    assert(ds.term_log[tx][li - 1] == alog[li - 1]);
                }
            }
            lemma_prefix_eq_shrink(alog, ds.term_log[tx], li, n);
            lemma_prefix_eq_trans(alog, ds.term_log[tx], tl, n);
        }
    }

}

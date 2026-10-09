// [S9, RaftOR] Commit transfer in the eager discipline (docs/ghost-log/spec/openraft-spec.md
// S9 §4b). A decision -- an election, or a commit step -- is made under the last configuration
// entry of the deciding log, whose other configuration entries are committed. The at-commit
// argument (commit_transfer.rs) walks the chain of committed configurations; here a decision's
// configuration is a chain point or one uncommitted child of one, and two children of the same
// parent (siblings) are ordered by the proposal guard: the newer one refines the parent or comes
// after its term's barrier.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::{election_inv, lemma_candidate_holds_cert_prefix};
use vstd::prelude::*;

verus! {

    // =====================================================================
    // Logs and folds
    // =====================================================================

    /// The facts of `conf_parent`: the configuration entry before `k` (or 0), with none
    /// between.
    pub proof fn lemma_conf_parent_facts(log: Seq<LLogEntry>, k: int)
        requires 1 <= k <= log.len(),
        ensures
            0 <= conf_parent(log, k) < k,
            conf_parent(log, k) > 0 ==> is_conf_entry(log, conf_parent(log, k)),
            forall |j: int| #![trigger is_conf_entry(log, j)] conf_parent(log, k) < j < k ==> !is_conf_entry(log, j),
    {
        let lt = log.take(k - 1);
        lemma_last_conf_index_facts(lt);
        let p = conf_parent(log, k);
        if p > 0 {
            assert(lt[p - 1] == log[p - 1]);
        }
        assert forall |j: int| #![trigger is_conf_entry(log, j)] p < j < k implies !is_conf_entry(log, j) by {
            assert(lt[j - 1] == log[j - 1]);
            assert(!is_conf_entry(lt, j));
        }
    }

    /// Two logs that agree up to `k` have the same configuration entries, folds and parents
    /// there.
    pub proof fn lemma_agree_conf(cfg0: Set<int>, a: Seq<LLogEntry>, b: Seq<LLogEntry>, k: int)
        requires prefix_eq(a, b, k),
        ensures
            fold_config(cfg0, a, k) == fold_config(cfg0, b, k),
            fold_outgoing(cfg0, a, k) == fold_outgoing(cfg0, b, k),
            k >= 1 ==> conf_parent(a, k) == conf_parent(b, k),
            forall |j: int| #![trigger is_conf_entry(a, j)] 1 <= j <= k ==> is_conf_entry(a, j) == is_conf_entry(b, j),
    {
        assert forall |i: int| 0 <= i < k implies a[i] == b[i] by {}
        lemma_fold_config_prefix(cfg0, a, b, k);
        if k >= 1 {
            assert(a.take(k - 1) =~= b.take(k - 1));
        }
        assert forall |j: int| #![trigger is_conf_entry(a, j)] 1 <= j <= k implies is_conf_entry(a, j) == is_conf_entry(b, j) by {
            assert(a[j - 1] == b[j - 1]);
        }
    }

    /// The fold up to the last configuration entry is the fold of the whole log.
    pub proof fn lemma_last_config_whole(cfg0: Set<int>, log: Seq<LLogEntry>)
        ensures
            last_config(cfg0, log) == fold_config(cfg0, log, log.len() as int),
            last_outgoing(cfg0, log) == fold_outgoing(cfg0, log, log.len() as int),
    {
        lemma_last_conf_index_facts(log);
        lemma_fold_config_flat(cfg0, log, last_conf_index(log), log.len() as int);
    }

    /// A configuration entry is one legal step from its parent (the chain step on any log).
    pub proof fn lemma_parent_step(cfg0: Set<int>, log: Seq<LLogEntry>, k: int)
        requires is_conf_entry(log, k), entry_legal(cfg0, log, k),
        ensures ({
            let p = conf_parent(log, k);
            phase_step(fold_config(cfg0, log, p), fold_outgoing(cfg0, log, p), fold_config(cfg0, log, k), fold_outgoing(cfg0, log, k))
        }),
    {
        let p = conf_parent(log, k);
        lemma_conf_parent_facts(log, k);
        lemma_fold_config_flat(cfg0, log, p, k - 1);
        let e = log[k - 1];
        let c1 = fold_config(cfg0, log, p);
        let o1 = fold_outgoing(cfg0, log, p);
        assert(fold_config(cfg0, log, k) == config_after(c1, o1, e.change));
        assert(fold_outgoing(cfg0, log, k) == outgoing_after(c1, o1, e.change));
        if change_applies(c1, o1, e.change) {
            match e.change {
                LConfChange::NoChange => { assert(false); },
                LConfChange::AddVoter { node } => { assert(fold_config(cfg0, log, k) == c1.insert(node)); },
                LConfChange::RemoveVoter { node } => { assert(fold_config(cfg0, log, k) == c1.remove(node)); },
                LConfChange::EnterJoint { adds, removes } => { assert(fold_outgoing(cfg0, log, k) == c1); },
                LConfChange::LeaveJoint => { assert(fold_config(cfg0, log, k) == c1); },
                LConfChange::SetConfig { incoming, outgoing } => {
                    assert(fold_config(cfg0, log, k) == incoming && fold_outgoing(cfg0, log, k) == outgoing);
                    assert(quorums_meet(incoming, outgoing, c1, o1));
                },
            }
        }
    }

    // =====================================================================
    // Quorums
    // =====================================================================

    /// Two configurations one legal step apart: their quorums (in the spec's sense) meet.
    pub proof fn lemma_step_quorums_meet(c1: Set<int>, o1: Set<int>, c2: Set<int>, o2: Set<int>, qa: Set<int>, qb: Set<int>)
        requires
            c1.finite(), o1.finite(), c2.finite(), o2.finite(),
            phase_step(c1, o1, c2, o2) || phase_step(c2, o2, c1, o1),
            quorum_ok(qa, c1, o1), quorum_ok(qb, c2, o2),
        ensures exists |w: int| #![auto] qa.contains(w) && qb.contains(w),
    {
        let ra = qa.intersect(c1.union(o1));
        let rb = qb.intersect(c2.union(o2));
        lemma_quorum_of_votes(qa, c1, o1);
        lemma_quorum_of_votes(qb, c2, o2);
        lemma_adjacent_quorums_meet(c1, o1, c2, o2, ra, rb);
        let w = choose |w: int| #![auto] ra.contains(w) && rb.contains(w);
        assert(qa.contains(w) && qb.contains(w));
    }

    /// A configuration whose quorums are quorums of `(c2, o2)` meets whatever meets `(c2, o2)`.
    pub proof fn lemma_refines_meet(c1: Set<int>, o1: Set<int>, c2: Set<int>, o2: Set<int>, c3: Set<int>, o3: Set<int>, qa: Set<int>, qb: Set<int>)
        requires
            quorum_refines(c1, o1, c2, o2),
            quorums_meet(c3, o3, c2, o2),
            quorum_ok(qa, c1, o1), quorum_ok(qb, c3, o3),
        ensures exists |w: int| #![auto] qa.contains(w) && qb.contains(w),
    {
        assert(quorum_ok(qa, c2, o2));
        assert(quorum_ok(qb, c3, o3) && quorum_ok(qa, c2, o2));
        let w = choose |w: int| qb.contains(w) && qa.contains(w);
        assert(qa.contains(w) && qb.contains(w));
    }

    /// One legal step makes the quorums meet in the spec's sense, on finite sets.
    pub proof fn lemma_step_meets(c1: Set<int>, o1: Set<int>, c2: Set<int>, o2: Set<int>)
        requires
            c1.finite(), o1.finite(), c2.finite(), o2.finite(),
            phase_step(c1, o1, c2, o2),
        ensures quorums_meet(c2, o2, c1, o1),
    {
        assert forall |q1: Set<int>, q2: Set<int>| #![trigger quorum_ok(q1, c2, o2), quorum_ok(q2, c1, o1)]
            quorum_ok(q1, c2, o2) && quorum_ok(q2, c1, o1) implies exists |x: int| q1.contains(x) && q2.contains(x) by {
            lemma_step_quorums_meet(c1, o1, c2, o2, q2, q1);
            let w = choose |w: int| #![auto] q2.contains(w) && q1.contains(w);
            assert(q1.contains(w) && q2.contains(w));
        }
    }

    /// The folds of a log whose entries name servers are finite.
    pub proof fn lemma_fold_finite(cfg0: Set<int>, log: Seq<LLogEntry>, k: int, n: int)
        requires
            cfg0.subset_of(Set::<int>::range(0, n)),
            conf_entries_in_universe(log, n),
        ensures
            fold_config(cfg0, log, k).finite(),
            fold_outgoing(cfg0, log, k).finite(),
    {
        vstd::set_lib::range_set_properties::<int>(0, n);
        if 0 <= k <= log.len() {
            lemma_fold_config_in_universe(cfg0, log, k, n);
            vstd::set_lib::lemma_len_subset(fold_config(cfg0, log, k), Set::<int>::range(0, n));
            vstd::set_lib::lemma_len_subset(fold_outgoing(cfg0, log, k), Set::<int>::range(0, n));
        } else {
            vstd::set_lib::lemma_len_subset(cfg0, Set::<int>::range(0, n));
            assert(fold_outgoing(cfg0, log, k) == Set::<int>::empty());
        }
    }

    /// A configuration entry's quorums meet its parent's.
    pub proof fn lemma_parent_meets(cfg0: Set<int>, log: Seq<LLogEntry>, k: int, n: int)
        requires
            is_conf_entry(log, k), entry_legal(cfg0, log, k),
            cfg0.subset_of(Set::<int>::range(0, n)),
            conf_entries_in_universe(log, n),
        ensures ({
            let p = conf_parent(log, k);
            quorums_meet(fold_config(cfg0, log, k), fold_outgoing(cfg0, log, k), fold_config(cfg0, log, p), fold_outgoing(cfg0, log, p))
        }),
    {
        let p = conf_parent(log, k);
        lemma_parent_step(cfg0, log, k);
        lemma_fold_finite(cfg0, log, k, n);
        lemma_fold_finite(cfg0, log, p, n);
        lemma_step_meets(fold_config(cfg0, log, p), fold_outgoing(cfg0, log, p), fold_config(cfg0, log, k), fold_outgoing(cfg0, log, k));
    }

    /// Two quorums of one configuration meet (finite sets).
    pub proof fn lemma_same_meets(c: Set<int>, o: Set<int>)
        requires c.finite(), o.finite(),
        ensures quorums_meet(c, o, c, o),
    {
        assert(phase_step(c, o, c, o));
        lemma_step_meets(c, o, c, o);
    }

    // =====================================================================
    // The invariants the eager transfer reads
    // =====================================================================

    /// Opaque, like `transfer_inv`.
    #[verifier::opaque]
    pub open spec fn transfer_inv_e(ds: RaftDistributedState) -> bool {
        &&& transfer_inv(ds)
        &&& conf_eager_of(ds)
        &&& EagerOk(ds)
        &&& ConfEntriesInUniverse(ds)
        &&& init_config_of(ds).subset_of(Set::<int>::range(0, ds.num_servers))
    }

    /// The eager bundle from its parts.
    pub proof fn lemma_transfer_inv_e_from(ds: RaftDistributedState)
        requires transfer_inv(ds), conf_eager_of(ds), EagerOk(ds), ConfEntriesInUniverse(ds), ConfigsInUniverse(ds),
        ensures transfer_inv_e(ds),
    {
        reveal(transfer_inv_e);
        assert(chain(ds, 0) == init_config_of(ds));
    }

    /// A commit event of `t` and a later recorded term `u`.
    pub open spec fn transfer_e_pre(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int) -> bool {
        &&& transfer_inv_e(ds)
        &&& event_shape(ds, t, n, q, lg)
        &&& (forall |w: int| #[trigger] q.contains(w) ==> replicated(ds, t, n, w))
        &&& ds.term_log.dom().contains(u)
        &&& t < u
    }

    /// The election log of a recorded term.
    pub open spec fn elog_of(ds: RaftDistributedState, u: int) -> Seq<LLogEntry> {
        ds.vote_log[(ds.term_leader[u], u)]
    }

    /// The election of `u`, unfolded: made under the last configuration entry of its log.
    pub proof fn lemma_election_e(ds: RaftDistributedState, u: int)
        requires transfer_inv_e(ds), ds.term_log.dom().contains(u),
        ensures ({
            let elog = elog_of(ds, u);
            let ka = ds.term_conf_index[u];
            let cfg0 = init_config_of(ds);
            &&& ka == last_conf_index(elog)
            &&& 0 <= ka <= elog.len()
            &&& (ka > 0 ==> is_conf_entry(elog, ka))
            &&& ds.term_config[u] == fold_config(cfg0, elog, ka)
            &&& ds.term_outgoing[u] == fold_outgoing(cfg0, elog, ka)
            &&& quorum_ok(term_voters_q(ds, u), ds.term_config[u], ds.term_outgoing[u])
            &&& (forall |w: int| #[trigger] term_voters_q(ds, u).contains(w) ==> ds.term_voters[u].contains(w))
            &&& conf_committed_by(ds, u - 1, elog)
            &&& log_from_leaders(ds, elog)
            &&& terms_monotone(elog)
            &&& last_term(elog) < u
            &&& prefix_eq(ds.term_log[u], elog, elog.len() as int)
            &&& entries_ok(ds, elog)
            &&& conf_entries_in_universe(elog, ds.num_servers)
            &&& cfg0.subset_of(Set::<int>::range(0, ds.num_servers))
            &&& (forall |i: int| #![trigger ds.term_log[u][i]] elog.len() <= i < ds.term_log[u].len() ==> ds.term_log[u][i].term == u)
            &&& u >= 0
        }),
    {
        reveal(transfer_inv_e);
        reveal(transfer_inv);
        let elog = elog_of(ds, u);
        assert(term_config_rec_e(ds, u));
        lemma_last_conf_index_facts(elog);
        assert(ds.vote_log.dom().contains((ds.term_leader[u], u)));
        lemma_from_leaders_ok(ds, elog);
    }

    /// A log from leaders inherits the term logs' legality and universe.
    pub proof fn lemma_from_leaders_ok(ds: RaftDistributedState, log: Seq<LLogEntry>)
        requires
            conf_eager_of(ds), EagerOk(ds), ConfEntriesInUniverse(ds), TermLogsWellFormed(ds),
            log_from_leaders(ds, log),
        ensures entries_ok(ds, log), conf_entries_in_universe(log, ds.num_servers),
    {
        let cfg0 = init_config_of(ds);
        assert forall |j: int| #![trigger is_conf_entry(log, j)] is_conf_entry(log, j) implies entry_ok(ds, log, j) by {
            let tau = log[j - 1].term;
            let tl = ds.term_log[tau];
            assert(ds.term_log.dom().contains(tau) && prefix_eq(log, tl, j));
            assert(tl[j - 1] == log[j - 1]);
            assert(is_conf_entry(tl, j) && tl[j - 1].term == tau);
            assert(own_entries_ok(ds, tl, tau));
            assert(entry_ok(ds, tl, j));
            lemma_agree_conf(cfg0, log, tl, j);
            let p = conf_parent(log, j);
            lemma_conf_parent_facts(log, j);
            lemma_agree_conf(cfg0, log, tl, p);
        }
        assert forall |k: int| #![trigger log[k]] 0 <= k < log.len() implies change_in_universe_n(log[k].change, ds.num_servers) by {
            let tau = log[k].term;
            assert(prefix_eq(log, ds.term_log[tau], k + 1));
            assert(ds.term_log[tau][k] == log[k]);
            assert(conf_entries_in_universe(ds.term_log[tau], ds.num_servers));
        }
    }

    /// A recorded term's log holding an earlier term's prefix: so does its election log (the
    /// prefix ends with an entry of the earlier term, the term log beyond the election log has
    /// only the term's own entries).
    pub proof fn lemma_elog_holds(ds: RaftDistributedState, u: int, t: int, n: int)
        requires
            transfer_inv_e(ds), ds.term_log.dom().contains(u), ds.term_log.dom().contains(t), t < u,
            0 < n <= ds.term_log[t].len(), ds.term_log[t][n - 1].term == t,
            prefix_eq(ds.term_log[u], ds.term_log[t], n),
        ensures prefix_eq(elog_of(ds, u), ds.term_log[t], n),
    {
        let elog = elog_of(ds, u);
        lemma_election_e(ds, u);
        assert(ds.term_log[u][n - 1] == ds.term_log[t][n - 1]);
        if n > elog.len() {
            assert(ds.term_log[u][n - 1].term == u);
        }
        assert forall |k: int| #![trigger elog[k]] 0 <= k < n implies elog[k] == ds.term_log[t][k] by {
            assert(ds.term_log[u][k] == elog[k]);
            assert(ds.term_log[u][k] == ds.term_log[t][k]);
        }
    }

    /// A voter of `u` in a quorum of a configuration whose quorums meet `u`'s.
    pub proof fn lemma_meet_voters(ds: RaftDistributedState, u: int, q: Set<int>, c: Set<int>, o: Set<int>)
        requires
            transfer_inv_e(ds), ds.term_log.dom().contains(u),
            quorum_ok(q, c, o),
            quorums_meet(c, o, ds.term_config[u], ds.term_outgoing[u]) || quorums_meet(ds.term_config[u], ds.term_outgoing[u], c, o),
        ensures exists |w: int| #![auto] q.contains(w) && ds.term_voters[u].contains(w),
    {
        lemma_election_e(ds, u);
        let vq = term_voters_q(ds, u);
        if quorums_meet(c, o, ds.term_config[u], ds.term_outgoing[u]) {
            assert(quorum_ok(q, c, o) && quorum_ok(vq, ds.term_config[u], ds.term_outgoing[u]));
            let w = choose |w: int| q.contains(w) && vq.contains(w);
            assert(q.contains(w) && ds.term_voters[u].contains(w));
        } else {
            assert(quorum_ok(vq, ds.term_config[u], ds.term_outgoing[u]) && quorum_ok(q, c, o));
            let w = choose |w: int| vq.contains(w) && q.contains(w);
            assert(q.contains(w) && ds.term_voters[u].contains(w));
        }
    }

    // =====================================================================
    // The three kinds of commit events
    // =====================================================================

    /// The latest commit record of a term.
    pub proof fn lemma_record_event(ds: RaftDistributedState, tp: int)
        requires transfer_inv_e(ds), ds.term_log.dom().contains(tp), ds.term_commit[tp] > 0,
        ensures
            event_shape(ds, tp, ds.term_commit[tp], ds.term_commit_quorum[tp], ds.term_commit_log[tp]),
            forall |w: int| #[trigger] ds.term_commit_quorum[tp].contains(w) ==> replicated(ds, tp, ds.term_commit[tp], w),
    {
        reveal(transfer_inv_e);
        reveal(transfer_inv);
        assert(term_commit_config_rec_e(ds, tp));
    }

    /// A term's barrier.
    pub proof fn lemma_barrier_event(ds: RaftDistributedState, tau: int)
        requires transfer_inv_e(ds), ds.term_log.dom().contains(tau), ds.term_barrier.dom().contains(tau),
        ensures
            barrier_rec(ds, tau),
            forall |w: int| #[trigger] ds.term_barrier[tau].quorum.contains(w) ==> replicated(ds, tau, ds.term_barrier[tau].commit, w),
    {
        reveal(transfer_inv_e);
    }

    /// A configuration entry's certificate.
    pub proof fn lemma_cert_event(ds: RaftDistributedState, ts: int, j: int)
        requires transfer_inv_e(ds), ds.term_conf_certs.dom().contains((ts, j)),
        ensures ({
            let cert = ds.term_conf_certs[(ts, j)];
            let clg = ds.term_log[ts].take(cert.commit);
            &&& ds.term_log.dom().contains(ts)
            &&& j <= cert.commit <= ds.commit_log.len()
            &&& event_shape(ds, ts, cert.commit, cert.quorum, clg)
            &&& (forall |w: int| #[trigger] cert.quorum.contains(w) ==> replicated(ds, ts, cert.commit, w))
            &&& last_conf_index(clg) == j
            &&& is_conf_entry(clg, j)
            &&& prefix_eq(clg, ds.commit_log, cert.commit)
        }),
    {
        reveal(transfer_inv_e);
        reveal(transfer_inv);
        let cert = ds.term_conf_certs[(ts, j)];
        assert(cert_ok(ds, ts, j, cert));
        reveal(cert_ok);
        assert(cert_ok_e(ds, ts, j, cert));
        let tl = ds.term_log[ts];
        let clg = tl.take(cert.commit);
        assert(prefix_eq(clg, ds.commit_log, cert.commit)) by {
            assert forall |k: int| #![trigger clg[k]] 0 <= k < cert.commit implies clg[k] == ds.commit_log[k] by {
                assert(clg[k] == tl[k]);
            }
        }
        lemma_last_conf_index_take(tl, j, cert.commit);
        assert(clg[j - 1] == tl[j - 1]);
    }

    /// A configuration entry of `lg` that is not its last was committed by a term at or below
    /// `t`, so certified by one: its certificate, a commit event of a term at or below `t`.
    pub proof fn lemma_inner_cert(ds: RaftDistributedState, t: int, lg: Seq<LLogEntry>, c: int, kb: int)
        requires
            transfer_inv_e(ds),
            conf_committed_by(ds, t, lg),
            is_conf_entry(lg, c), is_conf_entry(lg, kb), c < kb,
        ensures exists |ts: int| #![trigger ds.term_conf_certs.dom().contains((ts, c))]
            ts <= t && ds.term_conf_certs.dom().contains((ts, c)),
            prefix_eq(lg, ds.commit_log, c), c <= ds.commit_log.len(),
    {
        reveal(transfer_inv_e);
        reveal(transfer_inv);
        assert(committed_in(ds, t, lg, c));
        let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= t && c <= ds.term_commit[tc];
        assert(lg[c - 1] == ds.commit_log[c - 1]);
        assert(is_conf_entry(ds.commit_log, c));
        assert(TermConfCertsOk(ds));
        assert(cert_before(ds, tc, c));
        reveal(cert_before);
        let ts = choose |t2: int| #![trigger ds.term_conf_certs.dom().contains((t2, c))]
            t2 <= tc && ds.term_conf_certs.dom().contains((t2, c));
        assert(ts <= t && ds.term_conf_certs.dom().contains((ts, c)));
    }

    /// The first configuration entry of `lg` past `lo` is a child of `lo`.
    pub proof fn lemma_first_child(lg: Seq<LLogEntry>, lo: int, c: int)
        requires
            0 <= lo < c,
            lo == 0 || is_conf_entry(lg, lo),
            is_conf_entry(lg, c),
            forall |j: int| lo < j < c ==> !(#[trigger] is_conf_entry(lg, j)),
        ensures conf_parent(lg, c) == lo,
    {
        lemma_conf_parent_facts(lg, c);
        let p = conf_parent(lg, c);
        if p < lo { assert(is_conf_entry(lg, lo)); }
        if p > lo { assert(!is_conf_entry(lg, p)); }
    }

    // =====================================================================
    // The transfer
    // =====================================================================

    /// Commit transfer, eager (openraft-spec.md S9 §4b): the log of every later recorded term
    /// carries a commit event's prefix.
    pub proof fn lemma_transfer_e(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires transfer_e_pre(ds, t, n, q, lg, u),
        ensures prefix_eq(ds.term_log[u], ds.term_log[t], n),
        decreases u, 5int,
    {
        lemma_intermediate_e(ds, t, n, q, lg, u);
        let elog = elog_of(ds, u);
        lemma_election_e(ds, u);
        lemma_transfer_e_cases(ds, t, n, q, lg, u);
        assert(prefix_eq(elog, ds.term_log[t], n));
        assert(n <= elog.len());
        assert forall |k: int| #![trigger ds.term_log[u][k]] 0 <= k < n implies ds.term_log[u][k] == ds.term_log[t][k] by {
            assert(ds.term_log[u][k] == elog[k]);
        }
    }

    /// Every recorded term strictly between carries the prefix (the induction).
    pub proof fn lemma_intermediate_e(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires transfer_e_pre(ds, t, n, q, lg, u),
        ensures intermediate_prefixes(ds, t, n, u),
        decreases u, 0int,
    {
        assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t < t2 && t2 < u
            implies prefix_eq(ds.term_log[t2], ds.term_log[t], n) by
        {
            lemma_election_e(ds, t2);
            lemma_transfer_e(ds, t, n, q, lg, t2);
        }
    }

    /// The voter argument, ending in the election log.
    pub proof fn lemma_voter_e(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u),
            intermediate_prefixes(ds, t, n, u),
            exists |w: int| #![auto] q.contains(w) && ds.term_voters[u].contains(w),
        ensures prefix_eq(elog_of(ds, u), ds.term_log[t], n),
    {
        assert(voter_pre(ds, t, n, q, u)) by { reveal(transfer_inv_e); }
        lemma_commit_transfer_via_voter(ds, t, n, q, 0, u);
        lemma_elog_holds(ds, u, t, n);
    }

    /// The case split (S9 §4b, items 1-5).
    pub proof fn lemma_transfer_e_cases(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires transfer_e_pre(ds, t, n, q, lg, u), intermediate_prefixes(ds, t, n, u),
        ensures prefix_eq(elog_of(ds, u), ds.term_log[t], n),
        decreases u, 4int,
    {
        let elog = elog_of(ds, u);
        let ka = ds.term_conf_index[u];
        lemma_election_e(ds, u);
        if prefix_eq(elog, ds.term_log[t], n) {
        } else if ka > 0 && elog[ka - 1].term > t {
            lemma_case_newer_w(ds, Option::None, t, n, q, lg, u);
        } else if ka <= lg.len() && prefix_eq(elog, lg, ka) {
            lemma_case_in_log(ds, t, n, q, lg, u);
        } else {
            let a = conf_parent(elog, ka);
            lemma_conf_parent_facts(elog, ka);
            if a <= lg.len() && prefix_eq(lg, ds.commit_log, a) {
                lemma_case_parent_in_log(ds, t, n, q, lg, u);
            } else {
                lemma_case_overlap(ds, t, n, q, lg, u);
            }
        }
    }

    /// The election's configuration entry is in the committing log: the commit's entry is it,
    /// a child of it (the quorums meet), or past a committed child of it, whose certificate's
    /// quorum meets the election's and puts the child into the election log.
    pub proof fn lemma_case_in_log(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u), intermediate_prefixes(ds, t, n, u),
            ds.term_conf_index[u] <= lg.len(),
            prefix_eq(elog_of(ds, u), lg, ds.term_conf_index[u]),
        ensures prefix_eq(elog_of(ds, u), ds.term_log[t], n),
        decreases u, 2int,
    {
        let elog = elog_of(ds, u);
        let ka = ds.term_conf_index[u];
        let cfg0 = init_config_of(ds);
        let kb = last_conf_index(lg);
        lemma_election_e(ds, u);
        if ka >= n {
            assert forall |k: int| #![trigger elog[k]] 0 <= k < n implies elog[k] == ds.term_log[t][k] by {
                assert(elog[k] == lg[k]);
            }
            return;
        }
        lemma_last_conf_index_facts(lg);
        lemma_agree_conf(cfg0, elog, lg, ka);
        if ka > 0 { assert(is_conf_entry(lg, ka)); }
        assert(kb >= ka);
        lemma_fold_finite(cfg0, lg, kb, ds.num_servers);
        lemma_fold_finite(cfg0, lg, ka, ds.num_servers);
        if kb == ka {
            lemma_same_meets(fold_config(cfg0, lg, ka), fold_outgoing(cfg0, lg, ka));
            lemma_meet_voters(ds, u, q, fold_config(cfg0, lg, ka), fold_outgoing(cfg0, lg, ka));
            lemma_voter_e(ds, t, n, q, lg, u);
            return;
        }
        lemma_first_conf_entry_after(lg, ka, kb);
        let c = first_conf_entry_after(lg, ka, kb);
        lemma_first_child(lg, ka, c);
        lemma_parent_meets(cfg0, lg, c, ds.num_servers);
        if c == kb {
            lemma_meet_voters(ds, u, q, fold_config(cfg0, lg, kb), fold_outgoing(cfg0, lg, kb));
            lemma_voter_e(ds, t, n, q, lg, u);
        } else {
            lemma_inner_cert(ds, t, lg, c, kb);
            let ts = choose |ts: int| #![trigger ds.term_conf_certs.dom().contains((ts, c))]
                ts <= t && ds.term_conf_certs.dom().contains((ts, c));
            let cert = ds.term_conf_certs[(ts, c)];
            let clg = ds.term_log[ts].take(cert.commit);
            lemma_cert_event(ds, ts, c);
            // the certificate's configuration is the child's
            assert(prefix_eq(clg, lg, c)) by {
                assert forall |k: int| #![trigger clg[k]] 0 <= k < c implies clg[k] == lg[k] by {
                    assert(clg[k] == ds.commit_log[k]);
                }
            }
            lemma_agree_conf(cfg0, clg, lg, c);
            lemma_meet_voters(ds, u, cert.quorum, fold_config(cfg0, lg, c), fold_outgoing(cfg0, lg, c));
            lemma_intermediate_e(ds, ts, cert.commit, cert.quorum, clg, u);
            lemma_voter_e(ds, ts, cert.commit, cert.quorum, clg, u);
            // the election log holds the child, past its last configuration entry
            assert(elog[c - 1] == ds.term_log[ts][c - 1]);
            assert(clg[c - 1] == ds.term_log[ts][c - 1]);
            assert(is_conf_entry(elog, c));
            lemma_last_conf_index_facts(elog);
            assert(false);
        }
    }

    /// The election's parent entry is in the committing log, its configuration entry is not: the
    /// commit's entry is the parent (the quorums meet), a sibling, or past a committed sibling.
    pub proof fn lemma_case_parent_in_log(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u), intermediate_prefixes(ds, t, n, u),
            ds.term_conf_index[u] > 0,
            !(ds.term_conf_index[u] <= lg.len() && prefix_eq(elog_of(ds, u), lg, ds.term_conf_index[u])),
            elog_of(ds, u)[ds.term_conf_index[u] - 1].term <= t,
            conf_parent(elog_of(ds, u), ds.term_conf_index[u]) <= lg.len(),
            prefix_eq(lg, ds.commit_log, conf_parent(elog_of(ds, u), ds.term_conf_index[u])),
        ensures prefix_eq(elog_of(ds, u), ds.term_log[t], n),
        decreases u, 3int,
    {
        let elog = elog_of(ds, u);
        let ka = ds.term_conf_index[u];
        let cfg0 = init_config_of(ds);
        let kb = last_conf_index(lg);
        let a = conf_parent(elog, ka);
        lemma_election_e(ds, u);
        lemma_conf_parent_facts(elog, ka);
        lemma_elog_parent_committed(ds, u);
        // the election log and the committing log agree up to the parent
        assert(prefix_eq(elog, lg, a)) by {
            assert forall |k: int| #![trigger elog[k]] 0 <= k < a implies elog[k] == lg[k] by {
                assert(elog[k] == ds.commit_log[k]);
            }
        }
        lemma_agree_conf(cfg0, elog, lg, a);
        lemma_last_conf_index_facts(lg);
        if a > 0 { assert(is_conf_entry(lg, a)); }
        assert(kb >= a);
        lemma_parent_meets(cfg0, elog, ka, ds.num_servers);
        if kb == a {
            lemma_meet_voters(ds, u, q, fold_config(cfg0, lg, a), fold_outgoing(cfg0, lg, a));
            lemma_voter_e(ds, t, n, q, lg, u);
            return;
        }
        lemma_first_conf_entry_after(lg, a, kb);
        let c = first_conf_entry_after(lg, a, kb);
        lemma_first_child(lg, a, c);
        if c == kb {
            assert(prefix_eq(lg, elog, a));
            lemma_wit_e(ds, u, Option::None);
            lemma_sibling_w(ds, Option::None, t, n, q, lg, u);
        } else {
            lemma_inner_cert(ds, t, lg, c, kb);
            let ts = choose |ts: int| #![trigger ds.term_conf_certs.dom().contains((ts, c))]
                ts <= t && ds.term_conf_certs.dom().contains((ts, c));
            let cert = ds.term_conf_certs[(ts, c)];
            let clg = ds.term_log[ts].take(cert.commit);
            lemma_cert_event(ds, ts, c);
            assert(prefix_eq(clg, lg, c)) by {
                assert forall |k: int| #![trigger clg[k]] 0 <= k < c implies clg[k] == lg[k] by {
                    assert(clg[k] == ds.commit_log[k]);
                }
            }
            lemma_agree_conf(cfg0, clg, lg, c);
            assert(conf_parent(clg, c) == a);
            // distinct: the sibling's entry is not the election's (that one is not in lg)
            assert(!(c == ka && prefix_eq(elog, clg, ka))) by {
                if c == ka && prefix_eq(elog, clg, ka) {
                    assert forall |k: int| #![trigger elog[k]] 0 <= k < ka implies elog[k] == lg[k] by {
                        assert(elog[k] == clg[k]);
                    }
                }
            }
            assert(prefix_eq(clg, elog, a)) by {
                assert forall |k: int| #![trigger clg[k]] 0 <= k < a implies clg[k] == elog[k] by {
                    assert(clg[k] == ds.commit_log[k]);
                }
            }
            assert(transfer_e_pre(ds, ts, cert.commit, cert.quorum, clg, u));
            lemma_intermediate_e(ds, ts, cert.commit, cert.quorum, clg, u);
            lemma_wit_e(ds, u, Option::None);
            lemma_sibling_w(ds, Option::None, ts, cert.commit, cert.quorum, clg, u);
            // the election log holds the sibling
            assert(elog[c - 1] == ds.term_log[ts][c - 1]);
            assert(clg[c - 1] == ds.term_log[ts][c - 1]);
            assert(is_conf_entry(elog, c));
            lemma_last_conf_index_facts(elog);
            if c == ka {
                assert forall |k: int| #![trigger elog[k]] 0 <= k < ka implies elog[k] == lg[k] by {
                    assert(elog[k] == ds.term_log[ts][k]);
                    assert(clg[k] == ds.term_log[ts][k]);
                }
            }
            assert(false);
        }
    }

    /// The election's parent entry is committed (by a term below `u`), and the election log
    /// agrees with commit_log up to it.
    pub proof fn lemma_elog_parent_committed(ds: RaftDistributedState, u: int)
        requires transfer_inv_e(ds), ds.term_log.dom().contains(u), ds.term_conf_index[u] > 0,
        ensures ({
            let elog = elog_of(ds, u);
            let a = conf_parent(elog, ds.term_conf_index[u]);
            &&& a <= ds.commit_log.len()
            &&& prefix_eq(elog, ds.commit_log, a)
            &&& (a > 0 ==> exists |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                    ds.term_log.dom().contains(tc) && tc <= u - 1 && a <= ds.term_commit[tc])
        }),
    {
        let elog = elog_of(ds, u);
        let ka = ds.term_conf_index[u];
        lemma_election_e(ds, u);
        lemma_conf_parent_facts(elog, ka);
        let a = conf_parent(elog, ka);
        if a > 0 {
            assert(committed_in(ds, u - 1, elog, a));
        }
    }

    /// Neither the election's entry nor its parent is in the committing log: the parent was
    /// committed by a term below `u`, so the commit's prefix below it is commit_log's; the
    /// commit lies below the parent.
    pub proof fn lemma_case_overlap(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u), intermediate_prefixes(ds, t, n, u),
            ds.term_conf_index[u] > 0,
            !(conf_parent(elog_of(ds, u), ds.term_conf_index[u]) <= lg.len()
                && prefix_eq(lg, ds.commit_log, conf_parent(elog_of(ds, u), ds.term_conf_index[u]))),
        ensures prefix_eq(elog_of(ds, u), ds.term_log[t], n),
        decreases u, 2int,
    {
        let elog = elog_of(ds, u);
        let ka = ds.term_conf_index[u];
        let a = conf_parent(elog, ka);
        lemma_election_e(ds, u);
        lemma_elog_parent_committed(ds, u);
        assert(a > 0);
        let tp = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= u - 1 && a <= ds.term_commit[tc];
        let m = if n <= a { n } else { a };
        assert(CommitLogOk(ds)) by { reveal(transfer_inv_e); reveal(transfer_inv); }
        assert(prefix_eq(ds.commit_log, ds.term_log[tp], ds.term_commit[tp]));
        // the commit's term log agrees with commit_log up to m
        assert(prefix_eq(ds.term_log[t], ds.commit_log, m)) by {
            if tp == t {
            } else if tp < t {
                lemma_record_event(ds, tp);
                lemma_election_e(ds, t);
                lemma_transfer_e(ds, tp, ds.term_commit[tp], ds.term_commit_quorum[tp], ds.term_commit_log[tp], t);
                assert forall |k: int| #![trigger ds.term_log[t][k]] 0 <= k < m implies ds.term_log[t][k] == ds.commit_log[k] by {
                    assert(ds.term_log[t][k] == ds.term_log[tp][k]);
                }
            } else {
                assert(prefix_eq(ds.term_log[tp], ds.term_log[t], n));
                assert forall |k: int| #![trigger ds.term_log[t][k]] 0 <= k < m implies ds.term_log[t][k] == ds.commit_log[k] by {
                    assert(ds.term_log[t][k] == ds.term_log[tp][k]);
                }
            }
        }
        if n >= a {
            // then the parent is in the committing log
            assert(prefix_eq(lg, ds.commit_log, a)) by {
                assert forall |k: int| #![trigger lg[k]] 0 <= k < a implies lg[k] == ds.commit_log[k] by {
                    assert(lg[k] == ds.term_log[t][k]);
                }
            }
            assert(false);
        }
        assert forall |k: int| #![trigger elog[k]] 0 <= k < n implies elog[k] == ds.term_log[t][k] by {
            assert(elog[k] == ds.commit_log[k]);
        }
    }

    /// A configuration entry `k` of a commit event's log, of term `tau`: the log holds `tau`'s
    /// election log, and only entries of `tau` between it and `k`; it agrees with `tau`'s log
    /// up to `k` (an older term's entry) or up to the commit (the event's own term).
    pub proof fn lemma_event_run(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, k: int)
        requires transfer_inv_e(ds), event_shape(ds, t, n, q, lg), 1 <= k <= lg.len(),
        ensures ({
            let tau = lg[k - 1].term;
            let e = elog_of(ds, tau).len() as int;
            &&& ds.term_log.dom().contains(tau)
            &&& tau <= t
            &&& e < k
            &&& prefix_eq(lg, elog_of(ds, tau), e)
            &&& (forall |i: int| #![trigger lg[i]] e <= i < k ==> lg[i].term == tau)
            &&& prefix_eq(lg, ds.term_log[tau], if tau == t { n } else { k })
        }),
    {
        let tau = lg[k - 1].term;
        if tau < t {
            assert(ds.term_log.dom().contains(tau) && prefix_eq(lg, ds.term_log[tau], k));
        }
        assert(ds.term_log.dom().contains(tau));
        lemma_election_e(ds, tau);
        let tl = ds.term_log[tau];
        let el = elog_of(ds, tau);
        let e = el.len() as int;
        let m = if tau == t { n } else { k };
        assert(prefix_eq(lg, tl, m));
        // the last entry of the agreement is of term tau, past the election log
        assert(tl[m - 1].term == tau) by {
            if tau == t { } else { assert(tl[k - 1] == lg[k - 1]); }
        }
        assert(e < m) by {
            if e >= m {
                assert(tl[m - 1] == el[m - 1]);
                assert(el[m - 1].term <= el[e - 1].term);
            }
        }
        assert(e < k) by {
            if tau == t && k <= n {
                assert(tl[k - 1] == lg[k - 1]);
                if e >= k {
                    assert(tl[k - 1] == el[k - 1]);
                    assert(el[k - 1].term <= el[e - 1].term);
                }
            }
        }
        assert forall |i: int| #![trigger lg[i]] 0 <= i < e implies lg[i] == el[i] by {
            assert(lg[i] == tl[i]);
            assert(tl[i] == el[i]);
        }
        assert forall |i: int| #![trigger lg[i]] e <= i < k implies lg[i].term == tau by {
            if i < m {
                assert(lg[i] == tl[i]);
                assert(tl[i].term == tau);
            } else {
                // the event's own term, past its commit: ascending terms, none above t
                assert(tau == t);
                assert(lg[n - 1] == tl[n - 1]);
                assert(lg[n - 1].term <= lg[i].term);
            }
        }
    }

    /// The election of `tau` was made under the parent of a configuration entry `k` of `tau`
    /// in a log that holds `tau`'s election log and only `tau`'s entries between it and `k`,
    /// when the parent's entry is older than `tau`.
    pub proof fn lemma_election_at_parent(ds: RaftDistributedState, tau: int, lg: Seq<LLogEntry>, k: int)
        requires
            transfer_inv_e(ds), ds.term_log.dom().contains(tau),
            is_conf_entry(lg, k),
            elog_of(ds, tau).len() < k,
            prefix_eq(lg, elog_of(ds, tau), elog_of(ds, tau).len() as int),
            forall |i: int| #![trigger lg[i]] elog_of(ds, tau).len() <= i < k ==> lg[i].term == tau,
            conf_parent(lg, k) > 0 ==> lg[conf_parent(lg, k) - 1].term < tau,
        ensures
            ds.term_config[tau] == fold_config(init_config_of(ds), lg, conf_parent(lg, k)),
            ds.term_outgoing[tau] == fold_outgoing(init_config_of(ds), lg, conf_parent(lg, k)),
    {
        let el = elog_of(ds, tau);
        let e = el.len() as int;
        let a = conf_parent(lg, k);
        lemma_election_e(ds, tau);
        lemma_conf_parent_facts(lg, k);
        assert(a <= e) by {
            if a > e { assert(lg[a - 1].term == tau); }
        }
        assert forall |j: int| #![trigger is_conf_entry(lg, j)] a < j <= e implies !is_conf_entry(lg, j) by {}
        lemma_last_conf_index_take(lg, a, e);
        assert(el =~= lg.take(e));
        assert(prefix_eq(el, lg, a));
        lemma_agree_conf(init_config_of(ds), el, lg, a);
    }

    // =====================================================================
    // Election witnesses: the recorded election of `u`, or a candidate at `u`
    // =====================================================================

    pub open spec fn wit_log(ds: RaftDistributedState, u: int, cand: Option<int>) -> Seq<LLogEntry> {
        match cand {
            Option::Some(i) => ds.server_states[i].log,
            Option::None => elog_of(ds, u),
        }
    }

    pub open spec fn wit_k(ds: RaftDistributedState, u: int, cand: Option<int>) -> int {
        last_conf_index(wit_log(ds, u, cand))
    }

    /// The witness's voters (the recorded voters within the configuration, or the votes the
    /// candidate counted).
    pub open spec fn wit_q(ds: RaftDistributedState, u: int, cand: Option<int>) -> Set<int> {
        match cand {
            Option::Some(i) => ds.server_states[i].votes_granted,
            Option::None => term_voters_q(ds, u),
        }
    }

    pub open spec fn wit_ok(ds: RaftDistributedState, u: int, cand: Option<int>) -> bool {
        &&& transfer_inv_e(ds)
        &&& ds.term_log.dom().contains(u)
        &&& match cand {
            Option::Some(i) => {
                &&& election_inv(ds)
                &&& 0 <= i < ds.num_servers
                &&& ds.server_states[i].role is Candidate
                &&& ds.server_states[i].current_term == u
                &&& election_quorum_ok(ds.server_states[i])
            },
            Option::None => true,
        }
    }

    /// The witness's facts: its quorum is of the last configuration entry of its log, which
    /// came from leaders.
    pub proof fn lemma_wit_e(ds: RaftDistributedState, u: int, cand: Option<int>)
        requires wit_ok(ds, u, cand),
        ensures ({
            let lw = wit_log(ds, u, cand);
            let k = wit_k(ds, u, cand);
            let cfg0 = init_config_of(ds);
            &&& 0 <= k <= lw.len()
            &&& (k > 0 ==> is_conf_entry(lw, k))
            &&& quorum_ok(wit_q(ds, u, cand), fold_config(cfg0, lw, k), fold_outgoing(cfg0, lw, k))
            &&& log_from_leaders(ds, lw)
            &&& terms_monotone(lw)
            &&& last_term(lw) < u
            &&& entries_ok(ds, lw)
            &&& conf_entries_in_universe(lw, ds.num_servers)
            &&& cfg0.subset_of(Set::<int>::range(0, ds.num_servers))
            &&& (cand is None ==> k == ds.term_conf_index[u])
            &&& u >= 0
        }),
    {
        lemma_election_e(ds, u);
        lemma_last_conf_index_facts(wit_log(ds, u, cand));
        match cand {
            Option::None => {},
            Option::Some(i) => {
                lemma_candidate_facts_e(ds, i);
            },
        }
    }

    /// A candidate's facts, in the eager discipline.
    pub proof fn lemma_candidate_facts_e(ds: RaftDistributedState, i: int)
        requires
            transfer_inv_e(ds), election_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Candidate,
            election_quorum_ok(ds.server_states[i]),
        ensures ({
            let s = ds.server_states[i];
            let cfg0 = init_config_of(ds);
            let k = last_conf_index(s.log);
            &&& quorum_ok(s.votes_granted, fold_config(cfg0, s.log, k), fold_outgoing(cfg0, s.log, k))
            &&& log_from_leaders(ds, s.log)
            &&& terms_monotone(s.log)
            &&& last_term(s.log) < s.current_term
            &&& entries_ok(ds, s.log)
            &&& conf_entries_in_universe(s.log, ds.num_servers)
            &&& conf_committed_by(ds, s.current_term, s.log)
        }),
    {
        reveal(election_inv);
        reveal(transfer_inv_e);
        reveal(transfer_inv);
        let s = ds.server_states[i];
        assert(conf_srv_ok(init_config_of(ds), conf_eager_of(ds), s));
        lemma_quorum_config_nonempty(s.votes_granted, s.config, s.outgoing);
        assert(loaded(s));
        assert(visible_log(ds, i) == s.log);
        assert forall |j: int, k: int| #![trigger s.log[j], s.log[k]] 0 <= j <= k < s.log.len() implies s.log[j].term <= s.log[k].term by {
            assert(ds.server_states[i].log[j].term <= ds.server_states[i].log[k].term);
        }
        lemma_from_leaders_ok(ds, s.log);
        assert(conf_committed_log(s.log, s.commit_index));
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(s.log, j1), is_conf_entry(s.log, j2)]
            is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2) && j1 < j2 implies committed_in(ds, s.current_term, s.log, j1) by {
            assert(s.commit_index >= j1);
        }
    }

    /// The voter argument for a witness. A candidate's needs the prefix at `u` itself (its
    /// voters may have voted after `u`'s election).
    pub proof fn lemma_voter_w(ds: RaftDistributedState, cand: Option<int>, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u),
            intermediate_prefixes(ds, t, n, u),
            wit_ok(ds, u, cand),
            cand is Some ==> prefix_eq(ds.term_log[u], ds.term_log[t], n),
            exists |w: int| #![auto] q.contains(w) && wit_q(ds, u, cand).contains(w),
        ensures prefix_eq(wit_log(ds, u, cand), ds.term_log[t], n),
    {
        let w = choose |w: int| #![auto] q.contains(w) && wit_q(ds, u, cand).contains(w);
        match cand {
            Option::None => {
                assert(q.contains(w) && ds.term_voters[u].contains(w));
                lemma_voter_e(ds, t, n, q, lg, u);
            },
            Option::Some(i) => {
                assert(0 <= w < ds.num_servers && replicated(ds, t, n, w));
                assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                    ds.term_log.dom().contains(t2) && t < t2 && t2 <= ds.server_states[i].current_term
                    implies prefix_eq(ds.term_log[t2], ds.term_log[t], n) by {}
                lemma_candidate_holds_cert_prefix(ds, i, t, n, w);
            },
        }
    }

    /// Two quorums of configurations whose quorums meet.
    pub proof fn lemma_meet_q(c1: Set<int>, o1: Set<int>, c2: Set<int>, o2: Set<int>, q1: Set<int>, q2: Set<int>)
        requires quorums_meet(c1, o1, c2, o2), quorum_ok(q1, c1, o1), quorum_ok(q2, c2, o2),
        ensures exists |w: int| #![auto] q1.contains(w) && q2.contains(w),
    {
        let w = choose |w: int| q1.contains(w) && q2.contains(w);
        assert(q1.contains(w) && q2.contains(w));
    }

    /// The witness's configuration entry is newer than the commit: the induction at its term.
    pub proof fn lemma_case_newer_w(ds: RaftDistributedState, cand: Option<int>, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u), wit_ok(ds, u, cand),
            wit_k(ds, u, cand) > 0,
            wit_log(ds, u, cand)[wit_k(ds, u, cand) - 1].term > t,
        ensures prefix_eq(wit_log(ds, u, cand), ds.term_log[t], n),
        decreases u, 1int,
    {
        let lw = wit_log(ds, u, cand);
        let ka = wit_k(ds, u, cand);
        lemma_wit_e(ds, u, cand);
        let ta = lw[ka - 1].term;
        assert(ds.term_log.dom().contains(ta) && ds.term_log[ta].len() > ka - 1 && prefix_eq(lw, ds.term_log[ta], ka));
        assert(ta <= last_term(lw)) by { assert(lw[ka - 1].term <= lw[lw.len() - 1].term); }
        lemma_election_e(ds, ta);
        lemma_transfer_e(ds, t, n, q, lg, ta);
        let tl = ds.term_log[ta];
        assert(TermLogsWellFormed(ds)) by { reveal(transfer_inv_e); reveal(transfer_inv); }
        assert(terms_monotone(tl));
        assert(tl[ka - 1] == lw[ka - 1]);
        assert(tl[n - 1] == ds.term_log[t][n - 1]);
        assert(n < ka) by { if n >= ka { assert(tl[ka - 1].term <= tl[n - 1].term); } }
        assert forall |k: int| #![trigger lw[k]] 0 <= k < n implies lw[k] == ds.term_log[t][k] by {
            assert(lw[k] == tl[k]);
        }
    }

    // =====================================================================
    // Siblings
    // =====================================================================

    /// The witness's configuration entry and the commit event's last one are distinct children
    /// of one parent, agreed on by both logs.
    pub open spec fn sibling_pre_w(ds: RaftDistributedState, cand: Option<int>, lg: Seq<LLogEntry>, u: int) -> bool {
        let lw = wit_log(ds, u, cand);
        let ka = wit_k(ds, u, cand);
        let kd = last_conf_index(lg);
        let a = conf_parent(lw, ka);
        &&& ka > 0
        &&& kd > 0
        &&& is_conf_entry(lg, kd)
        &&& conf_parent(lg, kd) == a
        &&& a <= lg.len()
        &&& prefix_eq(lg, lw, a)
        &&& !(kd == ka && prefix_eq(lw, lg, ka))
    }

    /// The recursion rank of the sibling lemmas: a candidate's may use the transfer at `u`.
    pub open spec fn sib_rank(cand: Option<int>, base: int) -> int {
        if cand is Some { base + 7 } else { base }
    }

    /// The sibling lemma (S9 §4b): the witness's configuration entry `A` and a commit event's
    /// `D` are distinct children of one committed parent. The witness's log carries the
    /// commit's prefix, or there is a contradiction.
    pub proof fn lemma_sibling_w(ds: RaftDistributedState, cand: Option<int>, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u), intermediate_prefixes(ds, t, n, u), wit_ok(ds, u, cand),
            cand is Some ==> prefix_eq(ds.term_log[u], ds.term_log[t], n),
            sibling_pre_w(ds, cand, lg, u),
        ensures prefix_eq(wit_log(ds, u, cand), ds.term_log[t], n),
        decreases u, sib_rank(cand, 2),
    {
        let lw = wit_log(ds, u, cand);
        let ka = wit_k(ds, u, cand);
        let kd = last_conf_index(lg);
        lemma_wit_e(ds, u, cand);
        let ta = lw[ka - 1].term;
        let td = lg[kd - 1].term;
        if ta > t {
            lemma_case_newer_w(ds, cand, t, n, q, lg, u);
        } else if ta == td {
            lemma_sibling_same_term_w(ds, cand, t, n, q, lg, u);
        } else if ta < td {
            lemma_sibling_newer_commit_w(ds, cand, t, n, q, lg, u);
        } else {
            lemma_sibling_newer_election_w(ds, cand, t, n, q, lg, u);
        }
    }

    /// Siblings of one term: impossible (a term log only grows, so the later one's parent is
    /// the earlier one), unless the witness's log carries the commit's prefix.
    pub proof fn lemma_sibling_same_term_w(ds: RaftDistributedState, cand: Option<int>, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u), wit_ok(ds, u, cand),
            sibling_pre_w(ds, cand, lg, u),
            wit_log(ds, u, cand)[wit_k(ds, u, cand) - 1].term <= t,
            wit_log(ds, u, cand)[wit_k(ds, u, cand) - 1].term == lg[last_conf_index(lg) - 1].term,
        ensures prefix_eq(wit_log(ds, u, cand), ds.term_log[t], n),
    {
        let lw = wit_log(ds, u, cand);
        let ka = wit_k(ds, u, cand);
        let kd = last_conf_index(lg);
        let a = conf_parent(lw, ka);
        lemma_wit_e(ds, u, cand);
        lemma_last_conf_index_facts(lg);
        let tau = lw[ka - 1].term;
        let tl = ds.term_log[tau];
        assert(ds.term_log.dom().contains(tau) && prefix_eq(lw, tl, ka));
        lemma_event_run(ds, t, n, q, lg, kd);
        let md = if tau == t { n } else { kd };
        assert(prefix_eq(lg, tl, md));
        lemma_conf_parent_facts(lw, ka);
        lemma_conf_parent_facts(lg, kd);
        if tau == t && ka > n {
            assert forall |i: int| #![trigger lw[i]] 0 <= i < n implies lw[i] == ds.term_log[t][i] by {}
            return;
        }
        if ka == kd {
            assert(prefix_eq(lw, lg, ka)) by {
                assert forall |i: int| #![trigger lw[i]] 0 <= i < ka implies lw[i] == lg[i] by {
                    assert(lw[i] == tl[i]);
                    assert(lg[i] == tl[i]);
                }
            }
        } else if ka < kd {
            assert(lg[ka - 1] == tl[ka - 1]);
            assert(is_conf_entry(lg, ka));
        } else {
            assert(kd <= md);
            assert(lw[kd - 1] == tl[kd - 1]);
            assert(lg[kd - 1] == tl[kd - 1]);
            assert(is_conf_entry(lw, kd));
        }
    }

    /// The commit's entry is the newer sibling: it refines the parent (the quorums meet), or its
    /// term's barrier, made under the parent, came before it; the witness's log then holds the
    /// barrier and the older sibling below it, which the newer one's log did not.
    pub proof fn lemma_sibling_newer_commit_w(ds: RaftDistributedState, cand: Option<int>, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u), intermediate_prefixes(ds, t, n, u), wit_ok(ds, u, cand),
            cand is Some ==> prefix_eq(ds.term_log[u], ds.term_log[t], n),
            sibling_pre_w(ds, cand, lg, u),
            wit_log(ds, u, cand)[wit_k(ds, u, cand) - 1].term < lg[last_conf_index(lg) - 1].term,
        ensures prefix_eq(wit_log(ds, u, cand), ds.term_log[t], n),
        decreases u, sib_rank(cand, 1),
    {
        let lw = wit_log(ds, u, cand);
        let ka = wit_k(ds, u, cand);
        let kd = last_conf_index(lg);
        let a = conf_parent(lw, ka);
        let cfg0 = init_config_of(ds);
        let n_s = ds.num_servers;
        lemma_wit_e(ds, u, cand);
        lemma_last_conf_index_facts(lg);
        lemma_conf_parent_facts(lw, ka);
        lemma_conf_parent_facts(lg, kd);
        let ta = lw[ka - 1].term;
        let tdd = lg[kd - 1].term;
        lemma_event_run(ds, t, n, q, lg, kd);
        lemma_agree_conf(cfg0, lg, lw, a);
        let pa = fold_config(cfg0, lg, a);
        let po = fold_outgoing(cfg0, lg, a);
        let wq = wit_q(ds, u, cand);
        lemma_parent_meets(cfg0, lw, ka, n_s);
        assert(entry_ok(ds, lg, kd));
        lemma_last_config_whole(cfg0, lg);
        assert(quorum_ok(q, fold_config(cfg0, lg, kd), fold_outgoing(cfg0, lg, kd)));
        if quorum_refines(fold_config(cfg0, lg, kd), fold_outgoing(cfg0, lg, kd), pa, po) {
            assert(quorum_ok(q, pa, po));
            lemma_meet_q(fold_config(cfg0, lw, ka), fold_outgoing(cfg0, lw, ka), pa, po, wq, q);
            lemma_voter_w(ds, cand, t, n, q, lg, u);
            return;
        }
        // the barrier of the newer sibling's term, made under the parent
        assert(ds.term_barrier.dom().contains(tdd) && ds.term_barrier[tdd].commit < kd);
        let b = ds.term_barrier[tdd];
        let blog = ds.term_barrier_log[tdd];
        lemma_barrier_event(ds, tdd);
        if a > 0 {
            assert(lg[a - 1] == lw[a - 1]);
            assert(lw[a - 1].term <= lw[ka - 1].term);
        }
        lemma_election_at_parent(ds, tdd, lg, kd);
        assert(quorum_ok(b.quorum, pa, po));
        lemma_meet_q(fold_config(cfg0, lw, ka), fold_outgoing(cfg0, lw, ka), pa, po, wq, b.quorum);
        assert(transfer_e_pre(ds, tdd, b.commit, b.quorum, blog, u));
        lemma_intermediate_e(ds, tdd, b.commit, b.quorum, blog, u);
        if cand is Some {
            lemma_transfer_e(ds, tdd, b.commit, b.quorum, blog, u);
        }
        lemma_voter_w(ds, cand, tdd, b.commit, b.quorum, blog, u);
        // the witness's log holds the barrier, and its own entry below it
        let bc = b.commit;
        assert(lw[bc - 1] == ds.term_log[tdd][bc - 1]);
        assert(ka < bc) by {
            if ka >= bc { assert(lw[bc - 1].term <= lw[ka - 1].term); }
        }
        let md = if tdd == t { n } else { kd };
        assert(bc <= md);
        assert(lg[ka - 1] == ds.term_log[tdd][ka - 1]);
        assert(lw[ka - 1] == ds.term_log[tdd][ka - 1]);
        assert(is_conf_entry(lg, ka));
    }

    /// The witness's entry is the newer sibling: it refines the parent (the quorums meet), or
    /// its term's barrier came before it; the commit's log, at that term or (by the induction)
    /// carried past the barrier, puts the older sibling into the newer one's log.
    pub proof fn lemma_sibling_newer_election_w(ds: RaftDistributedState, cand: Option<int>, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>, u: int)
        requires
            transfer_e_pre(ds, t, n, q, lg, u), intermediate_prefixes(ds, t, n, u), wit_ok(ds, u, cand),
            cand is Some ==> prefix_eq(ds.term_log[u], ds.term_log[t], n),
            sibling_pre_w(ds, cand, lg, u),
            wit_log(ds, u, cand)[wit_k(ds, u, cand) - 1].term <= t,
            lg[last_conf_index(lg) - 1].term < wit_log(ds, u, cand)[wit_k(ds, u, cand) - 1].term,
        ensures prefix_eq(wit_log(ds, u, cand), ds.term_log[t], n),
        decreases u, 1int,
    {
        let lw = wit_log(ds, u, cand);
        let ka = wit_k(ds, u, cand);
        let kd = last_conf_index(lg);
        let a = conf_parent(lw, ka);
        let cfg0 = init_config_of(ds);
        let n_s = ds.num_servers;
        lemma_wit_e(ds, u, cand);
        lemma_last_conf_index_facts(lg);
        lemma_conf_parent_facts(lw, ka);
        lemma_conf_parent_facts(lg, kd);
        let ta = lw[ka - 1].term;
        let tdd = lg[kd - 1].term;
        lemma_agree_conf(cfg0, lg, lw, a);
        let pa = fold_config(cfg0, lg, a);
        let po = fold_outgoing(cfg0, lg, a);
        let wq = wit_q(ds, u, cand);
        assert(entry_ok(ds, lw, ka));
        if quorum_refines(fold_config(cfg0, lw, ka), fold_outgoing(cfg0, lw, ka), pa, po) {
            lemma_parent_meets(cfg0, lg, kd, n_s);
            lemma_last_config_whole(cfg0, lg);
            assert(quorum_ok(wq, pa, po));
            assert(quorum_ok(q, fold_config(cfg0, lg, kd), fold_outgoing(cfg0, lg, kd)));
            lemma_meet_q(fold_config(cfg0, lg, kd), fold_outgoing(cfg0, lg, kd), pa, po, q, wq);
            lemma_voter_w(ds, cand, t, n, q, lg, u);
            return;
        }
        assert(ds.term_barrier.dom().contains(ta) && ds.term_barrier[ta].commit < ka);
        let tl = ds.term_log[ta];
        assert(ds.term_log.dom().contains(ta) && prefix_eq(lw, tl, ka));
        // the older sibling sits below the commit in the commit's term log
        assert(lg[n - 1] == ds.term_log[t][n - 1]);
        assert(kd < n) by {
            if kd >= n { assert(lg[n - 1].term <= lg[kd - 1].term); }
        }
        assert(lg[kd - 1] == ds.term_log[t][kd - 1]);
        assert(TermLogsWellFormed(ds)) by { reveal(transfer_inv_e); reveal(transfer_inv); }
        if t == ta {
            assert(terms_monotone(tl));
            assert(kd < ka) by {
                if kd >= ka { assert(tl[ka - 1].term <= tl[kd - 1].term); }
            }
        } else {
            let b = ds.term_barrier[ta];
            let blog = ds.term_barrier_log[ta];
            lemma_barrier_event(ds, ta);
            assert(transfer_e_pre(ds, ta, b.commit, b.quorum, blog, t));
            lemma_election_e(ds, t);
            lemma_transfer_e(ds, ta, b.commit, b.quorum, blog, t);
            let bc = b.commit;
            let tlt = ds.term_log[t];
            assert(terms_monotone(tlt));
            assert(tlt[bc - 1] == tl[bc - 1]);
            assert(kd < bc) by {
                if kd >= bc { assert(tlt[bc - 1].term <= tlt[kd - 1].term); }
            }
            assert(tl[kd - 1] == tlt[kd - 1]);
        }
        assert(lw[kd - 1] == tl[kd - 1]);
        assert(is_conf_entry(lw, kd));
    }

} // verus!

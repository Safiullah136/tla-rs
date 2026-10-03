//! [D0] The combined progress-tracking protocol (Combined.thy, ITP 2021
//! section 6): the exchange protocol over pointstamps `(location, time)`
//! ordered by could-result-in, together with one local propagation per
//! worker. A received progress message is applied to the receiver's
//! pointstamps (`cm_all`); a worker propagates until its worklists are
//! empty and is then initialized. Safety (`safe_combined`): every
//! initialized worker's implication frontier at `loc2` accounts for every
//! pointstamp `(loc1, t)` present anywhere in the system, along every path
//! summary from `loc1` to `loc2`.
//!
//! Two departures from the Isabelle model, both widenings that keep the
//! statement: `cm_all` is defined by its counts rather than as a fold of
//! guarded `change_multiplicity` steps (the guard is a proof device there,
//! here `InvMsgInGlob` plays its part directly), and `propagate_all` is
//! witnessed by a chain of `propagate` steps ending with empty worklists.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::graph::*;
use crate::protocol::Timely::exchange::*;
use crate::protocol::Timely::exchange_inv::*;
use crate::protocol::Timely::exchange_mono::*;
use crate::protocol::Timely::exchange_safety::*;
use crate::protocol::Timely::propagate::*;
use crate::protocol::Timely::propagate_safety::*;

verus! {

    // -----------------------------------------------------------------
    // The could-result-in order on pointstamps
    // -----------------------------------------------------------------

    /// `(l1, t1)` could result in `(l2, t2)`: they are equal, or some path
    /// summary from `l1` to `l2` takes `t1` to at most `t2`. (Equality is
    /// included so that the order is reflexive at every pointstamp, those
    /// at non-existent locations included: the exchange protocol's order
    /// ranges over all of them, and in a run they carry no records.)
    pub open spec fn cri_le<T, S>(g: Dataflow<T, S>, a: (int, T), b: (int, T)) -> bool {
        ||| a == b
        ||| exists|s: S| #[trigger] is_path_sum(g, a.0, b.0, s) && g.po.le(g.results_in(a.1, s), b.1)
    }

    pub open spec fn cri_po<T, S>(g: Dataflow<T, S>) -> PO<(int, T)> {
        PO { le: |a: (int, T), b: (int, T)| cri_le(g, a, b) }
    }

    pub proof fn lemma_cri_trans<T, S>(g: Dataflow<T, S>, a: (int, T), b: (int, T), c: (int, T))
        requires g.wf(), cri_le(g, a, b), cri_le(g, b, c),
        ensures cri_le(g, a, c),
    {
        if a == b || b == c {
        } else {
            let s1 = choose|s: S| #[trigger] is_path_sum(g, a.0, b.0, s) && g.po.le(g.results_in(a.1, s), b.1);
            let s2 = choose|s: S| #[trigger] is_path_sum(g, b.0, c.0, s) && g.po.le(g.results_in(b.1, s), c.1);
            lemma_is_path_sum_trans(g, a.0, b.0, c.0, s1, s2);
            let s3 = g.sm.plus(s1, s2);
            lemma_results_in_compose(g, a.1, s1, s2);
            lemma_results_in_mono_t(g, g.results_in(a.1, s1), b.1, s2);
            assert((g.po.le)(g.results_in(g.results_in(a.1, s1), s2), g.results_in(b.1, s2)) && (g.po.le)(g.results_in(b.1, s2), c.1));
            assert(g.po.le(g.results_in(a.1, s3), c.1));
            assert(is_path_sum(g, a.0, c.0, s3) && g.po.le(g.results_in(a.1, s3), c.1));
        }
    }

    pub proof fn lemma_cri_antisym<T, S>(g: Dataflow<T, S>, a: (int, T), b: (int, T))
        requires g.wf(), g.no_zero_cycle(), cri_le(g, a, b), cri_le(g, b, a),
        ensures a == b,
    {
        if a == b {
        } else {
            let s1 = choose|s: S| #[trigger] is_path_sum(g, a.0, b.0, s) && g.po.le(g.results_in(a.1, s), b.1);
            let s2 = choose|s: S| #[trigger] is_path_sum(g, b.0, a.0, s) && g.po.le(g.results_in(b.1, s), a.1);
            let xs = choose|xs: Seq<Edge<S>>| #[trigger] path(g, a.0, b.0, xs) && s1 == path_sum(g, xs);
            let ys = choose|ys: Seq<Edge<S>>| #[trigger] path(g, b.0, a.0, ys) && s2 == path_sum(g, ys);
            lemma_path_trans(g, a.0, b.0, a.0, xs, ys);
            let s3 = g.sm.plus(s1, s2);
            // a.1 <= results_in a.1 (s1 + s2) <= a.1
            lemma_results_in_compose(g, a.1, s1, s2);
            lemma_results_in_mono_t(g, g.results_in(a.1, s1), b.1, s2);
            assert((g.po.le)(g.results_in(g.results_in(a.1, s1), s2), g.results_in(b.1, s2)) && (g.po.le)(g.results_in(b.1, s2), a.1));
            assert(g.po.le(g.results_in(a.1, s3), a.1));
            if (xs + ys).len() > 0 {
                // a proper cycle: contradiction with no_zero_cycle
                assert(path(g, a.0, a.0, xs + ys) && (xs + ys).len() > 0);
                assert(g.po.lt(a.1, (g.results_in)(a.1, path_sum(g, xs + ys))));
                assert((g.po.le)(a.1, g.results_in(a.1, s3)) && (g.po.le)(g.results_in(a.1, s3), a.1));
                assert(false);
            } else {
                // both paths are empty: same location, zero summaries, t1 <= t2 <= t1
                assert(xs.len() == 0 && ys.len() == 0);
                assert(a.0 == b.0);
                assert(s1 == g.sm.zero && s2 == g.sm.zero);
                lemma_results_in_zero(g, a.1);
                lemma_results_in_zero(g, b.1);
                assert((g.po.le)(a.1, b.1) && (g.po.le)(b.1, a.1));
                assert(a.1 == b.1);
                assert(false);
            }
        }
    }

    /// Could-result-in is a partial order on pointstamps, which is what the
    /// exchange protocol asks of its order.
    pub proof fn lemma_cri_wf<T, S>(g: Dataflow<T, S>)
        requires g.wf(), g.no_zero_cycle(),
        ensures cri_po(g).wf(),
    {
        let po = cri_po(g);
        assert forall|a: (int, T)| #[trigger] (po.le)(a, a) by {}
        assert forall|a: (int, T), b: (int, T)| #[trigger] (po.le)(a, b) && #[trigger] (po.le)(b, a) implies a == b by {
            lemma_cri_antisym(g, a, b);
        }
        assert forall|a: (int, T), b: (int, T), c: (int, T)| #[trigger] (po.le)(a, b) && #[trigger] (po.le)(b, c) implies (po.le)(a, c) by {
            lemma_cri_trans(g, a, b, c);
        }
    }

    /// From `y` could-result-in `(loc1, t)` with `loc1` a location: a path
    /// summary from `y`'s location to `loc1` taking `y`'s time to at most `t`.
    pub proof fn lemma_cri_path<T, S>(g: Dataflow<T, S>, y: (int, T), loc1: int, t: T)
        requires g.wf(), g.loc_ok(loc1), cri_le(g, y, (loc1, t)),
        ensures exists|s0: S| #[trigger] is_path_sum(g, y.0, loc1, s0) && g.po.le(g.results_in(y.1, s0), t),
    {
        if y == (loc1, t) {
            lemma_path_empty(g, loc1);
            lemma_results_in_zero(g, t);
            assert(is_path_sum(g, y.0, loc1, g.sm.zero) && g.po.le(g.results_in(y.1, g.sm.zero), t));
        }
    }

    // -----------------------------------------------------------------
    // Configurations and the actions
    // -----------------------------------------------------------------

    pub struct CConfig<T> {
        /// The exchange protocol over pointstamps `(location, time)`.
        pub exch: EConfig<(int, T)>,
        /// One local propagation per worker.
        pub prop: Seq<PConfig<T>>,
        /// Whether the worker has completed a propagation.
        pub init: Seq<bool>,
    }

    impl<T> CConfig<T> {
        pub open spec fn shape_ok<S>(self, g: Dataflow<T, S>) -> bool {
            &&& self.exch.shape_ok()
            &&& self.prop.len() == self.exch.n
            &&& self.init.len() == self.exch.n
            &&& forall|p: int| 0 <= p < self.exch.n ==> #[trigger] self.prop[p].shape_ok(g)
        }
    }

    /// The pointstamps `m` of a progress message, per location (`slice`
    /// takes the first component).
    pub open spec fn msg_at<T>(m: ZMset<(int, T)>, loc: int) -> ZMset<T> {
        slice(m, loc)
    }

    /// Applying a progress message to a worker's pointstamps: every location's
    /// counts change by the message's, and every worklist takes the change of
    /// its pointstamp frontier (Isabelle `cm_all`, by counts).
    pub open spec fn cm_all<T, S>(g: Dataflow<T, S>, c: PConfig<T>, m: ZMset<(int, T)>) -> PConfig<T> {
        PConfig {
            nl: c.nl,
            pts: Seq::new(c.nl as nat, |l: int| c.pts[l].add(msg_at(m, l))),
            imp: c.imp,
            work: Seq::new(c.nl as nat, |l: int| c.work[l].add(frontier_changes(g.po, c.pts[l].add(msg_at(m, l)), c.pts[l]))),
        }
    }

    /// One `propagate` step, at some location and timestamp.
    pub open spec fn propagate_step<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>) -> bool {
        exists|loc: int, t: T| #[trigger] next_propagate(g, c0, c1, loc, t)
    }

    /// A chain of `propagate` steps.
    pub open spec fn propagate_chain<T, S>(g: Dataflow<T, S>, b: Seq<PConfig<T>>) -> bool {
        &&& b.len() > 0
        &&& forall|i: int| 0 <= i < b.len() - 1 ==> #[trigger] propagate_step(g, b[i], b[i + 1])
    }

    /// Isabelle `propagate_all`: `c1` is reached from `c0` by propagating until every worklist is empty.
    pub open spec fn propagate_all<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>) -> bool {
        exists|b: Seq<PConfig<T>>| #[trigger] propagate_chain(g, b) && b[0] == c0 && b.last() == c1 && all_work_empty(c1)
    }

    pub open spec fn c_init<T, S>(g: Dataflow<T, S>, c: CConfig<T>) -> bool {
        &&& c.shape_ok(g)
        &&& forall|p: int| 0 <= p < c.exch.n ==> !(#[trigger] c.init[p])
        &&& crate::protocol::Timely::exchange::init_config(c.exch)
        &&& forall|p: int| 0 <= p < c.exch.n ==> crate::protocol::Timely::propagate::init_config(g, #[trigger] c.prop[p])
        &&& forall|p: int, loc: int, t: T| 0 <= p < c.exch.n && 0 <= loc < g.nl ==>
                #[trigger] c.prop[p].pts[loc].zcount(t) == c.exch.glob[p].zcount((loc, t))
    }

    pub open spec fn c_next_performop<T, S>(
        g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>, p: int,
        neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>,
    ) -> bool {
        &&& next_performop(cri_po(g), c0.exch, c1.exch, p, neg, mint_msg, mint_self)
        &&& c1.prop == c0.prop
        &&& c1.init == c0.init
    }

    pub open spec fn c_next_recvcap<T, S>(g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>, p: int, x: (int, T)) -> bool {
        &&& next_recvcap(c0.exch, c1.exch, p, x)
        &&& c1.prop == c0.prop
        &&& c1.init == c0.init
    }

    pub open spec fn c_next_sendupd<T, S>(g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>, p: int, tt: Set<(int, T)>) -> bool {
        &&& next_sendupd(cri_po(g), c0.exch, c1.exch, p, tt)
        &&& c1.prop == c0.prop
        &&& c1.init == c0.init
    }

    /// An initialized worker `q` receives `p`'s oldest message and applies it to its pointstamps.
    pub open spec fn c_next_recvupd<T, S>(g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>, p: int, q: int) -> bool {
        &&& 0 <= q < c0.exch.n
        &&& c0.init[q]
        &&& next_recvupd(c0.exch, c1.exch, p, q)
        &&& c1.prop == c0.prop.update(q, cm_all(g, c0.prop[q], c0.exch.msg[p][q][0]))
        &&& c1.init == c0.init
    }

    /// Worker `p` propagates until its worklists are empty and is initialized.
    pub open spec fn c_next_propagate<T, S>(g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>, p: int) -> bool {
        &&& 0 <= p < c0.exch.n
        &&& c1.exch == c0.exch
        &&& c1.init == c0.init.update(p, true)
        &&& propagate_all(g, c0.prop[p], c1.prop[p])
        &&& c1.prop == c0.prop.update(p, c1.prop[p])
    }

    pub open spec fn c_next<T, S>(g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>) -> bool {
        ||| c1 == c0
        ||| exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                c_next_performop(g, c0, c1, p, neg, mint_msg, mint_self)
        ||| exists|p: int, x: (int, T)| c_next_recvcap(g, c0, c1, p, x)
        ||| exists|p: int, tt: Set<(int, T)>| c_next_sendupd(g, c0, c1, p, tt)
        ||| exists|p: int, q: int| c_next_recvupd(g, c0, c1, p, q)
        ||| exists|p: int| c_next_propagate(g, c0, c1, p)
    }

    /// Every combined step is an exchange step on the exchange component (a stutter for `propagate`).
    pub proof fn lemma_c_next_exch<T, S>(g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>)
        requires c_next(g, c0, c1),
        ensures crate::protocol::Timely::exchange::next(cri_po(g), c0.exch, c1.exch),
    {
        if c1 == c0 {
        } else if exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                c_next_performop(g, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                c_next_performop(g, c0, c1, p, neg, mint_msg, mint_self);
            assert(next_performop(cri_po(g), c0.exch, c1.exch, p, neg, mint_msg, mint_self));
        } else if exists|p: int, x: (int, T)| c_next_recvcap(g, c0, c1, p, x) {
            let (p, x) = choose|p: int, x: (int, T)| c_next_recvcap(g, c0, c1, p, x);
            assert(next_recvcap(c0.exch, c1.exch, p, x));
        } else if exists|p: int, tt: Set<(int, T)>| c_next_sendupd(g, c0, c1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<(int, T)>| c_next_sendupd(g, c0, c1, p, tt);
            assert(next_sendupd(cri_po(g), c0.exch, c1.exch, p, tt));
        } else if exists|p: int, q: int| c_next_recvupd(g, c0, c1, p, q) {
            let (p, q) = choose|p: int, q: int| c_next_recvupd(g, c0, c1, p, q);
            assert(next_recvupd(c0.exch, c1.exch, p, q));
        } else {
            let p = choose|p: int| c_next_propagate(g, c0, c1, p);
            assert(c1.exch == c0.exch);
        }
    }

    // -----------------------------------------------------------------
    // cm_all and propagate chains keep the propagation invariants
    // -----------------------------------------------------------------

    pub proof fn lemma_cm_all_shape<T, S>(g: Dataflow<T, S>, c: PConfig<T>, m: ZMset<(int, T)>)
        requires c.shape_ok(g),
        ensures cm_all(g, c, m).shape_ok(g), cm_all(g, c, m).imp == c.imp,
    {
    }

    /// `cm_all` keeps `inv_iws`: the implications, hence the pushed frontiers,
    /// do not move, and each worklist takes its pointstamp frontier's change.
    pub proof fn lemma_cm_all_preserves_iws<T, S>(g: Dataflow<T, S>, c: PConfig<T>, m: ZMset<(int, T)>)
        requires c.shape_ok(g), inv_iws(g, c),
        ensures inv_iws(g, cm_all(g, c, m)),
    {
        let c1 = cm_all(g, c, m);
        assert forall|l: int, u: T| 0 <= l < c1.nl implies
            c1.imp[l].zcount(u) + #[trigger] c1.work[l].zcount(u)
                == frontier_mset(g.po, c1.pts[l]).zcount(u) + union_frontiers(g, c1, l).zcount(u) by {
            lemma_zcount_union_frontiers(g, c, l, u);
            lemma_zcount_union_frontiers(g, c1, l, u);
            let b0 = uf_counts(g, c, l, u);
            let b1 = uf_counts(g, c1, l, u);
            assert forall|l2: int| 0 <= l2 < c.nl implies #[trigger] b0(l2) == b1(l2) by {
                assert(c1.imp[l2] == c.imp[l2]);
            }
            lemma_sum_int_congr(b0, b1, c.nl);
            assert(c.imp[l].zcount(u) + c.work[l].zcount(u) == frontier_mset(g.po, c.pts[l]).zcount(u) + union_frontiers(g, c, l).zcount(u));
            let pts1 = c.pts[l].add(msg_at(m, l));
            lemma_zcount_add(c.work[l], frontier_changes(g.po, pts1, c.pts[l]), u);
            lemma_zcount_sub(frontier_mset(g.po, pts1), frontier_mset(g.po, c.pts[l]), u);
        }
    }

    /// Along a chain of `propagate` steps the propagation invariants hold and
    /// the pointstamps do not change.
    pub proof fn lemma_chain_invs<T, S>(g: Dataflow<T, S>, b: Seq<PConfig<T>>, i: int)
        requires g.wf(), propagate_chain(g, b), propagate_invs(g, b[0]), 0 <= i < b.len(),
        ensures propagate_invs(g, b[i]), b[i].pts == b[0].pts, b[i].nl == b[0].nl,
        decreases i,
    {
        if i > 0 {
            lemma_chain_invs(g, b, i - 1);
            let j = i - 1;
            assert(propagate_step(g, b[j], b[j + 1]));
            assert(b[j + 1] == b[i]);
            assert(propagate_step(g, b[i - 1], b[i]));
            let (loc, t) = choose|loc: int, t: T| #[trigger] next_propagate(g, b[i - 1], b[i], loc, t);
            assert(crate::protocol::Timely::propagate::next(g, b[i - 1], b[i]));
            lemma_next_preserves_propagate_invs(g, b[i - 1], b[i]);
        }
    }

    pub proof fn lemma_propagate_all_invs<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>)
        requires g.wf(), propagate_invs(g, c0), propagate_all(g, c0, c1),
        ensures propagate_invs(g, c1), c1.pts == c0.pts, safe(g, c1), impl_safe(g, c1),
    {
        let b = choose|b: Seq<PConfig<T>>| #[trigger] propagate_chain(g, b) && b[0] == c0 && b.last() == c1 && all_work_empty(c1);
        lemma_chain_invs(g, b, b.len() - 1);
        lemma_safe(g, c1);
        lemma_impl_safe(g, c1);
    }

    // -----------------------------------------------------------------
    // The combined invariants
    // -----------------------------------------------------------------

    /// Each worker's pointstamps are its view of the exchange (`InvGlobPointstampsEq`).
    pub open spec fn inv_pts_eq_glob<T, S>(g: Dataflow<T, S>, c: CConfig<T>) -> bool {
        forall|p: int, loc: int, t: T| 0 <= p < c.exch.n && 0 <= loc < g.nl ==>
            #[trigger] c.prop[p].pts[loc].zcount(t) == c.exch.glob[p].zcount((loc, t))
    }

    /// An initialized worker is propagation-safe (`inv_init_imp_prop_safe`).
    pub open spec fn inv_init_prop_safe<T, S>(g: Dataflow<T, S>, c: CConfig<T>) -> bool {
        forall|p: int| 0 <= p < c.exch.n && #[trigger] c.init[p] ==> safe(g, c.prop[p]) && impl_safe(g, c.prop[p])
    }

    pub open spec fn c_invs<T, S>(g: Dataflow<T, S>, c: CConfig<T>) -> bool {
        &&& c.shape_ok(g)
        &&& exchange_invs(cri_po(g), c.exch)
        &&& forall|p: int| 0 <= p < c.exch.n ==> propagate_invs(g, #[trigger] c.prop[p])
        &&& inv_pts_eq_glob(g, c)
        &&& inv_init_prop_safe(g, c)
    }

    pub proof fn lemma_c_init_invs<T, S>(g: Dataflow<T, S>, c: CConfig<T>)
        requires g.wf(), g.no_zero_cycle(), c_init(g, c),
        ensures c_invs(g, c),
    {
        lemma_cri_wf(g);
        lemma_init_exchange_invs(cri_po(g), c.exch);
        assert forall|p: int| 0 <= p < c.exch.n implies propagate_invs(g, #[trigger] c.prop[p]) by {
            lemma_init_invs(g, c.prop[p]);
        }
    }

    /// A received message's pointstamps are each reflected, in the
    /// receiver's implication frontier, downstream of a pointstamp the
    /// receiver already tracks (the content of Isabelle `msg_is_cm_safe`
    /// and the composition lemma that follows it).
    pub proof fn lemma_recvupd_preserves_prop_safe<T, S>(g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>, p: int, q: int)
        requires
            g.wf(), g.no_zero_cycle(), c_invs(g, c0), c_next_recvupd(g, c0, c1, p, q),
        ensures safe(g, c1.prop[q]), impl_safe(g, c1.prop[q]),
    {
        let po = cri_po(g);
        lemma_cri_wf(g);
        let m = c0.exch.msg[p][q][0];
        let pc0 = c0.prop[q];
        let pc1 = cm_all(g, pc0, m);
        assert(c1.prop[q] == pc1);
        assert(safe(g, pc0) && impl_safe(g, pc0));
        assert(pc1.imp == pc0.imp);
        // the exchange invariants give InvMsgInGlob at c0
        lemma_records_nonneg(c0.exch);
        lemma_justified_ii_implies_gii(po, c0.exch);
        lemma_invs_imp_msg_in_glob(po, c0.exch);
        assert(0 <= p < c0.exch.n && c0.exch.msg[p][q].len() > 0);
        assert forall|l1: int, l2: int, u: T, s: S|
            #[trigger] pc1.pts[l1].zcount(u) > 0 && #[trigger] is_path_sum(g, l1, l2, s)
            implies exists|t2: T| #[trigger] frontier(g.po, pc1.imp[l2]).contains(t2) && g.po.le(t2, g.results_in(u, s)) by {
            let xs = choose|xs: Seq<Edge<S>>| #[trigger] path(g, l1, l2, xs) && s == path_sum(g, xs);
            lemma_path_locs(g, l1, l2, xs);
            lemma_zcount_add(pc0.pts[l1], msg_at(m, l1), u);
            lemma_zcount_slice(m, l1, u);
            if pc0.pts[l1].zcount(u) > 0 {
                assert(pc0.pts[l1].zcount(u) > 0 && is_path_sum(g, l1, l2, s));
            } else {
                // the message brought (l1, u): the receiver's view holds a pointstamp that could result in it
                assert(m.zcount((l1, u)) > 0);
                let y = choose|y: (int, T)| #[trigger] po.le(y, (l1, u)) && c0.exch.glob[q].zcount(y) > 0;
                assert(cri_le(g, y, (l1, u)));
                lemma_cri_path(g, y, l1, u);
                let s0 = choose|s0: S| #[trigger] is_path_sum(g, y.0, l1, s0) && g.po.le(g.results_in(y.1, s0), u);
                let ys = choose|ys: Seq<Edge<S>>| #[trigger] path(g, y.0, l1, ys) && s0 == path_sum(g, ys);
                lemma_path_locs(g, y.0, l1, ys);
                assert(pc0.pts[y.0].zcount(y.1) > 0);
                lemma_is_path_sum_trans(g, y.0, l1, l2, s0, s);
                let s3 = g.sm.plus(s0, s);
                assert(pc0.pts[y.0].zcount(y.1) > 0 && is_path_sum(g, y.0, l2, s3));
                let t2 = choose|t2: T| #[trigger] frontier(g.po, pc0.imp[l2]).contains(t2) && g.po.le(t2, g.results_in(y.1, s3));
                lemma_results_in_compose(g, y.1, s0, s);
                lemma_results_in_mono_t(g, g.results_in(y.1, s0), u, s);
                assert((g.po.le)(t2, g.results_in(y.1, s3)) && (g.po.le)(g.results_in(y.1, s3), g.results_in(u, s)));
                assert(g.po.le(t2, g.results_in(u, s)));
            }
        }
    }

    pub proof fn lemma_c_next_preserves_invs<T, S>(g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>)
        requires g.wf(), g.no_zero_cycle(), c_invs(g, c0), c_next(g, c0, c1),
        ensures c_invs(g, c1),
    {
        let po = cri_po(g);
        lemma_cri_wf(g);
        lemma_c_next_exch(g, c0, c1);
        lemma_next_preserves_exchange_invs(po, c0.exch, c1.exch);
        if c1 == c0 {
        } else if exists|p: int, q: int| c_next_recvupd(g, c0, c1, p, q) {
            let (p, q) = choose|p: int, q: int| c_next_recvupd(g, c0, c1, p, q);
            let m = c0.exch.msg[p][q][0];
            lemma_cm_all_shape(g, c0.prop[q], m);
            lemma_cm_all_preserves_iws(g, c0.prop[q], m);
            assert forall|p2: int| 0 <= p2 < c1.exch.n implies propagate_invs(g, #[trigger] c1.prop[p2]) by {
                if p2 == q {
                    assert(inv_imp_nonneg(g, c1.prop[q])) by {
                        assert forall|l: int, u: T| 0 <= l < c1.prop[q].nl implies #[trigger] c1.prop[q].imp[l].zcount(u) >= 0 by {
                            assert(c0.prop[q].imp[l].zcount(u) >= 0);
                        }
                    }
                }
            }
            assert forall|p2: int, loc: int, t: T| 0 <= p2 < c1.exch.n && 0 <= loc < g.nl implies
                #[trigger] c1.prop[p2].pts[loc].zcount(t) == c1.exch.glob[p2].zcount((loc, t)) by {
                if p2 == q {
                    lemma_zcount_add(c0.prop[q].pts[loc], msg_at(m, loc), t);
                    lemma_zcount_slice(m, loc, t);
                    lemma_zcount_add(c0.exch.glob[q], m, (loc, t));
                }
            }
            lemma_recvupd_preserves_prop_safe(g, c0, c1, p, q);
        } else if exists|p: int| c_next_propagate(g, c0, c1, p) {
            let p = choose|p: int| c_next_propagate(g, c0, c1, p);
            lemma_propagate_all_invs(g, c0.prop[p], c1.prop[p]);
            assert forall|p2: int, loc: int, t: T| 0 <= p2 < c1.exch.n && 0 <= loc < g.nl implies
                #[trigger] c1.prop[p2].pts[loc].zcount(t) == c1.exch.glob[p2].zcount((loc, t)) by {
                if p2 == p {
                    assert(c1.prop[p].pts == c0.prop[p].pts);
                }
            }
        } else {
            // performop, recvcap, sendupd: the views and the propagations do not change
            assert(c1.prop == c0.prop && c1.init == c0.init);
            assert forall|p2: int, loc: int, t: T| 0 <= p2 < c1.exch.n && 0 <= loc < g.nl implies
                #[trigger] c1.prop[p2].pts[loc].zcount(t) == c1.exch.glob[p2].zcount((loc, t)) by {
                assert(c1.exch.glob == c0.exch.glob);
            }
        }
    }

    // -----------------------------------------------------------------
    // Safety
    // -----------------------------------------------------------------

    /// Isabelle `safe_combined`: every pointstamp `(loc1, t)` in the
    /// system is reflected, at every initialized worker, in the implication
    /// frontier of every location reachable from `loc1`, through the path summary.
    pub open spec fn safe_combined<T, S>(g: Dataflow<T, S>, c: CConfig<T>) -> bool {
        forall|loc1: int, loc2: int, t: T, s: S, p: int|
            #[trigger] records(c.exch).zcount((loc1, t)) > 0 && #[trigger] is_path_sum(g, loc1, loc2, s)
            && 0 <= p < c.exch.n && #[trigger] c.init[p]
            ==> exists|t2: T| #[trigger] frontier(g.po, c.prop[p].imp[loc2]).contains(t2) && g.po.le(t2, g.results_in(t, s))
    }

    /// Isabelle `safe_satisfied`: from the invariants to `safe_combined`.
    pub proof fn lemma_safe_combined<T, S>(g: Dataflow<T, S>, c: CConfig<T>)
        requires g.wf(), g.no_zero_cycle(), c_invs(g, c),
        ensures safe_combined(g, c),
    {
        let po = cri_po(g);
        lemma_cri_wf(g);
        lemma_records_nonneg(c.exch);
        lemma_justified_ii_implies_gii(po, c.exch);
        lemma_glob_vacant_imp_records_vacant(po, c.exch);
        lemma_glob_nonpos_eq_vacant(po, c.exch);
        assert forall|loc1: int, loc2: int, t: T, s: S, p: int|
            #[trigger] records(c.exch).zcount((loc1, t)) > 0 && #[trigger] is_path_sum(g, loc1, loc2, s)
            && 0 <= p < c.exch.n && #[trigger] c.init[p]
            implies exists|t2: T| #[trigger] frontier(g.po, c.prop[p].imp[loc2]).contains(t2) && g.po.le(t2, g.results_in(t, s)) by {
            let x = (loc1, t);
            let xs0 = choose|xs: Seq<Edge<S>>| #[trigger] path(g, loc1, loc2, xs) && s == path_sum(g, xs);
            lemma_path_locs(g, loc1, loc2, xs0);
            // p's view is not vacant up to x (the records are positive at x), so it is not non-positive either
            assert(po.le(x, x));
            assert(!vacant_upto(po, c.exch.glob[p], x));
            assert(!nonpos_upto(po, c.exch.glob[p], x));
            let y = choose|y: (int, T)| #[trigger] po.le(y, x) && !(c.exch.glob[p].zcount(y) <= 0);
            assert(cri_le(g, y, x));
            lemma_cri_path(g, y, loc1, t);
            let s0 = choose|s0: S| #[trigger] is_path_sum(g, y.0, loc1, s0) && g.po.le(g.results_in(y.1, s0), t);
            let ys = choose|ys: Seq<Edge<S>>| #[trigger] path(g, y.0, loc1, ys) && s0 == path_sum(g, ys);
            lemma_path_locs(g, y.0, loc1, ys);
            assert(c.prop[p].pts[y.0].zcount(y.1) > 0);
            lemma_is_path_sum_trans(g, y.0, loc1, loc2, s0, s);
            let s3 = g.sm.plus(s0, s);
            assert(safe(g, c.prop[p]));
            assert(c.prop[p].pts[y.0].zcount(y.1) > 0 && is_path_sum(g, y.0, loc2, s3));
            let t2 = choose|t2: T| #[trigger] frontier(g.po, c.prop[p].imp[loc2]).contains(t2) && g.po.le(t2, g.results_in(y.1, s3));
            lemma_results_in_compose(g, y.1, s0, s);
            lemma_results_in_mono_t(g, g.results_in(y.1, s0), t, s);
            assert((g.po.le)(t2, g.results_in(y.1, s3)) && (g.po.le)(g.results_in(y.1, s3), g.results_in(t, s)));
            assert(g.po.le(t2, g.results_in(t, s)));
        }
    }

    pub open spec fn c_behavior<T, S>(g: Dataflow<T, S>, b: Seq<CConfig<T>>) -> bool {
        &&& b.len() > 0
        &&& c_init(g, b[0])
        &&& forall|i: int| 0 <= i < b.len() - 1 ==> c_next(g, #[trigger] b[i], b[i + 1])
    }

    pub proof fn lemma_c_invs_at<T, S>(g: Dataflow<T, S>, b: Seq<CConfig<T>>, i: int)
        requires g.wf(), g.no_zero_cycle(), c_behavior(g, b), 0 <= i < b.len(),
        ensures c_invs(g, b[i]),
        decreases i,
    {
        if i == 0 {
            lemma_c_init_invs(g, b[0]);
        } else {
            lemma_c_invs_at(g, b, i - 1);
            lemma_c_next_preserves_invs(g, b[i - 1], b[i]);
        }
    }

    /// The main theorem (Isabelle `alw_safe_combined`): along every behavior
    /// of the combined protocol, `safe_combined` holds at every point.
    pub proof fn theorem_combined_safe<T, S>(g: Dataflow<T, S>, b: Seq<CConfig<T>>, i: int)
        requires g.wf(), g.no_zero_cycle(), c_behavior(g, b), 0 <= i < b.len(),
        ensures safe_combined(g, b[i]),
    {
        lemma_c_invs_at(g, b, i);
        lemma_safe_combined(g, b[i]);
    }

}

//! [D0] Local progress propagation (Propagate.thy, ITP 2021 section 5): on
//! one worker, pointstamp counts per location (`pts`) are turned into
//! frontiers at every downstream location (`imp`, the implications) by
//! pushing frontier changes along the graph's summaries through worklists
//! (`work`). Two actions: `change_multiplicity` (the input: a count changes
//! at a location) and `propagate` (one worklist entry, globally minimal, is
//! applied to its location's implications and its frontier change pushed
//! to the successors).
//!
//! The invariant that carries the safety proof (`inv_iws`,
//! `inv_imps_work_sum`): at every location, implications plus worklist
//! equal the frontier of the pointstamps plus every predecessor's frontier
//! of implications pushed through the summary.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::finsum::*;
use crate::protocol::Timely::image::*;
use crate::protocol::Timely::graph::*;

verus! {

    pub struct PConfig<T> {
        /// Number of locations; the locations are `0..nl`.
        pub nl: int,
        /// Tracked pointstamps per location.
        pub pts: Seq<ZMset<T>>,
        /// Implications per location (its frontier is the output).
        pub imp: Seq<ZMset<T>>,
        /// Worklists per location: frontier changes not yet propagated.
        pub work: Seq<ZMset<T>>,
    }

    impl<T> PConfig<T> {
        pub open spec fn shape_ok<S>(self, g: Dataflow<T, S>) -> bool {
            &&& self.nl == g.nl
            &&& self.pts.len() == self.nl
            &&& self.imp.len() == self.nl
            &&& self.work.len() == self.nl
        }
    }

    // -----------------------------------------------------------------
    // Frontiers as multisets, images through summaries
    // -----------------------------------------------------------------

    /// The frontier of `m` as a multiset with count 1 (`zmset_frontier`).
    pub open spec fn frontier_mset<T>(po: PO<T>, m: ZMset<T>) -> ZMset<T> {
        ZMset::<T>::from_counts(frontier(po, m), |t: T| 1int)
    }

    pub proof fn lemma_zcount_frontier_mset<T>(po: PO<T>, m: ZMset<T>, t: T)
        ensures frontier_mset(po, m).zcount(t) == if frontier(po, m).contains(t) { 1int } else { 0int },
    {
        lemma_zcount_from_counts(frontier(po, m), |t: T| 1int, t);
    }

    pub proof fn lemma_frontier_mset_nonneg<T>(po: PO<T>, m: ZMset<T>)
        ensures frontier_mset(po, m).nonneg(),
    {
        assert forall|t: T| #[trigger] frontier_mset(po, m).zcount(t) >= 0 by { lemma_zcount_frontier_mset(po, m, t); }
    }

    /// `frontier_mset(m1) - frontier_mset(m0)`: how the frontier changed.
    pub open spec fn frontier_changes<T>(po: PO<T>, m1: ZMset<T>, m0: ZMset<T>) -> ZMset<T> {
        frontier_mset(po, m1).sub(frontier_mset(po, m0))
    }

    /// `results_in` with the summary fixed, as a function of the timestamp.
    pub open spec fn res_fn<T, S>(g: Dataflow<T, S>, s: S) -> spec_fn(T) -> T {
        |t: T| g.results_in(t, s)
    }

    /// The summand of `after_summary`: `m` pushed through one summary.
    pub open spec fn after_fn<T, S>(g: Dataflow<T, S>, m: ZMset<T>) -> spec_fn(S) -> ZMset<T> {
        |s: S| image(res_fn(g, s), m)
    }

    /// `m` pushed through every summary of an antichain (`after_summary`).
    pub open spec fn after_summary<T, S>(g: Dataflow<T, S>, m: ZMset<T>, ss: Set<S>) -> ZMset<T> {
        sum_set_z(ss, after_fn(g, m))
    }

    /// The count of `after_summary` as a sum of image counts.
    pub open spec fn after_counts<T, S>(g: Dataflow<T, S>, m: ZMset<T>, u: T) -> spec_fn(S) -> int {
        |s: S| image_count(res_fn(g, s), m, u)
    }

    pub proof fn lemma_zcount_after_summary<T, S>(g: Dataflow<T, S>, m: ZMset<T>, ss: Set<S>, u: T)
        ensures after_summary(g, m, ss).zcount(u) == sum_set(ss, after_counts(g, m, u)),
    {
        let f = after_fn(g, m);
        lemma_zcount_sum_set_z(ss, f, u);
        let a = |s: S| f(s).zcount(u);
        let b = after_counts(g, m, u);
        assert forall|s: S| ss.contains(s) implies #[trigger] a(s) == b(s) by {
            lemma_zcount_image(res_fn(g, s), m, u);
        }
        lemma_sum_set_congr(ss, a, b);
    }

    pub proof fn lemma_after_summary_sub<T, S>(g: Dataflow<T, S>, a: ZMset<T>, b: ZMset<T>, ss: Set<S>, u: T)
        ensures after_summary(g, a.sub(b), ss).zcount(u) == after_summary(g, a, ss).zcount(u) - after_summary(g, b, ss).zcount(u),
    {
        lemma_zcount_after_summary(g, a.sub(b), ss, u);
        lemma_zcount_after_summary(g, a, ss, u);
        lemma_zcount_after_summary(g, b, ss, u);
        let fab = after_counts(g, a.sub(b), u);
        let fa = after_counts(g, a, u);
        let fb = after_counts(g, b, u);
        let fnb = |s: S| fb(s) * -1;
        let h = |s: S| fa(s) + fnb(s);
        assert forall|s: S| ss.contains(s) implies #[trigger] fab(s) == h(s) by {
            lemma_image_sub(res_fn(g, s), a, b, u);
        }
        lemma_sum_set_congr(ss, fab, h);
        lemma_sum_set_add(ss, fa, fnb);
        lemma_sum_set_neg(ss, fb);
    }

    pub proof fn lemma_after_summary_congr<T, S>(g: Dataflow<T, S>, a: ZMset<T>, b: ZMset<T>, ss: Set<S>, u: T)
        requires forall|t: T| #[trigger] a.zcount(t) == b.zcount(t),
        ensures after_summary(g, a, ss).zcount(u) == after_summary(g, b, ss).zcount(u),
    {
        lemma_zcount_after_summary(g, a, ss, u);
        lemma_zcount_after_summary(g, b, ss, u);
        let fa = after_counts(g, a, u);
        let fb = after_counts(g, b, u);
        assert forall|s: S| ss.contains(s) implies #[trigger] fa(s) == fb(s) by {
            lemma_image_congr(res_fn(g, s), a, b, u);
        }
        lemma_sum_set_congr(ss, fa, fb);
    }

    pub proof fn lemma_after_summary_nonneg<T, S>(g: Dataflow<T, S>, m: ZMset<T>, ss: Set<S>, u: T)
        requires m.nonneg(),
        ensures after_summary(g, m, ss).zcount(u) >= 0,
    {
        lemma_zcount_after_summary(g, m, ss, u);
        let f = after_counts(g, m, u);
        assert forall|s: S| ss.contains(s) implies #[trigger] f(s) >= 0 by {
            lemma_image_nonneg(res_fn(g, s), m, u);
        }
        lemma_sum_set_nonneg(ss, f);
    }

    pub proof fn lemma_after_summary_empty_set<T, S>(g: Dataflow<T, S>, m: ZMset<T>, ss: Set<S>, u: T)
        requires ss =~= Set::<S>::empty(),
        ensures after_summary(g, m, ss).zcount(u) == 0,
    {
        broadcast use vstd::set::lemma_set_empty_len;
        lemma_zcount_after_summary(g, m, ss, u);
        assert(ss.len() == 0);
    }

    /// A positive entry pushed through a member summary is positive at its image.
    pub proof fn lemma_after_summary_pos_of<T, S>(g: Dataflow<T, S>, m: ZMset<T>, ss: Set<S>, s: S, t: T)
        requires m.nonneg(), m.zcount(t) > 0, ss.contains(s),
        ensures after_summary(g, m, ss).zcount(g.results_in(t, s)) > 0,
    {
        let u = g.results_in(t, s);
        lemma_zcount_after_summary(g, m, ss, u);
        let f = after_counts(g, m, u);
        let z = |s2: S| 0int;
        assert forall|s2: S| ss.contains(s2) && s2 != s implies #[trigger] f(s2) >= z(s2) by {
            lemma_image_nonneg(res_fn(g, s2), m, u);
        }
        lemma_image_pos_of(res_fn(g, s), m, t);
        assert(res_fn(g, s)(t) == u);
        assert(f(s) >= z(s) + 1);
        lemma_sum_set_ge_pick(ss, z, f, s, 1);
        lemma_sum_set_zero::<S>(ss);
    }

    /// A positive count after pushing comes from a positive entry and a member summary.
    pub proof fn lemma_after_summary_pos_ex<T, S>(g: Dataflow<T, S>, m: ZMset<T>, ss: Set<S>, u: T)
        requires after_summary(g, m, ss).zcount(u) > 0,
        ensures exists|s: S, t: T| ss.contains(s) && m.zcount(t) > 0 && #[trigger] g.results_in(t, s) == u,
    {
        lemma_zcount_after_summary(g, m, ss, u);
        let f = after_counts(g, m, u);
        lemma_sum_set_pos_ex(ss, f);
        let s = choose|s: S| ss.contains(s) && #[trigger] f(s) > 0;
        lemma_image_pos_ex(res_fn(g, s), m, u);
        let t = choose|t: T| #[trigger] res_fn(g, s)(t) == u && m.zcount(t) > 0;
        assert(g.results_in(t, s) == u);
    }

    // -----------------------------------------------------------------
    // union_frontiers: the predecessors' implication frontiers, pushed
    // -----------------------------------------------------------------

    /// The summand of `union_frontiers` at `loc`: location `l2`'s implication frontier pushed to `loc`.
    pub open spec fn uf_fn<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int) -> spec_fn(int) -> ZMset<T> {
        |l2: int| after_summary(g, frontier_mset(g.po, c.imp[l2]), g.summary(l2, loc))
    }

    pub open spec fn union_frontiers<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int) -> ZMset<T> {
        sum_range(uf_fn(g, c, loc), c.nl)
    }

    pub open spec fn uf_counts<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int, t: T) -> spec_fn(int) -> int {
        |l2: int| after_summary(g, frontier_mset(g.po, c.imp[l2]), g.summary(l2, loc)).zcount(t)
    }

    pub proof fn lemma_zcount_union_frontiers<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int, t: T)
        ensures union_frontiers(g, c, loc).zcount(t) == sum_int(uf_counts(g, c, loc, t), c.nl),
    {
        let f = uf_fn(g, c, loc);
        let a = |l2: int| f(l2).zcount(t);
        let b = uf_counts(g, c, loc, t);
        lemma_zcount_sum_range(f, c.nl, t);
        assert forall|l2: int| 0 <= l2 < c.nl implies #[trigger] a(l2) == b(l2) by {}
        lemma_sum_int_congr(a, b, c.nl);
    }

    pub proof fn lemma_union_frontiers_nonneg<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int, t: T)
        ensures union_frontiers(g, c, loc).zcount(t) >= 0,
    {
        lemma_zcount_union_frontiers(g, c, loc, t);
        let b = uf_counts(g, c, loc, t);
        assert forall|l2: int| 0 <= l2 < c.nl implies #[trigger] b(l2) >= 0 by {
            lemma_frontier_mset_nonneg(g.po, c.imp[l2]);
            lemma_after_summary_nonneg(g, frontier_mset(g.po, c.imp[l2]), g.summary(l2, loc), t);
        }
        lemma_sum_int_nonneg(b, c.nl);
    }

    // -----------------------------------------------------------------
    // The actions
    // -----------------------------------------------------------------

    /// Initially nothing is implied and every worklist holds its location's pointstamp frontier.
    pub open spec fn init_config<T, S>(g: Dataflow<T, S>, c: PConfig<T>) -> bool {
        &&& c.shape_ok(g)
        &&& forall|l: int, t: T| 0 <= l < c.nl ==> #[trigger] c.imp[l].zcount(t) == 0
        &&& forall|l: int, t: T| 0 <= l < c.nl ==> #[trigger] c.work[l].zcount(t) == frontier_mset(g.po, c.pts[l]).zcount(t)
    }

    /// The count of `t` at `loc` changes by `n`, which may only happen at a
    /// timestamp the location's implications already account for; the
    /// worklist takes the change of the pointstamp frontier.
    /// The configuration after the count of `t` at `loc` changed by `n` (the result half of
    /// `next_cm`, named so that a refinement proof can compare it field by field; D3).
    pub open spec fn cm_result<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, loc: int, t: T, n: int) -> PConfig<T> {
        let pts1 = c0.pts[loc].add(ZMset::<T>::single(t, n));
        PConfig {
            pts: c0.pts.update(loc, pts1),
            work: c0.work.update(loc, c0.work[loc].add(frontier_changes(g.po, pts1, c0.pts[loc]))),
            ..c0
        }
    }

    pub open spec fn next_cm<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>, loc: int, t: T, n: int) -> bool {
        &&& g.loc_ok(loc)
        &&& n != 0
        &&& exists|t2: T| #[trigger] frontier(g.po, c0.imp[loc]).contains(t2) && g.po.le(t2, t)
        &&& c1 == cm_result(g, c0, loc, t, n)
    }

    /// The worklist entry `t` at `loc`, minimal over all worklists, moves into
    /// the implications; the change of their frontier, pushed through each
    /// outgoing summary, enters the successors' worklists.
    /// The configuration after propagating `t` at `loc` (the result half of `next_propagate`,
    /// named so that a refinement proof can compare it field by field; D3).
    pub open spec fn propagate_result<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, loc: int, t: T) -> PConfig<T> {
        let k = c0.work[loc].zcount(t);
        let imp1 = c0.imp[loc].add(ZMset::<T>::single(t, k));
        let fc = frontier_changes(g.po, imp1, c0.imp[loc]);
        PConfig {
            imp: c0.imp.update(loc, imp1),
            work: Seq::new(c0.nl as nat, |l2: int|
                if l2 == loc { c0.work[loc].sub(ZMset::<T>::single(t, k)) }
                else { c0.work[l2].add(after_summary(g, fc, g.summary(loc, l2))) }),
            ..c0
        }
    }

    pub open spec fn next_propagate<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>, loc: int, t: T) -> bool {
        let k = c0.work[loc].zcount(t);
        &&& g.loc_ok(loc)
        &&& k != 0
        &&& forall|l2: int, t2: T| 0 <= l2 < c0.nl && #[trigger] c0.work[l2].zcount(t2) != 0 ==> !g.po.lt(t2, t)
        &&& c1 == propagate_result(g, c0, loc, t)
    }

    pub open spec fn next<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>) -> bool {
        ||| c1 == c0
        ||| exists|loc: int, t: T, n: int| next_cm(g, c0, c1, loc, t, n)
        ||| exists|loc: int, t: T| next_propagate(g, c0, c1, loc, t)
    }

    pub proof fn lemma_next_shape<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>)
        requires c0.shape_ok(g), next(g, c0, c1),
        ensures c1.shape_ok(g),
    {
    }

    // -----------------------------------------------------------------
    // inv_imps_work_sum and inv_implications_nonneg
    // -----------------------------------------------------------------

    /// Implications plus worklist equal the pointstamp frontier plus the
    /// predecessors' pushed implication frontiers, at every location.
    pub open spec fn inv_iws<T, S>(g: Dataflow<T, S>, c: PConfig<T>) -> bool {
        forall|loc: int, t: T| 0 <= loc < c.nl ==>
            c.imp[loc].zcount(t) + #[trigger] c.work[loc].zcount(t)
                == frontier_mset(g.po, c.pts[loc]).zcount(t) + union_frontiers(g, c, loc).zcount(t)
    }

    pub open spec fn inv_imp_nonneg<T, S>(g: Dataflow<T, S>, c: PConfig<T>) -> bool {
        forall|loc: int, t: T| 0 <= loc < c.nl ==> #[trigger] c.imp[loc].zcount(t) >= 0
    }

    pub proof fn lemma_init_invs<T, S>(g: Dataflow<T, S>, c: PConfig<T>)
        requires g.wf(), init_config(g, c),
        ensures inv_iws(g, c), inv_imp_nonneg(g, c),
    {
        assert forall|loc: int, t: T| 0 <= loc < c.nl implies
            c.imp[loc].zcount(t) + #[trigger] c.work[loc].zcount(t)
                == frontier_mset(g.po, c.pts[loc]).zcount(t) + union_frontiers(g, c, loc).zcount(t) by {
            // every implication frontier is empty, so nothing is pushed
            lemma_zcount_union_frontiers(g, c, loc, t);
            let b = uf_counts(g, c, loc, t);
            let z = |l2: int| 0int;
            assert forall|l2: int| 0 <= l2 < c.nl implies #[trigger] b(l2) == z(l2) by {
                let fm = frontier_mset(g.po, c.imp[l2]);
                assert forall|u: T| #[trigger] fm.zcount(u) == ZMset::<T>::empty().zcount(u) by {
                    lemma_zcount_frontier_mset(g.po, c.imp[l2], u);
                    if frontier(g.po, c.imp[l2]).contains(u) {
                        lemma_frontier_pos(g.po, c.imp[l2], u);
                    }
                }
                lemma_after_summary_congr(g, fm, ZMset::<T>::empty(), g.summary(l2, loc), t);
                lemma_zcount_after_summary(g, ZMset::<T>::empty(), g.summary(l2, loc), t);
                let f0 = after_counts(g, ZMset::<T>::empty(), t);
                let zs = |s: S| 0int;
                assert forall|s: S| g.summary(l2, loc).contains(s) implies #[trigger] f0(s) == zs(s) by {
                    lemma_image_nonneg(res_fn(g, s), ZMset::<T>::empty(), t);
                    if image_count(res_fn(g, s), ZMset::<T>::empty(), t) > 0 {
                        lemma_image_pos_ex(res_fn(g, s), ZMset::<T>::empty(), t);
                    }
                }
                lemma_sum_set_congr(g.summary(l2, loc), f0, zs);
                lemma_sum_set_zero::<S>(g.summary(l2, loc));
            }
            lemma_sum_int_congr(b, z, c.nl);
            lemma_sum_int_zero(c.nl);
        }
    }

    /// `change_multiplicity` keeps `inv_iws`: the pointstamp frontier's
    /// change goes to the worklist, and the implications do not move.
    pub proof fn lemma_cm_preserves_iws<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>, loc: int, t: T, n: int)
        requires c0.shape_ok(g), inv_iws(g, c0), next_cm(g, c0, c1, loc, t, n),
        ensures inv_iws(g, c1),
    {
        let pts1 = c0.pts[loc].add(ZMset::<T>::single(t, n));
        assert forall|l: int, u: T| 0 <= l < c1.nl implies
            c1.imp[l].zcount(u) + #[trigger] c1.work[l].zcount(u)
                == frontier_mset(g.po, c1.pts[l]).zcount(u) + union_frontiers(g, c1, l).zcount(u) by {
            // the implications, hence every pushed frontier, are unchanged
            lemma_zcount_union_frontiers(g, c0, l, u);
            lemma_zcount_union_frontiers(g, c1, l, u);
            let b0 = uf_counts(g, c0, l, u);
            let b1 = uf_counts(g, c1, l, u);
            assert forall|l2: int| 0 <= l2 < c0.nl implies #[trigger] b0(l2) == b1(l2) by {
                assert(c1.imp[l2] == c0.imp[l2]);
            }
            lemma_sum_int_congr(b0, b1, c0.nl);
            assert(c0.imp[l].zcount(u) + c0.work[l].zcount(u) == frontier_mset(g.po, c0.pts[l]).zcount(u) + union_frontiers(g, c0, l).zcount(u));
            if l == loc {
                lemma_zcount_add(c0.work[loc], frontier_changes(g.po, pts1, c0.pts[loc]), u);
                lemma_zcount_sub(frontier_mset(g.po, pts1), frontier_mset(g.po, c0.pts[loc]), u);
            }
        }
    }

    /// `propagate` keeps `inv_iws`: at `loc` the entry moves from the worklist
    /// to the implications; everywhere else the worklist gains exactly what
    /// `loc`'s changed implication frontier contributes to `union_frontiers`.
    pub proof fn lemma_propagate_preserves_iws<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>, loc: int, t: T)
        requires g.wf(), c0.shape_ok(g), inv_iws(g, c0), next_propagate(g, c0, c1, loc, t),
        ensures inv_iws(g, c1),
    {
        let k = c0.work[loc].zcount(t);
        let one = ZMset::<T>::single(t, k);
        let imp1 = c0.imp[loc].add(one);
        let fc = frontier_changes(g.po, imp1, c0.imp[loc]);
        assert forall|l: int, u: T| 0 <= l < c1.nl implies
            c1.imp[l].zcount(u) + #[trigger] c1.work[l].zcount(u)
                == frontier_mset(g.po, c1.pts[l]).zcount(u) + union_frontiers(g, c1, l).zcount(u) by {
            assert(c0.imp[l].zcount(u) + c0.work[l].zcount(u) == frontier_mset(g.po, c0.pts[l]).zcount(u) + union_frontiers(g, c0, l).zcount(u));
            lemma_zcount_union_frontiers(g, c0, l, u);
            lemma_zcount_union_frontiers(g, c1, l, u);
            let b0 = uf_counts(g, c0, l, u);
            let b1 = uf_counts(g, c1, l, u);
            // only loc's summand of union_frontiers changes, by after_summary(fc, summary(loc, l))
            assert forall|l2: int| 0 <= l2 < c0.nl && l2 != loc implies #[trigger] b1(l2) == b0(l2) by {
                assert(c1.imp[l2] == c0.imp[l2]);
            }
            let d = after_summary(g, fc, g.summary(loc, l)).zcount(u);
            assert(b1(loc) == b0(loc) + d) by {
                lemma_after_summary_sub(g, frontier_mset(g.po, imp1), frontier_mset(g.po, c0.imp[loc]), g.summary(loc, l), u);
            }
            lemma_sum_int_pick_changed(b0, b1, c0.nl, loc, d);
            if l == loc {
                // nothing is pushed from loc to itself
                lemma_no_self_edge(g, loc);
                lemma_after_summary_empty_set(g, fc, g.summary(loc, loc), u);
                assert(d == 0);
                lemma_zcount_add(c0.imp[loc], one, u);
                lemma_zcount_sub(c0.work[loc], one, u);
                lemma_zcount_single(t, k, u);
            } else {
                lemma_zcount_add(c0.work[l], after_summary(g, fc, g.summary(loc, l)), u);
            }
        }
    }

    pub proof fn lemma_next_preserves_iws<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>)
        requires g.wf(), c0.shape_ok(g), inv_iws(g, c0), next(g, c0, c1),
        ensures inv_iws(g, c1),
    {
        if c1 == c0 {
        } else if exists|loc: int, t: T, n: int| next_cm(g, c0, c1, loc, t, n) {
            let (loc, t, n) = choose|loc: int, t: T, n: int| next_cm(g, c0, c1, loc, t, n);
            lemma_cm_preserves_iws(g, c0, c1, loc, t, n);
        } else {
            let (loc, t) = choose|loc: int, t: T| next_propagate(g, c0, c1, loc, t);
            lemma_propagate_preserves_iws(g, c0, c1, loc, t);
        }
    }

    /// Under `inv_iws`, implications plus worklist are non-negative (both
    /// sides of the sum are frontiers or pushed frontiers).
    pub proof fn lemma_imp_plus_work_nonneg<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int, t: T)
        requires inv_iws(g, c), 0 <= loc < c.nl,
        ensures c.imp[loc].zcount(t) + c.work[loc].zcount(t) >= 0,
    {
        lemma_zcount_frontier_mset(g.po, c.pts[loc], t);
        lemma_union_frontiers_nonneg(g, c, loc, t);
    }

    pub proof fn lemma_next_preserves_imp_nonneg<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>)
        requires g.wf(), c0.shape_ok(g), inv_iws(g, c0), inv_imp_nonneg(g, c0), next(g, c0, c1),
        ensures inv_imp_nonneg(g, c1),
    {
        if c1 == c0 {
        } else if exists|loc: int, t: T, n: int| next_cm(g, c0, c1, loc, t, n) {
            let (loc, t, n) = choose|loc: int, t: T, n: int| next_cm(g, c0, c1, loc, t, n);
            assert(c1.imp == c0.imp);
        } else {
            let (loc, t) = choose|loc: int, t: T| next_propagate(g, c0, c1, loc, t);
            let k = c0.work[loc].zcount(t);
            assert forall|l: int, u: T| 0 <= l < c1.nl implies #[trigger] c1.imp[l].zcount(u) >= 0 by {
                if l == loc {
                    lemma_zcount_add(c0.imp[loc], ZMset::<T>::single(t, k), u);
                    lemma_zcount_single(t, k, u);
                    if u == t {
                        lemma_imp_plus_work_nonneg(g, c0, loc, t);
                    }
                }
            }
        }
    }

}

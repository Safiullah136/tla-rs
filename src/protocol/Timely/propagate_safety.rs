//! [D0] Safety of local propagation (Propagate.thy "Proof of Safety"): a
//! pointstamp at `l1` is reflected, through every path summary to `l2`, in
//! the frontier of `l2`'s implications, as soon as no worklist entry can
//! still reach that timestamp (`inv_safe`); with empty worklists this is
//! `safe`, and `impl_safe` is the same from an implication instead of a
//! pointstamp. The argument follows the Isabelle one: the "forward
//! implication multiset" of a path (`fw_mset`, Isabelle `loc_imps_fw`) and
//! two inductions along the path, resting on `inv_iws`.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::finsum::*;
use crate::protocol::Timely::image::*;
use crate::protocol::Timely::graph::*;
use crate::protocol::Timely::propagate::*;

verus! {

    // -----------------------------------------------------------------
    // The forward implication multiset of a path
    // -----------------------------------------------------------------

    /// `l1`'s implications pushed along the path `xs`, collecting each
    /// visited location's implications on the way (`loc_imps_fw`).
    pub open spec fn fw_mset<T, S>(g: Dataflow<T, S>, c: PConfig<T>, l1: int, xs: Seq<Edge<S>>) -> ZMset<T>
        decreases xs.len(),
    {
        if xs.len() == 0 {
            c.imp[l1]
        } else {
            let e = xs.last();
            image(res_fn(g, e.lbl), fw_mset(g, c, l1, xs.drop_last())).add(c.imp[e.to])
        }
    }

    /// Following a path is `results_in` through its last edge after the rest.
    pub proof fn lemma_results_in_last<T, S>(g: Dataflow<T, S>, t: T, xs: Seq<Edge<S>>)
        requires g.wf(), xs.len() > 0,
        ensures g.results_in(t, path_sum(g, xs)) == g.results_in(g.results_in(t, path_sum(g, xs.drop_last())), xs.last().lbl),
    {
        lemma_results_in_compose(g, t, path_sum(g, xs.drop_last()), xs.last().lbl);
    }

    pub proof fn lemma_fw_nonneg<T, S>(g: Dataflow<T, S>, c: PConfig<T>, l1: int, l2: int, xs: Seq<Edge<S>>)
        requires c.shape_ok(g), inv_imp_nonneg(g, c), path(g, l1, l2, xs),
        ensures fw_mset(g, c, l1, xs).nonneg(),
        decreases xs.len(),
    {
        if xs.len() == 0 {
            assert forall|t: T| #[trigger] fw_mset(g, c, l1, xs).zcount(t) >= 0 by {
                assert(c.imp[l1].zcount(t) >= 0);
            }
        } else {
            let e = xs.last();
            let ys = xs.drop_last();
            lemma_fw_nonneg(g, c, l1, e.from, ys);
            assert forall|t: T| #[trigger] fw_mset(g, c, l1, xs).zcount(t) >= 0 by {
                lemma_zcount_add(image(res_fn(g, e.lbl), fw_mset(g, c, l1, ys)), c.imp[e.to], t);
                lemma_zcount_image(res_fn(g, e.lbl), fw_mset(g, c, l1, ys), t);
                lemma_image_nonneg(res_fn(g, e.lbl), fw_mset(g, c, l1, ys), t);
                assert(c.imp[e.to].zcount(t) >= 0);
            }
        }
    }

    /// An implication at the start of a path is in the forward multiset at
    /// its image under the path's summary (`loc_imps_fw_implication_in_M`).
    pub proof fn lemma_fw_implication_in<T, S>(g: Dataflow<T, S>, c: PConfig<T>, l1: int, l2: int, xs: Seq<Edge<S>>, t: T)
        requires g.wf(), c.shape_ok(g), inv_imp_nonneg(g, c), path(g, l1, l2, xs), c.imp[l1].zcount(t) > 0,
        ensures fw_mset(g, c, l1, xs).zcount(g.results_in(t, path_sum(g, xs))) > 0,
        decreases xs.len(),
    {
        if xs.len() == 0 {
            lemma_results_in_zero(g, t);
        } else {
            let e = xs.last();
            let ys = xs.drop_last();
            lemma_fw_implication_in(g, c, l1, e.from, ys, t);
            lemma_fw_nonneg(g, c, l1, e.from, ys);
            let m = fw_mset(g, c, l1, ys);
            let t1 = g.results_in(t, path_sum(g, ys));
            lemma_image_pos_of(res_fn(g, e.lbl), m, t1);
            lemma_results_in_last(g, t, xs);
            let u = g.results_in(t, path_sum(g, xs));
            assert(res_fn(g, e.lbl)(t1) == u);
            lemma_zcount_image(res_fn(g, e.lbl), m, u);
            lemma_zcount_add(image(res_fn(g, e.lbl), m), c.imp[e.to], u);
            assert(c.imp[e.to].zcount(u) >= 0);
        }
    }

    // -----------------------------------------------------------------
    // Worklists vacant up to a timestamp
    // -----------------------------------------------------------------

    /// No worklist entry anywhere can reach a timestamp at or below `t`
    /// (`worklists_vacant_to`).
    pub open spec fn worklists_vacant_to<T, S>(g: Dataflow<T, S>, c: PConfig<T>, t: T) -> bool {
        forall|l1: int, l2: int, s: S, t2: T|
            #[trigger] is_path_sum(g, l1, l2, s) && #[trigger] c.work[l1].zcount(t2) != 0 ==> !g.po.le(g.results_in(t2, s), t)
    }

    pub proof fn lemma_wvt_trans<T, S>(g: Dataflow<T, S>, c: PConfig<T>, t: T, t2: T)
        requires g.wf(), worklists_vacant_to(g, c, t), g.po.le(t2, t),
        ensures worklists_vacant_to(g, c, t2),
    {
        assert forall|l1: int, l2: int, s: S, t3: T|
            #[trigger] is_path_sum(g, l1, l2, s) && #[trigger] c.work[l1].zcount(t3) != 0 implies !g.po.le(g.results_in(t3, s), t2) by {
            if g.po.le(g.results_in(t3, s), t2) {
                assert((g.po.le)(g.results_in(t3, s), t2) && (g.po.le)(t2, t));
                assert(g.po.le(g.results_in(t3, s), t));
            }
        }
    }

    /// Vacant worklists hold nothing at or below `t` at any location.
    pub proof fn lemma_wvt_self<T, S>(g: Dataflow<T, S>, c: PConfig<T>, t: T, loc: int, t2: T)
        requires g.wf(), worklists_vacant_to(g, c, t), g.loc_ok(loc), g.po.le(t2, t),
        ensures c.work[loc].zcount(t2) == 0,
    {
        lemma_path_empty(g, loc);
        lemma_results_in_zero(g, t2);
        if c.work[loc].zcount(t2) != 0 {
            assert(is_path_sum(g, loc, loc, g.sm.zero) && c.work[loc].zcount(t2) != 0);
            assert(!g.po.le(g.results_in(t2, g.sm.zero), t));
        }
    }

    /// A positive entry of the forward multiset at `t`, with the worklists
    /// vacant up to `t`, is witnessed by a frontier element of the path's
    /// end at or below `t` (`loc_imps_fw_M_in_implications'`).
    pub proof fn lemma_fw_in_implications<T, S>(g: Dataflow<T, S>, c: PConfig<T>, l1: int, l2: int, xs: Seq<Edge<S>>, t: T)
        requires
            g.wf(), c.shape_ok(g), inv_iws(g, c), inv_imp_nonneg(g, c),
            path(g, l1, l2, xs), worklists_vacant_to(g, c, t),
            fw_mset(g, c, l1, xs).zcount(t) > 0,
        ensures exists|u: T| #[trigger] frontier(g.po, c.imp[l2]).contains(u) && g.po.le(u, t),
        decreases xs.len(),
    {
        if xs.len() == 0 {
            lemma_frontier_below(g.po, c.imp[l1], t);
        } else {
            let e = xs.last();
            let ys = xs.drop_last();
            let m = fw_mset(g, c, l1, ys);
            let img = image(res_fn(g, e.lbl), m);
            lemma_zcount_add(img, c.imp[l2], t);
            if c.imp[l2].zcount(t) > 0 {
                lemma_frontier_below(g.po, c.imp[l2], t);
            } else {
                lemma_zcount_image(res_fn(g, e.lbl), m, t);
                lemma_image_pos_ex(res_fn(g, e.lbl), m, t);
                let t2 = choose|t2: T| #[trigger] res_fn(g, e.lbl)(t2) == t && m.zcount(t2) > 0;
                assert(g.results_in(t2, e.lbl) == t);
                // t2 <= t, so the worklists are vacant up to t2 as well
                lemma_results_in_ge(g, t2, e.lbl);
                lemma_wvt_trans(g, c, t, t2);
                lemma_fw_in_implications(g, c, l1, e.from, ys, t2);
                let u = choose|u: T| #[trigger] frontier(g.po, c.imp[e.from]).contains(u) && g.po.le(u, t2);
                // u pushed through the edge lands at or below t, and is pushed into l2's union_frontiers
                let v = g.results_in(u, e.lbl);
                lemma_results_in_mono_t(g, u, t2, e.lbl);
                assert(g.po.le(v, t));
                let fm = frontier_mset(g.po, c.imp[e.from]);
                lemma_frontier_mset_nonneg(g.po, c.imp[e.from]);
                lemma_zcount_frontier_mset(g.po, c.imp[e.from], u);
                lemma_after_summary_pos_of(g, fm, g.summary(e.from, l2), e.lbl, u);
                lemma_zcount_union_frontiers(g, c, l2, v);
                let b = uf_counts(g, c, l2, v);
                let z = |l: int| 0int;
                assert forall|l: int| 0 <= l < c.nl && l != e.from implies #[trigger] b(l) >= z(l) by {
                    lemma_frontier_mset_nonneg(g.po, c.imp[l]);
                    lemma_after_summary_nonneg(g, frontier_mset(g.po, c.imp[l]), g.summary(l, l2), v);
                }
                assert(b(e.from) >= z(e.from) + 1);
                lemma_sum_int_ge_pick(z, b, c.nl, e.from, 1);
                lemma_sum_int_zero(c.nl);
                assert(union_frontiers(g, c, l2).zcount(v) > 0);
                // so l2's implications plus worklist are positive at v; the worklist is vacant there
                assert(c.imp[l2].zcount(v) + c.work[l2].zcount(v) == frontier_mset(g.po, c.pts[l2]).zcount(v) + union_frontiers(g, c, l2).zcount(v));
                lemma_zcount_frontier_mset(g.po, c.pts[l2], v);
                lemma_wvt_self(g, c, t, l2, v);
                assert(c.imp[l2].zcount(v) > 0);
                lemma_frontier_below(g.po, c.imp[l2], v);
                let u2 = choose|x: T| #[trigger] frontier(g.po, c.imp[l2]).contains(x) && g.po.le(x, v);
                assert((g.po.le)(u2, v) && (g.po.le)(v, t));
                assert(g.po.le(u2, t));
            }
        }
    }

    // -----------------------------------------------------------------
    // inv_safe, safe, impl_safe
    // -----------------------------------------------------------------

    /// A pointstamp at `l1` is reflected in `l2`'s implication frontier along
    /// every path summary, once no worklist entry can reach the result.
    pub open spec fn inv_safe<T, S>(g: Dataflow<T, S>, c: PConfig<T>) -> bool {
        forall|l1: int, l2: int, t: T, s: S|
            #[trigger] c.pts[l1].zcount(t) > 0 && #[trigger] is_path_sum(g, l1, l2, s)
            && worklists_vacant_to(g, c, g.results_in(t, s))
            ==> exists|t2: T| #[trigger] frontier(g.po, c.imp[l2]).contains(t2) && g.po.le(t2, g.results_in(t, s))
    }

    pub open spec fn safe<T, S>(g: Dataflow<T, S>, c: PConfig<T>) -> bool {
        forall|l1: int, l2: int, t: T, s: S|
            #[trigger] c.pts[l1].zcount(t) > 0 && #[trigger] is_path_sum(g, l1, l2, s)
            ==> exists|t2: T| #[trigger] frontier(g.po, c.imp[l2]).contains(t2) && g.po.le(t2, g.results_in(t, s))
    }

    pub open spec fn impl_safe<T, S>(g: Dataflow<T, S>, c: PConfig<T>) -> bool {
        forall|l1: int, l2: int, t: T, s: S|
            #[trigger] c.imp[l1].zcount(t) > 0 && #[trigger] is_path_sum(g, l1, l2, s)
            ==> exists|t2: T| #[trigger] frontier(g.po, c.imp[l2]).contains(t2) && g.po.le(t2, g.results_in(t, s))
    }

    pub open spec fn all_work_empty<T>(c: PConfig<T>) -> bool {
        forall|l: int, t: T| 0 <= l < c.nl ==> #[trigger] c.work[l].zcount(t) == 0
    }

    pub proof fn lemma_empty_work_vacant<T, S>(g: Dataflow<T, S>, c: PConfig<T>, t: T)
        requires c.shape_ok(g), all_work_empty(c),
        ensures worklists_vacant_to(g, c, t),
    {
        assert forall|l1: int, l2: int, s: S, t2: T|
            #[trigger] is_path_sum(g, l1, l2, s) && #[trigger] c.work[l1].zcount(t2) != 0 implies !g.po.le(g.results_in(t2, s), t) by {
            let xs = choose|xs: Seq<Edge<S>>| #[trigger] path(g, l1, l2, xs) && s == path_sum(g, xs);
            lemma_path_locs(g, l1, l2, xs);
            assert(c.work[l1].zcount(t2) == 0);
        }
    }

    /// Isabelle `inv_safe`.
    pub proof fn lemma_inv_safe<T, S>(g: Dataflow<T, S>, c: PConfig<T>)
        requires g.wf(), c.shape_ok(g), inv_iws(g, c), inv_imp_nonneg(g, c),
        ensures inv_safe(g, c),
    {
        assert forall|l1: int, l2: int, t: T, s: S|
            #[trigger] c.pts[l1].zcount(t) > 0 && #[trigger] is_path_sum(g, l1, l2, s)
            && worklists_vacant_to(g, c, g.results_in(t, s))
            implies exists|t2: T| #[trigger] frontier(g.po, c.imp[l2]).contains(t2) && g.po.le(t2, g.results_in(t, s)) by {
            let xs = choose|xs: Seq<Edge<S>>| #[trigger] path(g, l1, l2, xs) && s == path_sum(g, xs);
            lemma_path_locs(g, l1, l2, xs);
            let r = g.results_in(t, s);
            // a frontier element t1 <= t of the pointstamps is in imp + work at l1 (inv_iws)
            lemma_frontier_below(g.po, c.pts[l1], t);
            let t1 = choose|x: T| #[trigger] frontier(g.po, c.pts[l1]).contains(x) && g.po.le(x, t);
            lemma_zcount_frontier_mset(g.po, c.pts[l1], t1);
            lemma_union_frontiers_nonneg(g, c, l1, t1);
            assert(c.imp[l1].zcount(t1) + c.work[l1].zcount(t1) == frontier_mset(g.po, c.pts[l1]).zcount(t1) + union_frontiers(g, c, l1).zcount(t1));
            // t1 <= t <= results_in t s, so l1's worklist is vacant at t1
            lemma_results_in_ge(g, t, s);
            assert((g.po.le)(t1, t) && (g.po.le)(t, r));
            assert(g.po.le(t1, r));
            lemma_wvt_self(g, c, r, l1, t1);
            assert(c.imp[l1].zcount(t1) > 0);
            // an implication frontier element t2 <= t1 at l1, pushed along the path
            lemma_frontier_below(g.po, c.imp[l1], t1);
            let t2 = choose|x: T| #[trigger] frontier(g.po, c.imp[l1]).contains(x) && g.po.le(x, t1);
            lemma_frontier_pos(g.po, c.imp[l1], t2);
            lemma_fw_implication_in(g, c, l1, l2, xs, t2);
            let r2 = g.results_in(t2, s);
            assert((g.po.le)(t2, t1) && (g.po.le)(t1, t));
            assert(g.po.le(t2, t));
            lemma_results_in_mono_t(g, t2, t, s);
            lemma_wvt_trans(g, c, r, r2);
            lemma_fw_in_implications(g, c, l1, l2, xs, r2);
            let u = choose|u: T| #[trigger] frontier(g.po, c.imp[l2]).contains(u) && g.po.le(u, r2);
            assert((g.po.le)(u, r2) && (g.po.le)(r2, r));
            assert(g.po.le(u, r));
        }
    }

    /// Isabelle `safe`: with empty worklists, `inv_safe` is `safe`.
    pub proof fn lemma_safe<T, S>(g: Dataflow<T, S>, c: PConfig<T>)
        requires g.wf(), c.shape_ok(g), inv_iws(g, c), inv_imp_nonneg(g, c), all_work_empty(c),
        ensures safe(g, c),
    {
        lemma_inv_safe(g, c);
        assert forall|l1: int, l2: int, t: T, s: S|
            #[trigger] c.pts[l1].zcount(t) > 0 && #[trigger] is_path_sum(g, l1, l2, s)
            implies exists|t2: T| #[trigger] frontier(g.po, c.imp[l2]).contains(t2) && g.po.le(t2, g.results_in(t, s)) by {
            lemma_empty_work_vacant(g, c, g.results_in(t, s));
        }
    }

    /// Isabelle `impl_safe`: with empty worklists, an implication is reflected downstream.
    pub proof fn lemma_impl_safe<T, S>(g: Dataflow<T, S>, c: PConfig<T>)
        requires g.wf(), c.shape_ok(g), inv_iws(g, c), inv_imp_nonneg(g, c), all_work_empty(c),
        ensures impl_safe(g, c),
    {
        assert forall|l1: int, l2: int, t: T, s: S|
            #[trigger] c.imp[l1].zcount(t) > 0 && #[trigger] is_path_sum(g, l1, l2, s)
            implies exists|t2: T| #[trigger] frontier(g.po, c.imp[l2]).contains(t2) && g.po.le(t2, g.results_in(t, s)) by {
            let xs = choose|xs: Seq<Edge<S>>| #[trigger] path(g, l1, l2, xs) && s == path_sum(g, xs);
            lemma_path_locs(g, l1, l2, xs);
            let r = g.results_in(t, s);
            lemma_frontier_below(g.po, c.imp[l1], t);
            let t1 = choose|x: T| #[trigger] frontier(g.po, c.imp[l1]).contains(x) && g.po.le(x, t);
            lemma_frontier_pos(g.po, c.imp[l1], t1);
            lemma_fw_implication_in(g, c, l1, l2, xs, t1);
            let r1 = g.results_in(t1, s);
            lemma_results_in_mono_t(g, t1, t, s);
            lemma_empty_work_vacant(g, c, r1);
            lemma_fw_in_implications(g, c, l1, l2, xs, r1);
            let u = choose|u: T| #[trigger] frontier(g.po, c.imp[l2]).contains(u) && g.po.le(u, r1);
            assert((g.po.le)(u, r1) && (g.po.le)(r1, r));
            assert(g.po.le(u, r));
        }
    }

    /// `change_multiplicity` keeps `impl_safe`: the implications do not move.
    pub proof fn lemma_cm_preserves_impl_safe<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>, loc: int, t: T, n: int)
        requires impl_safe(g, c0), next_cm(g, c0, c1, loc, t, n),
        ensures impl_safe(g, c1),
    {
        assert(c1.imp == c0.imp);
    }

    /// `change_multiplicity` keeps `safe` (Isabelle `cm_preserves_safe`): a
    /// new pointstamp sits at or above an implication frontier element of
    /// its location, which `impl_safe` reflects downstream.
    pub proof fn lemma_cm_preserves_safe<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>, loc: int, t: T, n: int)
        requires g.wf(), c0.shape_ok(g), safe(g, c0), impl_safe(g, c0), next_cm(g, c0, c1, loc, t, n),
        ensures safe(g, c1),
    {
        assert(c1.imp == c0.imp);
        assert forall|l1: int, l2: int, u: T, s: S|
            #[trigger] c1.pts[l1].zcount(u) > 0 && #[trigger] is_path_sum(g, l1, l2, s)
            implies exists|t2: T| #[trigger] frontier(g.po, c1.imp[l2]).contains(t2) && g.po.le(t2, g.results_in(u, s)) by {
            let xs = choose|xs: Seq<Edge<S>>| #[trigger] path(g, l1, l2, xs) && s == path_sum(g, xs);
            lemma_path_locs(g, l1, l2, xs);
            if l1 == loc {
                lemma_zcount_add(c0.pts[loc], ZMset::<T>::single(t, n), u);
                lemma_zcount_single(t, n, u);
            }
            if l1 == loc && u == t && n > 0 && c0.pts[l1].zcount(u) <= 0 {
                // the change's guard: a frontier element t2 <= t of loc's implications
                let t2 = choose|t2: T| #[trigger] frontier(g.po, c0.imp[loc]).contains(t2) && g.po.le(t2, t);
                lemma_frontier_pos(g.po, c0.imp[loc], t2);
                assert(c0.imp[loc].zcount(t2) > 0 && is_path_sum(g, loc, l2, s));
                let t3 = choose|t3: T| #[trigger] frontier(g.po, c0.imp[l2]).contains(t3) && g.po.le(t3, g.results_in(t2, s));
                lemma_results_in_mono_t(g, t2, t, s);
                assert((g.po.le)(t3, g.results_in(t2, s)) && (g.po.le)(g.results_in(t2, s), g.results_in(t, s)));
                assert(g.po.le(t3, g.results_in(t, s)));
            } else {
                assert(c0.pts[l1].zcount(u) > 0);
            }
        }
    }

    // -----------------------------------------------------------------
    // Along a behavior
    // -----------------------------------------------------------------

    pub open spec fn propagate_behavior<T, S>(g: Dataflow<T, S>, b: Seq<PConfig<T>>) -> bool {
        &&& b.len() > 0
        &&& init_config(g, b[0])
        &&& forall|i: int| 0 <= i < b.len() - 1 ==> next(g, #[trigger] b[i], b[i + 1])
    }

    pub open spec fn propagate_invs<T, S>(g: Dataflow<T, S>, c: PConfig<T>) -> bool {
        &&& c.shape_ok(g)
        &&& inv_iws(g, c)
        &&& inv_imp_nonneg(g, c)
    }

    pub proof fn lemma_next_preserves_propagate_invs<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>)
        requires g.wf(), propagate_invs(g, c0), next(g, c0, c1),
        ensures propagate_invs(g, c1),
    {
        lemma_next_shape(g, c0, c1);
        lemma_next_preserves_iws(g, c0, c1);
        lemma_next_preserves_imp_nonneg(g, c0, c1);
    }

    pub proof fn lemma_propagate_invs_at<T, S>(g: Dataflow<T, S>, b: Seq<PConfig<T>>, i: int)
        requires g.wf(), propagate_behavior(g, b), 0 <= i < b.len(),
        ensures propagate_invs(g, b[i]),
        decreases i,
    {
        if i == 0 {
            lemma_init_invs(g, b[0]);
        } else {
            lemma_propagate_invs_at(g, b, i - 1);
            lemma_next_preserves_propagate_invs(g, b[i - 1], b[i]);
        }
    }

    /// Propagation safety (Isabelle `alw_inv_safe` and `safe`): at every
    /// point of a behavior `inv_safe` holds, and wherever the worklists are
    /// empty so do `safe` and `impl_safe`.
    pub proof fn theorem_propagate_safe<T, S>(g: Dataflow<T, S>, b: Seq<PConfig<T>>, i: int)
        requires g.wf(), propagate_behavior(g, b), 0 <= i < b.len(),
        ensures
            inv_safe(g, b[i]),
            all_work_empty(b[i]) ==> safe(g, b[i]) && impl_safe(g, b[i]),
    {
        lemma_propagate_invs_at(g, b, i);
        lemma_inv_safe(g, b[i]);
        if all_work_empty(b[i]) {
            lemma_safe(g, b[i]);
            lemma_impl_safe(g, b[i]);
        }
    }

}

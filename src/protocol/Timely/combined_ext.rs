//! [D7] The combined protocol of a nested scope (`roadmap.md` §3.3.1): `combined.rs` over the
//! nested exchange of `exchange_ext.rs`. Child 0's locations are the scope's inputs (external
//! sources) and outputs (external targets). The parent's frontier arrives by `Accept` and is applied
//! to the worker's pointstamps like a received message (`cm_all`); its records arrive by `Deliver`
//! into the pool; a received progress message is applied in its inner part. Safety (`safe_combined_ext`)
//! is the flat statement for every record that is not at a scope output: the records at the inputs
//! are covered by the environment premises (every worker's view dominates them).
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::graph::*;
use crate::protocol::Timely::exchange::*;
use crate::protocol::Timely::exchange_inv::*;
use crate::protocol::Timely::exchange_mono::*;
use crate::protocol::Timely::exchange_ext::*;
use crate::protocol::Timely::propagate::*;
use crate::protocol::Timely::propagate_safety::*;
use crate::protocol::Timely::combined::*;

verus! {

    // -----------------------------------------------------------------
    // The actions
    // -----------------------------------------------------------------

    pub open spec fn c_init_ext<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c: CConfig<T>) -> bool {
        &&& c.shape_ok(g)
        &&& forall|p: int| 0 <= p < c.exch.n ==> !(#[trigger] c.init[p])
        &&& init_config_ext(e, c.exch)
        &&& forall|p: int| 0 <= p < c.exch.n ==> crate::protocol::Timely::propagate::init_config(g, #[trigger] c.prop[p])
        &&& forall|p: int, loc: int, t: T| 0 <= p < c.exch.n && 0 <= loc < g.nl ==>
                #[trigger] c.prop[p].pts[loc].zcount(t) == c.exch.glob[p].zcount((loc, t))
    }

    pub open spec fn c_next_performop_ext<T, S>(
        g: Dataflow<T, S>, e: Ext<(int, T)>, c0: CConfig<T>, c1: CConfig<T>, p: int,
        neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>,
    ) -> bool {
        &&& next_performop_ext(cri_po(g), e, c0.exch, c1.exch, p, neg, mint_msg, mint_self)
        &&& c1.prop == c0.prop
        &&& c1.init == c0.init
    }

    pub open spec fn c_next_recvcap_ext<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c0: CConfig<T>, c1: CConfig<T>, p: int, x: (int, T)) -> bool {
        &&& next_recvcap_ext(e, c0.exch, c1.exch, p, x)
        &&& c1.prop == c0.prop
        &&& c1.init == c0.init
    }

    /// An initialized worker `q` receives `p`'s oldest message and applies its inner part.
    pub open spec fn c_next_recvupd_ext<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c0: CConfig<T>, c1: CConfig<T>, p: int, q: int) -> bool {
        &&& 0 <= q < c0.exch.n
        &&& c0.init[q]
        &&& next_recvupd_ext(e, c0.exch, c1.exch, p, q)
        &&& c1.prop == c0.prop.update(q, cm_all(g, c0.prop[q], inner_part(e, c0.exch.msg[p][q][0])))
        &&& c1.init == c0.init
    }

    /// The parent's data: a record enters the pool for worker `p` (premise: every view dominates it).
    pub open spec fn c_next_deliver<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c0: CConfig<T>, c1: CConfig<T>, p: int, x: (int, T)) -> bool {
        &&& next_deliver(cri_po(g), e, c0.exch, c1.exch, p, x)
        &&& c1.prop == c0.prop
        &&& c1.init == c0.init
    }

    /// The parent's frontier: worker `q`'s view at the inputs changes by `d`, applied to its
    /// pointstamps as a received message is.
    pub open spec fn c_next_accept<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c0: CConfig<T>, c1: CConfig<T>, q: int, d: ZMset<(int, T)>) -> bool {
        &&& 0 <= q < c0.exch.n
        &&& next_accept(cri_po(g), e, c0.exch, c1.exch, q, d)
        &&& c1.prop == c0.prop.update(q, cm_all(g, c0.prop[q], d))
        &&& c1.init == c0.init
    }

    pub open spec fn c_next_ext<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c0: CConfig<T>, c1: CConfig<T>) -> bool {
        ||| c1 == c0
        ||| exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                c_next_performop_ext(g, e, c0, c1, p, neg, mint_msg, mint_self)
        ||| exists|p: int, x: (int, T)| c_next_recvcap_ext(g, e, c0, c1, p, x)
        ||| exists|p: int, tt: Set<(int, T)>| c_next_sendupd(g, c0, c1, p, tt)
        ||| exists|p: int, q: int| c_next_recvupd_ext(g, e, c0, c1, p, q)
        ||| exists|p: int| c_next_propagate(g, c0, c1, p)
        ||| exists|p: int, x: (int, T)| c_next_deliver(g, e, c0, c1, p, x)
        ||| exists|q: int, d: ZMset<(int, T)>| c_next_accept(g, e, c0, c1, q, d)
    }

    /// Every combined step is a nested exchange step on the exchange component (a stutter for `propagate`).
    pub proof fn lemma_c_next_ext_exch<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c0: CConfig<T>, c1: CConfig<T>)
        requires c_next_ext(g, e, c0, c1),
        ensures next_ext(cri_po(g), e, c0.exch, c1.exch),
    {
        let po = cri_po(g);
        if c1 == c0 {
        } else if exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                c_next_performop_ext(g, e, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                c_next_performop_ext(g, e, c0, c1, p, neg, mint_msg, mint_self);
            assert(next_performop_ext(po, e, c0.exch, c1.exch, p, neg, mint_msg, mint_self));
        } else if exists|p: int, x: (int, T)| c_next_recvcap_ext(g, e, c0, c1, p, x) {
            let (p, x) = choose|p: int, x: (int, T)| c_next_recvcap_ext(g, e, c0, c1, p, x);
            assert(next_recvcap_ext(e, c0.exch, c1.exch, p, x));
        } else if exists|p: int, tt: Set<(int, T)>| c_next_sendupd(g, c0, c1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<(int, T)>| c_next_sendupd(g, c0, c1, p, tt);
            assert(next_sendupd(po, c0.exch, c1.exch, p, tt));
        } else if exists|p: int, q: int| c_next_recvupd_ext(g, e, c0, c1, p, q) {
            let (p, q) = choose|p: int, q: int| c_next_recvupd_ext(g, e, c0, c1, p, q);
            assert(next_recvupd_ext(e, c0.exch, c1.exch, p, q));
        } else if exists|p: int| c_next_propagate(g, c0, c1, p) {
            let p = choose|p: int| c_next_propagate(g, c0, c1, p);
            assert(c1.exch == c0.exch);
        } else if exists|p: int, x: (int, T)| c_next_deliver(g, e, c0, c1, p, x) {
            let (p, x) = choose|p: int, x: (int, T)| c_next_deliver(g, e, c0, c1, p, x);
            assert(next_deliver(po, e, c0.exch, c1.exch, p, x));
        } else {
            let (q, d) = choose|q: int, d: ZMset<(int, T)>| c_next_accept(g, e, c0, c1, q, d);
            assert(next_accept(po, e, c0.exch, c1.exch, q, d));
        }
    }

    // -----------------------------------------------------------------
    // The invariants
    // -----------------------------------------------------------------

    pub open spec fn c_invs_ext<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c: CConfig<T>) -> bool {
        &&& c.shape_ok(g)
        &&& exchange_invs_ext(cri_po(g), e, c.exch)
        &&& forall|p: int| 0 <= p < c.exch.n ==> propagate_invs(g, #[trigger] c.prop[p])
        &&& inv_pts_eq_glob(g, c)
        &&& inv_init_prop_safe(g, c)
    }

    pub proof fn lemma_c_init_ext_invs<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c: CConfig<T>)
        requires g.wf(), g.no_zero_cycle(), e.wf(cri_po(g)), c_init_ext(g, e, c),
        ensures c_invs_ext(g, e, c),
    {
        lemma_cri_wf(g);
        lemma_init_ext_invs(cri_po(g), e, c.exch);
        assert forall|p: int| 0 <= p < c.exch.n implies propagate_invs(g, #[trigger] c.prop[p]) by {
            lemma_init_invs(g, c.prop[p]);
        }
    }

    /// A message `m` applied to an initialized worker's pointstamps keeps it propagation-safe when
    /// every pointstamp the message brings is dominated by one the worker already tracks (the
    /// content of Isabelle `msg_is_cm_safe`; the flat `lemma_recvupd_preserves_prop_safe`, with the
    /// domination as a hypothesis so that `RecvUpd` and `Accept` share it).
    pub proof fn lemma_cm_all_preserves_prop_safe<T, S>(g: Dataflow<T, S>, c: CConfig<T>, q: int, m: ZMset<(int, T)>)
        requires
            g.wf(), g.no_zero_cycle(), c.shape_ok(g), inv_pts_eq_glob(g, c), 0 <= q < c.exch.n,
            safe(g, c.prop[q]), impl_safe(g, c.prop[q]),
            forall|x: (int, T)| #[trigger] m.zcount(x) > 0 ==> pos_below(cri_po(g), c.exch.glob[q], x),
        ensures safe(g, cm_all(g, c.prop[q], m)), impl_safe(g, cm_all(g, c.prop[q], m)),
    {
        let po = cri_po(g);
        lemma_cri_wf(g);
        let pc0 = c.prop[q];
        let pc1 = cm_all(g, pc0, m);
        assert(pc0.shape_ok(g));
        lemma_cm_all_shape(g, pc0, m);
        assert(pc1.imp == pc0.imp);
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
                assert(m.zcount((l1, u)) > 0);
                assert(pos_below(po, c.exch.glob[q], (l1, u)));
                let y = choose|y: (int, T)| #[trigger] po.le(y, (l1, u)) && c.exch.glob[q].zcount(y) > 0;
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

    /// `cm_all` of `m` at `q` keeps the propagation invariants and the pointstamp / view equation.
    pub proof fn lemma_cm_all_at_keeps_invs<T, S>(g: Dataflow<T, S>, c0: CConfig<T>, c1: CConfig<T>, q: int, m: ZMset<(int, T)>)
        requires
            g.wf(), c0.shape_ok(g), 0 <= q < c0.exch.n,
            forall|p: int| 0 <= p < c0.exch.n ==> propagate_invs(g, #[trigger] c0.prop[p]),
            inv_pts_eq_glob(g, c0),
            c1.exch.n == c0.exch.n, c1.prop == c0.prop.update(q, cm_all(g, c0.prop[q], m)),
            c1.exch.glob == c0.exch.glob.update(q, c0.exch.glob[q].add(m)),
        ensures
            forall|p: int| 0 <= p < c1.exch.n ==> propagate_invs(g, #[trigger] c1.prop[p]),
            inv_pts_eq_glob(g, c1),
    {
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
    }

    pub proof fn lemma_c_next_ext_preserves_invs<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c0: CConfig<T>, c1: CConfig<T>)
        requires g.wf(), g.no_zero_cycle(), e.wf(cri_po(g)), c_invs_ext(g, e, c0), c_next_ext(g, e, c0, c1),
        ensures c_invs_ext(g, e, c1),
    {
        let po = cri_po(g);
        lemma_cri_wf(g);
        lemma_c_next_ext_exch(g, e, c0, c1);
        lemma_next_ext_preserves_invs(po, e, c0.exch, c1.exch);
        if c1 == c0 {
        } else if exists|p: int, q: int| c_next_recvupd_ext(g, e, c0, c1, p, q) {
            let (p, q) = choose|p: int, q: int| c_next_recvupd_ext(g, e, c0, c1, p, q);
            let m = inner_part(e, c0.exch.msg[p][q][0]);
            lemma_cm_all_at_keeps_invs(g, c0, c1, q, m);
            // every inner pointstamp the message brings is dominated by the receiver's view
            lemma_invs_imp_msg_in_glob_ext(po, e, c0.exch);
            assert forall|x: (int, T)| #[trigger] m.zcount(x) > 0 implies pos_below(po, c0.exch.glob[q], x) by {
                lemma_zcount_inner_part(e, c0.exch.msg[p][q][0], x);
            }
            lemma_cm_all_preserves_prop_safe(g, c0, q, m);
            assert forall|p2: int| 0 <= p2 < c1.exch.n && #[trigger] c1.init[p2] implies safe(g, c1.prop[p2]) && impl_safe(g, c1.prop[p2]) by {
                if p2 != q { assert(c1.prop[p2] == c0.prop[p2]); }
            }
        } else if exists|q: int, d: ZMset<(int, T)>| c_next_accept(g, e, c0, c1, q, d) {
            let (q, d) = choose|q: int, d: ZMset<(int, T)>| c_next_accept(g, e, c0, c1, q, d);
            lemma_cm_all_at_keeps_invs(g, c0, c1, q, d);
            assert forall|p2: int| 0 <= p2 < c1.exch.n && #[trigger] c1.init[p2] implies safe(g, c1.prop[p2]) && impl_safe(g, c1.prop[p2]) by {
                if p2 == q {
                    lemma_cm_all_preserves_prop_safe(g, c0, q, d);
                } else {
                    assert(c1.prop[p2] == c0.prop[p2]);
                }
            }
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
            // performop, recvcap, sendupd, deliver: the views and the propagations do not change
            assert(c1.prop == c0.prop && c1.init == c0.init);
            assert(c1.exch.glob == c0.exch.glob);
            assert forall|p2: int, loc: int, t: T| 0 <= p2 < c1.exch.n && 0 <= loc < g.nl implies
                #[trigger] c1.prop[p2].pts[loc].zcount(t) == c1.exch.glob[p2].zcount((loc, t)) by {}
        }
    }

    // -----------------------------------------------------------------
    // Safety
    // -----------------------------------------------------------------

    /// Every record that is not at a scope output is reflected, at every initialized worker, in the
    /// implication frontier of every reachable location.
    pub open spec fn safe_combined_ext<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c: CConfig<T>) -> bool {
        forall|loc1: int, loc2: int, t: T, s: S, p: int|
            #[trigger] records(c.exch).zcount((loc1, t)) > 0 && !e.is_tgt((loc1, t)) && #[trigger] is_path_sum(g, loc1, loc2, s)
            && 0 <= p < c.exch.n && #[trigger] c.init[p]
            ==> exists|t2: T| #[trigger] frontier(g.po, c.prop[p].imp[loc2]).contains(t2) && g.po.le(t2, g.results_in(t, s))
    }

    pub proof fn lemma_safe_combined_ext<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, c: CConfig<T>)
        requires g.wf(), g.no_zero_cycle(), e.wf(cri_po(g)), c_invs_ext(g, e, c),
        ensures safe_combined_ext(g, e, c),
    {
        let po = cri_po(g);
        lemma_cri_wf(g);
        lemma_glob_nonpos_imp_records_nt_nonpos_ext(po, e, c.exch);
        assert forall|loc1: int, loc2: int, t: T, s: S, p: int|
            #[trigger] records(c.exch).zcount((loc1, t)) > 0 && !e.is_tgt((loc1, t)) && #[trigger] is_path_sum(g, loc1, loc2, s)
            && 0 <= p < c.exch.n && #[trigger] c.init[p]
            implies exists|t2: T| #[trigger] frontier(g.po, c.prop[p].imp[loc2]).contains(t2) && g.po.le(t2, g.results_in(t, s)) by {
            let x = (loc1, t);
            let xs0 = choose|xs: Seq<Edge<S>>| #[trigger] path(g, loc1, loc2, xs) && s == path_sum(g, xs);
            lemma_path_locs(g, loc1, loc2, xs0);
            // p's view has a positive entry at or below x: otherwise the non-target records would be
            // non-positive up to x, and x is one of them
            assert(po.le(x, x));
            lemma_zcount_records_nt(e, c.exch, x);
            assert(records_nt(e, c.exch).zcount(x) > 0);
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

    pub open spec fn c_behavior_ext<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, b: Seq<CConfig<T>>) -> bool {
        &&& b.len() > 0
        &&& c_init_ext(g, e, b[0])
        &&& forall|i: int| 0 <= i < b.len() - 1 ==> c_next_ext(g, e, #[trigger] b[i], b[i + 1])
    }

    pub proof fn lemma_c_invs_ext_at<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, b: Seq<CConfig<T>>, i: int)
        requires g.wf(), g.no_zero_cycle(), e.wf(cri_po(g)), c_behavior_ext(g, e, b), 0 <= i < b.len(),
        ensures c_invs_ext(g, e, b[i]),
        decreases i,
    {
        if i == 0 {
            lemma_c_init_ext_invs(g, e, b[0]);
        } else {
            lemma_c_invs_ext_at(g, e, b, i - 1);
            lemma_c_next_ext_preserves_invs(g, e, b[i - 1], b[i]);
        }
    }

    /// The main theorem of the nested scope: along every behavior under the environment premises,
    /// `safe_combined_ext` holds at every point.
    pub proof fn theorem_combined_safe_ext<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, b: Seq<CConfig<T>>, i: int)
        requires g.wf(), g.no_zero_cycle(), e.wf(cri_po(g)), c_behavior_ext(g, e, b), 0 <= i < b.len(),
        ensures safe_combined_ext(g, e, b[i]),
    {
        lemma_c_invs_ext_at(g, e, b, i);
        lemma_safe_combined_ext(g, e, b[i]);
    }

    /// The flat model is the instance with no external pointstamps: a flat behavior is a nested one.
    pub open spec fn no_ext<T>() -> Ext<(int, T)> {
        Ext { src: |x: (int, T)| false, tgt: |x: (int, T)| false }
    }

}

//! [D7 step 3a] The combined protocol of a scope with a non-local child (`roadmap.md` §3.3.4):
//! `combined.rs` over the two-channel exchange of `exchange_nl.rs`. A statement received on the
//! second channel, and a change of a worker's view at the non-local operator's outputs, are
//! applied to the worker's pointstamps as a received message is (`cm_all`). Safety is the flat
//! `safe_combined` for every record, under the premise `prem_h` at every state of the behavior.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::graph::*;
use crate::protocol::Timely::exchange::*;
use crate::protocol::Timely::exchange_inv::*;
use crate::protocol::Timely::exchange_ext::{pos_below};
use crate::protocol::Timely::exchange_nl::*;
use crate::protocol::Timely::propagate::*;
use crate::protocol::Timely::propagate_safety::*;
use crate::protocol::Timely::combined::*;
use crate::protocol::Timely::combined_ext::{lemma_cm_all_preserves_prop_safe, lemma_cm_all_at_keeps_invs};

verus! {

    /// The combined configuration with the second channel.
    pub struct CNConfig<T> {
        pub cc: CConfig<T>,
        pub d: EConfig<(int, T)>,
    }

    /// The exchange part.
    pub open spec fn nview<T>(x: CNConfig<T>) -> NConfig<(int, T)> {
        NConfig { c: x.cc.exch, d: x.d }
    }

    pub open spec fn c_init_nl<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x: CNConfig<T>) -> bool {
        let c = x.cc;
        &&& c.shape_ok(g)
        &&& forall|p: int| 0 <= p < c.exch.n ==> !(#[trigger] c.init[p])
        &&& init_config_nl(o, nview(x))
        &&& forall|p: int| 0 <= p < c.exch.n ==> crate::protocol::Timely::propagate::init_config(g, #[trigger] c.prop[p])
        &&& forall|p: int, loc: int, t: T| 0 <= p < c.exch.n && 0 <= loc < g.nl ==>
                #[trigger] c.prop[p].pts[loc].zcount(t) == c.exch.glob[p].zcount((loc, t))
    }

    /// The first channel's combined actions (with the class guards on `PerformOp`), the second
    /// channel untouched.
    pub open spec fn c_next_c_nl<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x0: CNConfig<T>, x1: CNConfig<T>) -> bool {
        let c0 = x0.cc;
        let c1 = x1.cc;
        &&& x1.d == x0.d
        &&& {
            ||| c1 == c0
            ||| exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                    c_next_performop(g, c0, c1, p, neg, mint_msg, mint_self)
                    && (forall|t: (int, T)| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                    && (forall|y: (int, (int, T))| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                    && (forall|t: (int, T)| #[trigger] neg.zcount(t) != 0 ==> !o(t))
            ||| exists|p: int, y: (int, T)| c_next_recvcap(g, c0, c1, p, y)
            ||| exists|p: int, tt: Set<(int, T)>| c_next_sendupd(g, c0, c1, p, tt)
            ||| exists|p: int, q: int| c_next_recvupd(g, c0, c1, p, q)
            ||| exists|p: int| c_next_propagate(g, c0, c1, p)
        }
    }

    pub open spec fn c_next_nlstep<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x0: CNConfig<T>, x1: CNConfig<T>, p: int,
        neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>) -> bool {
        &&& next_nlstep(cri_po(g), o, nview(x0), nview(x1), p, neg, mint_msg)
        &&& x1.cc.prop == x0.cc.prop
        &&& x1.cc.init == x0.cc.init
    }

    pub open spec fn c_next_nlsend<T, S>(g: Dataflow<T, S>, x0: CNConfig<T>, x1: CNConfig<T>, p: int, tt: Set<(int, T)>) -> bool {
        &&& next_nlsend(cri_po(g), nview(x0), nview(x1), p, tt)
        &&& x1.cc.prop == x0.cc.prop
        &&& x1.cc.init == x0.cc.init
    }

    /// Worker `q` receives `p`'s oldest second-channel statement and applies it to its pointstamps.
    pub open spec fn c_next_nlrecv<T, S>(g: Dataflow<T, S>, x0: CNConfig<T>, x1: CNConfig<T>, p: int, q: int) -> bool {
        &&& 0 <= q < x0.cc.exch.n
        &&& next_nlrecv(nview(x0), nview(x1), p, q)
        &&& x1.cc.prop == x0.cc.prop.update(q, cm_all(g, x0.cc.prop[q], x0.d.msg[p][q][0]))
        &&& x1.cc.init == x0.cc.init
    }

    /// Worker `q`'s view at the non-local operator's outputs changes by `dd`, applied to its pointstamps.
    pub open spec fn c_next_nlinternals<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x0: CNConfig<T>, x1: CNConfig<T>, q: int, dd: ZMset<(int, T)>) -> bool {
        &&& next_nlinternals(cri_po(g), o, nview(x0), nview(x1), q, dd)
        &&& x1.cc.prop == x0.cc.prop.update(q, cm_all(g, x0.cc.prop[q], dd))
        &&& x1.cc.init == x0.cc.init
    }

    pub open spec fn c_next_nl<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x0: CNConfig<T>, x1: CNConfig<T>) -> bool {
        ||| c_next_c_nl(g, o, x0, x1)
        ||| exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>| c_next_nlstep(g, o, x0, x1, p, neg, mint_msg)
        ||| exists|p: int, tt: Set<(int, T)>| c_next_nlsend(g, x0, x1, p, tt)
        ||| exists|p: int, q: int| c_next_nlrecv(g, x0, x1, p, q)
        ||| exists|q: int, dd: ZMset<(int, T)>| c_next_nlinternals(g, o, x0, x1, q, dd)
    }

    /// Every combined step is a step of the two-channel exchange (a stutter for `propagate`).
    pub proof fn lemma_c_next_nl_exch<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x0: CNConfig<T>, x1: CNConfig<T>)
        requires c_next_nl(g, o, x0, x1),
        ensures next_nl(cri_po(g), o, nview(x0), nview(x1)),
    {
        let po = cri_po(g);
        let c0 = x0.cc;
        let c1 = x1.cc;
        if c_next_c_nl(g, o, x0, x1) {
            if c1 == c0 {
                assert(next_c_nl(po, o, nview(x0), nview(x1)));
            } else if exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                c_next_performop(g, c0, c1, p, neg, mint_msg, mint_self)
                && (forall|t: (int, T)| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                && (forall|y: (int, (int, T))| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                && (forall|t: (int, T)| #[trigger] neg.zcount(t) != 0 ==> !o(t)) {
                let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                    c_next_performop(g, c0, c1, p, neg, mint_msg, mint_self)
                    && (forall|t: (int, T)| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                    && (forall|y: (int, (int, T))| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                    && (forall|t: (int, T)| #[trigger] neg.zcount(t) != 0 ==> !o(t));
                assert(next_performop(po, c0.exch, c1.exch, p, neg, mint_msg, mint_self));
                assert(next_c_nl(po, o, nview(x0), nview(x1)));
            } else if exists|p: int, y: (int, T)| c_next_recvcap(g, c0, c1, p, y) {
                let (p, y) = choose|p: int, y: (int, T)| c_next_recvcap(g, c0, c1, p, y);
                assert(next_recvcap(c0.exch, c1.exch, p, y));
                assert(next_c_nl(po, o, nview(x0), nview(x1)));
            } else if exists|p: int, tt: Set<(int, T)>| c_next_sendupd(g, c0, c1, p, tt) {
                let (p, tt) = choose|p: int, tt: Set<(int, T)>| c_next_sendupd(g, c0, c1, p, tt);
                assert(next_sendupd(po, c0.exch, c1.exch, p, tt));
                assert(next_c_nl(po, o, nview(x0), nview(x1)));
            } else if exists|p: int, q: int| c_next_recvupd(g, c0, c1, p, q) {
                let (p, q) = choose|p: int, q: int| c_next_recvupd(g, c0, c1, p, q);
                assert(next_recvupd(c0.exch, c1.exch, p, q));
                assert(next_c_nl(po, o, nview(x0), nview(x1)));
            } else {
                let p = choose|p: int| c_next_propagate(g, c0, c1, p);
                assert(c1.exch == c0.exch);
                assert(nview(x1) == nview(x0));
                assert(next_c_nl(po, o, nview(x0), nview(x1)));
            }
        } else if exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>| c_next_nlstep(g, o, x0, x1, p, neg, mint_msg) {
            let (p, neg, mint_msg) = choose|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>| c_next_nlstep(g, o, x0, x1, p, neg, mint_msg);
            assert(next_nlstep(po, o, nview(x0), nview(x1), p, neg, mint_msg));
        } else if exists|p: int, tt: Set<(int, T)>| c_next_nlsend(g, x0, x1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<(int, T)>| c_next_nlsend(g, x0, x1, p, tt);
            assert(next_nlsend(po, nview(x0), nview(x1), p, tt));
        } else if exists|p: int, q: int| c_next_nlrecv(g, x0, x1, p, q) {
            let (p, q) = choose|p: int, q: int| c_next_nlrecv(g, x0, x1, p, q);
            assert(next_nlrecv(nview(x0), nview(x1), p, q));
        } else {
            let (q, dd) = choose|q: int, dd: ZMset<(int, T)>| c_next_nlinternals(g, o, x0, x1, q, dd);
            assert(next_nlinternals(po, o, nview(x0), nview(x1), q, dd));
        }
    }

    // -----------------------------------------------------------------
    // The invariants
    // -----------------------------------------------------------------

    pub open spec fn c_invs_nl<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x: CNConfig<T>) -> bool {
        let c = x.cc;
        &&& c.shape_ok(g)
        &&& exchange_invs_nl(cri_po(g), o, nview(x))
        &&& forall|p: int| 0 <= p < c.exch.n ==> propagate_invs(g, #[trigger] c.prop[p])
        &&& inv_pts_eq_glob(g, c)
        &&& inv_init_prop_safe(g, c)
    }

    pub proof fn lemma_c_init_nl_invs<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x: CNConfig<T>)
        requires g.wf(), g.no_zero_cycle(), c_init_nl(g, o, x),
        ensures c_invs_nl(g, o, x),
    {
        lemma_cri_wf(g);
        lemma_init_nl_invs(cri_po(g), o, nview(x));
        assert forall|p: int| 0 <= p < x.cc.exch.n implies propagate_invs(g, #[trigger] x.cc.prop[p]) by {
            lemma_init_invs(g, x.cc.prop[p]);
        }
    }

    /// The invariants are kept, under the premise at both ends of the step (a first-channel receipt
    /// needs it after the step, as Isabelle's `InvMsgInGlob` needs the invariants there).
    pub proof fn lemma_c_next_nl_preserves_invs<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x0: CNConfig<T>, x1: CNConfig<T>)
        requires
            g.wf(), g.no_zero_cycle(), c_invs_nl(g, o, x0), c_next_nl(g, o, x0, x1),
            prem_h(cri_po(g), nview(x0)), prem_h(cri_po(g), nview(x1)),
        ensures c_invs_nl(g, o, x1),
    {
        let po = cri_po(g);
        lemma_cri_wf(g);
        lemma_c_next_nl_exch(g, o, x0, x1);
        lemma_next_nl_preserves_invs(po, o, nview(x0), nview(x1));
        let c0 = x0.cc;
        let c1 = x1.cc;
        if c_next_c_nl(g, o, x0, x1) && exists|p: int, q: int| c_next_recvupd(g, c0, c1, p, q) {
            let (p, q) = choose|p: int, q: int| c_next_recvupd(g, c0, c1, p, q);
            let m = c0.exch.msg[p][q][0];
            lemma_cm_all_at_keeps_invs(g, c0, c1, q, m);
            lemma_recvupd_nl_msg_in_glob(po, o, nview(x0), nview(x1), p, q);
            assert forall|y: (int, T)| #[trigger] m.zcount(y) > 0 implies pos_below(po, c0.exch.glob[q], y) by {}
            lemma_cm_all_preserves_prop_safe(g, c0, q, m);
            assert forall|p2: int| 0 <= p2 < c1.exch.n && #[trigger] c1.init[p2] implies safe(g, c1.prop[p2]) && impl_safe(g, c1.prop[p2]) by {
                if p2 != q { assert(c1.prop[p2] == c0.prop[p2]); }
            }
        } else if c_next_c_nl(g, o, x0, x1) && exists|p: int| c_next_propagate(g, c0, c1, p) {
            let p = choose|p: int| c_next_propagate(g, c0, c1, p);
            lemma_propagate_all_invs(g, c0.prop[p], c1.prop[p]);
            assert forall|p2: int, loc: int, t: T| 0 <= p2 < c1.exch.n && 0 <= loc < g.nl implies
                #[trigger] c1.prop[p2].pts[loc].zcount(t) == c1.exch.glob[p2].zcount((loc, t)) by {
                if p2 == p { assert(c1.prop[p].pts == c0.prop[p].pts); }
            }
        } else if exists|p: int, q: int| c_next_nlrecv(g, x0, x1, p, q) {
            let (p, q) = choose|p: int, q: int| c_next_nlrecv(g, x0, x1, p, q);
            let m = x0.d.msg[p][q][0];
            lemma_cm_all_at_keeps_invs(g, c0, c1, q, m);
            assert forall|p2: int| 0 <= p2 < c1.exch.n && #[trigger] c1.init[p2] implies safe(g, c1.prop[p2]) && impl_safe(g, c1.prop[p2]) by {
                if p2 == q {
                    lemma_cm_all_preserves_prop_safe(g, c0, q, m);
                } else {
                    assert(c1.prop[p2] == c0.prop[p2]);
                }
            }
        } else if exists|q: int, dd: ZMset<(int, T)>| c_next_nlinternals(g, o, x0, x1, q, dd) {
            let (q, dd) = choose|q: int, dd: ZMset<(int, T)>| c_next_nlinternals(g, o, x0, x1, q, dd);
            lemma_cm_all_at_keeps_invs(g, c0, c1, q, dd);
            assert forall|p2: int| 0 <= p2 < c1.exch.n && #[trigger] c1.init[p2] implies safe(g, c1.prop[p2]) && impl_safe(g, c1.prop[p2]) by {
                if p2 == q {
                    lemma_cm_all_preserves_prop_safe(g, c0, q, dd);
                } else {
                    assert(c1.prop[p2] == c0.prop[p2]);
                }
            }
        } else {
            // the other actions move neither the views nor the propagation states
            assert(c1.prop == c0.prop && c1.init == c0.init);
            assert(c1.exch.glob == c0.exch.glob);
            assert forall|p2: int, loc: int, t: T| 0 <= p2 < c1.exch.n && 0 <= loc < g.nl implies
                #[trigger] c1.prop[p2].pts[loc].zcount(t) == c1.exch.glob[p2].zcount((loc, t)) by {}
        }
    }

    // -----------------------------------------------------------------
    // Safety
    // -----------------------------------------------------------------

    pub proof fn lemma_safe_combined_nl<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, x: CNConfig<T>)
        requires g.wf(), g.no_zero_cycle(), c_invs_nl(g, o, x), prem_h(cri_po(g), nview(x)),
        ensures safe_combined(g, x.cc),
    {
        let po = cri_po(g);
        let c = x.cc;
        lemma_cri_wf(g);
        lemma_glob_nonpos_imp_records_nonpos_nl(po, o, nview(x));
        assert forall|loc1: int, loc2: int, t: T, s: S, p: int|
            #[trigger] records(c.exch).zcount((loc1, t)) > 0 && #[trigger] is_path_sum(g, loc1, loc2, s)
            && 0 <= p < c.exch.n && #[trigger] c.init[p]
            implies exists|t2: T| #[trigger] frontier(g.po, c.prop[p].imp[loc2]).contains(t2) && g.po.le(t2, g.results_in(t, s)) by {
            let y0 = (loc1, t);
            let xs0 = choose|xs: Seq<Edge<S>>| #[trigger] path(g, loc1, loc2, xs) && s == path_sum(g, xs);
            lemma_path_locs(g, loc1, loc2, xs0);
            assert(po.le(y0, y0));
            assert(!nonpos_upto(po, c.exch.glob[p], y0));
            let y = choose|y: (int, T)| #[trigger] po.le(y, y0) && !(c.exch.glob[p].zcount(y) <= 0);
            assert(cri_le(g, y, y0));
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

    pub open spec fn c_behavior_nl<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, b: Seq<CNConfig<T>>) -> bool {
        &&& b.len() > 0
        &&& c_init_nl(g, o, b[0])
        &&& forall|i: int| 0 <= i < b.len() - 1 ==> c_next_nl(g, o, #[trigger] b[i], b[i + 1])
    }

    pub proof fn lemma_c_invs_nl_at<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, b: Seq<CNConfig<T>>, i: int)
        requires
            g.wf(), g.no_zero_cycle(), c_behavior_nl(g, o, b), 0 <= i < b.len(),
            forall|j: int| 0 <= j < b.len() ==> prem_h(cri_po(g), nview(#[trigger] b[j])),
        ensures c_invs_nl(g, o, b[i]),
        decreases i,
    {
        if i == 0 {
            lemma_c_init_nl_invs(g, o, b[0]);
        } else {
            lemma_c_invs_nl_at(g, o, b, i - 1);
            let j = i - 1;
            assert(c_next_nl(g, o, b[j], b[j + 1]));
            assert(prem_h(cri_po(g), nview(b[j])) && prem_h(cri_po(g), nview(b[j + 1])));
            lemma_c_next_nl_preserves_invs(g, o, b[j], b[j + 1]);
        }
    }

    /// THE PARENT'S THEOREM (step 3a): along every behavior of a scope with a non-local child in
    /// which the premise holds at every state, `safe_combined` holds at every point, for every
    /// record.
    pub proof fn theorem_combined_safe_nl<T, S>(g: Dataflow<T, S>, o: spec_fn((int, T)) -> bool, b: Seq<CNConfig<T>>, i: int)
        requires
            g.wf(), g.no_zero_cycle(), c_behavior_nl(g, o, b), 0 <= i < b.len(),
            forall|j: int| 0 <= j < b.len() ==> prem_h(cri_po(g), nview(#[trigger] b[j])),
        ensures safe_combined(g, b[i].cc),
    {
        lemma_c_invs_nl_at(g, o, b, i);
        lemma_safe_combined_nl(g, o, b[i]);
    }


    // -----------------------------------------------------------------
    // The flat model is the instance with no non-local operator
    // -----------------------------------------------------------------

    /// An empty second channel for `n` workers.
    pub open spec fn empty_channel<P>(n: int) -> EConfig<P> {
        EConfig {
            n,
            temp: Seq::new(n as nat, |p: int| ZMset::<P>::empty()),
            msg: Seq::new(n as nat, |p: int| Seq::new(n as nat, |q: int| Seq::<ZMset<P>>::empty())),
            glob: Seq::new(n as nat, |p: int| ZMset::<P>::empty()),
            caps: Seq::new(n as nat, |p: int| ZMset::<P>::empty()),
            data_msg: ZMset::<(int, P)>::empty(),
        }
    }

    pub open spec fn no_nl<T>() -> spec_fn((int, T)) -> bool {
        |y: (int, T)| false
    }

    pub open spec fn lift_flat<T>(b: Seq<CConfig<T>>) -> Seq<CNConfig<T>> {
        Seq::new(b.len(), |i: int| CNConfig { cc: b[i], d: empty_channel::<(int, T)>(b[0].exch.n) })
    }

    /// Nothing ever travels on an empty second channel: the premise holds.
    pub proof fn lemma_empty_channel_prem<T, S>(g: Dataflow<T, S>, cc: CConfig<T>)
        requires cc.exch.n > 0,
        ensures prem_h(cri_po(g), NConfig { c: cc.exch, d: empty_channel::<(int, T)>(cc.exch.n) }),
    {
        let d = empty_channel::<(int, T)>(cc.exch.n);
        assert forall|q: int, t: (int, T)| 0 <= q < cc.exch.n implies #[trigger] gii_at(d, q).zcount(t) <= 0 by {
            lemma_zcount_gii_at(d, q, t);
            let h = incoming_counts(d, q, t);
            let z = |p2: int| 0int;
            assert forall|p2: int| 0 <= p2 < d.n implies #[trigger] h(p2) == z(p2) by {
                lemma_zcount_incoming_info(d, 0, p2, q, t);
                lemma_drop_seq_zero(d.msg[p2][q]);
                assert(sum_seq(d.msg[p2][q]) == ZMset::<(int, T)>::empty());
                lemma_zcount_empty::<(int, T)>(t);
            }
            lemma_sum_int_congr(h, z, d.n);
            lemma_sum_int_zero(d.n);
        }
    }

    /// The worker count and the exchange's shape are those of the start, all along a flat behavior.
    pub proof fn lemma_behavior_n<T, S>(g: Dataflow<T, S>, b: Seq<CConfig<T>>, i: int)
        requires c_behavior(g, b), 0 <= i < b.len(),
        ensures b[i].exch.n == b[0].exch.n, b[i].exch.shape_ok(),
        decreases i,
    {
        if i > 0 {
            lemma_behavior_n(g, b, i - 1);
            let j = i - 1;
            assert(c_next(g, b[j], b[j + 1]));
            lemma_c_next_exch(g, b[j], b[j + 1]);
            let po = cri_po(g);
            let c0 = b[j].exch;
            let c1 = b[j + 1].exch;
            crate::protocol::Timely::exchange::lemma_next_shape(po, c0, c1);
            if c1 == c0 {
            } else if exists|p: int, t: (int, T)| next_recvcap(c0, c1, p, t) {
                let (p, t) = choose|p: int, t: (int, T)| next_recvcap(c0, c1, p, t);
            } else if exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>| next_performop(po, c0, c1, p, neg, mint_msg, mint_self) {
                let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>| next_performop(po, c0, c1, p, neg, mint_msg, mint_self);
            } else if exists|p: int, tt: Set<(int, T)>| next_sendupd(po, c0, c1, p, tt) {
                let (p, tt) = choose|p: int, tt: Set<(int, T)>| next_sendupd(po, c0, c1, p, tt);
            } else {
                let (p, q) = choose|p: int, q: int| next_recvupd(c0, c1, p, q);
            }
        }
    }

    /// A flat behavior is a behavior with an empty second channel and no class, and the premise
    /// holds along it: the flat theorem is the instance.
    pub proof fn lemma_flat_is_nl<T, S>(g: Dataflow<T, S>, b: Seq<CConfig<T>>)
        requires g.wf(), c_behavior(g, b),
        ensures
            c_behavior_nl(g, no_nl::<T>(), lift_flat(b)),
            forall|j: int| 0 <= j < lift_flat(b).len() ==> prem_h(cri_po(g), nview(#[trigger] lift_flat(b)[j])),
    {
        let o = no_nl::<T>();
        let bn = lift_flat(b);
        let n = b[0].exch.n;
        let d = empty_channel::<(int, T)>(n);
        // every configuration of the behavior has the same worker count
        assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]).exch.n == n && b[i].exch.shape_ok() by {
            lemma_behavior_n(g, b, i);
        }
        assert(init_config_nl(o, nview(bn[0]))) by {
            assert(d.shape_ok());
        }
        assert(c_init_nl(g, o, bn[0]));
        assert forall|i: int| 0 <= i < bn.len() - 1 implies c_next_nl(g, o, #[trigger] bn[i], bn[i + 1]) by {
            assert(c_next(g, b[i], b[i + 1]));
            let c0 = b[i];
            let c1 = b[i + 1];
            if c1 == c0 {
            } else if exists|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                c_next_performop(g, c0, c1, p, neg, mint_msg, mint_self) {
                let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<(int, T)>, mint_msg: ZMset<(int, (int, T))>, mint_self: ZMset<(int, T)>|
                    c_next_performop(g, c0, c1, p, neg, mint_msg, mint_self);
                assert(c_next_performop(g, c0, c1, p, neg, mint_msg, mint_self)
                    && (forall|t: (int, T)| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                    && (forall|y: (int, (int, T))| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                    && (forall|t: (int, T)| #[trigger] neg.zcount(t) != 0 ==> !o(t)));
            }
            assert(c_next_c_nl(g, o, bn[i], bn[i + 1]));
        }
        assert forall|j: int| 0 <= j < bn.len() implies prem_h(cri_po(g), nview(#[trigger] bn[j])) by {
            lemma_empty_channel_prem(g, b[j]);
            let dd = empty_channel::<(int, T)>(b[j].exch.n);
            assert(dd == d);
            assert forall|p: int, q: int, t: (int, T)| 0 <= p < n && 0 <= q < n && d.msg[p][q].len() > 0 && #[trigger] d.msg[p][q][0].zcount(t) > 0
                implies pos_below(cri_po(g), b[j].exch.glob[q], t) by {}
        }
    }

}

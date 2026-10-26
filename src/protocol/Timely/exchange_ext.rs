//! [D7] The exchange protocol of a nested scope (`roadmap.md` §3.3.1): the protocol of
//! `exchange.rs` with two classes of *external* pointstamps, `src` (child 0's sources, the scope's
//! inputs) and `tgt` (child 0's targets, the scope's outputs). The parent's frontier at an input is
//! the worker's own view `glob[q]` at the `src` pointstamps: it arrives by `Accept` (never through
//! the exchange), and the exchanged entries at external pointstamps are diverted to the parent as
//! the scope's reports instead of applied (`RecvUpd` applies the inner part). Records enter at the
//! inputs by `Deliver`, into the pool. The two environment actions carry the premises the parent's
//! own safety discharges: a delivered record is dominated by every worker's view, and an accepted
//! frontier dominates every record still unseen by that worker.
//!
//! The flat protocol is the instance with both classes empty; its lemmas are reused wherever an
//! action is unchanged. What changes: `InvRecordCount` is stated for inner pointstamps, and the
//! vacancy chain gains one case per lemma.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::justified::*;
use crate::protocol::Timely::exchange::*;
use crate::protocol::Timely::exchange_inv::*;
use crate::protocol::Timely::exchange_mono::*;

verus! {

    // -----------------------------------------------------------------
    // External pointstamps
    // -----------------------------------------------------------------

    /// The two classes of external pointstamps.
    #[verifier::reject_recursive_types(P)]
    pub struct Ext<P> {
        pub src: spec_fn(P) -> bool,
        pub tgt: spec_fn(P) -> bool,
    }

    impl<P> Ext<P> {
        pub open spec fn is_src(self, t: P) -> bool { (self.src)(t) }
        pub open spec fn is_tgt(self, t: P) -> bool { (self.tgt)(t) }
        pub open spec fn is_ext(self, t: P) -> bool { (self.src)(t) || (self.tgt)(t) }
        pub open spec fn is_inner(self, t: P) -> bool { !(self.src)(t) && !(self.tgt)(t) }

        /// The classes are disjoint; the `tgt` class is upward closed (nothing leaves a scope
        /// output) and the `src` class downward closed (nothing enters a scope input). On the
        /// instance both come from node 0 having no internal connectivity (`node0_blank`): a path
        /// from a scope output, or into a scope input, is empty.
        pub open spec fn wf(self, po: PO<P>) -> bool {
            &&& forall|t: P| #[trigger] (self.src)(t) ==> !(self.tgt)(t)
            &&& forall|s: P, t: P| #[trigger] (self.tgt)(s) && #[trigger] po.le(s, t) ==> (self.tgt)(t)
            &&& forall|s: P, t: P| #[trigger] (self.src)(t) && #[trigger] po.le(s, t) ==> (self.src)(s)
        }
    }

    /// A positive entry at or below `t` (`!nonpos_upto`, in positive form).
    pub open spec fn pos_below<P>(po: PO<P>, m: ZMset<P>, t: P) -> bool {
        exists|s: P| #[trigger] po.le(s, t) && m.zcount(s) > 0
    }

    /// The inner part of a message (what `RecvUpd` applies).
    pub open spec fn inner_part<P>(e: Ext<P>, m: ZMset<P>) -> ZMset<P> {
        ZMset::<P>::from_counts(m.support(), |t: P| if e.is_ext(t) { 0 } else { m.zcount(t) })
    }

    pub proof fn lemma_zcount_inner_part<P>(e: Ext<P>, m: ZMset<P>, t: P)
        ensures inner_part(e, m).zcount(t) == if e.is_ext(t) { 0 } else { m.zcount(t) },
    {
        lemma_zcount_from_counts(m.support(), |t: P| if e.is_ext(t) { 0 } else { m.zcount(t) }, t);
        if m.zcount(t) != 0 { lemma_zcount_in_dom(m, t); }
    }

    /// The records that are not at the scope's outputs (what a worker's view can speak for).
    pub open spec fn records_nt<P>(e: Ext<P>, c: EConfig<P>) -> ZMset<P> {
        ZMset::<P>::from_counts(records(c).support(), |t: P| if e.is_tgt(t) { 0 } else { records(c).zcount(t) })
    }

    pub proof fn lemma_zcount_records_nt<P>(e: Ext<P>, c: EConfig<P>, t: P)
        ensures records_nt(e, c).zcount(t) == if e.is_tgt(t) { 0 } else { records(c).zcount(t) },
    {
        lemma_zcount_from_counts(records(c).support(), |t: P| if e.is_tgt(t) { 0 } else { records(c).zcount(t) }, t);
        if records(c).zcount(t) != 0 { lemma_zcount_in_dom(records(c), t); }
    }

    // -----------------------------------------------------------------
    // The actions
    // -----------------------------------------------------------------

    pub open spec fn init_config_ext<P>(e: Ext<P>, c: EConfig<P>) -> bool {
        &&& c.shape_ok()
        &&& forall|p: int, t: P| 0 <= p < c.n ==> #[trigger] c.temp[p].zcount(t) == 0
        &&& forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==> #[trigger] c.msg[p][q].len() == 0
        &&& forall|p: int, t: P| 0 <= p < c.n ==> #[trigger] c.caps[p].zcount(t) >= 0
        // no capability at an external pointstamp yet
        &&& forall|p: int, t: P| 0 <= p < c.n && e.is_ext(t) ==> #[trigger] c.caps[p].zcount(t) == 0
        // every worker knows every inner record; its view at the inputs is its accepted frontier
        &&& forall|p: int, t: P| 0 <= p < c.n && e.is_inner(t) ==> #[trigger] c.glob[p].zcount(t) == records(c).zcount(t)
        &&& forall|p: int, t: P| 0 <= p < c.n && e.is_src(t) ==> #[trigger] c.glob[p].zcount(t) >= 0
        &&& forall|p: int, t: P| 0 <= p < c.n && e.is_tgt(t) ==> #[trigger] c.glob[p].zcount(t) == 0
        &&& forall|x: (int, P)| #[trigger] c.data_msg.zcount(x) == 0
    }

    /// The parent's data: a record at a scope input enters the pool for worker `p`. Premise: every
    /// worker's view dominates it.
    pub open spec fn next_deliver<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, t: P) -> bool {
        &&& 0 <= p < c0.n
        &&& e.is_src(t)
        &&& forall|q: int| 0 <= q < c0.n ==> pos_below(po, #[trigger] c0.glob[q], t)
        &&& c1 == (EConfig { data_msg: c0.data_msg.add(ZMset::<(int, P)>::single((p, t), 1)), ..c0 })
    }

    /// The parent's frontier: worker `q`'s view at the inputs changes by `d`. Guards: only `src`
    /// pointstamps, the view stays non-negative and only advances. Premise: the new view dominates
    /// every delivered record `q` has not yet seen consumed.
    pub open spec fn next_accept<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>, q: int, d: ZMset<P>) -> bool {
        &&& 0 <= q < c0.n
        &&& forall|x: P| #[trigger] d.zcount(x) != 0 ==> e.is_src(x)
        &&& forall|x: P| #[trigger] d.zcount(x) > 0 ==> pos_below(po, c0.glob[q], x)
        &&& forall|x: P| #[trigger] d.zcount(x) != 0 ==> c0.glob[q].zcount(x) + d.zcount(x) >= 0
        &&& forall|t: P| #[trigger] e.is_src(t) && records(c0).zcount(t) - gii_at(c0, q).zcount(t) > 0 ==> pos_below(po, c0.glob[q].add(d), t)
        &&& c1 == (EConfig { glob: c0.glob.update(q, c0.glob[q].add(d)), ..c0 })
    }

    /// Worker `q` receives `p`'s oldest message and applies its inner part; the external part is
    /// the scope's report to the parent.
    pub open spec fn next_recvupd_ext<P>(e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, q: int) -> bool {
        &&& 0 <= p < c0.n
        &&& 0 <= q < c0.n
        &&& c0.msg[p][q].len() > 0
        &&& c1 == (EConfig {
            msg: c0.msg.update(p, c0.msg[p].update(q, c0.msg[p][q].drop_first())),
            glob: c0.glob.update(q, c0.glob[q].add(inner_part(e, c0.msg[p][q][0]))),
            ..c0
        })
    }

    /// A `PerformOp` that mints nothing at the inputs and drops nothing at the outputs.
    pub open spec fn next_performop_ext<P>(
        po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>,
    ) -> bool {
        &&& next_performop(po, c0, c1, p, neg, mint_msg, mint_self)
        &&& forall|t: P| #[trigger] mint_self.zcount(t) != 0 ==> !e.is_src(t)
        &&& forall|x: (int, P)| #[trigger] mint_msg.zcount(x) != 0 ==> !e.is_src(x.1)
        &&& forall|t: P| #[trigger] neg.zcount(t) != 0 ==> !e.is_tgt(t)
    }

    /// A `RecvCap` that takes no scope-output record.
    pub open spec fn next_recvcap_ext<P>(e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, t: P) -> bool {
        &&& next_recvcap(c0, c1, p, t)
        &&& !e.is_tgt(t)
    }

    pub open spec fn next_ext<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>) -> bool {
        ||| c1 == c0
        ||| exists|p: int, t: P| next_recvcap_ext(e, c0, c1, p, t)
        ||| exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self)
        ||| exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt)
        ||| exists|p: int, q: int| next_recvupd_ext(e, c0, c1, p, q)
        ||| exists|p: int, t: P| next_deliver(po, e, c0, c1, p, t)
        ||| exists|q: int, d: ZMset<P>| next_accept(po, e, c0, c1, q, d)
    }

    // -----------------------------------------------------------------
    // The invariants
    // -----------------------------------------------------------------

    /// `InvRecordCount` for the inner pointstamps.
    pub open spec fn inv_record_count_ext<P>(e: Ext<P>, c: EConfig<P>) -> bool {
        forall|q: int, t: P| 0 <= q < c.n && e.is_inner(t) ==>
            records(c).zcount(t) == gii_at(c, q).zcount(t) + #[trigger] c.glob[q].zcount(t)
    }

    /// Every record at an input that `q` has not seen consumed is dominated by `q`'s view.
    pub open spec fn inv_ext_dom<P>(po: PO<P>, e: Ext<P>, c: EConfig<P>) -> bool {
        forall|q: int, t: P| 0 <= q < c.n && e.is_src(t) && records(c).zcount(t) - #[trigger] gii_at(c, q).zcount(t) > 0
            ==> pos_below(po, c.glob[q], t)
    }

    /// Unsent and queued changes are non-positive at the inputs (harvests only).
    pub open spec fn inv_src_info_nonpos<P>(e: Ext<P>, c: EConfig<P>) -> bool {
        &&& forall|p: int, t: P| 0 <= p < c.n && e.is_src(t) ==> #[trigger] c.temp[p].zcount(t) <= 0
        &&& forall|p: int, q: int, k: int, t: P| 0 <= p < c.n && 0 <= q < c.n && 0 <= k < c.msg[p][q].len() && e.is_src(t)
            ==> #[trigger] c.msg[p][q][k].zcount(t) <= 0
    }

    /// The views are zero at the outputs and non-negative at the inputs.
    pub open spec fn inv_glob_ext<P>(e: Ext<P>, c: EConfig<P>) -> bool {
        &&& forall|q: int, t: P| 0 <= q < c.n && e.is_tgt(t) ==> #[trigger] c.glob[q].zcount(t) == 0
        &&& forall|q: int, t: P| 0 <= q < c.n && e.is_src(t) ==> #[trigger] c.glob[q].zcount(t) >= 0
    }

    /// The inductive invariants of the nested exchange, bundled.
    pub open spec fn exchange_invs_ext<P>(po: PO<P>, e: Ext<P>, c: EConfig<P>) -> bool {
        &&& c.shape_ok()
        &&& inv_caps_nonneg(c)
        &&& inv_pool_nonneg(c)
        &&& inv_record_count_ext(e, c)
        &&& inv_justified_ii(po, c)
        &&& inv_info_jw_ii(po, c)
        &&& inv_ext_dom(po, e, c)
        &&& inv_src_info_nonpos(e, c)
        &&& inv_glob_ext(e, c)
    }

    // -----------------------------------------------------------------
    // What depends on the view only through the inner pointstamps
    // -----------------------------------------------------------------

    /// Two configurations that differ in `glob` alone share every invariant that does not read it.
    pub proof fn lemma_glob_irrelevant<P>(po: PO<P>, c: EConfig<P>, c2: EConfig<P>)
        requires c2 == (EConfig { glob: c2.glob, ..c }),
        ensures
            inv_caps_nonneg(c) == inv_caps_nonneg(c2),
            inv_pool_nonneg(c) == inv_pool_nonneg(c2),
            inv_justified_ii(po, c) == inv_justified_ii(po, c2),
            inv_info_jw_ii(po, c) == inv_info_jw_ii(po, c2),
            forall|t: P| #[trigger] records(c2).zcount(t) == records(c).zcount(t),
            forall|q: int, t: P| #[trigger] gii_at(c2, q).zcount(t) == gii_at(c, q).zcount(t),
            forall|k: int, p: int, q: int| #[trigger] incoming_info(c2, k, p, q) == incoming_info(c, k, p, q),
            forall|k: int, p: int, q: int| #[trigger] info_at(c2, k, p, q) == info_at(c, k, p, q),
    {
        assert(c2.n == c.n && c2.temp == c.temp && c2.msg == c.msg && c2.caps == c.caps && c2.data_msg == c.data_msg);
        assert forall|k: int, p: int, q: int| #[trigger] incoming_info(c2, k, p, q) == incoming_info(c, k, p, q) by {}
        assert forall|k: int, p: int, q: int| #[trigger] info_at(c2, k, p, q) == info_at(c, k, p, q) by {}
        assert forall|t: P| #[trigger] records(c2).zcount(t) == records(c).zcount(t) by {
            lemma_zcount_records(c2, t);
            lemma_zcount_records(c, t);
            let g2 = caps_counts(c2, t);
            let g = caps_counts(c, t);
            assert forall|p: int| 0 <= p < c.n implies #[trigger] g2(p) == g(p) by {}
            lemma_sum_int_congr(g2, g, c.n);
        }
        assert forall|q: int, t: P| #[trigger] gii_at(c2, q).zcount(t) == gii_at(c, q).zcount(t) by {
            lemma_zcount_gii_at(c2, q, t);
            lemma_zcount_gii_at(c, q, t);
            let g2 = incoming_counts(c2, q, t);
            let g = incoming_counts(c, q, t);
            assert forall|p: int| 0 <= p < c.n implies #[trigger] g2(p) == g(p) by {
                assert(incoming_info(c2, 0, p, q) == incoming_info(c, 0, p, q));
            }
            lemma_sum_int_congr(g2, g, c.n);
        }
        assert(inv_caps_nonneg(c) == inv_caps_nonneg(c2));
        assert(inv_pool_nonneg(c) == inv_pool_nonneg(c2));
        assert(inv_justified_ii(po, c) == inv_justified_ii(po, c2)) by {
            if inv_justified_ii(po, c) {
                assert forall|k: int, p: int, q: int| 0 <= p < c2.n && 0 <= q < c2.n implies justified(po, c2.caps[p], #[trigger] incoming_info(c2, k, p, q)) by {
                    assert(justified(po, c.caps[p], incoming_info(c, k, p, q)));
                }
            }
            if inv_justified_ii(po, c2) {
                assert forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies justified(po, c.caps[p], #[trigger] incoming_info(c, k, p, q)) by {
                    assert(justified(po, c2.caps[p], incoming_info(c2, k, p, q)));
                }
            }
        }
        assert(inv_info_jw_ii(po, c) == inv_info_jw_ii(po, c2)) by {
            if inv_info_jw_ii(po, c) {
                assert forall|k: int, p: int, q: int| 0 <= p < c2.n && 0 <= q < c2.n implies
                    justified_with(po, c2.caps[p], #[trigger] info_at(c2, k, p, q), incoming_info(c2, k + 1, p, q)) by {
                    assert(justified_with(po, c.caps[p], info_at(c, k, p, q), incoming_info(c, k + 1, p, q)));
                }
            }
            if inv_info_jw_ii(po, c2) {
                assert forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies
                    justified_with(po, c.caps[p], #[trigger] info_at(c, k, p, q), incoming_info(c, k + 1, p, q)) by {
                    assert(justified_with(po, c2.caps[p], info_at(c2, k, p, q), incoming_info(c2, k + 1, p, q)));
                }
            }
        }
    }

    /// The flat configuration a nested receipt would reach (the whole message applied): what the
    /// flat per-action lemmas speak about.
    pub open spec fn flat_recv<P>(c0: EConfig<P>, p: int, q: int) -> EConfig<P> {
        EConfig {
            msg: c0.msg.update(p, c0.msg[p].update(q, c0.msg[p][q].drop_first())),
            glob: c0.glob.update(q, c0.glob[q].add(c0.msg[p][q][0])),
            ..c0
        }
    }

    pub proof fn lemma_flat_recv<P>(e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, q: int)
        requires next_recvupd_ext(e, c0, c1, p, q),
        ensures next_recvupd(c0, flat_recv(c0, p, q), p, q), c1 == (EConfig { glob: c1.glob, ..flat_recv(c0, p, q) }),
    {
    }

    // -----------------------------------------------------------------
    // Shape, non-negativity, justification: the flat lemmas carry over
    // -----------------------------------------------------------------

    pub proof fn lemma_next_ext_shape<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires c0.shape_ok(), next_ext(po, e, c0, c1),
        ensures c1.shape_ok(),
    {
        if c1 == c0 {
        } else if exists|p: int, t: P| next_recvcap_ext(e, c0, c1, p, t) {
            let (p, t) = choose|p: int, t: P| next_recvcap_ext(e, c0, c1, p, t);
            assert(next(po, c0, c1));
            lemma_next_shape(po, c0, c1);
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self);
            assert(next_performop(po, c0, c1, p, neg, mint_msg, mint_self));
            assert(next(po, c0, c1));
            lemma_next_shape(po, c0, c1);
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
            assert(next(po, c0, c1));
            lemma_next_shape(po, c0, c1);
        } else if exists|p: int, q: int| next_recvupd_ext(e, c0, c1, p, q) {
            let (p, q) = choose|p: int, q: int| next_recvupd_ext(e, c0, c1, p, q);
            assert(c1.glob.len() == c0.glob.len() && c1.msg.len() == c0.msg.len());
            assert forall|p2: int| 0 <= p2 < c1.n implies #[trigger] c1.msg[p2].len() == c1.n by {
                if p2 == p { assert(c1.msg[p] == c0.msg[p].update(q, c0.msg[p][q].drop_first())); }
            }
        } else if exists|p: int, t: P| next_deliver(po, e, c0, c1, p, t) {
        } else {
            let (q, d) = choose|q: int, d: ZMset<P>| next_accept(po, e, c0, c1, q, d);
        }
    }

    pub proof fn lemma_next_ext_preserves_caps_pool_justified<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires
            po.wf(), c0.shape_ok(), inv_caps_nonneg(c0), inv_pool_nonneg(c0), inv_justified_ii(po, c0), inv_info_jw_ii(po, c0),
            next_ext(po, e, c0, c1),
        ensures inv_caps_nonneg(c1), inv_pool_nonneg(c1), inv_justified_ii(po, c1), inv_info_jw_ii(po, c1),
    {
        if c1 == c0 {
        } else if exists|p: int, t: P| next_recvcap_ext(e, c0, c1, p, t) {
            let (p, t) = choose|p: int, t: P| next_recvcap_ext(e, c0, c1, p, t);
            assert(next(po, c0, c1));
            lemma_next_preserves_caps_nonneg(po, c0, c1);
            lemma_next_preserves_justified_ii(po, c0, c1);
            lemma_next_preserves_info_jw_ii(po, c0, c1);
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self);
            assert(next_performop(po, c0, c1, p, neg, mint_msg, mint_self));
            assert(next(po, c0, c1));
            lemma_next_preserves_caps_nonneg(po, c0, c1);
            lemma_next_preserves_justified_ii(po, c0, c1);
            lemma_next_preserves_info_jw_ii(po, c0, c1);
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
            assert(next(po, c0, c1));
            lemma_next_preserves_caps_nonneg(po, c0, c1);
            lemma_next_preserves_justified_ii(po, c0, c1);
            lemma_next_preserves_info_jw_ii(po, c0, c1);
        } else if exists|p: int, q: int| next_recvupd_ext(e, c0, c1, p, q) {
            let (p, q) = choose|p: int, q: int| next_recvupd_ext(e, c0, c1, p, q);
            lemma_flat_recv(e, c0, c1, p, q);
            let cf = flat_recv(c0, p, q);
            assert(next(po, c0, cf));
            lemma_next_preserves_caps_nonneg(po, c0, cf);
            lemma_next_preserves_justified_ii(po, c0, cf);
            lemma_next_preserves_info_jw_ii(po, c0, cf);
            lemma_glob_irrelevant(po, cf, c1);
        } else if exists|p: int, t: P| next_deliver(po, e, c0, c1, p, t) {
            let (p, t) = choose|p: int, t: P| next_deliver(po, e, c0, c1, p, t);
            assert forall|x: (int, P)| #[trigger] c1.data_msg.zcount(x) >= 0 by {
                lemma_zcount_add(c0.data_msg, ZMset::<(int, P)>::single((p, t), 1), x);
                lemma_zcount_single((p, t), 1, x);
            }
            assert(inv_justified_ii(po, c1)) by {
                assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies justified(po, c1.caps[p2], #[trigger] incoming_info(c1, k, p2, q)) by {
                    assert(incoming_info(c1, k, p2, q) == incoming_info(c0, k, p2, q));
                }
            }
            assert(inv_info_jw_ii(po, c1)) by {
                assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies
                    justified_with(po, c1.caps[p2], #[trigger] info_at(c1, k, p2, q), incoming_info(c1, k + 1, p2, q)) by {
                    assert(info_at(c1, k, p2, q) == info_at(c0, k, p2, q));
                    assert(incoming_info(c1, k + 1, p2, q) == incoming_info(c0, k + 1, p2, q));
                }
            }
        } else {
            let (q, d) = choose|q: int, d: ZMset<P>| next_accept(po, e, c0, c1, q, d);
            lemma_glob_irrelevant(po, c0, c1);
        }
    }

} // verus!

verus! {

    // -----------------------------------------------------------------
    // The nested invariants are inductive
    // -----------------------------------------------------------------

    /// A delivery's effect on the counts: one more record at `t0` (in the pool), nothing else.
    pub proof fn lemma_deliver_counts<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, t0: P, q: int, t: P)
        requires c0.shape_ok(), 0 <= q < c0.n, next_deliver(po, e, c0, c1, p, t0),
        ensures
            records(c1).zcount(t) == records(c0).zcount(t) + (if t == t0 { 1int } else { 0int }),
            gii_at(c1, q).zcount(t) == gii_at(c0, q).zcount(t),
            c1.glob == c0.glob,
    {
        let one = ZMset::<(int, P)>::single((p, t0), 1);
        let d = if t == t0 { 1int } else { 0int };
        lemma_zcount_records(c0, t);
        lemma_zcount_records(c1, t);
        let g0 = caps_counts(c0, t);
        let g1 = caps_counts(c1, t);
        assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] g0(p2) == g1(p2) by {}
        lemma_sum_int_congr(g0, g1, c0.n);
        lemma_timestamps_add(c0.data_msg, one, c0.n, t);
        lemma_zcount_timestamps(one, c0.n, t);
        let z = |p2: int| 0int;
        let o = pool_counts(one, t);
        assert forall|p2: int| 0 <= p2 < c0.n && p2 != p implies #[trigger] o(p2) == z(p2) by {
            lemma_zcount_single((p, t0), 1, (p2, t));
        }
        assert(o(p) == z(p) + d) by { lemma_zcount_single((p, t0), 1, (p, t)); }
        lemma_sum_int_pick_changed(z, o, c0.n, p, d);
        lemma_sum_int_zero(c0.n);
        // the queues and the unsent changes are as they were
        lemma_zcount_gii_at(c0, q, t);
        lemma_zcount_gii_at(c1, q, t);
        let h0 = incoming_counts(c0, q, t);
        let h1 = incoming_counts(c1, q, t);
        assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] h0(p2) == h1(p2) by {
            assert(incoming_info(c1, 0, p2, q) == incoming_info(c0, 0, p2, q));
        }
        lemma_sum_int_congr(h0, h1, c0.n);
    }

    pub proof fn lemma_next_ext_preserves_record_count_ext<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires c0.shape_ok(), inv_record_count_ext(e, c0), next_ext(po, e, c0, c1),
        ensures inv_record_count_ext(e, c1),
    {
        assert forall|q: int, t: P| 0 <= q < c1.n && e.is_inner(t) implies
            records(c1).zcount(t) == gii_at(c1, q).zcount(t) + #[trigger] c1.glob[q].zcount(t) by {
            if c1 == c0 {
            } else if exists|p: int, t0: P| next_recvcap_ext(e, c0, c1, p, t0) {
                let (p, t0) = choose|p: int, t0: P| next_recvcap_ext(e, c0, c1, p, t0);
                lemma_recvcap_counts(c0, c1, p, t0, q, t);
            } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self) {
                let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self);
                lemma_performop_counts(po, c0, c1, p, neg, mint_msg, mint_self, q, t);
            } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
                let (p, tt) = choose|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt);
                lemma_sendupd_counts(po, c0, c1, p, tt, q, t);
            } else if exists|p: int, q0: int| next_recvupd_ext(e, c0, c1, p, q0) {
                let (p, q0) = choose|p: int, q0: int| next_recvupd_ext(e, c0, c1, p, q0);
                lemma_flat_recv(e, c0, c1, p, q0);
                let cf = flat_recv(c0, p, q0);
                lemma_recvupd_counts(c0, cf, p, q0, q, t);
                lemma_glob_irrelevant(po, cf, c1);
                let m = c0.msg[p][q0][0];
                if q == q0 {
                    lemma_zcount_add(c0.glob[q], inner_part(e, m), t);
                    lemma_zcount_inner_part(e, m, t);
                } else {
                    assert(c1.glob[q] == c0.glob[q]);
                }
            } else if exists|p: int, t0: P| next_deliver(po, e, c0, c1, p, t0) {
                let (p, t0) = choose|p: int, t0: P| next_deliver(po, e, c0, c1, p, t0);
                lemma_deliver_counts(po, e, c0, c1, p, t0, q, t);
            } else {
                let (q0, d) = choose|q0: int, d: ZMset<P>| next_accept(po, e, c0, c1, q0, d);
                lemma_glob_irrelevant(po, c0, c1);
                if q == q0 {
                    lemma_zcount_add(c0.glob[q], d, t);
                    assert(d.zcount(t) == 0);
                } else {
                    assert(c1.glob[q] == c0.glob[q]);
                }
            }
        }
    }

    /// Nothing is minted at an input: a `PerformOp`'s change there is the drop alone.
    pub proof fn lemma_performop_ext_src_delta<P>(
        po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>, t: P,
    )
        requires c0.shape_ok(), e.is_src(t), next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self),
        ensures performop_delta(neg, mint_msg, mint_self, c0.n, t) == -neg.zcount(t), neg.zcount(t) >= 0,
    {
        lemma_timestamps_nonneg(mint_msg, c0.n, t);
        if timestamps(mint_msg, c0.n).zcount(t) > 0 {
            lemma_timestamps_pos_ex(mint_msg, c0.n, t);
            let p3 = choose|p3: int| 0 <= p3 < c0.n && #[trigger] mint_msg.zcount((p3, t)) > 0;
            assert(false);
        }
    }

    pub proof fn lemma_next_ext_preserves_ext_dom<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires
            po.wf(), e.wf(po), c0.shape_ok(), inv_src_info_nonpos(e, c0), inv_ext_dom(po, e, c0), next_ext(po, e, c0, c1),
        ensures inv_ext_dom(po, e, c1),
    {
        assert forall|q: int, t: P| 0 <= q < c1.n && e.is_src(t) && records(c1).zcount(t) - #[trigger] gii_at(c1, q).zcount(t) > 0
            implies pos_below(po, c1.glob[q], t) by {
            if c1 == c0 {
            } else if exists|p: int, t0: P| next_recvcap_ext(e, c0, c1, p, t0) {
                let (p, t0) = choose|p: int, t0: P| next_recvcap_ext(e, c0, c1, p, t0);
                lemma_recvcap_counts(c0, c1, p, t0, q, t);
            } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self) {
                let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self);
                lemma_performop_counts(po, c0, c1, p, neg, mint_msg, mint_self, q, t);
                lemma_performop_ext_src_delta(po, e, c0, c1, p, neg, mint_msg, mint_self, t);
            } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
                let (p, tt) = choose|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt);
                lemma_sendupd_counts(po, c0, c1, p, tt, q, t);
            } else if exists|p: int, q0: int| next_recvupd_ext(e, c0, c1, p, q0) {
                let (p, q0) = choose|p: int, q0: int| next_recvupd_ext(e, c0, c1, p, q0);
                lemma_flat_recv(e, c0, c1, p, q0);
                let cf = flat_recv(c0, p, q0);
                lemma_recvupd_counts(c0, cf, p, q0, q, t);
                lemma_glob_irrelevant(po, cf, c1);
                let m = c0.msg[p][q0][0];
                if q == q0 {
                    // the message is non-positive at the input: `q` has fewer records to see
                    assert(m.zcount(t) <= 0);
                    assert(records(c0).zcount(t) - gii_at(c0, q).zcount(t) > 0);
                    assert(pos_below(po, c0.glob[q], t));
                    let s = choose|s: P| #[trigger] po.le(s, t) && c0.glob[q].zcount(s) > 0;
                    assert(e.is_src(s));
                    lemma_zcount_add(c0.glob[q], inner_part(e, m), s);
                    lemma_zcount_inner_part(e, m, s);
                    assert(c1.glob[q].zcount(s) > 0);
                } else {
                    assert(c1.glob[q] == c0.glob[q]);
                }
            } else if exists|p: int, t0: P| next_deliver(po, e, c0, c1, p, t0) {
                let (p, t0) = choose|p: int, t0: P| next_deliver(po, e, c0, c1, p, t0);
                lemma_deliver_counts(po, e, c0, c1, p, t0, q, t);
                if t == t0 {
                    assert(pos_below(po, c0.glob[q], t));
                }
            } else {
                let (q0, d) = choose|q0: int, d: ZMset<P>| next_accept(po, e, c0, c1, q0, d);
                lemma_glob_irrelevant(po, c0, c1);
                if q == q0 {
                    assert(records(c0).zcount(t) - gii_at(c0, q).zcount(t) > 0);
                } else {
                    assert(c1.glob[q] == c0.glob[q]);
                }
            }
        }
    }

    pub proof fn lemma_next_ext_preserves_src_info_nonpos<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires c0.shape_ok(), inv_src_info_nonpos(e, c0), next_ext(po, e, c0, c1),
        ensures inv_src_info_nonpos(e, c1),
    {
        if c1 == c0 {
        } else if exists|p: int, t0: P| next_recvcap_ext(e, c0, c1, p, t0) {
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self);
            assert forall|p2: int, t: P| 0 <= p2 < c1.n && e.is_src(t) implies #[trigger] c1.temp[p2].zcount(t) <= 0 by {
                if p2 == p {
                    lemma_performop_ext_src_delta(po, e, c0, c1, p, neg, mint_msg, mint_self, t);
                    lemma_zcount_sub(c0.temp[p].add(timestamps(mint_msg, c0.n)).add(mint_self), neg, t);
                    lemma_zcount_add(c0.temp[p].add(timestamps(mint_msg, c0.n)), mint_self, t);
                    lemma_zcount_add(c0.temp[p], timestamps(mint_msg, c0.n), t);
                }
            }
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt);
            let gamma = restrict(c0.temp[p], tt);
            assert forall|p2: int, t: P| 0 <= p2 < c1.n && e.is_src(t) implies #[trigger] c1.temp[p2].zcount(t) <= 0 by {
                if p2 == p {
                    lemma_zcount_sub(c0.temp[p], gamma, t);
                    lemma_zcount_restrict(c0.temp[p], tt, t);
                }
            }
            assert forall|p2: int, q: int, k: int, t: P| 0 <= p2 < c1.n && 0 <= q < c1.n && 0 <= k < c1.msg[p2][q].len() && e.is_src(t)
                implies #[trigger] c1.msg[p2][q][k].zcount(t) <= 0 by {
                if p2 == p {
                    assert(c1.msg[p][q] == c0.msg[p][q].push(gamma));
                    if k == c0.msg[p][q].len() {
                        lemma_zcount_restrict(c0.temp[p], tt, t);
                    } else {
                        assert(c1.msg[p][q][k] == c0.msg[p][q][k]);
                    }
                } else {
                    assert(c1.msg[p2] == c0.msg[p2]);
                }
            }
        } else if exists|p: int, q0: int| next_recvupd_ext(e, c0, c1, p, q0) {
            let (p, q0) = choose|p: int, q0: int| next_recvupd_ext(e, c0, c1, p, q0);
            assert forall|p2: int, q: int, k: int, t: P| 0 <= p2 < c1.n && 0 <= q < c1.n && 0 <= k < c1.msg[p2][q].len() && e.is_src(t)
                implies #[trigger] c1.msg[p2][q][k].zcount(t) <= 0 by {
                if p2 == p && q == q0 {
                    assert(c1.msg[p][q] == c0.msg[p][q].drop_first());
                    assert(c1.msg[p][q][k] == c0.msg[p][q][k + 1]);
                } else {
                    assert(c1.msg[p2][q] == c0.msg[p2][q]);
                }
            }
        } else if exists|p: int, t0: P| next_deliver(po, e, c0, c1, p, t0) {
        } else {
            let (q0, d) = choose|q0: int, d: ZMset<P>| next_accept(po, e, c0, c1, q0, d);
        }
    }

    pub proof fn lemma_next_ext_preserves_glob_ext<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires po.wf(), e.wf(po), c0.shape_ok(), inv_glob_ext(e, c0), next_ext(po, e, c0, c1),
        ensures inv_glob_ext(e, c1),
    {
        if c1 == c0 {
        } else if exists|p: int, t0: P| next_recvcap_ext(e, c0, c1, p, t0) {
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>| next_performop_ext(po, e, c0, c1, p, neg, mint_msg, mint_self) {
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
        } else if exists|p: int, q0: int| next_recvupd_ext(e, c0, c1, p, q0) {
            let (p, q0) = choose|p: int, q0: int| next_recvupd_ext(e, c0, c1, p, q0);
            let m = c0.msg[p][q0][0];
            assert forall|q: int, t: P| 0 <= q < c1.n && e.is_ext(t) implies #[trigger] c1.glob[q].zcount(t) == c0.glob[q].zcount(t) by {
                if q == q0 {
                    lemma_zcount_add(c0.glob[q], inner_part(e, m), t);
                    lemma_zcount_inner_part(e, m, t);
                } else {
                    assert(c1.glob[q] == c0.glob[q]);
                }
            }
        } else if exists|p: int, t0: P| next_deliver(po, e, c0, c1, p, t0) {
        } else {
            let (q0, d) = choose|q0: int, d: ZMset<P>| next_accept(po, e, c0, c1, q0, d);
            assert forall|q: int, t: P| 0 <= q < c1.n && e.is_tgt(t) implies #[trigger] c1.glob[q].zcount(t) == 0 by {
                if q == q0 {
                    lemma_zcount_add(c0.glob[q], d, t);
                    assert(d.zcount(t) == 0);
                } else {
                    assert(c1.glob[q] == c0.glob[q]);
                }
            }
            assert forall|q: int, t: P| 0 <= q < c1.n && e.is_src(t) implies #[trigger] c1.glob[q].zcount(t) >= 0 by {
                if q == q0 {
                    lemma_zcount_add(c0.glob[q], d, t);
                } else {
                    assert(c1.glob[q] == c0.glob[q]);
                }
            }
        }
    }

    pub proof fn lemma_init_ext_invs<P>(po: PO<P>, e: Ext<P>, c: EConfig<P>)
        requires po.wf(), init_config_ext(e, c),
        ensures exchange_invs_ext(po, e, c),
    {
        // the flat initial configuration differs only in the view at external pointstamps
        assert forall|p: int, t: P| 0 <= p < c.n implies #[trigger] c.caps[p].zcount(t) >= 0 by {}
        assert(inv_caps_nonneg(c));
        assert(inv_pool_nonneg(c));
        assert forall|q: int, t: P| 0 <= q < c.n && e.is_inner(t) implies
            records(c).zcount(t) == gii_at(c, q).zcount(t) + #[trigger] c.glob[q].zcount(t) by {
            lemma_zcount_gii_at(c, q, t);
            let g = incoming_counts(c, q, t);
            let z = |p2: int| 0int;
            assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] g(p2) == z(p2) by {
                lemma_drop_seq_zero(c.msg[p2][q]);
                lemma_zcount_incoming_info(c, 0, p2, q, t);
            }
            lemma_sum_int_congr(g, z, c.n);
            lemma_sum_int_zero(c.n);
        }
        assert(inv_justified_ii(po, c)) by {
            assert forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies justified(po, c.caps[p], #[trigger] incoming_info(c, k, p, q)) by {
                let m = incoming_info(c, k, p, q);
                assert forall|t: P| #[trigger] m.zcount(t) <= 0 by {
                    lemma_zcount_incoming_info(c, k, p, q, t);
                    assert(drop_seq(c.msg[p][q], k) =~= Seq::<ZMset<P>>::empty());
                }
                lemma_justified_nonpos(po, c.caps[p], m);
            }
        }
        assert(inv_info_jw_ii(po, c)) by {
            assert forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies
                justified_with(po, c.caps[p], #[trigger] info_at(c, k, p, q), incoming_info(c, k + 1, p, q)) by {
                assert(info_at(c, k, p, q) == ZMset::<P>::empty());
                lemma_justified_with_nonpos(po, c.caps[p], info_at(c, k, p, q), incoming_info(c, k + 1, p, q));
            }
        }
        assert(inv_ext_dom(po, e, c)) by {
            assert forall|q: int, t: P| 0 <= q < c.n && e.is_src(t) && records(c).zcount(t) - #[trigger] gii_at(c, q).zcount(t) > 0
                implies pos_below(po, c.glob[q], t) by {
                // no record at an external pointstamp yet: the capabilities are zero there, the pool is empty
                lemma_zcount_records(c, t);
                let g = caps_counts(c, t);
                let z = |p2: int| 0int;
                assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] g(p2) == z(p2) by {}
                lemma_sum_int_congr(g, z, c.n);
                lemma_sum_int_zero(c.n);
                lemma_zcount_timestamps(c.data_msg, c.n, t);
                let o = pool_counts(c.data_msg, t);
                assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] o(p2) == z(p2) by {}
                lemma_sum_int_congr(o, z, c.n);
                assert(records(c).zcount(t) == 0);
                lemma_zcount_gii_at(c, q, t);
                let h = incoming_counts(c, q, t);
                assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] h(p2) == z(p2) by {
                    lemma_drop_seq_zero(c.msg[p2][q]);
                    lemma_zcount_incoming_info(c, 0, p2, q, t);
                }
                lemma_sum_int_congr(h, z, c.n);
                assert(false);
            }
        }
        assert(inv_src_info_nonpos(e, c));
        assert(inv_glob_ext(e, c));
    }

    pub proof fn lemma_next_ext_preserves_invs<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires po.wf(), e.wf(po), exchange_invs_ext(po, e, c0), next_ext(po, e, c0, c1),
        ensures exchange_invs_ext(po, e, c1),
    {
        lemma_next_ext_shape(po, e, c0, c1);
        lemma_next_ext_preserves_caps_pool_justified(po, e, c0, c1);
        lemma_next_ext_preserves_record_count_ext(po, e, c0, c1);
        lemma_next_ext_preserves_ext_dom(po, e, c0, c1);
        lemma_next_ext_preserves_src_info_nonpos(po, e, c0, c1);
        lemma_next_ext_preserves_glob_ext(po, e, c0, c1);
    }

} // verus!

verus! {

    // -----------------------------------------------------------------
    // The vacancy chain, with the external cases
    // -----------------------------------------------------------------

    /// A sum of entries non-positive at `t` is non-positive at `t`.
    pub proof fn lemma_sum_seq_nonpos_at<P>(s: Seq<ZMset<P>>, t: P)
        requires forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i].zcount(t) <= 0,
        ensures sum_seq(s).zcount(t) <= 0,
        decreases s.len(),
    {
        if s.len() == 0 {
            assert(sum_seq(s) == ZMset::<P>::empty());
            assert(ZMset::<P>::empty().zcount(t) == 0);
        } else {
            lemma_sum_seq_head_tail(s, t);
            let r = s.drop_first();
            assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i].zcount(t) <= 0 by { assert(r[i] == s[i + 1]); }
            lemma_sum_seq_nonpos_at(r, t);
            assert(s[0].zcount(t) <= 0);
        }
    }

    /// What `q` has yet to learn from `p` is non-positive at an input.
    pub proof fn lemma_incoming_src_nonpos<P>(e: Ext<P>, c: EConfig<P>, k: int, p: int, q: int, t: P)
        requires c.shape_ok(), inv_src_info_nonpos(e, c), e.is_src(t), 0 <= p < c.n, 0 <= q < c.n,
        ensures incoming_info(c, k, p, q).zcount(t) <= 0,
    {
        lemma_zcount_incoming_info(c, k, p, q, t);
        let d = drop_seq(c.msg[p][q], k);
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i].zcount(t) <= 0 by {
            if k <= 0 {
                assert(d[i] == c.msg[p][q][i]);
            } else if k < c.msg[p][q].len() {
                assert(d[i] == c.msg[p][q][i + k]);
            }
        }
        lemma_sum_seq_nonpos_at(d, t);
        assert(c.temp[p].zcount(t) <= 0);
    }

    /// Everything on its way to `q` is non-positive at an input.
    pub proof fn lemma_gii_src_nonpos<P>(e: Ext<P>, c: EConfig<P>, k: int, p: int, q: int, t: P)
        requires c.shape_ok(), inv_src_info_nonpos(e, c), e.is_src(t), 0 <= p < c.n, 0 <= q < c.n,
        ensures global_incoming_info(c, k, p, q).zcount(t) <= 0,
    {
        let f = incoming_fn(c, k, p, q);
        let g = |p2: int| f(p2).zcount(t);
        lemma_zcount_sum_range(f, c.n, t);
        assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] g(p2) <= 0 by {
            lemma_incoming_src_nonpos(e, c, if p2 == p { k } else { 0 }, p2, q, t);
        }
        lemma_sum_int_nonpos(g, c.n);
    }

    /// A view non-positive up to `t` leaves the non-target records non-positive up to `t`
    /// (Isabelle `invs_imp_InvGlobNonposImpRecordsNonpos`, with the input case by `inv_ext_dom`
    /// and the output case by terminality).
    pub open spec fn inv_glob_nonpos_imp_records_nt_nonpos<P>(po: PO<P>, e: Ext<P>, c: EConfig<P>) -> bool {
        forall|q: int, t: P| 0 <= q < c.n && #[trigger] nonpos_upto(po, c.glob[q], t) ==> nonpos_upto(po, records_nt(e, c), t)
    }

    pub proof fn lemma_glob_nonpos_imp_records_nt_nonpos_ext<P>(po: PO<P>, e: Ext<P>, c: EConfig<P>)
        requires po.wf(), e.wf(po), exchange_invs_ext(po, e, c),
        ensures inv_glob_nonpos_imp_records_nt_nonpos(po, e, c),
    {
        lemma_records_nonneg(c);
        lemma_justified_ii_implies_gii(po, c);
        let rnt = records_nt(e, c);
        assert forall|q: int, t: P| 0 <= q < c.n && #[trigger] nonpos_upto(po, c.glob[q], t) implies nonpos_upto(po, rnt, t) by {
            if !nonpos_upto(po, rnt, t) {
                let u = choose|u: P| #[trigger] po.le(u, t) && !(rnt.zcount(u) <= 0);
                lemma_min_pos_below(po, rnt, u);
                let u2 = choose|x: P| #[trigger] po.le(x, u) && least_pos(po, rnt, x);
                assert((po.le)(u2, u) && (po.le)(u, t));
                assert(po.le(u2, t));
                lemma_zcount_records_nt(e, c, u2);
                assert(!e.is_tgt(u2));
                assert(records(c).zcount(u2) > 0);
                let gii = gii_at(c, q);
                if e.is_src(u2) {
                    lemma_gii_src_nonpos(e, c, 0, q, q, u2);
                    assert(records(c).zcount(u2) - gii.zcount(u2) > 0);
                    assert(pos_below(po, c.glob[q], u2));
                    let s = choose|s: P| #[trigger] po.le(s, u2) && c.glob[q].zcount(s) > 0;
                    assert((po.le)(s, u2) && (po.le)(u2, t));
                    assert(po.le(s, t));
                    assert(false);
                } else {
                    assert(e.is_inner(u2));
                    assert(records(c).zcount(u2) == gii.zcount(u2) + c.glob[q].zcount(u2));
                    assert(c.glob[q].zcount(u2) <= 0);
                    assert(gii.zcount(u2) > 0);
                    assert(justified(po, records(c), global_incoming_info(c, 0, q, q)));
                    lemma_justified_strong(po, records(c), gii, u2);
                    if supported_strong(po, gii, u2) {
                        let v = choose|v: P| #[trigger] po.lt(v, u2) && gii.zcount(v) < 0 && nonpos_upto(po, gii, v);
                        lemma_lt_le_trans(po, v, u2, t);
                        assert(po.le(v, t));
                        if e.is_tgt(v) {
                            assert(po.le(v, u2));
                            assert(e.is_tgt(u2));
                            assert(false);
                        } else if e.is_src(v) {
                            assert(records(c).zcount(v) >= 0);
                            assert(records(c).zcount(v) - gii.zcount(v) > 0);
                            assert(pos_below(po, c.glob[q], v));
                            let s = choose|s: P| #[trigger] po.le(s, v) && c.glob[q].zcount(s) > 0;
                            assert((po.le)(s, v) && (po.le)(v, t));
                            assert(po.le(s, t));
                            assert(false);
                        } else {
                            assert(records(c).zcount(v) == gii.zcount(v) + c.glob[q].zcount(v));
                            assert(c.glob[q].zcount(v) <= 0);
                            assert(records(c).zcount(v) < 0);
                            assert(false);
                        }
                    } else if cap_below(po, records(c), u2) {
                        let v = choose|v: P| #[trigger] po.lt(v, u2) && records(c).zcount(v) > 0;
                        if e.is_tgt(v) {
                            assert(po.le(v, u2));
                            assert(e.is_tgt(u2));
                            assert(false);
                        }
                        lemma_zcount_records_nt(e, c, v);
                        assert(rnt.zcount(v) > 0);
                        assert(false);
                    } else {
                        assert(gii.zcount(u2) < records(c).zcount(u2));
                        assert(c.glob[q].zcount(u2) > 0);
                        assert(false);
                    }
                }
            }
        }
    }

    /// A view non-positive up to `t` is vacant up to `t` (Isabelle `invs_imp_InvGlobNonposEqVacant`;
    /// the view is zero at the outputs and non-negative at the inputs, so the least negative entry
    /// is inner and the flat argument applies, with the input case of the justification by
    /// `inv_ext_dom`).
    pub proof fn lemma_glob_nonpos_eq_vacant_ext<P>(po: PO<P>, e: Ext<P>, c: EConfig<P>)
        requires po.wf(), e.wf(po), exchange_invs_ext(po, e, c),
        ensures inv_glob_nonpos_eq_vacant(po, c),
    {
        lemma_records_nonneg(c);
        lemma_justified_ii_implies_gii(po, c);
        lemma_glob_nonpos_imp_records_nt_nonpos_ext(po, e, c);
        let rnt = records_nt(e, c);
        assert forall|q: int, t: P| 0 <= q < c.n && #[trigger] nonpos_upto(po, c.glob[q], t) implies vacant_upto(po, c.glob[q], t) by {
            assert(nonpos_upto(po, rnt, t));
            if !vacant_upto(po, c.glob[q], t) {
                let w = choose|w: P| #[trigger] po.le(w, t) && !(c.glob[q].zcount(w) == 0);
                lemma_min_nonzero_below(po, c.glob[q], w);
                let s = choose|x: P| #[trigger] po.le(x, w) && c.glob[q].zcount(x) != 0 && (forall|y: P| #[trigger] po.lt(y, x) ==> c.glob[q].zcount(y) == 0);
                assert((po.le)(s, w) && (po.le)(w, t));
                assert(po.le(s, t));
                assert(c.glob[q].zcount(s) < 0);
                if e.is_tgt(s) {
                    assert(false);
                } else if e.is_src(s) {
                    assert(false);
                } else {
                    lemma_zcount_records_nt(e, c, s);
                    assert(records(c).zcount(s) <= 0);
                    assert(records(c).zcount(s) >= 0);
                    let gii = gii_at(c, q);
                    assert(records(c).zcount(s) == gii.zcount(s) + c.glob[q].zcount(s));
                    assert(gii.zcount(s) > 0);
                    assert(justified(po, records(c), global_incoming_info(c, 0, q, q)));
                    lemma_justified_strong(po, records(c), gii, s);
                    if supported_strong(po, gii, s) {
                        let v = choose|v: P| #[trigger] po.lt(v, s) && gii.zcount(v) < 0 && nonpos_upto(po, gii, v);
                        assert((po.le)(v, s));
                        assert(po.le(v, t));
                        if e.is_tgt(v) {
                            assert(po.le(v, s));
                            assert(e.is_tgt(s));
                            assert(false);
                        } else if e.is_src(v) {
                            assert(records(c).zcount(v) >= 0);
                            assert(records(c).zcount(v) - gii.zcount(v) > 0);
                            assert(pos_below(po, c.glob[q], v));
                            let y = choose|y: P| #[trigger] po.le(y, v) && c.glob[q].zcount(y) > 0;
                            assert((po.le)(y, v) && (po.le)(v, t));
                            assert(po.le(y, t));
                            assert(false);
                        } else {
                            assert(c.glob[q].zcount(v) == 0);
                            assert(records(c).zcount(v) == gii.zcount(v) + c.glob[q].zcount(v));
                            assert(records(c).zcount(v) < 0);
                            assert(false);
                        }
                    } else if cap_below(po, records(c), s) {
                        let v = choose|v: P| #[trigger] po.lt(v, s) && records(c).zcount(v) > 0;
                        assert((po.le)(v, s));
                        assert(po.le(v, t));
                        if e.is_tgt(v) {
                            assert(po.le(v, s));
                            assert(e.is_tgt(s));
                            assert(false);
                        }
                        lemma_zcount_records_nt(e, c, v);
                        assert(rnt.zcount(v) > 0);
                        assert(false);
                    } else {
                        assert(gii.zcount(s) < records(c).zcount(s));
                        assert(false);
                    }
                }
            }
        }
    }

    /// Receiving a message keeps the view vacant up to `t` (Isabelle `recvupd_preserves_GlobVacantUpto`,
    /// the applied part being the inner part of the message).
    pub proof fn lemma_recvupd_ext_preserves_glob_vacant<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, q: int, t: P)
        requires
            po.wf(), e.wf(po), exchange_invs_ext(po, e, c0),
            vacant_upto(po, c0.glob[q], t),
            next_recvupd_ext(e, c0, c1, p, q),
            inv_glob_nonpos_eq_vacant(po, c1),
        ensures vacant_upto(po, c1.glob[q], t),
    {
        lemma_records_nonneg(c0);
        lemma_justified_ii_implies_gii(po, c0);
        lemma_info_jw_ii_implies_gii(po, c0);
        lemma_glob_nonpos_imp_records_nt_nonpos_ext(po, e, c0);
        let rnt = records_nt(e, c0);
        assert(nonpos_upto(po, c0.glob[q], t));
        assert(nonpos_upto(po, rnt, t));
        let kappa = c0.msg[p][q][0];
        let kin = inner_part(e, kappa);
        assert(info_at(c0, 0, p, q) == kappa);
        if !vacant_upto(po, c1.glob[q], t) {
            assert(!nonpos_upto(po, c1.glob[q], t));
            let w = choose|w: P| #[trigger] po.le(w, t) && !(c1.glob[q].zcount(w) <= 0);
            lemma_min_pos_below(po, c1.glob[q], w);
            let t2 = choose|x: P| #[trigger] po.le(x, w) && least_pos(po, c1.glob[q], x);
            assert((po.le)(t2, w) && (po.le)(w, t));
            assert(po.le(t2, t));
            assert forall|x: P| #[trigger] po.le(x, t) implies c1.glob[q].zcount(x) == c0.glob[q].zcount(x) + kin.zcount(x) by {
                lemma_zcount_add(c0.glob[q], kin, x);
            }
            assert(c0.glob[q].zcount(t2) == 0);
            lemma_zcount_inner_part(e, kappa, t2);
            assert(kin.zcount(t2) > 0);
            assert(e.is_inner(t2));
            assert(kappa.zcount(t2) > 0);
            let rest = global_incoming_info(c0, 1, p, q);
            assert(justified_with(po, records(c0), kappa, rest));
            if supported_either(po, kappa, rest, t2) {
                let s = choose|s: P| #[trigger] po.lt(s, t2) && (kappa.zcount(s) < 0 || rest.zcount(s) < 0);
                lemma_lt_le_trans(po, s, t2, t);
                assert(po.le(s, t));
                assert(c0.glob[q].zcount(s) == 0);
                lemma_zcount_inner_part(e, kappa, s);
                if e.is_tgt(s) {
                    assert(po.le(s, t2));
                    assert(e.is_tgt(t2));
                    assert(false);
                } else if e.is_src(s) {
                    // the message and what follows are non-positive at an input, one of them negative:
                    // `q` still has a record to see there, which its view dominates
                    lemma_gii1_eq_gia(c0, p, q, s);
                    lemma_gii_src_nonpos(e, c0, 1, p, q, s);
                    assert(kappa.zcount(s) <= 0);
                    assert(gii_at(c0, q).zcount(s) < 0);
                    assert(records(c0).zcount(s) >= 0);
                    assert(records(c0).zcount(s) - gii_at(c0, q).zcount(s) > 0);
                    assert(pos_below(po, c0.glob[q], s));
                    let y = choose|y: P| #[trigger] po.le(y, s) && c0.glob[q].zcount(y) > 0;
                    assert((po.le)(y, s) && (po.le)(s, t));
                    assert(po.le(y, t));
                    assert(false);
                } else if kappa.zcount(s) < 0 {
                    assert(c1.glob[q].zcount(s) < 0);
                    assert forall|y: P| #[trigger] po.le(y, s) implies c1.glob[q].zcount(y) <= 0 by {
                        lemma_le_lt_trans(po, y, s, t2);
                    }
                    assert(nonpos_upto(po, c1.glob[q], s));
                    assert(vacant_upto(po, c1.glob[q], s));
                    assert(po.le(s, s));
                    assert(c1.glob[q].zcount(s) == 0);
                    assert(false);
                } else {
                    lemma_gii1_eq_gia(c0, p, q, s);
                    lemma_zcount_records_nt(e, c0, s);
                    assert(records(c0).zcount(s) == 0);
                    assert(records(c0).zcount(s) == gii_at(c0, q).zcount(s) + c0.glob[q].zcount(s));
                    assert(kappa.zcount(s) > 0);
                    assert(c1.glob[q].zcount(s) > 0);
                    assert(false);
                }
            } else if cap_below(po, records(c0), t2) {
                let s = choose|s: P| #[trigger] po.lt(s, t2) && records(c0).zcount(s) > 0;
                lemma_lt_le_trans(po, s, t2, t);
                assert(po.le(s, t));
                if e.is_tgt(s) {
                    assert(po.le(s, t2));
                    assert(e.is_tgt(t2));
                    assert(false);
                }
                lemma_zcount_records_nt(e, c0, s);
                assert(rnt.zcount(s) > 0);
                assert(false);
            } else {
                assert(kappa.zcount(t2) + rest.zcount(t2) < records(c0).zcount(t2));
                lemma_gii1_eq_gia(c0, p, q, t2);
                assert(records(c0).zcount(t2) == gii_at(c0, q).zcount(t2) + c0.glob[q].zcount(t2));
                assert(false);
            }
        }
    }

    /// Every inner pointstamp a head message mentions has a positive entry at or below it in the
    /// receiver's view (Isabelle `InvMsgInGlob`, for the part the receiver applies).
    pub open spec fn inv_msg_in_glob_ext<P>(po: PO<P>, e: Ext<P>, c: EConfig<P>) -> bool {
        forall|p: int, q: int, t: P| 0 <= p < c.n && 0 <= q < c.n && c.msg[p][q].len() > 0 && e.is_inner(t) && #[trigger] c.msg[p][q][0].zcount(t) != 0
            ==> pos_below(po, c.glob[q], t)
    }

    pub proof fn lemma_invs_imp_msg_in_glob_ext<P>(po: PO<P>, e: Ext<P>, c0: EConfig<P>)
        requires po.wf(), e.wf(po), exchange_invs_ext(po, e, c0),
        ensures inv_msg_in_glob_ext(po, e, c0),
    {
        lemma_glob_nonpos_eq_vacant_ext(po, e, c0);
        assert forall|p: int, q: int, t: P| 0 <= p < c0.n && 0 <= q < c0.n && c0.msg[p][q].len() > 0 && e.is_inner(t) && #[trigger] c0.msg[p][q][0].zcount(t) != 0
            implies pos_below(po, c0.glob[q], t) by {
            if !pos_below(po, c0.glob[q], t) {
                assert(nonpos_upto(po, c0.glob[q], t));
                assert(vacant_upto(po, c0.glob[q], t));
                let kappa = c0.msg[p][q][0];
                let c1 = EConfig {
                    msg: c0.msg.update(p, c0.msg[p].update(q, c0.msg[p][q].drop_first())),
                    glob: c0.glob.update(q, c0.glob[q].add(inner_part(e, kappa))),
                    ..c0
                };
                assert(next_recvupd_ext(e, c0, c1, p, q));
                assert(next_ext(po, e, c0, c1));
                lemma_next_ext_preserves_invs(po, e, c0, c1);
                lemma_glob_nonpos_eq_vacant_ext(po, e, c1);
                lemma_recvupd_ext_preserves_glob_vacant(po, e, c0, c1, p, q, t);
                assert(po.le(t, t));
                assert(c1.glob[q].zcount(t) == 0);
                lemma_zcount_add(c0.glob[q], inner_part(e, kappa), t);
                lemma_zcount_inner_part(e, kappa, t);
                assert(c0.glob[q].zcount(t) == 0);
                assert(false);
            }
        }
    }

} // verus!

//! [D7 step 3a] The exchange protocol of a scope with a **non-local child** (`roadmap.md`
//! §3.3.4): the protocol of `exchange.rs` (the first channel, `c`) plus a second channel (`d`)
//! that carries the non-local operator's statements, and a class `o` of per-worker pointstamps
//! (the non-local operator's outputs, whose view at each worker is that worker's own report).
//!
//! A step of the non-local operator (`NLStep`) consumes capabilities it holds and produces data
//! messages, like a `PerformOp`, but its statement goes into the second channel's buffer, not the
//! first's; `NLSend` / `NLRecv` are the first channel's `SendUpd` / `RecvUpd` on the second;
//! `NLInternals` changes one worker's view at `o`. The non-local operator holds no capability at
//! `o`: what it may still produce is bounded by the premise `prem_h`, that every positive entry
//! still coming to `q` on the second channel lies at or above a positive entry of `q`'s view (step
//! 3b discharges it from the scope's side). The record count becomes two-channel off `o`, and the
//! vacancy chain gains the second channel's case, closed by the premise.
//!
//! The second channel is an `EConfig` whose `temp` and `msg` are used (its `glob` shadows what was
//! received, its `caps` and pool stay empty), so the first channel's per-action count lemmas apply
//! to it.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::justified::*;
use crate::protocol::Timely::exchange::*;
use crate::protocol::Timely::exchange_inv::*;
use crate::protocol::Timely::exchange_mono::*;
use crate::protocol::Timely::exchange_ext::{pos_below, lemma_glob_irrelevant, lemma_sum_seq_nonpos_at};

verus! {

    /// The configuration: the first channel with the views, capabilities and pool (`c`), and the
    /// second channel (`d`).
    pub struct NConfig<P> {
        pub c: EConfig<P>,
        pub d: EConfig<P>,
    }

    impl<P> NConfig<P> {
        pub open spec fn shape_ok(self) -> bool {
            &&& self.c.shape_ok()
            &&& self.d.shape_ok()
            &&& self.d.n == self.c.n
        }
    }

    // -----------------------------------------------------------------
    // The actions
    // -----------------------------------------------------------------

    pub open spec fn init_config_nl<P>(o: spec_fn(P) -> bool, x: NConfig<P>) -> bool {
        let c = x.c;
        &&& x.shape_ok()
        &&& forall|p: int, t: P| 0 <= p < c.n ==> #[trigger] c.temp[p].zcount(t) == 0
        &&& forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==> #[trigger] c.msg[p][q].len() == 0
        &&& forall|p: int, t: P| 0 <= p < c.n ==> #[trigger] c.caps[p].zcount(t) >= 0
        &&& forall|p: int, t: P| 0 <= p < c.n && o(t) ==> #[trigger] c.caps[p].zcount(t) == 0
        &&& forall|p: int, t: P| 0 <= p < c.n && !o(t) ==> #[trigger] c.glob[p].zcount(t) == records(c).zcount(t)
        &&& forall|p: int, t: P| 0 <= p < c.n && o(t) ==> #[trigger] c.glob[p].zcount(t) >= 0
        &&& forall|y: (int, P)| #[trigger] c.data_msg.zcount(y) == 0
        &&& forall|p: int, t: P| 0 <= p < c.n ==> #[trigger] x.d.temp[p].zcount(t) == 0
        &&& forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==> #[trigger] x.d.msg[p][q].len() == 0
    }

    /// The non-local operator at worker `p` drops capabilities `neg` it holds and produces the data
    /// messages `mint_msg`; the statement goes into the second channel. Guards: nothing at `o`; what
    /// `p` still holds keeps the first channel's statements from `p` justified (the operator
    /// contract: a local operator's statement is justified by a local operator's capability).
    pub open spec fn next_nlstep<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>) -> bool {
        let c0 = x0.c;
        let caps1 = c0.caps[p].sub(neg);
        &&& 0 <= p < c0.n
        &&& neg.nonneg() && mint_msg.nonneg()
        &&& forall|y: (int, P)| #[trigger] mint_msg.zcount(y) > 0 ==> 0 <= y.0 < c0.n
        &&& forall|t: P| #[trigger] neg.zcount(t) <= c0.caps[p].zcount(t)
        &&& forall|t: P| #[trigger] neg.zcount(t) != 0 ==> !o(t)
        &&& forall|y: (int, P)| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1)
        &&& forall|k: int, q: int| 0 <= q < c0.n ==> justified(po, caps1, #[trigger] incoming_info(c0, k, p, q))
        &&& forall|k: int, q: int| 0 <= q < c0.n ==> justified_with(po, caps1, #[trigger] info_at(c0, k, p, q), incoming_info(c0, k + 1, p, q))
        &&& x1.c == (EConfig { caps: c0.caps.update(p, caps1), data_msg: c0.data_msg.add(mint_msg), ..c0 })
        &&& x1.d == (EConfig { temp: x0.d.temp.update(p, x0.d.temp[p].add(timestamps(mint_msg, c0.n)).sub(neg)), ..x0.d })
    }

    /// The second channel's send (the first channel's `SendUpd` on it).
    pub open spec fn next_nlsend<P>(po: PO<P>, x0: NConfig<P>, x1: NConfig<P>, p: int, tt: Set<P>) -> bool {
        &&& next_sendupd(po, x0.d, x1.d, p, tt)
        &&& x1.c == x0.c
    }

    /// Worker `q` receives `p`'s oldest statement on the second channel and applies it to its view.
    pub open spec fn next_nlrecv<P>(x0: NConfig<P>, x1: NConfig<P>, p: int, q: int) -> bool {
        &&& next_recvupd(x0.d, x1.d, p, q)
        &&& x1.c == (EConfig { glob: x0.c.glob.update(q, x0.c.glob[q].add(x0.d.msg[p][q][0])), ..x0.c })
    }

    /// Worker `q`'s view at the non-local operator's outputs changes by `dd` (its own report). Guards:
    /// only at `o`, the view stays non-negative and only advances.
    pub open spec fn next_nlinternals<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>, q: int, dd: ZMset<P>) -> bool {
        let c0 = x0.c;
        &&& 0 <= q < c0.n
        &&& forall|t: P| #[trigger] dd.zcount(t) != 0 ==> o(t)
        &&& forall|t: P| #[trigger] dd.zcount(t) > 0 ==> pos_below(po, c0.glob[q], t)
        &&& forall|t: P| #[trigger] dd.zcount(t) != 0 ==> c0.glob[q].zcount(t) + dd.zcount(t) >= 0
        &&& x1.c == (EConfig { glob: c0.glob.update(q, c0.glob[q].add(dd)), ..c0 })
        &&& x1.d == x0.d
    }

    /// The first channel's actions, with the guards of the class (a local operator mints nothing at
    /// `o` and drops nothing there).
    pub open spec fn next_c_nl<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>) -> bool {
        &&& x1.d == x0.d
        &&& {
            ||| x1.c == x0.c
            ||| exists|p: int, t: P| next_recvcap(x0.c, x1.c, p, t)
            ||| exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                    next_performop(po, x0.c, x1.c, p, neg, mint_msg, mint_self)
                    && (forall|t: P| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                    && (forall|y: (int, P)| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                    && (forall|t: P| #[trigger] neg.zcount(t) != 0 ==> !o(t))
            ||| exists|p: int, tt: Set<P>| next_sendupd(po, x0.c, x1.c, p, tt)
            ||| exists|p: int, q: int| next_recvupd(x0.c, x1.c, p, q)
        }
    }

    pub open spec fn next_nl<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>) -> bool {
        ||| next_c_nl(po, o, x0, x1)
        ||| exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>| next_nlstep(po, o, x0, x1, p, neg, mint_msg)
        ||| exists|p: int, tt: Set<P>| next_nlsend(po, x0, x1, p, tt)
        ||| exists|p: int, q: int| next_nlrecv(x0, x1, p, q)
        ||| exists|q: int, dd: ZMset<P>| next_nlinternals(po, o, x0, x1, q, dd)
    }

    // -----------------------------------------------------------------
    // The invariants and the premise
    // -----------------------------------------------------------------

    /// `InvRecordCount` with two channels, off the class.
    pub open spec fn inv_record_count_nl<P>(o: spec_fn(P) -> bool, x: NConfig<P>) -> bool {
        forall|q: int, t: P| 0 <= q < x.c.n && !o(t) ==>
            records(x.c).zcount(t) == gii_at(x.c, q).zcount(t) + gii_at(x.d, q).zcount(t) + #[trigger] x.c.glob[q].zcount(t)
    }

    /// Nothing but the views is ever at the class.
    pub open spec fn inv_o_zero<P>(o: spec_fn(P) -> bool, x: NConfig<P>) -> bool {
        let c = x.c;
        let d = x.d;
        &&& forall|p: int, t: P| 0 <= p < c.n && o(t) ==> #[trigger] c.caps[p].zcount(t) == 0
        &&& forall|y: (int, P)| o(y.1) ==> #[trigger] c.data_msg.zcount(y) == 0
        &&& forall|p: int, t: P| 0 <= p < c.n && o(t) ==> #[trigger] c.temp[p].zcount(t) == 0
        &&& forall|p: int, t: P| 0 <= p < c.n && o(t) ==> #[trigger] d.temp[p].zcount(t) == 0
        &&& forall|p: int, q: int, k: int, t: P| 0 <= p < c.n && 0 <= q < c.n && 0 <= k < c.msg[p][q].len() && o(t)
            ==> #[trigger] c.msg[p][q][k].zcount(t) == 0
        &&& forall|p: int, q: int, k: int, t: P| 0 <= p < c.n && 0 <= q < c.n && 0 <= k < d.msg[p][q].len() && o(t)
            ==> #[trigger] d.msg[p][q][k].zcount(t) == 0
    }

    /// The views are non-negative at the class.
    pub open spec fn inv_glob_o<P>(o: spec_fn(P) -> bool, x: NConfig<P>) -> bool {
        forall|q: int, t: P| 0 <= q < x.c.n && o(t) ==> #[trigger] x.c.glob[q].zcount(t) >= 0
    }

    pub open spec fn exchange_invs_nl<P>(po: PO<P>, o: spec_fn(P) -> bool, x: NConfig<P>) -> bool {
        &&& x.shape_ok()
        &&& inv_caps_nonneg(x.c)
        &&& inv_pool_nonneg(x.c)
        &&& inv_record_count_nl(o, x)
        &&& inv_justified_ii(po, x.c)
        &&& inv_info_jw_ii(po, x.c)
        &&& inv_o_zero(o, x)
        &&& inv_glob_o(o, x)
    }

    /// THE PREMISE (discharged by step 3b from the scope's side): whatever is still coming to `q` on
    /// the second channel, and each head statement, is positive only at or above a positive entry of
    /// `q`'s view.
    pub open spec fn prem_h<P>(po: PO<P>, x: NConfig<P>) -> bool {
        &&& forall|q: int, t: P| 0 <= q < x.c.n && #[trigger] gii_at(x.d, q).zcount(t) > 0 ==> pos_below(po, x.c.glob[q], t)
        &&& forall|p: int, q: int, t: P| 0 <= p < x.c.n && 0 <= q < x.c.n && x.d.msg[p][q].len() > 0 && #[trigger] x.d.msg[p][q][0].zcount(t) > 0
            ==> pos_below(po, x.c.glob[q], t)
    }

    // -----------------------------------------------------------------
    // The counts of each action
    // -----------------------------------------------------------------

    /// A step of the non-local operator changes the records and everyone's second-channel incoming
    /// information by its statement; the first channel and the views are as they were.
    pub proof fn lemma_nlstep_counts<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, q: int, t: P)
        requires x0.shape_ok(), 0 <= q < x0.c.n, next_nlstep(po, o, x0, x1, p, neg, mint_msg),
        ensures
            records(x1.c).zcount(t) == records(x0.c).zcount(t) + timestamps(mint_msg, x0.c.n).zcount(t) - neg.zcount(t),
            gii_at(x1.d, q).zcount(t) == gii_at(x0.d, q).zcount(t) + timestamps(mint_msg, x0.c.n).zcount(t) - neg.zcount(t),
            gii_at(x1.c, q).zcount(t) == gii_at(x0.c, q).zcount(t),
            x1.c.glob == x0.c.glob,
    {
        let c0 = x0.c;
        let c1 = x1.c;
        let d0 = x0.d;
        let d1 = x1.d;
        let dl = timestamps(mint_msg, c0.n).zcount(t) - neg.zcount(t);
        // records: p's capabilities lose neg, the pool gains mint_msg
        lemma_zcount_records(c0, t);
        lemma_zcount_records(c1, t);
        let g0 = caps_counts(c0, t);
        let g1 = caps_counts(c1, t);
        assert(g1(p) == g0(p) - neg.zcount(t)) by { lemma_zcount_sub(c0.caps[p], neg, t); }
        assert forall|p2: int| 0 <= p2 < c0.n && p2 != p implies #[trigger] g1(p2) == g0(p2) by {}
        lemma_sum_int_pick_changed(g0, g1, c0.n, p, -neg.zcount(t));
        lemma_timestamps_add(c0.data_msg, mint_msg, c0.n, t);
        // the second channel: p's buffer changes by the statement
        lemma_zcount_gii_at(d0, q, t);
        lemma_zcount_gii_at(d1, q, t);
        let h0 = incoming_counts(d0, q, t);
        let h1 = incoming_counts(d1, q, t);
        assert(d1.temp[p].zcount(t) == d0.temp[p].zcount(t) + dl) by {
            lemma_zcount_sub(d0.temp[p].add(timestamps(mint_msg, c0.n)), neg, t);
            lemma_zcount_add(d0.temp[p], timestamps(mint_msg, c0.n), t);
        }
        assert forall|p2: int| 0 <= p2 < c0.n && p2 != p implies #[trigger] h1(p2) == h0(p2) by {
            lemma_zcount_incoming_info(d0, 0, p2, q, t);
            lemma_zcount_incoming_info(d1, 0, p2, q, t);
        }
        assert(h1(p) == h0(p) + dl) by {
            lemma_zcount_incoming_info(d0, 0, p, q, t);
            lemma_zcount_incoming_info(d1, 0, p, q, t);
        }
        lemma_sum_int_pick_changed(h0, h1, c0.n, p, dl);
        // the first channel is untouched
        lemma_zcount_gii_at(c0, q, t);
        lemma_zcount_gii_at(c1, q, t);
        let e0 = incoming_counts(c0, q, t);
        let e1 = incoming_counts(c1, q, t);
        assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] e1(p2) == e0(p2) by {
            assert(incoming_info(c1, 0, p2, q) == incoming_info(c0, 0, p2, q));
        }
        lemma_sum_int_congr(e1, e0, c0.n);
    }

    /// Only the views change: the first channel's counts are as they were.
    pub proof fn lemma_glob_only_counts<P>(c0: EConfig<P>, c1: EConfig<P>, q: int, t: P)
        requires c1 == (EConfig { glob: c1.glob, ..c0 }),
        ensures records(c1).zcount(t) == records(c0).zcount(t), gii_at(c1, q).zcount(t) == gii_at(c0, q).zcount(t),
    {
        assert(c1.n == c0.n && c1.temp == c0.temp && c1.msg == c0.msg && c1.caps == c0.caps && c1.data_msg == c0.data_msg);
        lemma_zcount_records(c0, t);
        lemma_zcount_records(c1, t);
        let g0 = caps_counts(c0, t);
        let g1 = caps_counts(c1, t);
        assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] g1(p2) == g0(p2) by {}
        lemma_sum_int_congr(g1, g0, c0.n);
        lemma_zcount_gii_at(c0, q, t);
        lemma_zcount_gii_at(c1, q, t);
        let e0 = incoming_counts(c0, q, t);
        let e1 = incoming_counts(c1, q, t);
        assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] e1(p2) == e0(p2) by {
            assert(incoming_info(c1, 0, p2, q) == incoming_info(c0, 0, p2, q));
        }
        lemma_sum_int_congr(e1, e0, c0.n);
    }

    pub proof fn lemma_next_nl_preserves_record_count<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>)
        requires x0.shape_ok(), inv_record_count_nl(o, x0), next_nl(po, o, x0, x1),
        ensures inv_record_count_nl(o, x1),
    {
        let c0 = x0.c;
        let c1 = x1.c;
        assert forall|q: int, t: P| 0 <= q < c1.n && !o(t) implies
            records(c1).zcount(t) == gii_at(c1, q).zcount(t) + gii_at(x1.d, q).zcount(t) + #[trigger] c1.glob[q].zcount(t) by {
            assert(records(c0).zcount(t) == gii_at(c0, q).zcount(t) + gii_at(x0.d, q).zcount(t) + c0.glob[q].zcount(t));
            if next_c_nl(po, o, x0, x1) {
                if c1 == c0 {
                } else if exists|p: int, t0: P| next_recvcap(c0, c1, p, t0) {
                    let (p, t0) = choose|p: int, t0: P| next_recvcap(c0, c1, p, t0);
                    lemma_recvcap_counts(c0, c1, p, t0, q, t);
                } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                    next_performop(po, c0, c1, p, neg, mint_msg, mint_self)
                    && (forall|t: P| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                    && (forall|y: (int, P)| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                    && (forall|t: P| #[trigger] neg.zcount(t) != 0 ==> !o(t)) {
                    let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                        next_performop(po, c0, c1, p, neg, mint_msg, mint_self)
                        && (forall|t: P| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                        && (forall|y: (int, P)| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                        && (forall|t: P| #[trigger] neg.zcount(t) != 0 ==> !o(t));
                    lemma_performop_counts(po, c0, c1, p, neg, mint_msg, mint_self, q, t);
                } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
                    let (p, tt) = choose|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt);
                    lemma_sendupd_counts(po, c0, c1, p, tt, q, t);
                } else {
                    let (p, q1) = choose|p: int, q1: int| next_recvupd(c0, c1, p, q1);
                    lemma_recvupd_counts(c0, c1, p, q1, q, t);
                }
            } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>| next_nlstep(po, o, x0, x1, p, neg, mint_msg) {
                let (p, neg, mint_msg) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>| next_nlstep(po, o, x0, x1, p, neg, mint_msg);
                lemma_nlstep_counts(po, o, x0, x1, p, neg, mint_msg, q, t);
            } else if exists|p: int, tt: Set<P>| next_nlsend(po, x0, x1, p, tt) {
                let (p, tt) = choose|p: int, tt: Set<P>| next_nlsend(po, x0, x1, p, tt);
                lemma_sendupd_counts(po, x0.d, x1.d, p, tt, q, t);
            } else if exists|p: int, q1: int| next_nlrecv(x0, x1, p, q1) {
                let (p, q1) = choose|p: int, q1: int| next_nlrecv(x0, x1, p, q1);
                lemma_recvupd_counts(x0.d, x1.d, p, q1, q, t);
                lemma_glob_only_counts(c0, c1, q, t);
                if q == q1 { lemma_zcount_add(c0.glob[q], x0.d.msg[p][q][0], t); }
            } else {
                let (q1, dd) = choose|q1: int, dd: ZMset<P>| next_nlinternals(po, o, x0, x1, q1, dd);
                lemma_glob_only_counts(c0, c1, q, t);
                if q == q1 { lemma_zcount_add(c0.glob[q], dd, t); }
            }
        }
    }

} // verus!

verus! {

    // -----------------------------------------------------------------
    // Shape, capabilities, pool, justification: the first channel's lemmas carry over
    // -----------------------------------------------------------------

    /// A first-channel action of the nested protocol is a step of the flat protocol on `c`.
    pub proof fn lemma_c_nl_is_next<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>)
        requires next_c_nl(po, o, x0, x1),
        ensures next(po, x0.c, x1.c), x1.d == x0.d,
    {
        let c0 = x0.c;
        let c1 = x1.c;
        if c1 == c0 {
        } else if exists|p: int, t0: P| next_recvcap(c0, c1, p, t0) {
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
            next_performop(po, c0, c1, p, neg, mint_msg, mint_self)
            && (forall|t: P| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
            && (forall|y: (int, P)| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
            && (forall|t: P| #[trigger] neg.zcount(t) != 0 ==> !o(t)) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self)
                && (forall|t: P| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                && (forall|y: (int, P)| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                && (forall|t: P| #[trigger] neg.zcount(t) != 0 ==> !o(t));
            assert(next_performop(po, c0, c1, p, neg, mint_msg, mint_self));
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
        } else {
        }
    }

    pub proof fn lemma_next_nl_shape<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>)
        requires x0.shape_ok(), next_nl(po, o, x0, x1),
        ensures x1.shape_ok(),
    {
        if next_c_nl(po, o, x0, x1) {
            lemma_c_nl_is_next(po, o, x0, x1);
            lemma_next_shape(po, x0.c, x1.c);
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>| next_nlstep(po, o, x0, x1, p, neg, mint_msg) {
        } else if exists|p: int, tt: Set<P>| next_nlsend(po, x0, x1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<P>| next_nlsend(po, x0, x1, p, tt);
            assert(next(po, x0.d, x1.d));
            lemma_next_shape(po, x0.d, x1.d);
        } else if exists|p: int, q: int| next_nlrecv(x0, x1, p, q) {
            let (p, q) = choose|p: int, q: int| next_nlrecv(x0, x1, p, q);
            assert(next(po, x0.d, x1.d));
            lemma_next_shape(po, x0.d, x1.d);
        } else {
        }
    }

    pub proof fn lemma_next_nl_preserves_caps_pool_justified<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>)
        requires
            po.wf(), x0.shape_ok(), inv_caps_nonneg(x0.c), inv_pool_nonneg(x0.c), inv_justified_ii(po, x0.c), inv_info_jw_ii(po, x0.c),
            next_nl(po, o, x0, x1),
        ensures inv_caps_nonneg(x1.c), inv_pool_nonneg(x1.c), inv_justified_ii(po, x1.c), inv_info_jw_ii(po, x1.c),
    {
        let c0 = x0.c;
        let c1 = x1.c;
        if next_c_nl(po, o, x0, x1) {
            lemma_c_nl_is_next(po, o, x0, x1);
            lemma_next_preserves_caps_nonneg(po, c0, c1);
            lemma_next_preserves_justified_ii(po, c0, c1);
            lemma_next_preserves_info_jw_ii(po, c0, c1);
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>| next_nlstep(po, o, x0, x1, p, neg, mint_msg) {
            let (p, neg, mint_msg) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>| next_nlstep(po, o, x0, x1, p, neg, mint_msg);
            assert forall|p2: int, t: P| 0 <= p2 < c1.n implies #[trigger] c1.caps[p2].zcount(t) >= 0 by {
                if p2 == p { lemma_zcount_sub(c0.caps[p], neg, t); }
            }
            assert forall|y: (int, P)| #[trigger] c1.data_msg.zcount(y) >= 0 by {
                lemma_zcount_add(c0.data_msg, mint_msg, y);
            }
            assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies justified(po, c1.caps[p2], #[trigger] incoming_info(c1, k, p2, q)) by {
                assert(incoming_info(c1, k, p2, q) == incoming_info(c0, k, p2, q));
                if p2 != p { assert(c1.caps[p2] == c0.caps[p2]); }
            }
            assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies
                justified_with(po, c1.caps[p2], #[trigger] info_at(c1, k, p2, q), incoming_info(c1, k + 1, p2, q)) by {
                assert(info_at(c1, k, p2, q) == info_at(c0, k, p2, q));
                assert(incoming_info(c1, k + 1, p2, q) == incoming_info(c0, k + 1, p2, q));
                if p2 != p { assert(c1.caps[p2] == c0.caps[p2]); }
            }
        } else if exists|p: int, tt: Set<P>| next_nlsend(po, x0, x1, p, tt) {
        } else if exists|p: int, q: int| next_nlrecv(x0, x1, p, q) {
            lemma_glob_irrelevant(po, c0, c1);
        } else {
            let (q, dd) = choose|q: int, dd: ZMset<P>| next_nlinternals(po, o, x0, x1, q, dd);
            lemma_glob_irrelevant(po, c0, c1);
        }
    }

    // -----------------------------------------------------------------
    // The class: nothing but the views there, the views non-negative
    // -----------------------------------------------------------------

    /// A pool with nothing at the class has its pointstamps' sum zero there.
    pub proof fn lemma_timestamps_o_zero<P>(o: spec_fn(P) -> bool, m: ZMset<(int, P)>, n: int, t: P)
        requires o(t), forall|y: (int, P)| #[trigger] m.zcount(y) != 0 ==> !o(y.1),
        ensures timestamps(m, n).zcount(t) == 0,
    {
        lemma_zcount_timestamps(m, n, t);
        let g = pool_counts(m, t);
        let z = |p: int| 0int;
        assert forall|p: int| 0 <= p < n implies #[trigger] g(p) == z(p) by {
            if m.zcount((p, t)) != 0 { assert(!o(t)); }
        }
        lemma_sum_int_congr(g, z, n);
        lemma_sum_int_zero(n);
    }

    /// A queue that gains an entry zero at `t`, or loses its head, stays zero at `t`.
    pub proof fn lemma_queue_push_zero<P>(s: Seq<ZMset<P>>, x: ZMset<P>, t: P)
        requires forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k].zcount(t) == 0, x.zcount(t) == 0,
        ensures forall|k: int| 0 <= k < s.push(x).len() ==> #[trigger] s.push(x)[k].zcount(t) == 0,
    {
        assert forall|k: int| 0 <= k < s.push(x).len() implies #[trigger] s.push(x)[k].zcount(t) == 0 by {
            if k < s.len() { assert(s.push(x)[k] == s[k]); }
        }
    }

    pub proof fn lemma_queue_drop_zero<P>(s: Seq<ZMset<P>>, t: P)
        requires s.len() > 0, forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k].zcount(t) == 0,
        ensures forall|k: int| 0 <= k < s.drop_first().len() ==> #[trigger] s.drop_first()[k].zcount(t) == 0,
    {
        assert forall|k: int| 0 <= k < s.drop_first().len() implies #[trigger] s.drop_first()[k].zcount(t) == 0 by {
            assert(s.drop_first()[k] == s[k + 1]);
        }
    }

    /// The zero-at-class facts of one channel (`temp` and queues), for a channel that sends a
    /// restriction of its buffer: kept.
    pub proof fn lemma_sendupd_o_zero<P>(po: PO<P>, o: spec_fn(P) -> bool, c0: EConfig<P>, c1: EConfig<P>, p: int, tt: Set<P>)
        requires
            c0.shape_ok(), next_sendupd(po, c0, c1, p, tt),
            forall|p2: int, t: P| 0 <= p2 < c0.n && o(t) ==> #[trigger] c0.temp[p2].zcount(t) == 0,
            forall|p2: int, q: int, k: int, t: P| 0 <= p2 < c0.n && 0 <= q < c0.n && 0 <= k < c0.msg[p2][q].len() && o(t)
                ==> #[trigger] c0.msg[p2][q][k].zcount(t) == 0,
        ensures
            forall|p2: int, t: P| 0 <= p2 < c1.n && o(t) ==> #[trigger] c1.temp[p2].zcount(t) == 0,
            forall|p2: int, q: int, k: int, t: P| 0 <= p2 < c1.n && 0 <= q < c1.n && 0 <= k < c1.msg[p2][q].len() && o(t)
                ==> #[trigger] c1.msg[p2][q][k].zcount(t) == 0,
    {
        let gamma = restrict(c0.temp[p], tt);
        assert forall|t: P| o(t) implies #[trigger] gamma.zcount(t) == 0 by { lemma_zcount_restrict(c0.temp[p], tt, t); }
        assert forall|p2: int, t: P| 0 <= p2 < c1.n && o(t) implies #[trigger] c1.temp[p2].zcount(t) == 0 by {
            if p2 == p { lemma_zcount_sub(c0.temp[p], gamma, t); }
        }
        assert forall|p2: int, q: int, k: int, t: P| 0 <= p2 < c1.n && 0 <= q < c1.n && 0 <= k < c1.msg[p2][q].len() && o(t)
            implies #[trigger] c1.msg[p2][q][k].zcount(t) == 0 by {
            if p2 == p {
                assert(c1.msg[p][q] == c0.msg[p][q].push(gamma));
                lemma_queue_push_zero(c0.msg[p][q], gamma, t);
            } else {
                assert(c1.msg[p2] == c0.msg[p2]);
            }
        }
    }

    pub proof fn lemma_recvupd_o_zero<P>(o: spec_fn(P) -> bool, c0: EConfig<P>, c1: EConfig<P>, p: int, q: int)
        requires
            c0.shape_ok(), next_recvupd(c0, c1, p, q),
            forall|p2: int, q2: int, k: int, t: P| 0 <= p2 < c0.n && 0 <= q2 < c0.n && 0 <= k < c0.msg[p2][q2].len() && o(t)
                ==> #[trigger] c0.msg[p2][q2][k].zcount(t) == 0,
        ensures
            forall|p2: int, q2: int, k: int, t: P| 0 <= p2 < c1.n && 0 <= q2 < c1.n && 0 <= k < c1.msg[p2][q2].len() && o(t)
                ==> #[trigger] c1.msg[p2][q2][k].zcount(t) == 0,
    {
        assert forall|p2: int, q2: int, k: int, t: P| 0 <= p2 < c1.n && 0 <= q2 < c1.n && 0 <= k < c1.msg[p2][q2].len() && o(t)
            implies #[trigger] c1.msg[p2][q2][k].zcount(t) == 0 by {
            if p2 == p && q2 == q {
                lemma_queue_drop_zero(c0.msg[p][q], t);
            } else if p2 == p {
                assert(c1.msg[p][q2] == c0.msg[p][q2]);
            } else {
                assert(c1.msg[p2] == c0.msg[p2]);
            }
        }
    }

    pub proof fn lemma_next_nl_preserves_o<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>)
        requires x0.shape_ok(), inv_o_zero(o, x0), inv_glob_o(o, x0), next_nl(po, o, x0, x1),
        ensures inv_o_zero(o, x1), inv_glob_o(o, x1),
    {
        let c0 = x0.c;
        let c1 = x1.c;
        let d0 = x0.d;
        let d1 = x1.d;
        if next_c_nl(po, o, x0, x1) {
            lemma_c_nl_is_next(po, o, x0, x1);
            if c1 == c0 {
            } else if exists|p: int, t0: P| next_recvcap(c0, c1, p, t0) {
                let (p, t0) = choose|p: int, t0: P| next_recvcap(c0, c1, p, t0);
                assert(!o(t0));
                assert forall|p2: int, t: P| 0 <= p2 < c1.n && o(t) implies #[trigger] c1.caps[p2].zcount(t) == 0 by {
                    if p2 == p { lemma_zcount_add(c0.caps[p], ZMset::<P>::single(t0, 1), t); lemma_zcount_single(t0, 1, t); }
                }
                assert forall|y: (int, P)| o(y.1) implies #[trigger] c1.data_msg.zcount(y) == 0 by {
                    lemma_zcount_sub(c0.data_msg, ZMset::<(int, P)>::single((p, t0), 1), y);
                    lemma_zcount_single((p, t0), 1, y);
                }
            } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self)
                && (forall|t: P| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                && (forall|y: (int, P)| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                && (forall|t: P| #[trigger] neg.zcount(t) != 0 ==> !o(t)) {
                let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                    next_performop(po, c0, c1, p, neg, mint_msg, mint_self)
                    && (forall|t: P| #[trigger] mint_self.zcount(t) != 0 ==> !o(t))
                    && (forall|y: (int, P)| #[trigger] mint_msg.zcount(y) != 0 ==> !o(y.1))
                    && (forall|t: P| #[trigger] neg.zcount(t) != 0 ==> !o(t));
                assert forall|p2: int, t: P| 0 <= p2 < c1.n && o(t) implies #[trigger] c1.caps[p2].zcount(t) == 0 by {
                    if p2 == p {
                        lemma_zcount_sub(c0.caps[p].add(mint_self), neg, t);
                        lemma_zcount_add(c0.caps[p], mint_self, t);
                    }
                }
                assert forall|y: (int, P)| o(y.1) implies #[trigger] c1.data_msg.zcount(y) == 0 by {
                    lemma_zcount_add(c0.data_msg, mint_msg, y);
                }
                assert forall|p2: int, t: P| 0 <= p2 < c1.n && o(t) implies #[trigger] c1.temp[p2].zcount(t) == 0 by {
                    if p2 == p {
                        lemma_zcount_sub(c0.temp[p].add(timestamps(mint_msg, c0.n)).add(mint_self), neg, t);
                        lemma_zcount_add(c0.temp[p].add(timestamps(mint_msg, c0.n)), mint_self, t);
                        lemma_zcount_add(c0.temp[p], timestamps(mint_msg, c0.n), t);
                        lemma_timestamps_o_zero(o, mint_msg, c0.n, t);
                    }
                }
            } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
                let (p, tt) = choose|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt);
                lemma_sendupd_o_zero(po, o, c0, c1, p, tt);
            } else {
                let (p, q) = choose|p: int, q: int| next_recvupd(c0, c1, p, q);
                lemma_recvupd_o_zero(o, c0, c1, p, q);
                assert forall|q2: int, t: P| 0 <= q2 < c1.n && o(t) implies #[trigger] c1.glob[q2].zcount(t) >= 0 by {
                    if q2 == q {
                        lemma_zcount_add(c0.glob[q], c0.msg[p][q][0], t);
                        assert(c0.msg[p][q][0].zcount(t) == 0);
                    }
                }
            }
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>| next_nlstep(po, o, x0, x1, p, neg, mint_msg) {
            let (p, neg, mint_msg) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>| next_nlstep(po, o, x0, x1, p, neg, mint_msg);
            assert forall|p2: int, t: P| 0 <= p2 < c1.n && o(t) implies #[trigger] c1.caps[p2].zcount(t) == 0 by {
                if p2 == p { lemma_zcount_sub(c0.caps[p], neg, t); }
            }
            assert forall|y: (int, P)| o(y.1) implies #[trigger] c1.data_msg.zcount(y) == 0 by {
                lemma_zcount_add(c0.data_msg, mint_msg, y);
            }
            assert forall|p2: int, t: P| 0 <= p2 < c1.n && o(t) implies #[trigger] d1.temp[p2].zcount(t) == 0 by {
                if p2 == p {
                    lemma_zcount_sub(d0.temp[p].add(timestamps(mint_msg, c0.n)), neg, t);
                    lemma_zcount_add(d0.temp[p], timestamps(mint_msg, c0.n), t);
                    lemma_timestamps_o_zero(o, mint_msg, c0.n, t);
                }
            }
        } else if exists|p: int, tt: Set<P>| next_nlsend(po, x0, x1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<P>| next_nlsend(po, x0, x1, p, tt);
            lemma_sendupd_o_zero(po, o, d0, d1, p, tt);
        } else if exists|p: int, q: int| next_nlrecv(x0, x1, p, q) {
            let (p, q) = choose|p: int, q: int| next_nlrecv(x0, x1, p, q);
            lemma_recvupd_o_zero(o, d0, d1, p, q);
            assert forall|q2: int, t: P| 0 <= q2 < c1.n && o(t) implies #[trigger] c1.glob[q2].zcount(t) >= 0 by {
                if q2 == q {
                    lemma_zcount_add(c0.glob[q], d0.msg[p][q][0], t);
                    assert(d0.msg[p][q][0].zcount(t) == 0);
                }
            }
        } else {
            let (q, dd) = choose|q: int, dd: ZMset<P>| next_nlinternals(po, o, x0, x1, q, dd);
            assert forall|q2: int, t: P| 0 <= q2 < c1.n && o(t) implies #[trigger] c1.glob[q2].zcount(t) >= 0 by {
                if q2 == q { lemma_zcount_add(c0.glob[q], dd, t); }
            }
        }
    }

    // -----------------------------------------------------------------
    // Initially, and the bundle
    // -----------------------------------------------------------------

    pub proof fn lemma_init_nl_invs<P>(po: PO<P>, o: spec_fn(P) -> bool, x: NConfig<P>)
        requires po.wf(), init_config_nl(o, x),
        ensures exchange_invs_nl(po, o, x),
    {
        let c = x.c;
        let d = x.d;
        assert(inv_caps_nonneg(c));
        assert(inv_pool_nonneg(c));
        assert forall|q: int, t: P| 0 <= q < c.n && !o(t) implies
            records(c).zcount(t) == gii_at(c, q).zcount(t) + gii_at(d, q).zcount(t) + #[trigger] c.glob[q].zcount(t) by {
            let z = |p2: int| 0int;
            lemma_zcount_gii_at(c, q, t);
            let g = incoming_counts(c, q, t);
            assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] g(p2) == z(p2) by {
                lemma_drop_seq_zero(c.msg[p2][q]);
                lemma_zcount_incoming_info(c, 0, p2, q, t);
            }
            lemma_sum_int_congr(g, z, c.n);
            lemma_zcount_gii_at(d, q, t);
            let h = incoming_counts(d, q, t);
            assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] h(p2) == z(p2) by {
                lemma_drop_seq_zero(d.msg[p2][q]);
                lemma_zcount_incoming_info(d, 0, p2, q, t);
            }
            lemma_sum_int_congr(h, z, c.n);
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
        assert(inv_o_zero(o, x));
        assert(inv_glob_o(o, x));
    }

    pub proof fn lemma_next_nl_preserves_invs<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>)
        requires po.wf(), exchange_invs_nl(po, o, x0), next_nl(po, o, x0, x1),
        ensures exchange_invs_nl(po, o, x1),
    {
        lemma_next_nl_shape(po, o, x0, x1);
        lemma_next_nl_preserves_caps_pool_justified(po, o, x0, x1);
        lemma_next_nl_preserves_record_count(po, o, x0, x1);
        lemma_next_nl_preserves_o(po, o, x0, x1);
    }

} // verus!

verus! {

    // -----------------------------------------------------------------
    // The vacancy chain, with the second channel's case
    // -----------------------------------------------------------------

    /// A sum of entries zero at `t` is zero at `t`.
    pub proof fn lemma_sum_seq_zero_at<P>(s: Seq<ZMset<P>>, t: P)
        requires forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i].zcount(t) == 0,
        ensures sum_seq(s).zcount(t) == 0,
        decreases s.len(),
    {
        if s.len() == 0 {
            assert(sum_seq(s) == ZMset::<P>::empty());
            assert(ZMset::<P>::empty().zcount(t) == 0);
        } else {
            lemma_sum_seq_head_tail(s, t);
            let r = s.drop_first();
            assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i].zcount(t) == 0 by { assert(r[i] == s[i + 1]); }
            lemma_sum_seq_zero_at(r, t);
        }
    }

    /// A channel whose buffers and queues are zero at the class has nothing pending there.
    pub proof fn lemma_gii_o_zero<P>(o: spec_fn(P) -> bool, c: EConfig<P>, k: int, p: int, q: int, t: P)
        requires
            c.shape_ok(), o(t), 0 <= p < c.n, 0 <= q < c.n,
            forall|p2: int, t2: P| 0 <= p2 < c.n && o(t2) ==> #[trigger] c.temp[p2].zcount(t2) == 0,
            forall|p2: int, q2: int, k2: int, t2: P| 0 <= p2 < c.n && 0 <= q2 < c.n && 0 <= k2 < c.msg[p2][q2].len() && o(t2)
                ==> #[trigger] c.msg[p2][q2][k2].zcount(t2) == 0,
        ensures global_incoming_info(c, k, p, q).zcount(t) == 0,
    {
        let f = incoming_fn(c, k, p, q);
        let g = |p2: int| f(p2).zcount(t);
        let z = |p2: int| 0int;
        lemma_zcount_sum_range(f, c.n, t);
        assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] g(p2) == z(p2) by {
            let kk = if p2 == p { k } else { 0 };
            lemma_zcount_incoming_info(c, kk, p2, q, t);
            let dq = drop_seq(c.msg[p2][q], kk);
            assert forall|i: int| 0 <= i < dq.len() implies #[trigger] dq[i].zcount(t) == 0 by {
                if kk <= 0 {
                    assert(dq[i] == c.msg[p2][q][i]);
                } else if kk < c.msg[p2][q].len() {
                    assert(dq[i] == c.msg[p2][q][i + kk]);
                }
            }
            lemma_sum_seq_zero_at(dq, t);
        }
        lemma_sum_int_congr(g, z, c.n);
        lemma_sum_int_zero(c.n);
    }

    /// No record at the class.
    pub proof fn lemma_records_o_zero<P>(o: spec_fn(P) -> bool, x: NConfig<P>, t: P)
        requires x.shape_ok(), inv_o_zero(o, x), o(t),
        ensures records(x.c).zcount(t) == 0,
    {
        let c = x.c;
        lemma_zcount_records(c, t);
        let g = caps_counts(c, t);
        let z = |p2: int| 0int;
        assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] g(p2) == z(p2) by {}
        lemma_sum_int_congr(g, z, c.n);
        lemma_sum_int_zero(c.n);
        lemma_zcount_timestamps(c.data_msg, c.n, t);
        let h = pool_counts(c.data_msg, t);
        assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] h(p2) == z(p2) by {}
        lemma_sum_int_congr(h, z, c.n);
    }

    /// Both channels' pending information is zero at the class.
    pub proof fn lemma_both_gii_o_zero<P>(o: spec_fn(P) -> bool, x: NConfig<P>, k: int, p: int, q: int, t: P)
        requires x.shape_ok(), inv_o_zero(o, x), o(t), 0 <= p < x.c.n, 0 <= q < x.c.n,
        ensures global_incoming_info(x.c, k, p, q).zcount(t) == 0, gii_at(x.d, q).zcount(t) == 0,
    {
        lemma_gii_o_zero(o, x.c, k, p, q, t);
        lemma_gii_o_zero(o, x.d, 0, q, q, t);
    }

    /// The premise, as used: a positive second-channel count at `v` below `t` contradicts a view
    /// non-positive up to `t`.
    pub proof fn lemma_h_contra<P>(po: PO<P>, x: NConfig<P>, q: int, v: P, t: P)
        requires po.wf(), prem_h(po, x), 0 <= q < x.c.n, gii_at(x.d, q).zcount(v) > 0, po.le(v, t), nonpos_upto(po, x.c.glob[q], t),
        ensures false,
    {
        let y = choose|y: P| #[trigger] po.le(y, v) && x.c.glob[q].zcount(y) > 0;
        assert((po.le)(y, v) && (po.le)(v, t));
        assert(po.le(y, t));
    }

    /// A view non-positive up to `t` leaves the records non-positive up to `t` (Isabelle
    /// `invs_imp_InvGlobNonposImpRecordsNonpos`, with the second channel's case by the premise).
    pub proof fn lemma_glob_nonpos_imp_records_nonpos_nl<P>(po: PO<P>, o: spec_fn(P) -> bool, x: NConfig<P>)
        requires po.wf(), exchange_invs_nl(po, o, x), prem_h(po, x),
        ensures inv_glob_nonpos_imp_records_nonpos(po, x.c),
    {
        let c = x.c;
        lemma_records_nonneg(c);
        lemma_justified_ii_implies_gii(po, c);
        assert forall|q: int, t: P| 0 <= q < c.n && #[trigger] nonpos_upto(po, c.glob[q], t) implies nonpos_upto(po, records(c), t) by {
            if !nonpos_upto(po, records(c), t) {
                let u = choose|u: P| #[trigger] po.le(u, t) && !(records(c).zcount(u) <= 0);
                lemma_min_pos_below(po, records(c), u);
                let u2 = choose|z: P| #[trigger] po.le(z, u) && least_pos(po, records(c), z);
                assert((po.le)(u2, u) && (po.le)(u, t));
                assert(po.le(u2, t));
                if o(u2) { lemma_records_o_zero(o, x, u2); assert(false); }
                let gii = gii_at(c, q);
                let gd = gii_at(x.d, q);
                assert(records(c).zcount(u2) == gii.zcount(u2) + gd.zcount(u2) + c.glob[q].zcount(u2));
                assert(c.glob[q].zcount(u2) <= 0);
                if gd.zcount(u2) > 0 {
                    lemma_h_contra(po, x, q, u2, t);
                } else {
                    assert(gii.zcount(u2) > 0);
                    assert(justified(po, records(c), global_incoming_info(c, 0, q, q)));
                    lemma_justified_strong(po, records(c), gii, u2);
                    if supported_strong(po, gii, u2) {
                        let v = choose|v: P| #[trigger] po.lt(v, u2) && gii.zcount(v) < 0 && nonpos_upto(po, gii, v);
                        lemma_lt_le_trans(po, v, u2, t);
                        assert(po.le(v, t));
                        if o(v) {
                            lemma_both_gii_o_zero(o, x, 0, q, q, v);
                            assert(false);
                        }
                        assert(records(c).zcount(v) == gii.zcount(v) + gd.zcount(v) + c.glob[q].zcount(v));
                        assert(c.glob[q].zcount(v) <= 0);
                        assert(records(c).zcount(v) >= 0);
                        assert(gd.zcount(v) > 0);
                        lemma_h_contra(po, x, q, v, t);
                    } else if cap_below(po, records(c), u2) {
                        let v = choose|v: P| #[trigger] po.lt(v, u2) && records(c).zcount(v) > 0;
                        assert(false);
                    } else {
                        assert(gii.zcount(u2) < records(c).zcount(u2));
                        assert(false);
                    }
                }
            }
        }
    }

    /// A view non-positive up to `t` is zero up to `t` (Isabelle `invs_imp_InvGlobNonposEqVacant`).
    pub proof fn lemma_glob_nonpos_eq_vacant_nl<P>(po: PO<P>, o: spec_fn(P) -> bool, x: NConfig<P>)
        requires po.wf(), exchange_invs_nl(po, o, x), prem_h(po, x),
        ensures inv_glob_nonpos_eq_vacant(po, x.c),
    {
        let c = x.c;
        lemma_records_nonneg(c);
        lemma_justified_ii_implies_gii(po, c);
        lemma_glob_nonpos_imp_records_nonpos_nl(po, o, x);
        assert forall|q: int, t: P| 0 <= q < c.n && #[trigger] nonpos_upto(po, c.glob[q], t) implies vacant_upto(po, c.glob[q], t) by {
            assert(nonpos_upto(po, records(c), t));
            if !vacant_upto(po, c.glob[q], t) {
                let w = choose|w: P| #[trigger] po.le(w, t) && !(c.glob[q].zcount(w) == 0);
                lemma_min_nonzero_below(po, c.glob[q], w);
                let s = choose|z: P| #[trigger] po.le(z, w) && c.glob[q].zcount(z) != 0 && (forall|y: P| #[trigger] po.lt(y, z) ==> c.glob[q].zcount(y) == 0);
                assert((po.le)(s, w) && (po.le)(w, t));
                assert(po.le(s, t));
                assert(c.glob[q].zcount(s) < 0);
                if o(s) { assert(false); }
                assert(records(c).zcount(s) <= 0);
                assert(records(c).zcount(s) >= 0);
                let gii = gii_at(c, q);
                let gd = gii_at(x.d, q);
                assert(records(c).zcount(s) == gii.zcount(s) + gd.zcount(s) + c.glob[q].zcount(s));
                if gd.zcount(s) > 0 {
                    let y = choose|y: P| #[trigger] po.le(y, s) && c.glob[q].zcount(y) > 0;
                    assert((po.le)(y, s) && (po.le)(s, t));
                    assert(po.le(y, t));
                    assert(false);
                }
                assert(gii.zcount(s) > 0);
                assert(justified(po, records(c), global_incoming_info(c, 0, q, q)));
                lemma_justified_strong(po, records(c), gii, s);
                if supported_strong(po, gii, s) {
                    let v = choose|v: P| #[trigger] po.lt(v, s) && gii.zcount(v) < 0 && nonpos_upto(po, gii, v);
                    assert((po.le)(v, s));
                    assert(po.le(v, t));
                    if o(v) {
                        lemma_both_gii_o_zero(o, x, 0, q, q, v);
                        assert(false);
                    }
                    assert(c.glob[q].zcount(v) == 0);
                    assert(records(c).zcount(v) == gii.zcount(v) + gd.zcount(v) + c.glob[q].zcount(v));
                    assert(gd.zcount(v) > 0);
                    let y = choose|y: P| #[trigger] po.le(y, v) && c.glob[q].zcount(y) > 0;
                    assert((po.le)(y, v));
                    if y == v { assert(false); }
                    assert(po.lt(y, v));
                    lemma_lt_le_trans(po, y, v, s);
                    assert(po.lt(y, s));
                    assert(false);
                } else if cap_below(po, records(c), s) {
                    let v = choose|v: P| #[trigger] po.lt(v, s) && records(c).zcount(v) > 0;
                    assert((po.le)(v, s));
                    assert(po.le(v, t));
                    assert(false);
                } else {
                    assert(gii.zcount(s) < records(c).zcount(s));
                    assert(false);
                }
            }
        }
    }

} // verus!

verus! {

    /// A first-channel receipt keeps the receiver's view vacant up to `t` (Isabelle
    /// `recvupd_preserves_GlobVacantUpto`, with the second channel's case by the premise).
    pub proof fn lemma_recvupd_nl_preserves_glob_vacant<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>, p: int, q: int, t: P)
        requires
            po.wf(), exchange_invs_nl(po, o, x0), prem_h(po, x0),
            vacant_upto(po, x0.c.glob[q], t),
            next_recvupd(x0.c, x1.c, p, q), x1.d == x0.d,
            inv_glob_nonpos_eq_vacant(po, x1.c),
        ensures vacant_upto(po, x1.c.glob[q], t),
    {
        let c0 = x0.c;
        let c1 = x1.c;
        lemma_records_nonneg(c0);
        lemma_justified_ii_implies_gii(po, c0);
        lemma_info_jw_ii_implies_gii(po, c0);
        lemma_glob_nonpos_imp_records_nonpos_nl(po, o, x0);
        assert(nonpos_upto(po, c0.glob[q], t));
        assert(nonpos_upto(po, records(c0), t));
        let kappa = c0.msg[p][q][0];
        assert(info_at(c0, 0, p, q) == kappa);
        let gd = gii_at(x0.d, q);
        if !vacant_upto(po, c1.glob[q], t) {
            assert(!nonpos_upto(po, c1.glob[q], t));
            let w = choose|w: P| #[trigger] po.le(w, t) && !(c1.glob[q].zcount(w) <= 0);
            lemma_min_pos_below(po, c1.glob[q], w);
            let t2 = choose|z: P| #[trigger] po.le(z, w) && least_pos(po, c1.glob[q], z);
            assert((po.le)(t2, w) && (po.le)(w, t));
            assert(po.le(t2, t));
            assert forall|z: P| #[trigger] po.le(z, t) implies c1.glob[q].zcount(z) == c0.glob[q].zcount(z) + kappa.zcount(z) by {
                lemma_zcount_add(c0.glob[q], kappa, z);
            }
            assert(c0.glob[q].zcount(t2) == 0);
            assert(kappa.zcount(t2) > 0);
            if o(t2) { assert(false); }
            let rest = global_incoming_info(c0, 1, p, q);
            assert(justified_with(po, records(c0), kappa, rest));
            if supported_either(po, kappa, rest, t2) {
                let sv = choose|sv: P| #[trigger] po.lt(sv, t2) && (kappa.zcount(sv) < 0 || rest.zcount(sv) < 0);
                lemma_lt_le_trans(po, sv, t2, t);
                assert(po.le(sv, t));
                assert(c0.glob[q].zcount(sv) == 0);
                if o(sv) {
                    lemma_both_gii_o_zero(o, x0, 1, p, q, sv);
                    assert(false);
                } else if kappa.zcount(sv) < 0 {
                    assert(c1.glob[q].zcount(sv) < 0);
                    assert forall|y: P| #[trigger] po.le(y, sv) implies c1.glob[q].zcount(y) <= 0 by {
                        lemma_le_lt_trans(po, y, sv, t2);
                    }
                    assert(nonpos_upto(po, c1.glob[q], sv));
                    assert(vacant_upto(po, c1.glob[q], sv));
                    assert(po.le(sv, sv));
                    assert(false);
                } else {
                    lemma_gii1_eq_gia(c0, p, q, sv);
                    assert(records(c0).zcount(sv) == 0);
                    assert(records(c0).zcount(sv) == gii_at(c0, q).zcount(sv) + gd.zcount(sv) + c0.glob[q].zcount(sv));
                    if gd.zcount(sv) > 0 {
                        lemma_h_contra(po, x0, q, sv, t);
                    }
                    assert(kappa.zcount(sv) > 0);
                    assert(c1.glob[q].zcount(sv) > 0);
                    assert(false);
                }
            } else if cap_below(po, records(c0), t2) {
                let sv = choose|sv: P| #[trigger] po.lt(sv, t2) && records(c0).zcount(sv) > 0;
                lemma_lt_le_trans(po, sv, t2, t);
                assert(po.le(sv, t));
                assert(false);
            } else {
                assert(kappa.zcount(t2) + rest.zcount(t2) < records(c0).zcount(t2));
                lemma_gii1_eq_gia(c0, p, q, t2);
                assert(records(c0).zcount(t2) == gii_at(c0, q).zcount(t2) + gd.zcount(t2) + c0.glob[q].zcount(t2));
                assert(gd.zcount(t2) > 0);
                lemma_h_contra(po, x0, q, t2, t);
            }
        }
    }

    /// Every pointstamp a first-channel head message mentions has a positive entry at or below it in
    /// the receiver's view (Isabelle `InvMsgInGlob`), for the receipt the behavior takes next.
    pub proof fn lemma_recvupd_nl_msg_in_glob<P>(po: PO<P>, o: spec_fn(P) -> bool, x0: NConfig<P>, x1: NConfig<P>, p: int, q: int)
        requires
            po.wf(), exchange_invs_nl(po, o, x0), prem_h(po, x0), prem_h(po, x1),
            next_recvupd(x0.c, x1.c, p, q), x1.d == x0.d,
        ensures forall|t: P| #[trigger] x0.c.msg[p][q][0].zcount(t) != 0 ==> pos_below(po, x0.c.glob[q], t),
    {
        let c0 = x0.c;
        let c1 = x1.c;
        assert(next_c_nl(po, o, x0, x1));
        assert(next_nl(po, o, x0, x1));
        lemma_next_nl_preserves_invs(po, o, x0, x1);
        lemma_glob_nonpos_eq_vacant_nl(po, o, x0);
        lemma_glob_nonpos_eq_vacant_nl(po, o, x1);
        assert forall|t: P| #[trigger] c0.msg[p][q][0].zcount(t) != 0 implies pos_below(po, c0.glob[q], t) by {
            if !pos_below(po, c0.glob[q], t) {
                assert(nonpos_upto(po, c0.glob[q], t));
                assert(vacant_upto(po, c0.glob[q], t));
                lemma_recvupd_nl_preserves_glob_vacant(po, o, x0, x1, p, q, t);
                assert(po.le(t, t));
                assert(c1.glob[q].zcount(t) == 0);
                lemma_zcount_add(c0.glob[q], c0.msg[p][q][0], t);
                assert(c0.glob[q].zcount(t) == 0);
                assert(false);
            }
        }
    }

} // verus!

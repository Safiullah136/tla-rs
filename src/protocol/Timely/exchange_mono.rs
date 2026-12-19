//! [D0] Monotonicity of a worker's view (Exchange.thy "SafeGlobMono and
//! InvMsgInGlob"): the invariant that every in-flight message is justified
//! together with the information that follows it (`InvInfoJustifiedWithII`),
//! the equivalence of "non-positive up to t" and "vacant up to t" for a
//! view, and the consequence the combined protocol needs, `InvMsgInGlob`:
//! every pointstamp a message at the head of a queue mentions has a
//! positive entry at or below it in the receiver's view.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::justified::*;
use crate::protocol::Timely::exchange::*;
use crate::protocol::Timely::exchange_inv::*;

verus! {

    /// The `k`-th message in flight from `p` to `q`, empty beyond the queue (`InfoAt`).
    pub open spec fn info_at<P>(c: EConfig<P>, k: int, p: int, q: int) -> ZMset<P> {
        if 0 <= k < c.msg[p][q].len() { c.msg[p][q][k] } else { ZMset::<P>::empty() }
    }

    /// Every message is justified, with everything that follows it, by its sender's capabilities.
    pub open spec fn inv_info_jw_ii<P>(po: PO<P>, c: EConfig<P>) -> bool {
        forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==>
            justified_with(po, c.caps[p], #[trigger] info_at(c, k, p, q), incoming_info(c, k + 1, p, q))
    }

    /// Every message is justified, with everything else on its way to the receiver, by the records.
    pub open spec fn inv_info_jw_gii<P>(po: PO<P>, c: EConfig<P>) -> bool {
        forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==>
            justified_with(po, records(c), #[trigger] info_at(c, k, p, q), global_incoming_info(c, k + 1, p, q))
    }

    pub proof fn lemma_init_info_jw_ii<P>(po: PO<P>, c: EConfig<P>)
        requires init_config(c),
        ensures inv_info_jw_ii(po, c),
    {
        assert forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies
            justified_with(po, c.caps[p], #[trigger] info_at(c, k, p, q), incoming_info(c, k + 1, p, q)) by {
            assert(c.msg[p][q].len() == 0);
            assert(info_at(c, k, p, q) == ZMset::<P>::empty());
            lemma_justified_with_nonpos(po, c.caps[p], info_at(c, k, p, q), incoming_info(c, k + 1, p, q));
        }
    }

    pub proof fn lemma_performop_preserves_info_jw_ii<P>(
        po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>,
    )
        requires
            po.wf(), c0.shape_ok(), inv_caps_nonneg(c0), inv_justified_ii(po, c0), inv_info_jw_ii(po, c0),
            next_performop(po, c0, c1, p, neg, mint_msg, mint_self),
        ensures inv_info_jw_ii(po, c1),
    {
        let ts = timestamps(mint_msg, c0.n);
        assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies
            justified_with(po, c1.caps[p2], #[trigger] info_at(c1, k, p2, q), incoming_info(c1, k + 1, p2, q)) by {
            let m = info_at(c0, k, p2, q);
            assert(info_at(c1, k, p2, q) == m);
            let n0 = incoming_info(c0, k + 1, p2, q);
            let n1 = incoming_info(c1, k + 1, p2, q);
            assert(justified_with(po, c0.caps[p2], m, n0));
            assert(justified(po, c0.caps[p2], n0));
            if p2 == p {
                assert forall|x: P| #[trigger] c1.caps[p].zcount(x) == c0.caps[p].zcount(x) + mint_self.zcount(x) - neg.zcount(x) by {
                    lemma_zcount_sub(c0.caps[p].add(mint_self), neg, x);
                    lemma_zcount_add(c0.caps[p], mint_self, x);
                }
                assert forall|x: P| #[trigger] n1.zcount(x) == n0.zcount(x) + ts.zcount(x) + mint_self.zcount(x) - neg.zcount(x) by {
                    lemma_zcount_incoming_info(c0, k + 1, p, q, x);
                    lemma_zcount_incoming_info(c1, k + 1, p, q, x);
                    lemma_zcount_sub(c0.temp[p].add(ts).add(mint_self), neg, x);
                    lemma_zcount_add(c0.temp[p].add(ts), mint_self, x);
                    lemma_zcount_add(c0.temp[p], ts, x);
                }
                assert(performop_counts(c0.caps[p], c1.caps[p], n0, n1, neg, mint_self, ts));
                assert forall|x: P| #[trigger] ts.zcount(x) >= 0 by { lemma_timestamps_nonneg(mint_msg, c0.n, x); }
                assert forall|x: P| #[trigger] ts.zcount(x) > 0 implies minting_at(po, c0.caps[p], x) by {
                    lemma_timestamps_pos_ex(mint_msg, c0.n, x);
                    let p3 = choose|p3: int| 0 <= p3 < c0.n && #[trigger] mint_msg.zcount((p3, x)) > 0;
                }
                assert(c0.caps[p].nonneg());
                assert(performop_guards(po, c0.caps[p], neg, mint_self, ts));
                lemma_performop_preserves_justified_with(po, c0.caps[p], c1.caps[p], m, n0, n1, neg, mint_self, ts);
            } else {
                assert forall|x: P| #[trigger] n1.zcount(x) == n0.zcount(x) by {
                    lemma_zcount_incoming_info(c0, k + 1, p2, q, x);
                    lemma_zcount_incoming_info(c1, k + 1, p2, q, x);
                }
                lemma_justified_with_congr(po, c0.caps[p2], c1.caps[p2], m, m, n0, n1);
            }
        }
    }

    pub proof fn lemma_sendupd_preserves_info_jw_ii<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, tt: Set<P>)
        requires po.wf(), c0.shape_ok(), inv_justified_ii(po, c0), inv_info_jw_ii(po, c0), next_sendupd(po, c0, c1, p, tt),
        ensures inv_info_jw_ii(po, c1),
    {
        let gamma = restrict(c0.temp[p], tt);
        assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies
            justified_with(po, c1.caps[p2], #[trigger] info_at(c1, k, p2, q), incoming_info(c1, k + 1, p2, q)) by {
            let m1 = info_at(c1, k, p2, q);
            let n1 = incoming_info(c1, k + 1, p2, q);
            if p2 == p {
                let s0 = c0.msg[p][q];
                assert(c1.msg[p][q] == s0.push(gamma));
                lemma_drop_seq_push(s0, gamma, k + 1);
                if k < 0 || k >= s0.len() + 1 {
                    assert(m1 == ZMset::<P>::empty());
                    lemma_justified_with_nonpos(po, c1.caps[p], m1, n1);
                } else if k < s0.len() {
                    // an old message: what follows it gained gamma at the end of the queue and lost it from temp
                    let m0 = info_at(c0, k, p, q);
                    let n0 = incoming_info(c0, k + 1, p, q);
                    assert(justified_with(po, c0.caps[p], m0, n0));
                    assert(m1 == m0);
                    assert forall|x: P| #[trigger] n1.zcount(x) == n0.zcount(x) by {
                        lemma_zcount_incoming_info(c0, k + 1, p, q, x);
                        lemma_zcount_incoming_info(c1, k + 1, p, q, x);
                        lemma_sum_seq_push(drop_seq(s0, k + 1), gamma, x);
                        lemma_zcount_sub(c0.temp[p], gamma, x);
                    }
                    lemma_justified_with_congr(po, c0.caps[p], c1.caps[p], m0, m1, n0, n1);
                } else {
                    // the new message gamma, followed by temp - gamma: justified since temp was
                    assert(k == s0.len());
                    assert(m1 == gamma);
                    let temp0 = incoming_info(c0, s0.len() as int, p, q);
                    assert(justified(po, c0.caps[p], temp0));
                    assert forall|x: P| #[trigger] temp0.zcount(x) == m1.zcount(x) + n1.zcount(x) by {
                        lemma_zcount_incoming_info(c0, s0.len() as int, p, q, x);
                        lemma_zcount_incoming_info(c1, k + 1, p, q, x);
                        assert(drop_seq(s0, s0.len() as int) =~= Seq::<ZMset<P>>::empty());
                        lemma_zcount_sub(c0.temp[p], gamma, x);
                    }
                    assert forall|x: P| #[trigger] m1.zcount(x) > 0 implies temp0.zcount(x) > 0 by {
                        lemma_zcount_restrict(c0.temp[p], tt, x);
                        lemma_zcount_incoming_info(c0, s0.len() as int, p, q, x);
                        assert(drop_seq(s0, s0.len() as int) =~= Seq::<ZMset<P>>::empty());
                    }
                    lemma_positive_implies_justified_with(po, c0.caps[p], m1, n1, temp0);
                }
            } else {
                let m0 = info_at(c0, k, p2, q);
                let n0 = incoming_info(c0, k + 1, p2, q);
                assert(justified_with(po, c0.caps[p2], m0, n0));
                assert(c1.msg[p2] == c0.msg[p2]);
                assert(m1 == m0);
                assert forall|x: P| #[trigger] n1.zcount(x) == n0.zcount(x) by {
                    lemma_zcount_incoming_info(c0, k + 1, p2, q, x);
                    lemma_zcount_incoming_info(c1, k + 1, p2, q, x);
                }
                lemma_justified_with_congr(po, c0.caps[p2], c1.caps[p2], m0, m1, n0, n1);
            }
        }
    }

    pub proof fn lemma_recvupd_preserves_info_jw_ii<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, q: int)
        requires c0.shape_ok(), inv_info_jw_ii(po, c0), next_recvupd(c0, c1, p, q),
        ensures inv_info_jw_ii(po, c1),
    {
        assert forall|k: int, p2: int, q2: int| 0 <= p2 < c1.n && 0 <= q2 < c1.n implies
            justified_with(po, c1.caps[p2], #[trigger] info_at(c1, k, p2, q2), incoming_info(c1, k + 1, p2, q2)) by {
            let m1 = info_at(c1, k, p2, q2);
            let n1 = incoming_info(c1, k + 1, p2, q2);
            if p2 == p && q2 == q {
                let s0 = c0.msg[p][q];
                assert(c1.msg[p][q] == s0.drop_first());
                if k < 0 {
                    assert(m1 == ZMset::<P>::empty());
                    lemma_justified_with_nonpos(po, c1.caps[p], m1, n1);
                } else {
                    // the k-th message of the shortened queue is the (k+1)-th of the old one
                    let m0 = info_at(c0, k + 1, p, q);
                    let n0 = incoming_info(c0, k + 2, p, q);
                    assert(justified_with(po, c0.caps[p], m0, n0));
                    assert(m1 == m0);
                    lemma_drop_seq_drop_first(s0, k + 1);
                    assert forall|x: P| #[trigger] n1.zcount(x) == n0.zcount(x) by {
                        lemma_zcount_incoming_info(c0, k + 2, p, q, x);
                        lemma_zcount_incoming_info(c1, k + 1, p, q, x);
                    }
                    lemma_justified_with_congr(po, c0.caps[p], c1.caps[p], m0, m1, n0, n1);
                }
            } else {
                let m0 = info_at(c0, k, p2, q2);
                let n0 = incoming_info(c0, k + 1, p2, q2);
                assert(justified_with(po, c0.caps[p2], m0, n0));
                assert(c1.msg[p2][q2] == c0.msg[p2][q2]);
                assert(m1 == m0);
                assert forall|x: P| #[trigger] n1.zcount(x) == n0.zcount(x) by {
                    lemma_zcount_incoming_info(c0, k + 1, p2, q2, x);
                    lemma_zcount_incoming_info(c1, k + 1, p2, q2, x);
                }
                lemma_justified_with_congr(po, c0.caps[p2], c1.caps[p2], m0, m1, n0, n1);
            }
        }
    }

    pub proof fn lemma_recvcap_preserves_info_jw_ii<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, t0: P)
        requires c0.shape_ok(), inv_info_jw_ii(po, c0), next_recvcap(c0, c1, p, t0),
        ensures inv_info_jw_ii(po, c1),
    {
        assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies
            justified_with(po, c1.caps[p2], #[trigger] info_at(c1, k, p2, q), incoming_info(c1, k + 1, p2, q)) by {
            let m0 = info_at(c0, k, p2, q);
            let m1 = info_at(c1, k, p2, q);
            let n0 = incoming_info(c0, k + 1, p2, q);
            let n1 = incoming_info(c1, k + 1, p2, q);
            assert(justified_with(po, c0.caps[p2], m0, n0));
            assert(m1 == m0);
            assert forall|x: P| #[trigger] n1.zcount(x) == n0.zcount(x) by {
                lemma_zcount_incoming_info(c0, k + 1, p2, q, x);
                lemma_zcount_incoming_info(c1, k + 1, p2, q, x);
            }
            lemma_justified_with_congr(po, c0.caps[p2], c0.caps[p2], m0, m1, n0, n1);
            assert forall|x: P| #[trigger] c1.caps[p2].zcount(x) >= c0.caps[p2].zcount(x) by {
                if p2 == p {
                    lemma_zcount_add(c0.caps[p], ZMset::<P>::single(t0, 1), x);
                    lemma_zcount_single(t0, 1, x);
                }
            }
            lemma_justified_with_mono_caps(po, c0.caps[p2], c1.caps[p2], m1, n1);
        }
    }

    pub proof fn lemma_next_preserves_info_jw_ii<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires po.wf(), c0.shape_ok(), inv_caps_nonneg(c0), inv_justified_ii(po, c0), inv_info_jw_ii(po, c0), next(po, c0, c1),
        ensures inv_info_jw_ii(po, c1),
    {
        if c1 == c0 {
        } else if exists|p: int, t: P| next_recvcap(c0, c1, p, t) {
            let (p, t) = choose|p: int, t: P| next_recvcap(c0, c1, p, t);
            lemma_recvcap_preserves_info_jw_ii(po, c0, c1, p, t);
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self);
            lemma_performop_preserves_info_jw_ii(po, c0, c1, p, neg, mint_msg, mint_self);
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt);
            lemma_sendupd_preserves_info_jw_ii(po, c0, c1, p, tt);
        } else {
            let (p, q) = choose|p: int, q: int| next_recvupd(c0, c1, p, q);
            lemma_recvupd_preserves_info_jw_ii(po, c0, c1, p, q);
        }
    }

    /// Isabelle `invs_imp_InvInfoJustifiedWithGII`.
    pub proof fn lemma_info_jw_ii_implies_gii<P>(po: PO<P>, c: EConfig<P>)
        requires po.wf(), c.shape_ok(), inv_caps_nonneg(c), inv_pool_nonneg(c), inv_justified_ii(po, c), inv_info_jw_ii(po, c),
        ensures inv_info_jw_gii(po, c),
    {
        assert forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies
            justified_with(po, records(c), #[trigger] info_at(c, k, p, q), global_incoming_info(c, k + 1, p, q)) by {
            let cf = caps_fn(c);
            let nf = incoming_fn(c, k + 1, p, q);
            let m = info_at(c, k, p, q);
            assert forall|i: int| 0 <= i < c.n implies #[trigger] cf(i).nonneg() by {}
            assert forall|i: int| 0 <= i < c.n implies justified(po, #[trigger] cf(i), nf(i)) by {
                assert(justified(po, c.caps[i], incoming_info(c, if i == p { k + 1 } else { 0 }, i, q)));
            }
            assert(nf(p) == incoming_info(c, k + 1, p, q));
            assert(justified_with(po, cf(p), m, nf(p)));
            lemma_justified_with_sum(po, cf, nf, c.n, p, m);
            assert forall|t: P| #[trigger] records(c).zcount(t) >= sum_range(cf, c.n).zcount(t) by {
                lemma_zcount_add(sum_range(cf, c.n), timestamps(c.data_msg, c.n), t);
                lemma_timestamps_nonneg(c.data_msg, c.n, t);
            }
            lemma_justified_with_mono_caps(po, sum_range(cf, c.n), records(c), m, global_incoming_info(c, k + 1, p, q));
        }
    }

    // -----------------------------------------------------------------
    // A view non-positive up to t is vacant up to t
    // -----------------------------------------------------------------

    pub open spec fn inv_glob_nonpos_eq_vacant<P>(po: PO<P>, c: EConfig<P>) -> bool {
        forall|q: int, t: P| 0 <= q < c.n && #[trigger] nonpos_upto(po, c.glob[q], t) ==> vacant_upto(po, c.glob[q], t)
    }

    /// Isabelle `invs_imp_InvGlobNonposEqVacant`: a least negative entry of
    /// the view would have to be made up by positive incoming information,
    /// whose justification fails since no record exists at or below it.
    pub proof fn lemma_glob_nonpos_eq_vacant<P>(po: PO<P>, c: EConfig<P>)
        requires po.wf(), c.shape_ok(), inv_justified_gii(po, c), inv_record_count(c), inv_records_nonneg(c),
        ensures inv_glob_nonpos_eq_vacant(po, c),
    {
        lemma_glob_nonpos_imp_records_nonpos(po, c);
        assert forall|q: int, t: P| 0 <= q < c.n && #[trigger] nonpos_upto(po, c.glob[q], t) implies vacant_upto(po, c.glob[q], t) by {
            assert(nonpos_upto(po, records(c), t));
            if !vacant_upto(po, c.glob[q], t) {
                let w = choose|w: P| #[trigger] po.le(w, t) && !(c.glob[q].zcount(w) == 0);
                lemma_min_nonzero_below(po, c.glob[q], w);
                let s = choose|x: P| #[trigger] po.le(x, w) && c.glob[q].zcount(x) != 0 && (forall|y: P| #[trigger] po.lt(y, x) ==> c.glob[q].zcount(y) == 0);
                assert((po.le)(s, w) && (po.le)(w, t));
                assert(po.le(s, t));
                assert(c.glob[q].zcount(s) < 0);
                // no record at or below s
                assert forall|y: P| #[trigger] po.le(y, s) implies records(c).zcount(y) == 0 by {
                    assert((po.le)(y, s) && (po.le)(s, t));
                    assert(po.le(y, t));
                    assert(records(c).zcount(y) <= 0);
                    assert(records(c).zcount(y) >= 0);
                }
                let gii = gii_at(c, q);
                assert(records(c).zcount(s) == gii.zcount(s) + c.glob[q].zcount(s));
                assert(gii.zcount(s) > 0);
                assert(justified(po, records(c), global_incoming_info(c, 0, q, q)));
                lemma_justified_strong(po, records(c), gii, s);
                if supported_strong(po, gii, s) {
                    let v = choose|v: P| #[trigger] po.lt(v, s) && gii.zcount(v) < 0 && nonpos_upto(po, gii, v);
                    assert(po.le(v, s));
                    assert(records(c).zcount(v) == gii.zcount(v) + c.glob[q].zcount(v));
                    assert(c.glob[q].zcount(v) == 0);
                    assert(false);
                } else if cap_below(po, records(c), s) {
                    let v = choose|v: P| #[trigger] po.lt(v, s) && records(c).zcount(v) > 0;
                    assert(po.le(v, s));
                    assert(false);
                } else {
                    assert(gii.zcount(s) < records(c).zcount(s));
                    assert(false);
                }
            }
        }
    }

    // -----------------------------------------------------------------
    // Receiving a message keeps the view vacant where it was
    // -----------------------------------------------------------------

    /// `GII_eq_GIA`: what `q` has yet to learn beyond `p`'s head message is
    /// everything on its way to `q` minus that head.
    pub proof fn lemma_gii1_eq_gia<P>(c: EConfig<P>, p: int, q: int, t: P)
        requires c.shape_ok(), 0 <= p < c.n, 0 <= q < c.n,
        ensures global_incoming_info(c, 1, p, q).zcount(t) == gii_at(c, q).zcount(t) - info_at(c, 0, p, q).zcount(t),
    {
        let f1 = incoming_fn(c, 1, p, q);
        let f0 = incoming_fn(c, 0, q, q);
        let g1 = |i: int| f1(i).zcount(t);
        let g0 = |i: int| f0(i).zcount(t);
        lemma_zcount_sum_range(f1, c.n, t);
        lemma_zcount_sum_range(f0, c.n, t);
        assert forall|i: int| 0 <= i < c.n && i != p implies #[trigger] g1(i) == g0(i) by {}
        let s0 = c.msg[p][q];
        let d = -info_at(c, 0, p, q).zcount(t);
        assert(g1(p) == g0(p) + d) by {
            lemma_zcount_incoming_info(c, 1, p, q, t);
            lemma_zcount_incoming_info(c, 0, p, q, t);
            lemma_drop_seq_zero(s0);
            if s0.len() == 0 {
                assert(drop_seq(s0, 1) =~= s0);
            } else {
                lemma_drop_seq_drop_first(s0, 0);
                lemma_drop_seq_zero(s0.drop_first());
                lemma_sum_seq_head_tail(s0, t);
            }
        }
        lemma_sum_int_pick_changed(g0, g1, c.n, p, d);
    }

    /// Isabelle `recvupd_preserves_GlobVacantUpto`.
    pub proof fn lemma_recvupd_preserves_glob_vacant<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, q: int, t: P)
        requires
            po.wf(), c0.shape_ok(),
            vacant_upto(po, c0.glob[q], t),
            next_recvupd(c0, c1, p, q),
            inv_info_jw_gii(po, c0),
            inv_glob_nonpos_eq_vacant(po, c1),
            inv_glob_vacant_imp_records_vacant(po, c0),
            inv_record_count(c0),
        ensures vacant_upto(po, c1.glob[q], t),
    {
        let kappa = c0.msg[p][q][0];
        assert(info_at(c0, 0, p, q) == kappa);
        assert(vacant_upto(po, records(c0), t));
        if !vacant_upto(po, c1.glob[q], t) {
            // not vacant, hence (by the equivalence) not non-positive: a positive entry at or below t
            assert(!nonpos_upto(po, c1.glob[q], t));
            let w = choose|w: P| #[trigger] po.le(w, t) && !(c1.glob[q].zcount(w) <= 0);
            lemma_min_pos_below(po, c1.glob[q], w);
            let t2 = choose|x: P| #[trigger] po.le(x, w) && least_pos(po, c1.glob[q], x);
            assert((po.le)(t2, w) && (po.le)(w, t));
            assert(po.le(t2, t));
            assert forall|x: P| #[trigger] po.le(x, t) implies c1.glob[q].zcount(x) == c0.glob[q].zcount(x) + kappa.zcount(x) by {
                lemma_zcount_add(c0.glob[q], kappa, x);
            }
            assert(c0.glob[q].zcount(t2) == 0);
            assert(kappa.zcount(t2) > 0);
            // kappa is justified with the rest of what is on its way to q, by the records
            let rest = global_incoming_info(c0, 1, p, q);
            assert(justified_with(po, records(c0), kappa, rest));
            if supported_either(po, kappa, rest, t2) {
                let s = choose|s: P| #[trigger] po.lt(s, t2) && (kappa.zcount(s) < 0 || rest.zcount(s) < 0);
                lemma_lt_le_trans(po, s, t2, t);
                assert(po.le(s, t));
                assert(c0.glob[q].zcount(s) == 0);
                if kappa.zcount(s) < 0 {
                    // the view would turn negative at s with nothing positive below: contradicts the equivalence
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
                    // rest(s) < 0: with no record at s, gii_at(q)(s) = 0, so kappa(s) > 0 and the view is positive at s < t2
                    lemma_gii1_eq_gia(c0, p, q, s);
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
                assert(false);
            } else {
                assert(kappa.zcount(t2) + rest.zcount(t2) < records(c0).zcount(t2));
                lemma_gii1_eq_gia(c0, p, q, t2);
                assert(records(c0).zcount(t2) == gii_at(c0, q).zcount(t2) + c0.glob[q].zcount(t2));
                assert(false);
            }
        }
    }

    // -----------------------------------------------------------------
    // InvMsgInGlob
    // -----------------------------------------------------------------

    /// Every pointstamp mentioned by a message at the head of a queue has a
    /// positive entry at or below it in the receiver's view.
    pub open spec fn inv_msg_in_glob<P>(po: PO<P>, c: EConfig<P>) -> bool {
        forall|p: int, q: int, t: P| 0 <= p < c.n && 0 <= q < c.n && c.msg[p][q].len() > 0 && #[trigger] c.msg[p][q][0].zcount(t) != 0
            ==> exists|t2: P| #[trigger] po.le(t2, t) && c.glob[q].zcount(t2) > 0
    }

    /// Isabelle `invs_imp_InvMsgInGlob`: were a head message to mention `t`
    /// with the view vacant up to `t`, receiving it would break the view's
    /// monotonicity, which `lemma_recvupd_preserves_glob_vacant` forbids.
    pub proof fn lemma_invs_imp_msg_in_glob<P>(po: PO<P>, c0: EConfig<P>)
        requires
            po.wf(), c0.shape_ok(), inv_caps_nonneg(c0), inv_pool_nonneg(c0),
            inv_record_count(c0), inv_justified_ii(po, c0), inv_info_jw_ii(po, c0),
        ensures inv_msg_in_glob(po, c0),
    {
        lemma_records_nonneg(c0);
        lemma_justified_ii_implies_gii(po, c0);
        lemma_info_jw_ii_implies_gii(po, c0);
        lemma_glob_nonpos_eq_vacant(po, c0);
        lemma_glob_vacant_imp_records_vacant(po, c0);
        assert forall|p: int, q: int, t: P| 0 <= p < c0.n && 0 <= q < c0.n && c0.msg[p][q].len() > 0 && #[trigger] c0.msg[p][q][0].zcount(t) != 0
            implies exists|t2: P| #[trigger] po.le(t2, t) && c0.glob[q].zcount(t2) > 0 by {
            if !(exists|t2: P| #[trigger] po.le(t2, t) && c0.glob[q].zcount(t2) > 0) {
                assert(nonpos_upto(po, c0.glob[q], t));
                assert(vacant_upto(po, c0.glob[q], t));
                // the configuration after q receives p's head message
                let kappa = c0.msg[p][q][0];
                let c1 = EConfig {
                    msg: c0.msg.update(p, c0.msg[p].update(q, c0.msg[p][q].drop_first())),
                    glob: c0.glob.update(q, c0.glob[q].add(kappa)),
                    ..c0
                };
                assert(next_recvupd(c0, c1, p, q));
                assert(next(po, c0, c1));
                lemma_next_shape(po, c0, c1);
                lemma_recvupd_preserves_record_count(c0, c1, p, q);
                lemma_next_preserves_caps_nonneg(po, c0, c1);
                lemma_recvupd_preserves_justified_ii(po, c0, c1, p, q);
                lemma_justified_ii_implies_gii(po, c1);
                lemma_records_nonneg(c1);
                lemma_glob_nonpos_eq_vacant(po, c1);
                lemma_recvupd_preserves_glob_vacant(po, c0, c1, p, q, t);
                assert(po.le(t, t));
                assert(c1.glob[q].zcount(t) == 0);
                lemma_zcount_add(c0.glob[q], kappa, t);
                assert(c0.glob[q].zcount(t) == 0);
                assert(false);
            }
        }
    }

}

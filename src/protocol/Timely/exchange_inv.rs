//! [D0] Exchange-protocol invariants, in the Isabelle order (Exchange.thy):
//! non-negativity of the capabilities, the pool and the records; positive
//! capabilities are positive records; and `SafeRecordsMono`: once the
//! records are vacant up to a pointstamp they stay vacant.
//! `InvRecordCount` is in `exchange.rs` with the actions.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::exchange::*;

verus! {

    // -----------------------------------------------------------------
    // Non-negativity
    // -----------------------------------------------------------------

    pub open spec fn inv_caps_nonneg<P>(c: EConfig<P>) -> bool {
        forall|p: int, t: P| 0 <= p < c.n ==> #[trigger] c.caps[p].zcount(t) >= 0
    }

    /// The pool is an unsigned multiset (Isabelle: by type).
    pub open spec fn inv_pool_nonneg<P>(c: EConfig<P>) -> bool {
        forall|x: (int, P)| #[trigger] c.data_msg.zcount(x) >= 0
    }

    pub open spec fn inv_records_nonneg<P>(c: EConfig<P>) -> bool {
        forall|t: P| #[trigger] records(c).zcount(t) >= 0
    }

    pub proof fn lemma_init_caps_nonneg<P>(c: EConfig<P>)
        requires init_config(c),
        ensures inv_caps_nonneg(c), inv_pool_nonneg(c),
    {
    }

    pub proof fn lemma_next_preserves_caps_nonneg<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires c0.shape_ok(), inv_caps_nonneg(c0), inv_pool_nonneg(c0), next(po, c0, c1),
        ensures inv_caps_nonneg(c1), inv_pool_nonneg(c1),
    {
        if c1 == c0 {
        } else if exists|p: int, t: P| next_recvcap(c0, c1, p, t) {
            let (p, t0) = choose|p: int, t: P| next_recvcap(c0, c1, p, t);
            assert forall|p2: int, t: P| 0 <= p2 < c1.n implies #[trigger] c1.caps[p2].zcount(t) >= 0 by {
                if p2 == p {
                    lemma_zcount_add(c0.caps[p], ZMset::<P>::single(t0, 1), t);
                    lemma_zcount_single(t0, 1, t);
                }
            }
            assert forall|x: (int, P)| #[trigger] c1.data_msg.zcount(x) >= 0 by {
                lemma_zcount_sub(c0.data_msg, ZMset::<(int, P)>::single((p, t0), 1), x);
                lemma_zcount_single((p, t0), 1, x);
            }
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self);
            assert forall|p2: int, t: P| 0 <= p2 < c1.n implies #[trigger] c1.caps[p2].zcount(t) >= 0 by {
                if p2 == p {
                    lemma_zcount_sub(c0.caps[p].add(mint_self), neg, t);
                    lemma_zcount_add(c0.caps[p], mint_self, t);
                }
            }
            assert forall|x: (int, P)| #[trigger] c1.data_msg.zcount(x) >= 0 by {
                lemma_zcount_add(c0.data_msg, mint_msg, x);
            }
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
        } else {
        }
    }

    /// The pool's pointstamps are non-negative when the pool is.
    pub proof fn lemma_timestamps_nonneg<P>(m: ZMset<(int, P)>, n: int, t: P)
        requires forall|x: (int, P)| #[trigger] m.zcount(x) >= 0,
        ensures timestamps(m, n).zcount(t) >= 0,
    {
        lemma_zcount_timestamps(m, n, t);
        let g = pool_counts(m, t);
        assert forall|p: int| 0 <= p < n implies #[trigger] g(p) >= 0 by {}
        lemma_sum_int_nonneg(g, n);
    }

    /// A positive pool count at `t` names a receiver (`pos_image_zmset_obtain_pre`).
    pub proof fn lemma_timestamps_pos_ex<P>(m: ZMset<(int, P)>, n: int, t: P)
        requires timestamps(m, n).zcount(t) > 0,
        ensures exists|p: int| 0 <= p < n && #[trigger] m.zcount((p, t)) > 0,
    {
        lemma_zcount_timestamps(m, n, t);
        let g = pool_counts(m, t);
        lemma_sum_int_pos_ex(g, n);
        let p = choose|p: int| 0 <= p < n && #[trigger] g(p) > 0;
        assert(m.zcount((p, t)) > 0);
    }

    pub proof fn lemma_records_nonneg<P>(c: EConfig<P>)
        requires inv_caps_nonneg(c), inv_pool_nonneg(c),
        ensures inv_records_nonneg(c),
    {
        assert forall|t: P| #[trigger] records(c).zcount(t) >= 0 by {
            lemma_zcount_records(c, t);
            let g = caps_counts(c, t);
            assert forall|p: int| 0 <= p < c.n implies #[trigger] g(p) >= 0 by {}
            lemma_sum_int_nonneg(g, c.n);
            lemma_timestamps_nonneg(c.data_msg, c.n, t);
        }
    }

    /// A positive capability is a positive record (`pos_caps_pos_records`).
    pub proof fn lemma_pos_caps_pos_records<P>(c: EConfig<P>, p: int, t: P)
        requires inv_caps_nonneg(c), inv_pool_nonneg(c), 0 <= p < c.n, c.caps[p].zcount(t) > 0,
        ensures records(c).zcount(t) > 0,
    {
        lemma_zcount_records(c, t);
        let g = caps_counts(c, t);
        let z = |p2: int| 0int;
        assert forall|p2: int| 0 <= p2 < c.n && p2 != p implies #[trigger] g(p2) >= z(p2) by {}
        lemma_sum_int_ge_pick(z, g, c.n, p, g(p));
        lemma_sum_int_zero(c.n);
        lemma_timestamps_nonneg(c.data_msg, c.n, t);
    }

    // -----------------------------------------------------------------
    // The records under each action
    // -----------------------------------------------------------------

    /// `PerformOp` changes the records by the change `Δ` it records in `temp`.
    pub proof fn lemma_records_performop<P>(
        po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>, t: P,
    )
        requires c0.shape_ok(), next_performop(po, c0, c1, p, neg, mint_msg, mint_self),
        ensures records(c1).zcount(t) == records(c0).zcount(t) + timestamps(mint_msg, c0.n).zcount(t) + mint_self.zcount(t) - neg.zcount(t),
    {
        let dc = mint_self.zcount(t) - neg.zcount(t);
        lemma_zcount_records(c0, t);
        lemma_zcount_records(c1, t);
        let g0 = caps_counts(c0, t);
        let g1 = caps_counts(c1, t);
        assert(g1(p) == g0(p) + dc) by {
            lemma_zcount_sub(c0.caps[p].add(mint_self), neg, t);
            lemma_zcount_add(c0.caps[p], mint_self, t);
        }
        assert forall|p2: int| 0 <= p2 < c0.n && p2 != p implies #[trigger] g1(p2) == g0(p2) by {}
        lemma_sum_int_pick_changed(g0, g1, c0.n, p, dc);
        lemma_timestamps_add(c0.data_msg, mint_msg, c0.n, t);
    }

    /// The other actions leave the records unchanged.
    pub proof fn lemma_records_unchanged<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, t: P)
        requires
            c0.shape_ok(),
            next(po, c0, c1),
            !(exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self)),
        ensures records(c1).zcount(t) == records(c0).zcount(t),
    {
        lemma_zcount_records(c0, t);
        lemma_zcount_records(c1, t);
        let g0 = caps_counts(c0, t);
        let g1 = caps_counts(c1, t);
        if c1 == c0 {
        } else if exists|p: int, t: P| next_recvcap(c0, c1, p, t) {
            let (p, t0) = choose|p: int, t: P| next_recvcap(c0, c1, p, t);
            let one = ZMset::<(int, P)>::single((p, t0), 1);
            let e = if t == t0 { 1int } else { 0int };
            assert(g1(p) == g0(p) + e) by {
                lemma_zcount_add(c0.caps[p], ZMset::<P>::single(t0, 1), t);
                lemma_zcount_single(t0, 1, t);
            }
            assert forall|p2: int| 0 <= p2 < c0.n && p2 != p implies #[trigger] g1(p2) == g0(p2) by {}
            lemma_sum_int_pick_changed(g0, g1, c0.n, p, e);
            lemma_timestamps_sub(c0.data_msg, one, c0.n, t);
            lemma_zcount_timestamps(one, c0.n, t);
            let z = |p2: int| 0int;
            let o = pool_counts(one, t);
            assert forall|p2: int| 0 <= p2 < c0.n && p2 != p implies #[trigger] o(p2) == z(p2) by {
                lemma_zcount_single((p, t0), 1, (p2, t));
            }
            assert(o(p) == z(p) + e) by {
                lemma_zcount_single((p, t0), 1, (p, t));
            }
            lemma_sum_int_pick_changed(z, o, c0.n, p, e);
            lemma_sum_int_zero(c0.n);
        } else {
            // sendupd or recvupd: neither caps nor the pool change
            assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] g0(p2) == g1(p2) by {}
            lemma_sum_int_congr(g0, g1, c0.n);
            assert(c1.data_msg == c0.data_msg);
        }
    }

    // -----------------------------------------------------------------
    // SafeRecordsMono: vacancy of the records is sticky
    // -----------------------------------------------------------------

    pub open spec fn records_vacant_upto<P>(po: PO<P>, c: EConfig<P>, t: P) -> bool {
        vacant_upto(po, records(c), t)
    }

    /// `PerformOp` cannot put a record at or below a vacant `t`: every
    /// minted pointstamp is at or above a held capability, which is a
    /// positive record, hence above `t`.
    pub proof fn lemma_performop_preserves_records_vacant<P>(
        po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>, t: P,
    )
        requires
            po.wf(), c0.shape_ok(), inv_caps_nonneg(c0), inv_pool_nonneg(c0),
            records_vacant_upto(po, c0, t),
            next_performop(po, c0, c1, p, neg, mint_msg, mint_self),
        ensures records_vacant_upto(po, c1, t),
    {
        assert forall|s: P| #[trigger] po.le(s, t) implies records(c1).zcount(s) == 0 by {
            lemma_records_performop(po, c0, c1, p, neg, mint_msg, mint_self, s);
            assert(records(c0).zcount(s) == 0);
            // the capability at s is 0, so nothing is dropped at s
            assert(c0.caps[p].zcount(s) <= records(c0).zcount(s)) by {
                if c0.caps[p].zcount(s) > 0 {
                    lemma_pos_caps_pos_records(c0, p, s);
                }
            }
            assert(neg.zcount(s) == 0);
            // nothing is minted at s: a mint at s needs a capability at or below s, a positive record below t
            if mint_self.zcount(s) > 0 {
                let u = choose|u: P| #[trigger] po.le(u, s) && c0.caps[p].zcount(u) > 0;
                lemma_pos_caps_pos_records(c0, p, u);
                assert(po.le(u, t));
                assert(false);
            }
            if timestamps(mint_msg, c0.n).zcount(s) > 0 {
                lemma_timestamps_pos_ex(mint_msg, c0.n, s);
                let p2 = choose|p2: int| 0 <= p2 < c0.n && #[trigger] mint_msg.zcount((p2, s)) > 0;
                assert(minting_at(po, c0.caps[p], s));
                let u = choose|u: P| #[trigger] po.lt(u, s) && c0.caps[p].zcount(u) > 0;
                lemma_pos_caps_pos_records(c0, p, u);
                assert(po.le(u, t));
                assert(false);
            }
            lemma_timestamps_nonneg(mint_msg, c0.n, s);
        }
    }

    /// Isabelle `next'_preserves_RecordsVacantUpto`.
    pub proof fn lemma_next_preserves_records_vacant<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, t: P)
        requires
            po.wf(), c0.shape_ok(), inv_caps_nonneg(c0), inv_pool_nonneg(c0),
            records_vacant_upto(po, c0, t),
            next(po, c0, c1),
        ensures records_vacant_upto(po, c1, t),
    {
        if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self);
            lemma_performop_preserves_records_vacant(po, c0, c1, p, neg, mint_msg, mint_self, t);
        } else {
            assert forall|s: P| #[trigger] po.le(s, t) implies records(c1).zcount(s) == 0 by {
                lemma_records_unchanged(po, c0, c1, s);
            }
        }
    }

}

// =====================================================================
// Justification invariants (Exchange.thy: InvJustifiedII, InvJustifiedGII)
// and the exchange safety invariant (InvGlobVacantImpRecordsVacant)
// =====================================================================

use crate::protocol::Timely::justified::*;

verus! {

    /// Every suffix of every queue, plus the sender's unsent changes, is
    /// justified by the sender's capabilities.
    pub open spec fn inv_justified_ii<P>(po: PO<P>, c: EConfig<P>) -> bool {
        forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==>
            justified(po, c.caps[p], #[trigger] incoming_info(c, k, p, q))
    }

    /// Everything on its way to `q` is justified by the records.
    pub open spec fn inv_justified_gii<P>(po: PO<P>, c: EConfig<P>) -> bool {
        forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==>
            justified(po, records(c), #[trigger] global_incoming_info(c, k, p, q))
    }

    pub proof fn lemma_init_justified_ii<P>(po: PO<P>, c: EConfig<P>)
        requires init_config(c),
        ensures inv_justified_ii(po, c),
    {
        assert forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies
            justified(po, c.caps[p], #[trigger] incoming_info(c, k, p, q)) by {
            assert forall|t: P| #[trigger] incoming_info(c, k, p, q).zcount(t) <= 0 by {
                lemma_zcount_incoming_info(c, k, p, q, t);
                assert(c.msg[p][q].len() == 0);
                assert(drop_seq(c.msg[p][q], k) =~= Seq::<ZMset<P>>::empty());
            }
            lemma_justified_nonpos(po, c.caps[p], incoming_info(c, k, p, q));
        }
    }

    pub proof fn lemma_performop_preserves_justified_ii<P>(
        po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>,
    )
        requires
            po.wf(), c0.shape_ok(), inv_caps_nonneg(c0), inv_justified_ii(po, c0),
            next_performop(po, c0, c1, p, neg, mint_msg, mint_self),
        ensures inv_justified_ii(po, c1),
    {
        let ts = timestamps(mint_msg, c0.n);
        assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies
            justified(po, c1.caps[p2], #[trigger] incoming_info(c1, k, p2, q)) by {
            let m0 = incoming_info(c0, k, p2, q);
            let m1 = incoming_info(c1, k, p2, q);
            assert(justified(po, c0.caps[p2], m0));
            if p2 == p {
                // the counts: c1 = c0 + ms - ng, m1 = m0 + ts + ms - ng
                assert forall|x: P| #[trigger] c1.caps[p].zcount(x) == c0.caps[p].zcount(x) + mint_self.zcount(x) - neg.zcount(x) by {
                    lemma_zcount_sub(c0.caps[p].add(mint_self), neg, x);
                    lemma_zcount_add(c0.caps[p], mint_self, x);
                }
                assert forall|x: P| #[trigger] m1.zcount(x) == m0.zcount(x) + ts.zcount(x) + mint_self.zcount(x) - neg.zcount(x) by {
                    lemma_zcount_incoming_info(c0, k, p, q, x);
                    lemma_zcount_incoming_info(c1, k, p, q, x);
                    lemma_zcount_sub(c0.temp[p].add(ts).add(mint_self), neg, x);
                    lemma_zcount_add(c0.temp[p].add(ts), mint_self, x);
                    lemma_zcount_add(c0.temp[p], ts, x);
                }
                assert(performop_counts(c0.caps[p], c1.caps[p], m0, m1, neg, mint_self, ts));
                // the guards
                assert forall|x: P| #[trigger] ts.zcount(x) >= 0 by { lemma_timestamps_nonneg(mint_msg, c0.n, x); }
                assert forall|x: P| #[trigger] ts.zcount(x) > 0 implies minting_at(po, c0.caps[p], x) by {
                    lemma_timestamps_pos_ex(mint_msg, c0.n, x);
                    let p3 = choose|p3: int| 0 <= p3 < c0.n && #[trigger] mint_msg.zcount((p3, x)) > 0;
                }
                assert(c0.caps[p].nonneg());
                assert(performop_guards(po, c0.caps[p], neg, mint_self, ts));
                lemma_performop_preserves_justified(po, c0.caps[p], c1.caps[p], m0, m1, neg, mint_self, ts);
            } else {
                assert forall|x: P| #[trigger] m1.zcount(x) == m0.zcount(x) by {
                    lemma_zcount_incoming_info(c0, k, p2, q, x);
                    lemma_zcount_incoming_info(c1, k, p2, q, x);
                }
                lemma_justified_congr(po, c0.caps[p2], c1.caps[p2], m0, m1);
            }
        }
    }

    pub proof fn lemma_sendupd_preserves_justified_ii<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, tt: Set<P>)
        requires c0.shape_ok(), inv_justified_ii(po, c0), next_sendupd(po, c0, c1, p, tt),
        ensures inv_justified_ii(po, c1),
    {
        let gamma = restrict(c0.temp[p], tt);
        assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies
            justified(po, c1.caps[p2], #[trigger] incoming_info(c1, k, p2, q)) by {
            let m1 = incoming_info(c1, k, p2, q);
            if p2 == p {
                assert(c1.msg[p][q] == c0.msg[p][q].push(gamma));
                lemma_drop_seq_push(c0.msg[p][q], gamma, k);
                if k <= c0.msg[p][q].len() {
                    // the suffix gained gamma at its end and temp lost it: the same counts as before
                    let m0 = incoming_info(c0, k, p, q);
                    assert(justified(po, c0.caps[p], m0));
                    assert forall|x: P| #[trigger] m1.zcount(x) == m0.zcount(x) by {
                        lemma_zcount_incoming_info(c0, k, p, q, x);
                        lemma_zcount_incoming_info(c1, k, p, q, x);
                        lemma_sum_seq_push(drop_seq(c0.msg[p][q], k), gamma, x);
                        lemma_zcount_sub(c0.temp[p], gamma, x);
                    }
                    lemma_justified_congr(po, c0.caps[p], c1.caps[p], m0, m1);
                } else {
                    // beyond the queue only temp - gamma remains, justified by the action's guard
                    let rest = c0.temp[p].sub(gamma);
                    assert(justified(po, c0.caps[p], rest));
                    assert forall|x: P| #[trigger] m1.zcount(x) == rest.zcount(x) by {
                        lemma_zcount_incoming_info(c1, k, p, q, x);
                    }
                    lemma_justified_congr(po, c0.caps[p], c1.caps[p], rest, m1);
                }
            } else {
                let m0 = incoming_info(c0, k, p2, q);
                assert(justified(po, c0.caps[p2], m0));
                assert(c1.msg[p2] == c0.msg[p2]);
                assert forall|x: P| #[trigger] m1.zcount(x) == m0.zcount(x) by {
                    lemma_zcount_incoming_info(c0, k, p2, q, x);
                    lemma_zcount_incoming_info(c1, k, p2, q, x);
                }
                lemma_justified_congr(po, c0.caps[p2], c1.caps[p2], m0, m1);
            }
        }
    }

    pub proof fn lemma_recvupd_preserves_justified_ii<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, q: int)
        requires c0.shape_ok(), inv_justified_ii(po, c0), next_recvupd(c0, c1, p, q),
        ensures inv_justified_ii(po, c1),
    {
        assert forall|k: int, p2: int, q2: int| 0 <= p2 < c1.n && 0 <= q2 < c1.n implies
            justified(po, c1.caps[p2], #[trigger] incoming_info(c1, k, p2, q2)) by {
            let m1 = incoming_info(c1, k, p2, q2);
            if p2 == p && q2 == q {
                // the suffix from k of the shortened queue is the suffix from k + 1 of the old one
                let k1 = if k < 0 { 1int } else { k + 1 };
                let m0 = incoming_info(c0, k1, p, q);
                assert(justified(po, c0.caps[p], m0));
                assert(c1.msg[p][q] == c0.msg[p][q].drop_first());
                if k < 0 {
                    lemma_drop_seq_drop_first(c0.msg[p][q], 0);
                    assert(drop_seq(c1.msg[p][q], k) == c0.msg[p][q].drop_first());
                    assert(drop_seq(c1.msg[p][q], 0) == c0.msg[p][q].drop_first());
                } else {
                    lemma_drop_seq_drop_first(c0.msg[p][q], k);
                }
                assert forall|x: P| #[trigger] m1.zcount(x) == m0.zcount(x) by {
                    lemma_zcount_incoming_info(c0, k1, p, q, x);
                    lemma_zcount_incoming_info(c1, k, p, q, x);
                }
                lemma_justified_congr(po, c0.caps[p], c1.caps[p], m0, m1);
            } else {
                let m0 = incoming_info(c0, k, p2, q2);
                assert(justified(po, c0.caps[p2], m0));
                assert(c1.msg[p2][q2] == c0.msg[p2][q2]);
                assert forall|x: P| #[trigger] m1.zcount(x) == m0.zcount(x) by {
                    lemma_zcount_incoming_info(c0, k, p2, q2, x);
                    lemma_zcount_incoming_info(c1, k, p2, q2, x);
                }
                lemma_justified_congr(po, c0.caps[p2], c1.caps[p2], m0, m1);
            }
        }
    }

    pub proof fn lemma_recvcap_preserves_justified_ii<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, t0: P)
        requires c0.shape_ok(), inv_justified_ii(po, c0), next_recvcap(c0, c1, p, t0),
        ensures inv_justified_ii(po, c1),
    {
        assert forall|k: int, p2: int, q: int| 0 <= p2 < c1.n && 0 <= q < c1.n implies
            justified(po, c1.caps[p2], #[trigger] incoming_info(c1, k, p2, q)) by {
            let m0 = incoming_info(c0, k, p2, q);
            let m1 = incoming_info(c1, k, p2, q);
            assert(justified(po, c0.caps[p2], m0));
            assert forall|x: P| #[trigger] m1.zcount(x) == m0.zcount(x) by {
                lemma_zcount_incoming_info(c0, k, p2, q, x);
                lemma_zcount_incoming_info(c1, k, p2, q, x);
            }
            lemma_justified_congr(po, c0.caps[p2], c0.caps[p2], m0, m1);
            // p's capabilities only grow
            assert forall|x: P| #[trigger] c1.caps[p2].zcount(x) >= c0.caps[p2].zcount(x) by {
                if p2 == p {
                    lemma_zcount_add(c0.caps[p], ZMset::<P>::single(t0, 1), x);
                    lemma_zcount_single(t0, 1, x);
                }
            }
            lemma_justified_mono_caps(po, c0.caps[p2], c1.caps[p2], m1);
        }
    }

    pub proof fn lemma_next_preserves_justified_ii<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires po.wf(), c0.shape_ok(), inv_caps_nonneg(c0), inv_justified_ii(po, c0), next(po, c0, c1),
        ensures inv_justified_ii(po, c1),
    {
        if c1 == c0 {
        } else if exists|p: int, t: P| next_recvcap(c0, c1, p, t) {
            let (p, t) = choose|p: int, t: P| next_recvcap(c0, c1, p, t);
            lemma_recvcap_preserves_justified_ii(po, c0, c1, p, t);
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self);
            lemma_performop_preserves_justified_ii(po, c0, c1, p, neg, mint_msg, mint_self);
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt);
            lemma_sendupd_preserves_justified_ii(po, c0, c1, p, tt);
        } else {
            let (p, q) = choose|p: int, q: int| next_recvupd(c0, c1, p, q);
            lemma_recvupd_preserves_justified_ii(po, c0, c1, p, q);
        }
    }

    /// Isabelle `InvJustifiedII_implies_InvJustifiedGII`: sum the justifications over the senders.
    pub proof fn lemma_justified_ii_implies_gii<P>(po: PO<P>, c: EConfig<P>)
        requires po.wf(), c.shape_ok(), inv_caps_nonneg(c), inv_pool_nonneg(c), inv_justified_ii(po, c),
        ensures inv_justified_gii(po, c),
    {
        assert forall|k: int, p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies
            justified(po, records(c), #[trigger] global_incoming_info(c, k, p, q)) by {
            let cf = caps_fn(c);
            let mf = incoming_fn(c, k, p, q);
            assert forall|i: int| 0 <= i < c.n implies #[trigger] cf(i).nonneg() by {}
            assert forall|i: int| 0 <= i < c.n implies justified(po, #[trigger] cf(i), mf(i)) by {
                assert(justified(po, c.caps[i], incoming_info(c, if i == p { k } else { 0 }, i, q)));
            }
            lemma_justified_sum(po, cf, mf, c.n);
            // the records are the capabilities plus the (non-negative) pool
            assert forall|t: P| #[trigger] records(c).zcount(t) >= sum_range(cf, c.n).zcount(t) by {
                lemma_zcount_add(sum_range(cf, c.n), timestamps(c.data_msg, c.n), t);
                lemma_timestamps_nonneg(c.data_msg, c.n, t);
            }
            lemma_justified_mono_caps(po, sum_range(cf, c.n), records(c), global_incoming_info(c, k, p, q));
        }
    }

    // -----------------------------------------------------------------
    // The exchange safety invariant: what a worker sees vacant is vacant
    // -----------------------------------------------------------------

    pub open spec fn inv_glob_nonpos_imp_records_nonpos<P>(po: PO<P>, c: EConfig<P>) -> bool {
        forall|q: int, t: P| 0 <= q < c.n && #[trigger] nonpos_upto(po, c.glob[q], t) ==> nonpos_upto(po, records(c), t)
    }

    pub open spec fn inv_glob_vacant_imp_records_vacant<P>(po: PO<P>, c: EConfig<P>) -> bool {
        forall|q: int, t: P| 0 <= q < c.n && #[trigger] vacant_upto(po, c.glob[q], t) ==> vacant_upto(po, records(c), t)
    }

    /// Isabelle `invs_imp_InvGlobNonposImpRecordsNonpos`: a least positive
    /// record below `t` would have to be justified in what `q` has yet to
    /// receive, and each justification contradicts something.
    pub proof fn lemma_glob_nonpos_imp_records_nonpos<P>(po: PO<P>, c: EConfig<P>)
        requires po.wf(), c.shape_ok(), inv_justified_gii(po, c), inv_record_count(c), inv_records_nonneg(c),
        ensures inv_glob_nonpos_imp_records_nonpos(po, c),
    {
        assert forall|q: int, t: P| 0 <= q < c.n && #[trigger] nonpos_upto(po, c.glob[q], t) implies nonpos_upto(po, records(c), t) by {
            if !nonpos_upto(po, records(c), t) {
                let u = choose|u: P| #[trigger] po.le(u, t) && !(records(c).zcount(u) <= 0);
                lemma_min_pos_below(po, records(c), u);
                let u2 = choose|x: P| #[trigger] po.le(x, u) && least_pos(po, records(c), x);
                assert(po.le(u2, t));
                let gii = gii_at(c, q);
                assert(records(c).zcount(u2) == gii.zcount(u2) + c.glob[q].zcount(u2));
                assert(c.glob[q].zcount(u2) <= 0);
                assert(gii.zcount(u2) > 0);
                assert(justified(po, records(c), global_incoming_info(c, 0, q, q)));
                lemma_justified_strong(po, records(c), gii, u2);
                if supported_strong(po, gii, u2) {
                    let v = choose|v: P| #[trigger] po.lt(v, u2) && gii.zcount(v) < 0 && nonpos_upto(po, gii, v);
                    lemma_lt_le_trans(po, v, u2, t);
                    assert(po.le(v, t));
                    assert(records(c).zcount(v) == gii.zcount(v) + c.glob[q].zcount(v));
                    assert(c.glob[q].zcount(v) <= 0);
                    assert(records(c).zcount(v) < 0);
                    assert(false);
                } else if cap_below(po, records(c), u2) {
                    let v = choose|v: P| #[trigger] po.lt(v, u2) && records(c).zcount(v) > 0;
                    assert(false);
                } else {
                    assert(gii.zcount(u2) < records(c).zcount(u2));
                    assert(c.glob[q].zcount(u2) > 0);
                    assert(false);
                }
            }
        }
    }

    pub proof fn lemma_glob_vacant_imp_records_vacant<P>(po: PO<P>, c: EConfig<P>)
        requires po.wf(), c.shape_ok(), inv_justified_gii(po, c), inv_record_count(c), inv_records_nonneg(c),
        ensures inv_glob_vacant_imp_records_vacant(po, c),
    {
        lemma_glob_nonpos_imp_records_nonpos(po, c);
        assert forall|q: int, t: P| 0 <= q < c.n && #[trigger] vacant_upto(po, c.glob[q], t) implies vacant_upto(po, records(c), t) by {
            assert(nonpos_upto(po, c.glob[q], t));
            assert(nonpos_upto(po, records(c), t));
            assert forall|s: P| #[trigger] po.le(s, t) implies records(c).zcount(s) == 0 by {
                assert(records(c).zcount(s) <= 0);
                assert(records(c).zcount(s) >= 0);
            }
        }
    }

}

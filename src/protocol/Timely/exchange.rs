//! [D0] The exchange protocol (Exchange.thy, ITP 2021 section 4): the
//! distributed half of progress tracking, over an abstract partially ordered
//! type of pointstamps `P`. Workers are the ranks `0..n`.
//!
//! State: each worker's capabilities `caps`, its unsent progress changes
//! `temp`, its view `glob` of all pointstamps in the system; the FIFO queues
//! `msg[p][q]` of progress messages from `p` to `q`; and the pool `data_msg`
//! of capabilities carried by in-flight data messages, as (receiver,
//! pointstamp) pairs. `records` (what `glob` approximates) is the sum of all
//! capabilities and the pool's pointstamps.
//!
//! Invariants are stated by counts (`zcount`), never by multiset equality,
//! so no well-formedness side conditions travel with the configurations.
//! Proofs about sums bind the summand as a closure first (`let g = ...`)
//! because a trigger may not contain a lambda.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;

verus! {

    pub struct EConfig<P> {
        /// Number of workers; the workers are `0..n`.
        pub n: int,
        pub temp: Seq<ZMset<P>>,
        /// `msg[p][q]`: the progress messages in flight from `p` to `q`, oldest first.
        pub msg: Seq<Seq<Seq<ZMset<P>>>>,
        pub glob: Seq<ZMset<P>>,
        pub caps: Seq<ZMset<P>>,
        /// Capabilities carried by in-flight data messages: `(receiver, pointstamp)`.
        pub data_msg: ZMset<(int, P)>,
    }

    impl<P> EConfig<P> {
        pub open spec fn shape_ok(self) -> bool {
            &&& self.n > 0
            &&& self.temp.len() == self.n
            &&& self.msg.len() == self.n
            &&& forall|p: int| 0 <= p < self.n ==> #[trigger] self.msg[p].len() == self.n
            &&& self.glob.len() == self.n
            &&& self.caps.len() == self.n
        }
    }

    // -----------------------------------------------------------------
    // Derived quantities
    // -----------------------------------------------------------------

    /// The pointstamps the pool holds for receiver `p` (`{# t. (p, t) in M #}`).
    pub open spec fn slice<P>(m: ZMset<(int, P)>, p: int) -> ZMset<P> {
        ZMset::<P>::from_counts(
            m.support().filter(|x: (int, P)| x.0 == p).map_by(|x: (int, P)| x.1, |t: P| (p, t)),
            |t: P| m.zcount((p, t)),
        )
    }

    pub proof fn lemma_zcount_slice<P>(m: ZMset<(int, P)>, p: int, t: P)
        ensures slice(m, p).zcount(t) == m.zcount((p, t)),
    {
        let cands = m.support().filter(|x: (int, P)| x.0 == p).map_by(|x: (int, P)| x.1, |t: P| (p, t));
        lemma_zcount_from_counts(cands, |t: P| m.zcount((p, t)), t);
        m.support().filter(|x: (int, P)| x.0 == p).lemma_map_by_contains(|x: (int, P)| x.1, |t: P| (p, t), t);
        if m.zcount((p, t)) != 0 {
            lemma_zcount_in_dom(m, (p, t));
        }
    }

    /// The pointstamps of the pool, receivers forgotten (`timestamps`).
    pub open spec fn timestamps<P>(m: ZMset<(int, P)>, n: int) -> ZMset<P> {
        sum_range(|p: int| slice(m, p), n)
    }

    /// The count of pointstamp `t` in the pool, per receiver.
    pub open spec fn pool_counts<P>(m: ZMset<(int, P)>, t: P) -> spec_fn(int) -> int {
        |p: int| m.zcount((p, t))
    }

    pub proof fn lemma_zcount_timestamps<P>(m: ZMset<(int, P)>, n: int, t: P)
        ensures timestamps(m, n).zcount(t) == sum_int(pool_counts(m, t), n),
    {
        let f = |p: int| slice(m, p);
        let g = |p: int| f(p).zcount(t);
        let h = pool_counts(m, t);
        lemma_zcount_sum_range(f, n, t);
        assert forall|p: int| 0 <= p < n implies #[trigger] g(p) == h(p) by {
            lemma_zcount_slice(m, p, t);
        }
        lemma_sum_int_congr(g, h, n);
    }

    /// `timestamps` is additive in counts.
    pub proof fn lemma_timestamps_add<P>(a: ZMset<(int, P)>, b: ZMset<(int, P)>, n: int, t: P)
        ensures timestamps(a.add(b), n).zcount(t) == timestamps(a, n).zcount(t) + timestamps(b, n).zcount(t),
    {
        lemma_zcount_timestamps(a.add(b), n, t);
        lemma_zcount_timestamps(a, n, t);
        lemma_zcount_timestamps(b, n, t);
        let g = pool_counts(a.add(b), t);
        let ga = pool_counts(a, t);
        let gb = pool_counts(b, t);
        let h = |p: int| ga(p) + gb(p);
        assert forall|p: int| 0 <= p < n implies #[trigger] g(p) == h(p) by {
            lemma_zcount_add(a, b, (p, t));
        }
        lemma_sum_int_congr(g, h, n);
        lemma_sum_int_add(ga, gb, n);
    }

    pub proof fn lemma_timestamps_sub<P>(a: ZMset<(int, P)>, b: ZMset<(int, P)>, n: int, t: P)
        ensures timestamps(a.sub(b), n).zcount(t) == timestamps(a, n).zcount(t) - timestamps(b, n).zcount(t),
    {
        lemma_zcount_timestamps(a.sub(b), n, t);
        lemma_zcount_timestamps(a, n, t);
        lemma_zcount_timestamps(b, n, t);
        let g = pool_counts(a.sub(b), t);
        let ga = pool_counts(a, t);
        let gb = pool_counts(b, t);
        let gnb = |p: int| gb(p) * -1;
        let h = |p: int| ga(p) + gnb(p);
        assert forall|p: int| 0 <= p < n implies #[trigger] g(p) == h(p) by {
            lemma_zcount_sub(a, b, (p, t));
        }
        lemma_sum_int_congr(g, h, n);
        lemma_sum_int_add(ga, gnb, n);
        lemma_sum_int_neg(gb, n);
    }

    /// Each worker's capabilities, as the summand of `records`.
    pub open spec fn caps_fn<P>(c: EConfig<P>) -> spec_fn(int) -> ZMset<P> {
        |p: int| c.caps[p]
    }

    /// All pointstamps in the system: every worker's capabilities and the pool's.
    pub open spec fn records<P>(c: EConfig<P>) -> ZMset<P> {
        sum_range(caps_fn(c), c.n).add(timestamps(c.data_msg, c.n))
    }

    /// The count of pointstamp `t` in each worker's capabilities.
    pub open spec fn caps_counts<P>(c: EConfig<P>, t: P) -> spec_fn(int) -> int {
        |p: int| c.caps[p].zcount(t)
    }

    /// Isabelle `drop k`: the elements from position `k` on; empty beyond
    /// the end (vstd's `skip` is unspecified there), all of `s` for `k <= 0`.
    pub open spec fn drop_seq<P>(s: Seq<ZMset<P>>, k: int) -> Seq<ZMset<P>> {
        if k <= 0 { s } else if k < s.len() { s.skip(k) } else { Seq::<ZMset<P>>::empty() }
    }

    pub proof fn lemma_drop_seq_zero<P>(s: Seq<ZMset<P>>)
        ensures drop_seq(s, 0) == s,
    {
    }

    /// Dropping after a push: the push survives up to the old length, and nothing is left beyond it.
    pub proof fn lemma_drop_seq_push<P>(s: Seq<ZMset<P>>, x: ZMset<P>, k: int)
        ensures
            0 <= k <= s.len() ==> drop_seq(s.push(x), k) =~= drop_seq(s, k).push(x),
            k > s.len() ==> drop_seq(s.push(x), k) =~= Seq::<ZMset<P>>::empty(),
    {
    }

    /// Dropping `k` after dropping the head is dropping `k + 1`.
    pub proof fn lemma_drop_seq_drop_first<P>(s: Seq<ZMset<P>>, k: int)
        requires s.len() > 0, k >= 0,
        ensures drop_seq(s.drop_first(), k) =~= drop_seq(s, k + 1),
    {
    }

    /// What `q` has yet to learn from `p`: the messages from position `k` on, and `p`'s unsent changes.
    pub open spec fn incoming_info<P>(c: EConfig<P>, k: int, p: int, q: int) -> ZMset<P> {
        sum_seq(drop_seq(c.msg[p][q], k)).add(c.temp[p])
    }

    /// What `q` has yet to learn from everyone (`p`'s queue from position `k`, the others' whole queues).
    /// The summand of `global_incoming_info`, named so that proofs refer to the same closure term.
    pub open spec fn incoming_fn<P>(c: EConfig<P>, k: int, p: int, q: int) -> spec_fn(int) -> ZMset<P> {
        |p2: int| incoming_info(c, if p2 == p { k } else { 0 }, p2, q)
    }

    pub open spec fn global_incoming_info<P>(c: EConfig<P>, k: int, p: int, q: int) -> ZMset<P> {
        sum_range(incoming_fn(c, k, p, q), c.n)
    }

    pub open spec fn gii_at<P>(c: EConfig<P>, q: int) -> ZMset<P> {
        global_incoming_info(c, 0, q, q)
    }

    /// The count of pointstamp `t` in what `q` has yet to learn from each worker.
    pub open spec fn incoming_counts<P>(c: EConfig<P>, q: int, t: P) -> spec_fn(int) -> int {
        |p: int| incoming_info(c, 0, p, q).zcount(t)
    }

    // -----------------------------------------------------------------
    // Initial configuration and the five actions
    // -----------------------------------------------------------------

    pub open spec fn init_config<P>(c: EConfig<P>) -> bool {
        &&& c.shape_ok()
        &&& forall|p: int, t: P| 0 <= p < c.n ==> #[trigger] c.temp[p].zcount(t) == 0
        &&& forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==> #[trigger] c.msg[p][q].len() == 0
        &&& forall|p: int, t: P| 0 <= p < c.n ==> #[trigger] c.caps[p].zcount(t) >= 0
        &&& forall|p: int, t: P| 0 <= p < c.n ==> #[trigger] c.glob[p].zcount(t) == records(c).zcount(t)
        &&& forall|x: (int, P)| #[trigger] c.data_msg.zcount(x) == 0
    }

    /// Worker `p` receives a data message carrying pointstamp `t`: the
    /// capability moves from the pool to `p`.
    pub open spec fn next_recvcap<P>(c0: EConfig<P>, c1: EConfig<P>, p: int, t: P) -> bool {
        &&& 0 <= p < c0.n
        &&& c0.data_msg.zcount((p, t)) > 0
        &&& c1 == (EConfig {
            caps: c0.caps.update(p, c0.caps[p].add(ZMset::<P>::single(t, 1))),
            data_msg: c0.data_msg.sub(ZMset::<(int, P)>::single((p, t), 1)),
            ..c0
        })
    }

    /// Worker `p` performs an operation: drops capabilities `neg` (which it
    /// holds), mints capabilities `mint_self` for itself (at or above held
    /// ones) and sends data messages `mint_msg` (minting strictly above held
    /// ones, into the pool). It records the whole change in `temp`.
    pub open spec fn next_performop<P>(
        po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>,
    ) -> bool {
        &&& 0 <= p < c0.n
        &&& neg.nonneg()
        &&& mint_msg.nonneg()
        &&& mint_self.nonneg()
        // the receivers named are workers
        &&& forall|x: (int, P)| #[trigger] mint_msg.zcount(x) > 0 ==> 0 <= x.0 < c0.n
        // (Isabelle also requires the change to be non-empty; dropped 2026-10-04, D4: the code
        // logs a `PerformOp` for a child that reported nothing, and the proofs never use the guard)
        // only held capabilities may be dropped
        &&& forall|t: P| #[trigger] neg.zcount(t) <= c0.caps[p].zcount(t)
        &&& minting_self(po, c0.caps[p], mint_self)
        &&& forall|x: (int, P)| #[trigger] mint_msg.zcount(x) > 0 ==> minting_at(po, c0.caps[p], x.1)
        &&& c1 == (EConfig {
            caps: c0.caps.update(p, c0.caps[p].add(mint_self).sub(neg)),
            data_msg: c0.data_msg.add(mint_msg),
            temp: c0.temp.update(p, c0.temp[p].add(timestamps(mint_msg, c0.n)).add(mint_self).sub(neg)),
            ..c0
        })
    }

    /// The part of `m` at the pointstamps in `tt`.
    pub open spec fn restrict<P>(m: ZMset<P>, tt: Set<P>) -> ZMset<P> {
        ZMset::<P>::from_counts(m.support(), |t: P| if tt.contains(t) { m.zcount(t) } else { 0 })
    }

    pub proof fn lemma_zcount_restrict<P>(m: ZMset<P>, tt: Set<P>, t: P)
        ensures restrict(m, tt).zcount(t) == if tt.contains(t) { m.zcount(t) } else { 0 },
    {
        lemma_zcount_from_counts(m.support(), |t: P| if tt.contains(t) { m.zcount(t) } else { 0 }, t);
        if m.zcount(t) != 0 { lemma_zcount_in_dom(m, t); }
    }

    /// Worker `p` broadcasts the changes at the pointstamps `tt`: the rest
    /// of its unsent changes must stay justified by its capabilities.
    pub open spec fn next_sendupd<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, tt: Set<P>) -> bool {
        let gamma = restrict(c0.temp[p], tt);
        &&& 0 <= p < c0.n
        // (Isabelle also requires `gamma` to be non-empty; dropped 2026-10-04, D4: the code can send an
        // empty batch (finding D3-1: `is_empty` is one-sided), and the proofs never use the guard)
        &&& justified(po, c0.caps[p], c0.temp[p].sub(gamma))
        &&& c1 == (EConfig {
            msg: c0.msg.update(p, Seq::new(c0.n as nat, |q: int| c0.msg[p][q].push(gamma))),
            temp: c0.temp.update(p, c0.temp[p].sub(gamma)),
            ..c0
        })
    }

    /// Worker `q` receives the oldest progress message from `p` and adds it to its view.
    pub open spec fn next_recvupd<P>(c0: EConfig<P>, c1: EConfig<P>, p: int, q: int) -> bool {
        &&& 0 <= p < c0.n
        &&& 0 <= q < c0.n
        &&& c0.msg[p][q].len() > 0
        &&& c1 == (EConfig {
            msg: c0.msg.update(p, c0.msg[p].update(q, c0.msg[p][q].drop_first())),
            glob: c0.glob.update(q, c0.glob[q].add(c0.msg[p][q][0])),
            ..c0
        })
    }

    pub open spec fn next<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>) -> bool {
        ||| c1 == c0
        ||| exists|p: int, t: P| next_recvcap(c0, c1, p, t)
        ||| exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self)
        ||| exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt)
        ||| exists|p: int, q: int| next_recvupd(c0, c1, p, q)
    }

    // -----------------------------------------------------------------
    // InvRecordCount: records == glob(q) + everything still coming to q
    // -----------------------------------------------------------------

    pub open spec fn inv_record_count<P>(c: EConfig<P>) -> bool {
        forall|q: int, t: P| 0 <= q < c.n ==>
            records(c).zcount(t) == gii_at(c, q).zcount(t) + #[trigger] c.glob[q].zcount(t)
    }

    /// Every action keeps the shape.
    pub proof fn lemma_next_shape<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires c0.shape_ok(), next(po, c0, c1),
        ensures c1.shape_ok(),
    {
        if c1 == c0 {
        } else if exists|p: int, t: P| next_recvcap(c0, c1, p, t) {
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self) {
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt);
            assert forall|p2: int| 0 <= p2 < c1.n implies #[trigger] c1.msg[p2].len() == c1.n by {
                if p2 == p {
                } else {
                    assert(c1.msg[p2] == c0.msg[p2]);
                }
            }
        } else {
            let (p, q) = choose|p: int, q: int| next_recvupd(c0, c1, p, q);
            assert forall|p2: int| 0 <= p2 < c1.n implies #[trigger] c1.msg[p2].len() == c1.n by {
                if p2 == p {
                } else {
                    assert(c1.msg[p2] == c0.msg[p2]);
                }
            }
        }
    }

    /// The count of `records` as the sum of the workers' capability counts plus the pool's.
    pub proof fn lemma_zcount_records<P>(c: EConfig<P>, t: P)
        ensures records(c).zcount(t) == sum_int(caps_counts(c, t), c.n) + timestamps(c.data_msg, c.n).zcount(t),
    {
        let f = caps_fn(c);
        let g = |p: int| f(p).zcount(t);
        let h = caps_counts(c, t);
        lemma_zcount_add(sum_range(f, c.n), timestamps(c.data_msg, c.n), t);
        lemma_zcount_sum_range(f, c.n, t);
        assert forall|p: int| 0 <= p < c.n implies #[trigger] g(p) == h(p) by {}
        lemma_sum_int_congr(g, h, c.n);
    }

    /// The count of `gii_at` as the sum of the workers' incoming-info counts.
    pub proof fn lemma_zcount_gii_at<P>(c: EConfig<P>, q: int, t: P)
        ensures gii_at(c, q).zcount(t) == sum_int(incoming_counts(c, q, t), c.n),
    {
        let f = incoming_fn(c, 0, q, q);
        let g = |p2: int| f(p2).zcount(t);
        let h = incoming_counts(c, q, t);
        lemma_zcount_sum_range(f, c.n, t);
        assert forall|p2: int| 0 <= p2 < c.n implies #[trigger] g(p2) == h(p2) by {}
        lemma_sum_int_congr(g, h, c.n);
    }

    pub proof fn lemma_zcount_incoming_info<P>(c: EConfig<P>, k: int, p: int, q: int, t: P)
        ensures incoming_info(c, k, p, q).zcount(t) == sum_seq(drop_seq(c.msg[p][q], k)).zcount(t) + c.temp[p].zcount(t),
    {
        lemma_zcount_add(sum_seq(drop_seq(c.msg[p][q], k)), c.temp[p], t);
    }

    pub proof fn lemma_init_record_count<P>(c: EConfig<P>)
        requires init_config(c),
        ensures inv_record_count(c),
    {
        assert forall|q: int, t: P| 0 <= q < c.n implies
            records(c).zcount(t) == gii_at(c, q).zcount(t) + #[trigger] c.glob[q].zcount(t) by {
            // every incoming-info count is 0: empty queues and empty temps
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
    }

    /// The change a `PerformOp` records at pointstamp `t`.
    pub open spec fn performop_delta<P>(neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>, n: int, t: P) -> int {
        timestamps(mint_msg, n).zcount(t) + mint_self.zcount(t) - neg.zcount(t)
    }

    /// [D7] A `PerformOp`'s effect on the counts at `t`: the records and every worker's incoming
    /// information change by the recorded change; the views do not.
    pub proof fn lemma_performop_counts<P>(
        po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>, q: int, t: P,
    )
        requires c0.shape_ok(), 0 <= q < c0.n, next_performop(po, c0, c1, p, neg, mint_msg, mint_self),
        ensures
            records(c1).zcount(t) == records(c0).zcount(t) + performop_delta(neg, mint_msg, mint_self, c0.n, t),
            gii_at(c1, q).zcount(t) == gii_at(c0, q).zcount(t) + performop_delta(neg, mint_msg, mint_self, c0.n, t),
            c1.glob == c0.glob,
    {
            // the change d at pointstamp t
            let dc = mint_self.zcount(t) - neg.zcount(t);
            let d = timestamps(mint_msg, c0.n).zcount(t) + dc;
            // records: the capabilities at p change by dc, the pool by timestamps(mint_msg)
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
            assert(records(c1).zcount(t) == records(c0).zcount(t) + d);
            // incoming info: only p's temp changes, by d
            lemma_zcount_gii_at(c0, q, t);
            lemma_zcount_gii_at(c1, q, t);
            let h0 = incoming_counts(c0, q, t);
            let h1 = incoming_counts(c1, q, t);
            assert(c1.temp[p].zcount(t) == c0.temp[p].zcount(t) + d) by {
                lemma_zcount_sub(c0.temp[p].add(timestamps(mint_msg, c0.n)).add(mint_self), neg, t);
                lemma_zcount_add(c0.temp[p].add(timestamps(mint_msg, c0.n)), mint_self, t);
                lemma_zcount_add(c0.temp[p], timestamps(mint_msg, c0.n), t);
            }
            assert forall|p2: int| 0 <= p2 < c0.n && p2 != p implies #[trigger] h1(p2) == h0(p2) by {
                lemma_zcount_incoming_info(c0, 0, p2, q, t);
                lemma_zcount_incoming_info(c1, 0, p2, q, t);
            }
            assert(h1(p) == h0(p) + d) by {
                lemma_zcount_incoming_info(c0, 0, p, q, t);
                lemma_zcount_incoming_info(c1, 0, p, q, t);
            }
            lemma_sum_int_pick_changed(h0, h1, c0.n, p, d);
    }

    pub proof fn lemma_performop_preserves_record_count<P>(
        po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int,
        neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>,
    )
        requires c0.shape_ok(), inv_record_count(c0), next_performop(po, c0, c1, p, neg, mint_msg, mint_self),
        ensures inv_record_count(c1),
    {
        assert forall|q: int, t: P| 0 <= q < c1.n implies
            records(c1).zcount(t) == gii_at(c1, q).zcount(t) + #[trigger] c1.glob[q].zcount(t) by {
            lemma_performop_counts(po, c0, c1, p, neg, mint_msg, mint_self, q, t);
        }
    }

    /// [D7] A `RecvUpd`'s effect on the counts at `t`: the records are unchanged, the receiver's
    /// incoming information loses the message, its view gains it.
    pub proof fn lemma_recvupd_counts<P>(c0: EConfig<P>, c1: EConfig<P>, p: int, q: int, q2: int, t: P)
        requires c0.shape_ok(), 0 <= q2 < c0.n, next_recvupd(c0, c1, p, q),
        ensures
            records(c1).zcount(t) == records(c0).zcount(t),
            gii_at(c1, q2).zcount(t) == gii_at(c0, q2).zcount(t) - (if q2 == q { c0.msg[p][q][0].zcount(t) } else { 0 }),
            c1.glob[q] == c0.glob[q].add(c0.msg[p][q][0]),
            q2 != q ==> c1.glob[q2] == c0.glob[q2],
    {
        let m = c0.msg[p][q][0];
            // records unchanged
            lemma_zcount_records(c0, t);
            lemma_zcount_records(c1, t);
            let g0 = caps_counts(c0, t);
            let g1 = caps_counts(c1, t);
            assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] g0(p2) == g1(p2) by {}
            lemma_sum_int_congr(g0, g1, c0.n);
            lemma_zcount_gii_at(c0, q2, t);
            lemma_zcount_gii_at(c1, q2, t);
            let h0 = incoming_counts(c0, q2, t);
            let h1 = incoming_counts(c1, q2, t);
            if q2 == q {
                // p's queue to q loses its head m; q's view gains m
                assert forall|p2: int| 0 <= p2 < c0.n && p2 != p implies #[trigger] h1(p2) == h0(p2) by {
                    assert(c1.msg[p2] == c0.msg[p2]);
                    lemma_zcount_incoming_info(c0, 0, p2, q2, t);
                    lemma_zcount_incoming_info(c1, 0, p2, q2, t);
                }
                assert(h1(p) == h0(p) + (-m.zcount(t))) by {
                    lemma_zcount_incoming_info(c0, 0, p, q, t);
                    lemma_zcount_incoming_info(c1, 0, p, q, t);
                    lemma_drop_seq_zero(c0.msg[p][q]);
                    lemma_drop_seq_zero(c1.msg[p][q]);
                    lemma_sum_seq_head_tail(c0.msg[p][q], t);
                }
                lemma_sum_int_pick_changed(h0, h1, c0.n, p, -m.zcount(t));
            } else {
                // nothing addressed to q2 changed
                assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] h0(p2) == h1(p2) by {
                    assert(c1.msg[p2][q2] == c0.msg[p2][q2]);
                    lemma_zcount_incoming_info(c0, 0, p2, q2, t);
                    lemma_zcount_incoming_info(c1, 0, p2, q2, t);
                }
                lemma_sum_int_congr(h0, h1, c0.n);
                assert(c1.glob[q2] == c0.glob[q2]);
            }
    }

    pub proof fn lemma_recvupd_preserves_record_count<P>(c0: EConfig<P>, c1: EConfig<P>, p: int, q: int)
        requires c0.shape_ok(), inv_record_count(c0), next_recvupd(c0, c1, p, q),
        ensures inv_record_count(c1),
    {
        let m = c0.msg[p][q][0];
        assert forall|q2: int, t: P| 0 <= q2 < c1.n implies
            records(c1).zcount(t) == gii_at(c1, q2).zcount(t) + #[trigger] c1.glob[q2].zcount(t) by {
            lemma_recvupd_counts(c0, c1, p, q, q2, t);
            if q2 == q { lemma_zcount_add(c0.glob[q], m, t); }
        }
    }

    /// [D7] A `SendUpd` leaves the counts at `t` as they are: what leaves `p`'s unsent changes
    /// enters every queue from `p`.
    pub proof fn lemma_sendupd_counts<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, tt: Set<P>, q: int, t: P)
        requires c0.shape_ok(), 0 <= q < c0.n, next_sendupd(po, c0, c1, p, tt),
        ensures
            records(c1).zcount(t) == records(c0).zcount(t),
            gii_at(c1, q).zcount(t) == gii_at(c0, q).zcount(t),
            c1.glob == c0.glob,
    {
        let gamma = restrict(c0.temp[p], tt);
            lemma_zcount_records(c0, t);
            lemma_zcount_records(c1, t);
            let g0 = caps_counts(c0, t);
            let g1 = caps_counts(c1, t);
            assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] g0(p2) == g1(p2) by {}
            lemma_sum_int_congr(g0, g1, c0.n);
            lemma_zcount_gii_at(c0, q, t);
            lemma_zcount_gii_at(c1, q, t);
            let h0 = incoming_counts(c0, q, t);
            let h1 = incoming_counts(c1, q, t);
            // p's queue to q gains gamma at the end and p's temp loses gamma: p's incoming info is unchanged
            assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] h0(p2) == h1(p2) by {
                lemma_zcount_incoming_info(c0, 0, p2, q, t);
                lemma_zcount_incoming_info(c1, 0, p2, q, t);
                if p2 == p {
                    assert(c1.msg[p][q] == c0.msg[p][q].push(gamma));
                    lemma_drop_seq_zero(c0.msg[p][q]);
                    lemma_drop_seq_zero(c1.msg[p][q]);
                    lemma_sum_seq_push(c0.msg[p][q], gamma, t);
                    lemma_zcount_sub(c0.temp[p], gamma, t);
                } else {
                    assert(c1.msg[p2] == c0.msg[p2]);
                }
            }
            lemma_sum_int_congr(h0, h1, c0.n);
            assert(c1.glob[q] == c0.glob[q]);
    }

    pub proof fn lemma_sendupd_preserves_record_count<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>, p: int, tt: Set<P>)
        requires c0.shape_ok(), inv_record_count(c0), next_sendupd(po, c0, c1, p, tt),
        ensures inv_record_count(c1),
    {
        assert forall|q: int, t: P| 0 <= q < c1.n implies
            records(c1).zcount(t) == gii_at(c1, q).zcount(t) + #[trigger] c1.glob[q].zcount(t) by {
            lemma_sendupd_counts(po, c0, c1, p, tt, q, t);
        }
    }

    /// [D7] A `RecvCap` leaves the counts at `t` as they are: the capability moves from the pool
    /// to the worker.
    pub proof fn lemma_recvcap_counts<P>(c0: EConfig<P>, c1: EConfig<P>, p: int, t0: P, q: int, t: P)
        requires c0.shape_ok(), 0 <= q < c0.n, next_recvcap(c0, c1, p, t0),
        ensures
            records(c1).zcount(t) == records(c0).zcount(t),
            gii_at(c1, q).zcount(t) == gii_at(c0, q).zcount(t),
            c1.glob == c0.glob,
    {
        let one = ZMset::<(int, P)>::single((p, t0), 1);
            lemma_zcount_records(c0, t);
            lemma_zcount_records(c1, t);
            // the capability moves from the pool to p: records unchanged
            let e = if t == t0 { 1int } else { 0int };
            let g0 = caps_counts(c0, t);
            let g1 = caps_counts(c1, t);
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
            // incoming info and glob unchanged
            lemma_zcount_gii_at(c0, q, t);
            lemma_zcount_gii_at(c1, q, t);
            let h0 = incoming_counts(c0, q, t);
            let h1 = incoming_counts(c1, q, t);
            assert forall|p2: int| 0 <= p2 < c0.n implies #[trigger] h0(p2) == h1(p2) by {
                lemma_zcount_incoming_info(c0, 0, p2, q, t);
                lemma_zcount_incoming_info(c1, 0, p2, q, t);
            }
            lemma_sum_int_congr(h0, h1, c0.n);
            assert(c1.glob[q] == c0.glob[q]);
    }

    pub proof fn lemma_recvcap_preserves_record_count<P>(c0: EConfig<P>, c1: EConfig<P>, p: int, t0: P)
        requires c0.shape_ok(), inv_record_count(c0), next_recvcap(c0, c1, p, t0),
        ensures inv_record_count(c1),
    {
        assert forall|q: int, t: P| 0 <= q < c1.n implies
            records(c1).zcount(t) == gii_at(c1, q).zcount(t) + #[trigger] c1.glob[q].zcount(t) by {
            lemma_recvcap_counts(c0, c1, p, t0, q, t);
        }
    }

    /// `InvRecordCount` is inductive (Isabelle `next_preserves_InvRecordCount`).
    pub proof fn lemma_next_preserves_record_count<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires c0.shape_ok(), inv_record_count(c0), next(po, c0, c1),
        ensures inv_record_count(c1),
    {
        if c1 == c0 {
        } else if exists|p: int, t: P| next_recvcap(c0, c1, p, t) {
            let (p, t) = choose|p: int, t: P| next_recvcap(c0, c1, p, t);
            lemma_recvcap_preserves_record_count(c0, c1, p, t);
        } else if exists|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self) {
            let (p, neg, mint_msg, mint_self) = choose|p: int, neg: ZMset<P>, mint_msg: ZMset<(int, P)>, mint_self: ZMset<P>|
                next_performop(po, c0, c1, p, neg, mint_msg, mint_self);
            lemma_performop_preserves_record_count(po, c0, c1, p, neg, mint_msg, mint_self);
        } else if exists|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt) {
            let (p, tt) = choose|p: int, tt: Set<P>| next_sendupd(po, c0, c1, p, tt);
            lemma_sendupd_preserves_record_count(po, c0, c1, p, tt);
        } else {
            let (p, q) = choose|p: int, q: int| next_recvupd(c0, c1, p, q);
            lemma_recvupd_preserves_record_count(c0, c1, p, q);
        }
    }

}

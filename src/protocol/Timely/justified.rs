//! [D0] Facts about `justified` (Exchange.thy "Facts about justified'ness"
//! and `next_performop'_preserves_justified`), protocol-independent: over a
//! partial order `po`, capabilities `c` and changes `m` as signed multisets.
//! Everything is stated by counts, so the exchange invariants instantiate
//! these lemmas with count equations rather than with multiset equalities.
//!
//! The two tools: the strong form of a justification (the supporting
//! negative entry can be taken with nothing non-zero below it,
//! `lemma_justified_strong`), and the introduction rule that only asks for
//! the least positive entries (`lemma_justified_leastI`). Both come from
//! the foundation lemma on finite sets.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;

verus! {

    /// Supported by a negative entry below which nothing is positive.
    pub open spec fn supported_strong<T>(po: PO<T>, a: ZMset<T>, t: T) -> bool {
        exists|s: T| #[trigger] po.lt(s, t) && a.zcount(s) < 0 && nonpos_upto(po, a, s)
    }

    pub open spec fn cap_below<T>(po: PO<T>, c: ZMset<T>, t: T) -> bool {
        exists|s: T| #[trigger] po.lt(s, t) && c.zcount(s) > 0
    }

    /// `t` is a least positive entry of `a`.
    pub open spec fn least_pos<T>(po: PO<T>, a: ZMset<T>, t: T) -> bool {
        a.zcount(t) > 0 && forall|s: T| #[trigger] po.lt(s, t) ==> a.zcount(s) <= 0
    }

    // -----------------------------------------------------------------
    // Minimal entries below a given one
    // -----------------------------------------------------------------

    /// Below a positive entry there is a least positive entry.
    pub proof fn lemma_min_pos_below<T>(po: PO<T>, a: ZMset<T>, t: T)
        requires po.wf(), a.zcount(t) > 0,
        ensures exists|x: T| #[trigger] po.le(x, t) && least_pos(po, a, x),
    {
        let s = a.support().filter(|x: T| a.zcount(x) > 0 && po.le(x, t));
        lemma_zcount_in_dom(a, t);
        assert(s.contains(t));
        lemma_exists_foundation(po, s, t);
        let x = choose|x: T| #[trigger] minimal_in(po, s, x) && po.le(x, t);
        assert forall|y: T| #[trigger] po.lt(y, x) implies a.zcount(y) <= 0 by {
            if a.zcount(y) > 0 {
                lemma_zcount_in_dom(a, y);
                lemma_lt_le_trans(po, y, x, t);
                assert(s.contains(y));
            }
        }
        assert(least_pos(po, a, x));
    }

    /// Below a non-zero entry there is a non-zero entry with nothing non-zero below it.
    pub proof fn lemma_min_nonzero_below<T>(po: PO<T>, a: ZMset<T>, t: T)
        requires po.wf(), a.zcount(t) != 0,
        ensures exists|x: T| #[trigger] po.le(x, t) && a.zcount(x) != 0 && (forall|y: T| #[trigger] po.lt(y, x) ==> a.zcount(y) == 0),
    {
        let s = a.support().filter(|x: T| a.zcount(x) != 0 && po.le(x, t));
        lemma_zcount_in_dom(a, t);
        assert(s.contains(t));
        lemma_exists_foundation(po, s, t);
        let x = choose|x: T| #[trigger] minimal_in(po, s, x) && po.le(x, t);
        assert forall|y: T| #[trigger] po.lt(y, x) implies a.zcount(y) == 0 by {
            if a.zcount(y) != 0 {
                lemma_zcount_in_dom(a, y);
                lemma_lt_le_trans(po, y, x, t);
                assert(s.contains(y));
            }
        }
        assert(po.le(x, t) && a.zcount(x) != 0 && (forall|y: T| #[trigger] po.lt(y, x) ==> a.zcount(y) == 0));
    }

    // -----------------------------------------------------------------
    // The strong form and the introduction rule
    // -----------------------------------------------------------------

    /// Isabelle `justified_alt`: a positive entry of a justified `m` is
    /// strongly supported, or has a capability strictly below, or is
    /// outnumbered by the capabilities at the same pointstamp.
    pub proof fn lemma_justified_strong<T>(po: PO<T>, c: ZMset<T>, m: ZMset<T>, t: T)
        requires po.wf(), justified(po, c, m), m.zcount(t) > 0,
        ensures supported_strong(po, m, t) || cap_below(po, c, t) || m.zcount(t) < c.zcount(t),
    {
        lemma_min_nonzero_below(po, m, t);
        let x = choose|x: T| #[trigger] po.le(x, t) && m.zcount(x) != 0 && (forall|y: T| #[trigger] po.lt(y, x) ==> m.zcount(y) == 0);
        if m.zcount(x) < 0 {
            // x is a strong support of t
            assert(x != t);
            assert(po.lt(x, t));
            assert forall|y: T| #[trigger] po.le(y, x) implies m.zcount(y) <= 0 by {
                if y != x { assert(po.lt(y, x)); }
            }
            assert(nonpos_upto(po, m, x));
            assert(supported_strong(po, m, t));
        } else {
            // x is positive: its own justification lifts to t
            assert(m.zcount(x) > 0);
            if supported(po, m, x) {
                let y = choose|y: T| #[trigger] po.lt(y, x) && m.zcount(y) < 0;
                assert(m.zcount(y) == 0);
                assert(false);
            } else if exists|s: T| #[trigger] po.lt(s, x) && c.zcount(s) > 0 {
                let s = choose|s: T| #[trigger] po.lt(s, x) && c.zcount(s) > 0;
                lemma_lt_le_trans(po, s, x, t);
                assert(cap_below(po, c, t));
            } else {
                assert(m.zcount(x) < c.zcount(x));
                if x == t {
                } else {
                    assert(po.lt(x, t));
                    assert(cap_below(po, c, t));
                }
            }
        }
    }

    /// Isabelle `justified_leastI`: it suffices to justify the least positive entries.
    pub proof fn lemma_justified_leastI<T>(po: PO<T>, c: ZMset<T>, m: ZMset<T>)
        requires
            po.wf(),
            forall|t: T| #[trigger] least_pos(po, m, t) ==> supported(po, m, t) || cap_below(po, c, t) || m.zcount(t) < c.zcount(t),
        ensures justified(po, c, m),
    {
        assert forall|t: T| #[trigger] m.zcount(t) > 0 implies
            supported(po, m, t) || (exists|s: T| #[trigger] po.lt(s, t) && c.zcount(s) > 0) || m.zcount(t) < c.zcount(t) by {
            lemma_min_pos_below(po, m, t);
            let x = choose|x: T| #[trigger] po.le(x, t) && least_pos(po, m, x);
            if supported(po, m, x) {
                let s = choose|s: T| #[trigger] po.lt(s, x) && m.zcount(s) < 0;
                lemma_lt_le_trans(po, s, x, t);
                assert(supported(po, m, t));
            } else if cap_below(po, c, x) {
                let s = choose|s: T| #[trigger] po.lt(s, x) && c.zcount(s) > 0;
                lemma_lt_le_trans(po, s, x, t);
            } else {
                assert(m.zcount(x) < c.zcount(x));
                if x == t {
                } else {
                    assert(po.lt(x, t));
                }
            }
        }
    }

    // -----------------------------------------------------------------
    // Congruence, monotonicity, emptiness
    // -----------------------------------------------------------------

    /// `justified` depends on its arguments only through their counts.
    pub proof fn lemma_justified_congr<T>(po: PO<T>, c: ZMset<T>, c2: ZMset<T>, m: ZMset<T>, m2: ZMset<T>)
        requires
            justified(po, c, m),
            forall|t: T| #[trigger] c2.zcount(t) == c.zcount(t),
            forall|t: T| #[trigger] m2.zcount(t) == m.zcount(t),
        ensures justified(po, c2, m2),
    {
        assert forall|t: T| #[trigger] m2.zcount(t) > 0 implies
            supported(po, m2, t) || (exists|s: T| #[trigger] po.lt(s, t) && c2.zcount(s) > 0) || m2.zcount(t) < c2.zcount(t) by {
            assert(m.zcount(t) > 0);
            if supported(po, m, t) {
                let s = choose|s: T| #[trigger] po.lt(s, t) && m.zcount(s) < 0;
                assert(m2.zcount(s) < 0);
            } else if exists|s: T| #[trigger] po.lt(s, t) && c.zcount(s) > 0 {
                let s = choose|s: T| #[trigger] po.lt(s, t) && c.zcount(s) > 0;
                assert(c2.zcount(s) > 0);
            }
        }
    }

    /// Isabelle `justified_add_records`: more capabilities keep a justification.
    pub proof fn lemma_justified_mono_caps<T>(po: PO<T>, c: ZMset<T>, c2: ZMset<T>, m: ZMset<T>)
        requires justified(po, c, m), forall|t: T| #[trigger] c2.zcount(t) >= c.zcount(t),
        ensures justified(po, c2, m),
    {
        assert forall|t: T| #[trigger] m.zcount(t) > 0 implies
            supported(po, m, t) || (exists|s: T| #[trigger] po.lt(s, t) && c2.zcount(s) > 0) || m.zcount(t) < c2.zcount(t) by {
            if supported(po, m, t) {
            } else if exists|s: T| #[trigger] po.lt(s, t) && c.zcount(s) > 0 {
                let s = choose|s: T| #[trigger] po.lt(s, t) && c.zcount(s) > 0;
                assert(c2.zcount(s) > 0);
            }
        }
    }

    /// A change with no positive entry is justified by anything.
    pub proof fn lemma_justified_nonpos<T>(po: PO<T>, c: ZMset<T>, m: ZMset<T>)
        requires forall|t: T| #[trigger] m.zcount(t) <= 0,
        ensures justified(po, c, m),
    {
    }

    // -----------------------------------------------------------------
    // Sums (Isabelle `justified_sum`, by a least positive entry rather
    // than by induction on the index set)
    // -----------------------------------------------------------------

    /// The union of the supports of `f(0) .. f(n-1)`.
    pub open spec fn supports_union<T>(f: spec_fn(int) -> ZMset<T>, n: int) -> Set<T>
        decreases n,
    {
        if n <= 0 { Set::<T>::empty() } else { supports_union(f, n - 1).union(f(n - 1).support()) }
    }

    pub proof fn lemma_supports_union_contains<T>(f: spec_fn(int) -> ZMset<T>, n: int, i: int, x: T)
        requires 0 <= i < n, f(i).zcount(x) != 0,
        ensures supports_union(f, n).contains(x),
        decreases n,
    {
        if i == n - 1 {
            lemma_zcount_in_dom(f(i), x);
        } else {
            lemma_supports_union_contains(f, n - 1, i, x);
        }
    }

    /// Justifications of a family of changes by a family of non-negative
    /// capabilities add up.
    pub proof fn lemma_justified_sum<T>(po: PO<T>, cf: spec_fn(int) -> ZMset<T>, mf: spec_fn(int) -> ZMset<T>, n: int)
        requires
            po.wf(),
            forall|i: int| 0 <= i < n ==> #[trigger] cf(i).nonneg(),
            forall|i: int| 0 <= i < n ==> justified(po, #[trigger] cf(i), mf(i)),
        ensures justified(po, sum_range(cf, n), sum_range(mf, n)),
    {
        let sc = sum_range(cf, n);
        let sm = sum_range(mf, n);
        assert forall|t: T| #[trigger] least_pos(po, sm, t) implies
            supported(po, sm, t) || cap_below(po, sc, t) || sm.zcount(t) < sc.zcount(t) by {
            if !(supported(po, sm, t) || cap_below(po, sc, t) || sm.zcount(t) < sc.zcount(t)) {
                // z: the entries at or below t where some summand is positive; x a minimal one
                let z = supports_union(mf, n).filter(|x: T| po.le(x, t) && exists|j: int| 0 <= j < n && #[trigger] mf(j).zcount(x) > 0);
                lemma_zcount_sum_range(mf, n, t);
                let gm_t = |i: int| mf(i).zcount(t);
                lemma_sum_int_pos_ex(gm_t, n);
                let j0 = choose|j: int| 0 <= j < n && #[trigger] gm_t(j) > 0;
                lemma_supports_union_contains(mf, n, j0, t);
                assert(mf(j0).zcount(t) > 0);
                assert(z.contains(t));
                lemma_exists_foundation(po, z, t);
                let x = choose|x: T| #[trigger] minimal_in(po, z, x) && po.le(x, t);
                let j = choose|j: int| 0 <= j < n && #[trigger] mf(j).zcount(x) > 0;
                // below x every summand is non-positive
                assert forall|y: T, k: int| #[trigger] po.lt(y, x) && 0 <= k < n implies #[trigger] mf(k).zcount(y) <= 0 by {
                    if mf(k).zcount(y) > 0 {
                        lemma_supports_union_contains(mf, n, k, y);
                        lemma_lt_le_trans(po, y, x, t);
                        assert(z.contains(y));
                    }
                }
                lemma_justified_strong(po, cf(j), mf(j), x);
                if supported_strong(po, mf(j), x) {
                    let u = choose|u: T| #[trigger] po.lt(u, x) && mf(j).zcount(u) < 0 && nonpos_upto(po, mf(j), u);
                    // the sum at u is negative: j's entry is, the others are non-positive
                    lemma_zcount_sum_range(mf, n, u);
                    let gm_u = |i: int| mf(i).zcount(u);
                    let z0 = |i: int| 0int;
                    assert forall|k: int| 0 <= k < n && k != j implies #[trigger] gm_u(k) <= z0(k) by {}
                    assert(gm_u(j) <= z0(j) + (-1));
                    lemma_sum_int_ge_pick(gm_u, z0, n, j, 1);
                    lemma_sum_int_zero(n);
                    lemma_lt_le_trans(po, u, x, t);
                    assert(supported(po, sm, t));
                } else if cap_below(po, cf(j), x) {
                    let u = choose|u: T| #[trigger] po.lt(u, x) && cf(j).zcount(u) > 0;
                    lemma_zcount_sum_range(cf, n, u);
                    let gc_u = |i: int| cf(i).zcount(u);
                    let z0 = |i: int| 0int;
                    assert forall|k: int| 0 <= k < n && k != j implies #[trigger] gc_u(k) >= z0(k) by { assert(cf(k).nonneg()); }
                    assert(gc_u(j) == cf(j).zcount(u));
                    assert(gc_u(j) > 0);
                    lemma_sum_int_ge_pick(z0, gc_u, n, j, gc_u(j));
                    lemma_sum_int_zero(n);
                    assert(sum_int(z0, n) == 0);
                    assert(sum_int(gc_u, n) > 0);
                    assert(sc.zcount(u) == sum_int(gc_u, n));
                    lemma_lt_le_trans(po, u, x, t);
                    assert(po.lt(u, t));
                    assert(cap_below(po, sc, t));
                } else {
                    assert(mf(j).zcount(x) < cf(j).zcount(x));
                    if x != t {
                        assert(po.lt(x, t));
                        // cf(j) is positive at x, so the sum of capabilities is
                        lemma_zcount_sum_range(cf, n, x);
                        let gc_x = |i: int| cf(i).zcount(x);
                        let z0 = |i: int| 0int;
                        assert forall|k: int| 0 <= k < n && k != j implies #[trigger] gc_x(k) >= z0(k) by { assert(cf(k).nonneg()); }
                        lemma_sum_int_ge_pick(z0, gc_x, n, j, gc_x(j));
                        lemma_sum_int_zero(n);
                        assert(cap_below(po, sc, t));
                    } else {
                        // every positive summand at t is outnumbered, the others are below their capabilities
                        lemma_zcount_sum_range(mf, n, t);
                        lemma_zcount_sum_range(cf, n, t);
                        let gc_t = |i: int| cf(i).zcount(t);
                        assert forall|k: int| 0 <= k < n && k != j implies #[trigger] gc_t(k) >= gm_t(k) by {
                            assert(cf(k).nonneg());
                            if mf(k).zcount(t) > 0 {
                                lemma_justified_strong(po, cf(k), mf(k), t);
                                if supported_strong(po, mf(k), t) {
                                    let u = choose|u: T| #[trigger] po.lt(u, t) && mf(k).zcount(u) < 0 && nonpos_upto(po, mf(k), u);
                                    lemma_zcount_sum_range(mf, n, u);
                                    let gm_u = |i: int| mf(i).zcount(u);
                                    let z0 = |i: int| 0int;
                                    assert forall|k2: int| 0 <= k2 < n && k2 != k implies #[trigger] gm_u(k2) <= z0(k2) by {}
                                    assert(gm_u(k) <= z0(k) + (-1));
                                    lemma_sum_int_ge_pick(gm_u, z0, n, k, 1);
                                    lemma_sum_int_zero(n);
                                    assert(supported(po, sm, t));
                                    assert(false);
                                } else if cap_below(po, cf(k), t) {
                                    let u = choose|u: T| #[trigger] po.lt(u, t) && cf(k).zcount(u) > 0;
                                    lemma_zcount_sum_range(cf, n, u);
                                    let gc_u = |i: int| cf(i).zcount(u);
                                    let z0 = |i: int| 0int;
                                    assert forall|k2: int| 0 <= k2 < n && k2 != k implies #[trigger] gc_u(k2) >= z0(k2) by { assert(cf(k2).nonneg()); }
                                    lemma_sum_int_ge_pick(z0, gc_u, n, k, gc_u(k));
                                    lemma_sum_int_zero(n);
                                    assert(cap_below(po, sc, t));
                                    assert(false);
                                }
                            }
                        }
                        assert(gc_t(j) >= gm_t(j) + 1);
                        lemma_sum_int_ge_pick(gm_t, gc_t, n, j, 1);
                        assert(sm.zcount(t) < sc.zcount(t));
                    }
                }
            }
        }
        lemma_justified_leastI(po, sc, sm);
    }

    // -----------------------------------------------------------------
    // PerformOp preserves a justification
    // (Isabelle `next_performop'_preserves_justified`)
    // -----------------------------------------------------------------

    /// The count equations of a `PerformOp` at worker `p`, abstracted:
    /// `c1 = c0 + ms - ng` and `m1 = m + ts + ms - ng`, with `ts` the
    /// pointstamps of the data messages sent.
    pub open spec fn performop_counts<T>(
        c0: ZMset<T>, c1: ZMset<T>, m: ZMset<T>, m1: ZMset<T>, ng: ZMset<T>, ms: ZMset<T>, ts: ZMset<T>,
    ) -> bool {
        &&& forall|x: T| #[trigger] c1.zcount(x) == c0.zcount(x) + ms.zcount(x) - ng.zcount(x)
        &&& forall|x: T| #[trigger] m1.zcount(x) == m.zcount(x) + ts.zcount(x) + ms.zcount(x) - ng.zcount(x)
    }

    /// The guards of a `PerformOp` at worker `p`, abstracted.
    pub open spec fn performop_guards<T>(po: PO<T>, c0: ZMset<T>, ng: ZMset<T>, ms: ZMset<T>, ts: ZMset<T>) -> bool {
        &&& c0.nonneg()
        &&& ng.nonneg()
        &&& ms.nonneg()
        &&& ts.nonneg()
        &&& forall|x: T| #[trigger] ng.zcount(x) <= c0.zcount(x)
        &&& minting_self(po, c0, ms)
        &&& forall|x: T| #[trigger] ts.zcount(x) > 0 ==> minting_at(po, c0, x)
    }

    /// Under `not_justified_at`'s facts at a least positive `t` of `m1`,
    /// no capability of `c0` lies strictly below `t`.
    /// (Isabelle: the `case 2` argument, shared by several cases.)
    proof fn lemma_perf_no_cap_below<T>(
        po: PO<T>, c0: ZMset<T>, c1: ZMset<T>, m: ZMset<T>, m1: ZMset<T>, ng: ZMset<T>, ms: ZMset<T>, ts: ZMset<T>, t: T,
    )
        requires
            po.wf(),
            performop_counts(c0, c1, m, m1, ng, ms, ts),
            performop_guards(po, c0, ng, ms, ts),
            justified(po, c0, m),
            forall|s: T| #[trigger] po.lt(s, t) ==> m1.zcount(s) == 0,
            forall|s: T| #[trigger] po.lt(s, t) ==> c1.zcount(s) == 0,
        ensures !cap_below(po, c0, t),
    {
        if cap_below(po, c0, t) {
            let s0 = choose|s: T| #[trigger] po.lt(s, t) && c0.zcount(s) > 0;
            lemma_min_pos_below(po, c0, s0);
            let u = choose|u: T| #[trigger] po.le(u, s0) && least_pos(po, c0, u);
            lemma_le_lt_trans(po, u, s0, t);
            assert(po.lt(u, t));
            // at u: nothing minted (no capability strictly below), everything held is dropped
            assert(ts.zcount(u) == 0) by {
                if ts.zcount(u) > 0 {
                    let v = choose|v: T| #[trigger] po.lt(v, u) && c0.zcount(v) > 0;
                    assert(c0.zcount(v) <= 0);
                }
            }
            assert(ms.zcount(u) == 0 && ng.zcount(u) == c0.zcount(u));
            assert(m.zcount(u) == c0.zcount(u));
            assert(m.zcount(u) > 0);
            lemma_justified_strong(po, c0, m, u);
            if supported_strong(po, m, u) {
                let v = choose|v: T| #[trigger] po.lt(v, u) && m.zcount(v) < 0 && nonpos_upto(po, m, v);
                lemma_lt_le_trans(po, v, u, t);
                // m(v) = c0(v) - ts(v) = -ts(v) <= 0, and < 0 needs a mint at v: a capability below v, below u
                assert(c0.zcount(v) <= 0);
                assert(ms.zcount(v) == 0 && ng.zcount(v) == c0.zcount(v));
                assert(ts.zcount(v) > 0);
                let w = choose|w: T| #[trigger] po.lt(w, v) && c0.zcount(w) > 0;
                lemma_lt_le_trans(po, w, v, u);
                assert(c0.zcount(w) <= 0);
                assert(false);
            } else if cap_below(po, c0, u) {
                let v = choose|v: T| #[trigger] po.lt(v, u) && c0.zcount(v) > 0;
                assert(c0.zcount(v) <= 0);
                assert(false);
            } else {
                assert(m.zcount(u) < c0.zcount(u));
                assert(false);
            }
        }
    }

    /// A `PerformOp` keeps `m` justified: `m + Δ` is justified by `c0 + mint_self - neg`.
    pub proof fn lemma_performop_preserves_justified<T>(
        po: PO<T>, c0: ZMset<T>, c1: ZMset<T>, m: ZMset<T>, m1: ZMset<T>, ng: ZMset<T>, ms: ZMset<T>, ts: ZMset<T>,
    )
        requires
            po.wf(),
            performop_counts(c0, c1, m, m1, ng, ms, ts),
            performop_guards(po, c0, ng, ms, ts),
            justified(po, c0, m),
        ensures justified(po, c1, m1),
    {
        assert forall|t: T| #[trigger] least_pos(po, m1, t) implies
            supported(po, m1, t) || cap_below(po, c1, t) || m1.zcount(t) < c1.zcount(t) by {
            if !(supported(po, m1, t) || cap_below(po, c1, t) || m1.zcount(t) < c1.zcount(t)) {
                // the facts below t: m1 is zero (least, not supported), c1 is zero (no capability below, non-negative)
                assert forall|s: T| #[trigger] po.lt(s, t) implies m1.zcount(s) == 0 by {
                    assert(m1.zcount(s) <= 0);
                    if m1.zcount(s) < 0 { assert(supported(po, m1, t)); }
                }
                assert forall|s: T| #[trigger] po.lt(s, t) implies c1.zcount(s) == 0 by {
                    assert(c1.zcount(s) >= 0);
                    if c1.zcount(s) > 0 { assert(cap_below(po, c1, t)); }
                }
                lemma_perf_no_cap_below(po, c0, c1, m, m1, ng, ms, ts, t);
                // so nothing is minted into the data messages at t
                assert(ts.zcount(t) == 0);
                if m.zcount(t) > 0 {
                    lemma_justified_strong(po, c0, m, t);
                    if supported_strong(po, m, t) {
                        // m(s) < 0 below t means a mint at s, hence a capability below s: contradiction
                        let s = choose|s: T| #[trigger] po.lt(s, t) && m.zcount(s) < 0 && nonpos_upto(po, m, s);
                        assert(ms.zcount(s) == 0 && ng.zcount(s) == c0.zcount(s));
                        assert(m.zcount(s) == c0.zcount(s) - ts.zcount(s));
                        assert(ts.zcount(s) > 0);
                        let w = choose|w: T| #[trigger] po.lt(w, s) && c0.zcount(w) > 0;
                        lemma_lt_le_trans(po, w, s, t);
                        assert(cap_below(po, c0, t));
                        assert(false);
                    } else if cap_below(po, c0, t) {
                        assert(false);
                    } else {
                        // m(t) < c0(t), and t's change is the same on both sides
                        assert(m1.zcount(t) < c1.zcount(t));
                        assert(false);
                    }
                } else {
                    // the change made t positive: a mint at t, hence a capability at t (below is impossible)
                    assert(ms.zcount(t) > 0);
                    let u = choose|u: T| #[trigger] po.le(u, t) && c0.zcount(u) > 0;
                    assert(u == t) by {
                        if u != t { assert(po.lt(u, t)); assert(cap_below(po, c0, t)); }
                    }
                    assert(c0.zcount(t) > 0);
                    // then c1(t) <= m1(t) gives c0(t) <= m(t) <= 0
                    assert(c1.zcount(t) <= m1.zcount(t));
                    assert(false);
                }
            }
        }
        lemma_justified_leastI(po, c1, m1);
    }

}

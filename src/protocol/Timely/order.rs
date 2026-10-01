//! [D0] A partial order on pointstamps as a value (the Isabelle `order`
//! class, carried as a locale parameter rather than a trait), and the
//! order-dependent notions on signed multisets: vacancy, support,
//! justification, the frontier (minimal elements with positive count).
//! The one lemma with content is `lemma_exists_foundation`: a finite set
//! has a minimal element below any of its members (Isabelle
//! `order_finite_set_exists_foundation`).
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;

verus! {

    #[verifier::reject_recursive_types(T)]
    pub struct PO<T> {
        pub le: spec_fn(T, T) -> bool,
    }

    impl<T> PO<T> {
        pub open spec fn le(self, a: T, b: T) -> bool {
            (self.le)(a, b)
        }

        pub open spec fn lt(self, a: T, b: T) -> bool {
            (self.le)(a, b) && a != b
        }

        /// Reflexive, antisymmetric, transitive.
        pub open spec fn wf(self) -> bool {
            &&& forall|a: T| #[trigger] (self.le)(a, a)
            &&& forall|a: T, b: T| #[trigger] (self.le)(a, b) && #[trigger] (self.le)(b, a) ==> a == b
            &&& forall|a: T, b: T, c: T| #[trigger] (self.le)(a, b) && #[trigger] (self.le)(b, c) ==> (self.le)(a, c)
        }
    }

    pub proof fn lemma_lt_irrefl<T>(po: PO<T>, a: T)
        ensures !po.lt(a, a),
    {
    }

    pub proof fn lemma_lt_le_trans<T>(po: PO<T>, a: T, b: T, c: T)
        requires po.wf(), po.lt(a, b), po.le(b, c),
        ensures po.lt(a, c),
    {
        if a == c {
            assert(po.le(b, a));
        }
    }

    pub proof fn lemma_le_lt_trans<T>(po: PO<T>, a: T, b: T, c: T)
        requires po.wf(), po.le(a, b), po.lt(b, c),
        ensures po.lt(a, c),
    {
        if a == c {
            assert(po.le(b, a));
        }
    }

    // -----------------------------------------------------------------
    // Order-dependent notions on signed multisets (Exchange.thy)
    // -----------------------------------------------------------------

    /// No count at or below `t`.
    pub open spec fn vacant_upto<T>(po: PO<T>, a: ZMset<T>, t: T) -> bool {
        forall|s: T| #[trigger] po.le(s, t) ==> a.zcount(s) == 0
    }

    /// No positive count at or below `t`.
    pub open spec fn nonpos_upto<T>(po: PO<T>, a: ZMset<T>, t: T) -> bool {
        forall|s: T| #[trigger] po.le(s, t) ==> a.zcount(s) <= 0
    }

    /// A positive entry at `t` is supported: some strictly smaller entry is negative.
    pub open spec fn supported<T>(po: PO<T>, a: ZMset<T>, t: T) -> bool {
        exists|s: T| #[trigger] po.lt(s, t) && a.zcount(s) < 0
    }

    /// Every positive entry of `m` is justified against the capabilities `c`:
    /// supported within `m`, or a strictly smaller capability is held, or
    /// fewer copies than the capabilities hold at the same pointstamp.
    pub open spec fn justified<T>(po: PO<T>, c: ZMset<T>, m: ZMset<T>) -> bool {
        forall|t: T| #[trigger] m.zcount(t) > 0 ==>
            supported(po, m, t)
            || (exists|s: T| #[trigger] po.lt(s, t) && c.zcount(s) > 0)
            || m.zcount(t) < c.zcount(t)
    }

    /// Minting conditions of `PerformOp`: a self-minted pointstamp has a
    /// capability at or below it; a message-minted one strictly below it.
    pub open spec fn minting_self<T>(po: PO<T>, c: ZMset<T>, m: ZMset<T>) -> bool {
        forall|t: T| #[trigger] m.zcount(t) > 0 ==> exists|s: T| #[trigger] po.le(s, t) && c.zcount(s) > 0
    }

    pub open spec fn minting_at<T>(po: PO<T>, c: ZMset<T>, t: T) -> bool {
        exists|s: T| #[trigger] po.lt(s, t) && c.zcount(s) > 0
    }

    /// The frontier: minimal elements with positive count.
    pub open spec fn frontier<T>(po: PO<T>, a: ZMset<T>) -> Set<T> {
        a.support().filter(|t: T| a.zcount(t) > 0 && !(exists|s: T| #[trigger] po.lt(s, t) && a.zcount(s) > 0))
    }

    pub proof fn lemma_frontier_pos<T>(po: PO<T>, a: ZMset<T>, t: T)
        requires frontier(po, a).contains(t),
        ensures a.zcount(t) > 0,
    {
    }

    pub proof fn lemma_frontier_incomparable<T>(po: PO<T>, a: ZMset<T>, s: T, t: T)
        requires frontier(po, a).contains(s), frontier(po, a).contains(t), po.lt(s, t),
        ensures false,
    {
        lemma_frontier_pos(po, a, s);
    }

    // -----------------------------------------------------------------
    // Foundation: a finite set has a minimal element below any member
    // -----------------------------------------------------------------

    pub open spec fn minimal_in<T>(po: PO<T>, s: Set<T>, x: T) -> bool {
        s.contains(x) && forall|u: T| s.contains(u) ==> !(#[trigger] po.lt(u, x))
    }

    /// Isabelle `order_finite_set_exists_foundation`: by induction on the
    /// size of the set, removing `t` and descending to a strictly smaller member.
    pub proof fn lemma_exists_foundation<T>(po: PO<T>, s: Set<T>, t: T)
        requires po.wf(), s.contains(t),
        ensures exists|x: T| #[trigger] minimal_in(po, s, x) && po.le(x, t),
        decreases s.len(),
    {
        if exists|u: T| s.contains(u) && #[trigger] po.lt(u, t) {
            let u = choose|u: T| s.contains(u) && #[trigger] po.lt(u, t);
            let s2 = s.remove(t);
            assert(s2.contains(u));
            vstd::set::lemma_set_remove_len(s, t);
            lemma_exists_foundation(po, s2, u);
            let x = choose|x: T| #[trigger] minimal_in(po, s2, x) && po.le(x, u);
            // x is below t, and minimal in s: the only new candidate is t itself.
            assert(po.le(x, t));
            assert forall|v: T| s.contains(v) implies !(#[trigger] po.lt(v, x)) by {
                if v == t {
                    if po.lt(t, x) {
                        lemma_lt_le_trans(po, t, x, u);
                        assert(po.lt(t, u));
                        assert(po.le(u, t) && po.le(t, u));
                    }
                } else {
                    assert(s2.contains(v));
                }
            }
            assert(minimal_in(po, s, x));
        } else {
            assert(minimal_in(po, s, t));
        }
    }

    /// The frontier witnesses every positive count: below any positive entry
    /// there is a frontier element.
    pub proof fn lemma_frontier_below<T>(po: PO<T>, a: ZMset<T>, t: T)
        requires po.wf(), a.zcount(t) > 0,
        ensures exists|x: T| #[trigger] frontier(po, a).contains(x) && po.le(x, t),
    {
        let p = a.support().filter(|u: T| a.zcount(u) > 0);
        lemma_zcount_in_dom(a, t);
        assert(p.contains(t));
        lemma_exists_foundation(po, p, t);
        let x = choose|x: T| #[trigger] minimal_in(po, p, x) && po.le(x, t);
        assert(a.zcount(x) > 0);
        assert forall|s: T| #[trigger] po.lt(s, x) implies !(a.zcount(s) > 0) by {
            if a.zcount(s) > 0 {
                lemma_zcount_in_dom(a, s);
                assert(p.contains(s));
            }
        }
        assert(frontier(po, a).contains(x));
    }

}

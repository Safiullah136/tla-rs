//! [D0] The image of a signed multiset under a function (Isabelle
//! `image_zmset`): the count of `u` is the sum of the counts of its
//! preimages. Used by the propagation model to push a frontier through a
//! path summary (`after_summary`). Defined by counts over the support, so
//! that additivity and the sign facts reduce to `finsum` lemmas.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::finsum::*;

verus! {

    /// The summand of an image count: `m`'s count at `t` if `t` maps to `u`.
    pub open spec fn image_summand<T, U>(f: spec_fn(T) -> U, m: ZMset<T>, u: U) -> spec_fn(T) -> int {
        |t: T| if f(t) == u { m.zcount(t) } else { 0 }
    }

    pub open spec fn image_count<T, U>(f: spec_fn(T) -> U, m: ZMset<T>, u: U) -> int {
        sum_set(m.support(), image_summand(f, m, u))
    }

    pub open spec fn image<T, U>(f: spec_fn(T) -> U, m: ZMset<T>) -> ZMset<U> {
        ZMset::<U>::from_counts(m.support().map(f), |u: U| image_count(f, m, u))
    }

    /// The image count over any index set containing the support.
    pub proof fn lemma_image_count_over<T, U>(f: spec_fn(T) -> U, m: ZMset<T>, u: U, s: Set<T>)
        requires m.support().subset_of(s),
        ensures image_count(f, m, u) == sum_set(s, image_summand(f, m, u)),
    {
        let g = image_summand(f, m, u);
        assert forall|x: T| s.contains(x) && !m.support().contains(x) implies #[trigger] g(x) == 0 by {}
        lemma_sum_set_superset(m.support(), s, g);
    }

    pub proof fn lemma_zcount_image<T, U>(f: spec_fn(T) -> U, m: ZMset<T>, u: U)
        ensures image(f, m).zcount(u) == image_count(f, m, u),
    {
        lemma_zcount_from_counts(m.support().map(f), |u: U| image_count(f, m, u), u);
        m.support().lemma_map_contains(f, u);
        if image_count(f, m, u) != 0 {
            let g = image_summand(f, m, u);
            lemma_sum_set_nonzero_ex(m.support(), g);
            let t = choose|t: T| m.support().contains(t) && #[trigger] g(t) != 0;
            assert(f(t) == u);
        }
    }

    pub proof fn lemma_image_nonneg<T, U>(f: spec_fn(T) -> U, m: ZMset<T>, u: U)
        requires m.nonneg(),
        ensures image_count(f, m, u) >= 0,
    {
        let g = image_summand(f, m, u);
        assert forall|t: T| m.support().contains(t) implies #[trigger] g(t) >= 0 by { assert(m.zcount(t) >= 0); }
        lemma_sum_set_nonneg(m.support(), g);
    }

    /// A positive image count comes from a positive preimage.
    pub proof fn lemma_image_pos_ex<T, U>(f: spec_fn(T) -> U, m: ZMset<T>, u: U)
        requires image_count(f, m, u) > 0,
        ensures exists|t: T| #[trigger] f(t) == u && m.zcount(t) > 0,
    {
        let g = image_summand(f, m, u);
        lemma_sum_set_pos_ex(m.support(), g);
        let t = choose|t: T| m.support().contains(t) && #[trigger] g(t) > 0;
        assert(f(t) == u && m.zcount(t) > 0);
    }

    /// A positive entry gives a positive image count at its image (for non-negative `m`).
    pub proof fn lemma_image_pos_of<T, U>(f: spec_fn(T) -> U, m: ZMset<T>, t: T)
        requires m.nonneg(), m.zcount(t) > 0,
        ensures image_count(f, m, f(t)) > 0,
    {
        let u = f(t);
        let g = image_summand(f, m, u);
        let z = |x: T| 0int;
        lemma_zcount_in_dom(m, t);
        assert forall|x: T| m.support().contains(x) && x != t implies #[trigger] g(x) >= z(x) by { assert(m.zcount(x) >= 0); }
        assert(g(t) >= z(t) + m.zcount(t));
        lemma_sum_set_ge_pick(m.support(), z, g, t, m.zcount(t));
        lemma_sum_set_zero::<T>(m.support());
    }

    /// The image is additive in counts.
    pub proof fn lemma_image_add<T, U>(f: spec_fn(T) -> U, a: ZMset<T>, b: ZMset<T>, u: U)
        ensures image_count(f, a.add(b), u) == image_count(f, a, u) + image_count(f, b, u),
    {
        let s = a.support().union(b.support()).union(a.add(b).support());
        lemma_image_count_over(f, a, u, s);
        lemma_image_count_over(f, b, u, s);
        lemma_image_count_over(f, a.add(b), u, s);
        let ga = image_summand(f, a, u);
        let gb = image_summand(f, b, u);
        let gab = image_summand(f, a.add(b), u);
        let h = |t: T| ga(t) + gb(t);
        assert forall|t: T| s.contains(t) implies #[trigger] gab(t) == h(t) by {
            lemma_zcount_add(a, b, t);
        }
        lemma_sum_set_congr(s, gab, h);
        lemma_sum_set_add(s, ga, gb);
    }

    pub proof fn lemma_image_neg<T, U>(f: spec_fn(T) -> U, a: ZMset<T>, u: U)
        ensures image_count(f, a.neg(), u) == -image_count(f, a, u),
    {
        let s = a.support().union(a.neg().support());
        lemma_image_count_over(f, a, u, s);
        lemma_image_count_over(f, a.neg(), u, s);
        let ga = image_summand(f, a, u);
        let gn = image_summand(f, a.neg(), u);
        let h = |t: T| ga(t) * -1;
        assert forall|t: T| s.contains(t) implies #[trigger] gn(t) == h(t) by {
            lemma_zcount_neg(a, t);
        }
        lemma_sum_set_congr(s, gn, h);
        lemma_sum_set_neg(s, ga);
    }

    pub proof fn lemma_image_sub<T, U>(f: spec_fn(T) -> U, a: ZMset<T>, b: ZMset<T>, u: U)
        ensures image_count(f, a.sub(b), u) == image_count(f, a, u) - image_count(f, b, u),
    {
        lemma_image_add(f, a, b.neg(), u);
        lemma_image_neg(f, b, u);
    }

    /// Images of multisets with equal counts have equal counts.
    pub proof fn lemma_image_congr<T, U>(f: spec_fn(T) -> U, a: ZMset<T>, b: ZMset<T>, u: U)
        requires forall|t: T| #[trigger] a.zcount(t) == b.zcount(t),
        ensures image_count(f, a, u) == image_count(f, b, u),
    {
        let s = a.support().union(b.support());
        lemma_image_count_over(f, a, u, s);
        lemma_image_count_over(f, b, u, s);
        let ga = image_summand(f, a, u);
        let gb = image_summand(f, b, u);
        assert forall|t: T| s.contains(t) implies #[trigger] ga(t) == gb(t) by {}
        lemma_sum_set_congr(s, ga, gb);
    }

}

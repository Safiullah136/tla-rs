//! [D0] Sums over finite sets (Isabelle `sum` over a `finite` set): of
//! integers (`sum_set`) and of signed multisets (`sum_set_z`), defined by
//! recursion on the set's size through `choose`. The lemmas are the ones
//! the propagation proof uses: remove/insert, congruence, additivity,
//! sign facts, a positive or non-zero summand, and extension to a superset
//! on which the summand vanishes.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;

verus! {

    pub open spec fn sum_set<A>(s: Set<A>, f: spec_fn(A) -> int) -> int
        decreases s.len(),
    {
        if s.len() == 0 { 0 } else { let x = s.choose(); f(x) + sum_set(s.remove(x), f) }
    }

    pub proof fn lemma_sum_set_empty<A>(s: Set<A>, f: spec_fn(A) -> int)
        requires s.len() == 0,
        ensures sum_set(s, f) == 0,
    {
    }

    /// Taking any member out first gives the same sum.
    pub proof fn lemma_sum_set_remove<A>(s: Set<A>, f: spec_fn(A) -> int, a: A)
        requires s.contains(a),
        ensures sum_set(s, f) == f(a) + sum_set(s.remove(a), f),
        decreases s.len(),
    {
        vstd::set::lemma_set_choose_len(s);
        let x = s.choose();
        if x == a {
        } else {
            let s1 = s.remove(x);
            assert(s1.contains(a));
            vstd::set::lemma_set_remove_len(s, x);
            lemma_sum_set_remove(s1, f, a);
            let s2 = s.remove(a);
            assert(s2.contains(x));
            vstd::set::lemma_set_remove_len(s, a);
            lemma_sum_set_remove(s2, f, x);
            assert(s1.remove(a) =~= s2.remove(x));
        }
    }

    pub proof fn lemma_sum_set_insert<A>(s: Set<A>, f: spec_fn(A) -> int, a: A)
        requires !s.contains(a),
        ensures sum_set(s.insert(a), f) == f(a) + sum_set(s, f),
    {
        lemma_sum_set_remove(s.insert(a), f, a);
        assert(s.insert(a).remove(a) =~= s);
    }

    pub proof fn lemma_sum_set_congr<A>(s: Set<A>, f: spec_fn(A) -> int, g: spec_fn(A) -> int)
        requires forall|x: A| s.contains(x) ==> #[trigger] f(x) == g(x),
        ensures sum_set(s, f) == sum_set(s, g),
        decreases s.len(),
    {
        if s.len() == 0 {
        } else {
            vstd::set::lemma_set_choose_len(s);
            let x = s.choose();
            vstd::set::lemma_set_remove_len(s, x);
            lemma_sum_set_congr(s.remove(x), f, g);
        }
    }

    pub proof fn lemma_sum_set_add<A>(s: Set<A>, f: spec_fn(A) -> int, g: spec_fn(A) -> int)
        ensures sum_set(s, |x: A| f(x) + g(x)) == sum_set(s, f) + sum_set(s, g),
        decreases s.len(),
    {
        if s.len() == 0 {
        } else {
            vstd::set::lemma_set_choose_len(s);
            let x = s.choose();
            vstd::set::lemma_set_remove_len(s, x);
            lemma_sum_set_add(s.remove(x), f, g);
        }
    }

    pub proof fn lemma_sum_set_neg<A>(s: Set<A>, f: spec_fn(A) -> int)
        ensures sum_set(s, |x: A| f(x) * -1) == -sum_set(s, f),
        decreases s.len(),
    {
        if s.len() == 0 {
        } else {
            vstd::set::lemma_set_choose_len(s);
            let x = s.choose();
            vstd::set::lemma_set_remove_len(s, x);
            lemma_sum_set_neg(s.remove(x), f);
        }
    }

    pub proof fn lemma_sum_set_zero<A>(s: Set<A>)
        ensures sum_set(s, |x: A| 0int) == 0,
        decreases s.len(),
    {
        if s.len() == 0 {
        } else {
            vstd::set::lemma_set_choose_len(s);
            let x = s.choose();
            vstd::set::lemma_set_remove_len(s, x);
            lemma_sum_set_zero::<A>(s.remove(x));
        }
    }

    pub proof fn lemma_sum_set_nonneg<A>(s: Set<A>, f: spec_fn(A) -> int)
        requires forall|x: A| s.contains(x) ==> #[trigger] f(x) >= 0,
        ensures sum_set(s, f) >= 0,
        decreases s.len(),
    {
        if s.len() == 0 {
        } else {
            vstd::set::lemma_set_choose_len(s);
            let x = s.choose();
            vstd::set::lemma_set_remove_len(s, x);
            lemma_sum_set_nonneg(s.remove(x), f);
        }
    }

    pub proof fn lemma_sum_set_ge<A>(s: Set<A>, f: spec_fn(A) -> int, g: spec_fn(A) -> int)
        requires forall|x: A| s.contains(x) ==> #[trigger] g(x) >= f(x),
        ensures sum_set(s, g) >= sum_set(s, f),
        decreases s.len(),
    {
        if s.len() == 0 {
        } else {
            vstd::set::lemma_set_choose_len(s);
            let x = s.choose();
            vstd::set::lemma_set_remove_len(s, x);
            lemma_sum_set_ge(s.remove(x), f, g);
        }
    }

    /// `g >= f` on `s` and `g(a) >= f(a) + d` at a member `a`: the sums differ by at least `d`.
    pub proof fn lemma_sum_set_ge_pick<A>(s: Set<A>, f: spec_fn(A) -> int, g: spec_fn(A) -> int, a: A, d: int)
        requires
            s.contains(a),
            g(a) >= f(a) + d,
            forall|x: A| s.contains(x) && x != a ==> #[trigger] g(x) >= f(x),
        ensures sum_set(s, g) >= sum_set(s, f) + d,
    {
        lemma_sum_set_remove(s, f, a);
        lemma_sum_set_remove(s, g, a);
        lemma_sum_set_ge(s.remove(a), f, g);
    }

    /// A positive sum has a positive summand.
    pub proof fn lemma_sum_set_pos_ex<A>(s: Set<A>, f: spec_fn(A) -> int)
        requires sum_set(s, f) > 0,
        ensures exists|x: A| s.contains(x) && #[trigger] f(x) > 0,
        decreases s.len(),
    {
        vstd::set::lemma_set_choose_len(s);
        let x = s.choose();
        if f(x) > 0 {
        } else {
            vstd::set::lemma_set_remove_len(s, x);
            lemma_sum_set_pos_ex(s.remove(x), f);
        }
    }

    /// A non-zero sum has a non-zero summand.
    pub proof fn lemma_sum_set_nonzero_ex<A>(s: Set<A>, f: spec_fn(A) -> int)
        requires sum_set(s, f) != 0,
        ensures exists|x: A| s.contains(x) && #[trigger] f(x) != 0,
        decreases s.len(),
    {
        vstd::set::lemma_set_choose_len(s);
        let x = s.choose();
        if f(x) != 0 {
        } else {
            vstd::set::lemma_set_remove_len(s, x);
            lemma_sum_set_nonzero_ex(s.remove(x), f);
        }
    }

    /// Extending the index set by elements where the summand is 0 does not change the sum.
    pub proof fn lemma_sum_set_superset<A>(s: Set<A>, s2: Set<A>, f: spec_fn(A) -> int)
        requires
            s.subset_of(s2),
            forall|x: A| s2.contains(x) && !s.contains(x) ==> #[trigger] f(x) == 0,
        ensures sum_set(s2, f) == sum_set(s, f),
        decreases s2.len(),
    {
        if s2.len() == 0 {
            broadcast use vstd::set::lemma_set_empty_len;
            assert(s =~= Set::<A>::empty());
            assert(s.len() == 0);
        } else {
            vstd::set::lemma_set_choose_len(s2);
            let x = s2.choose();
            vstd::set::lemma_set_remove_len(s2, x);
            if s.contains(x) {
                lemma_sum_set_remove(s, f, x);
                lemma_sum_set_superset(s.remove(x), s2.remove(x), f);
            } else {
                assert(f(x) == 0);
                lemma_sum_set_superset(s, s2.remove(x), f);
            }
        }
    }

    // -----------------------------------------------------------------
    // Sums of signed multisets over a finite set
    // -----------------------------------------------------------------

    pub open spec fn sum_set_z<A, T>(s: Set<A>, g: spec_fn(A) -> ZMset<T>) -> ZMset<T>
        decreases s.len(),
    {
        if s.len() == 0 { ZMset::<T>::empty() } else { let x = s.choose(); g(x).add(sum_set_z(s.remove(x), g)) }
    }

    /// The count of a multiset sum is the integer sum of the counts.
    pub proof fn lemma_zcount_sum_set_z<A, T>(s: Set<A>, g: spec_fn(A) -> ZMset<T>, t: T)
        ensures sum_set_z(s, g).zcount(t) == sum_set(s, |a: A| g(a).zcount(t)),
        decreases s.len(),
    {
        if s.len() == 0 {
        } else {
            vstd::set::lemma_set_choose_len(s);
            let x = s.choose();
            vstd::set::lemma_set_remove_len(s, x);
            lemma_zcount_sum_set_z(s.remove(x), g, t);
            lemma_zcount_add(g(x), sum_set_z(s.remove(x), g), t);
        }
    }

}

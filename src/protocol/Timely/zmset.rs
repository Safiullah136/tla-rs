//! [D0] Signed multisets (Isabelle `zmultiset`): a finite-support map from
//! elements to integer counts. The progress-tracking protocol passes
//! *changes* of pointstamp counts around, so negative counts are the normal
//! case (a worker's `temp`, a progress message, a worker's view `glob`); only
//! the capabilities and the global record are non-negative, and that is an
//! invariant to prove, not a type.
//!
//! Representation: `Map<T, int>` whose domain is exactly the support (no zero
//! values: `wf`). `Map` is finite in vstd, so finiteness is free. Equality of
//! two well-formed multisets follows from pointwise equal counts
//! (`lemma_ext`), which is how the algebra (commutativity, associativity,
//! the sum lemmas) is proved: by counts, as the Isabelle proofs do.
//!
//! Sums over the workers (`records`, `GlobalIncomingInfo`) are recursive sums
//! over the index range `0..n` (`sum_range`), the shape SMT handles.
use vstd::prelude::*;

verus! {

    #[verifier::ext_equal]
    pub struct ZMset<T> {
        pub m: Map<T, int>,
    }

    impl<T> ZMset<T> {
        /// The count of `t`; 0 outside the map's domain.
        pub open spec fn zcount(self, t: T) -> int {
            if self.m.dom().contains(t) { self.m[t] } else { 0 }
        }

        /// Canonical: the domain is the support.
        pub open spec fn wf(self) -> bool {
            forall|t: T| #[trigger] self.m.dom().contains(t) ==> self.m[t] != 0
        }

        pub open spec fn empty() -> Self {
            ZMset { m: Map::<T, int>::empty() }
        }

        /// `n` copies of `t` (`n` may be negative; 0 gives the empty multiset).
        pub open spec fn single(t: T, n: int) -> Self {
            if n == 0 { Self::empty() } else { ZMset { m: Map::<T, int>::empty().insert(t, n) } }
        }

        /// Build from a count function restricted to a finite candidate set:
        /// the result's domain is `cands` filtered to the non-zero counts.
        pub open spec fn from_counts(cands: Set<T>, f: spec_fn(T) -> int) -> Self {
            ZMset { m: Map::new(cands.filter(|t: T| f(t) != 0), f) }
        }

        pub open spec fn add(self, o: Self) -> Self {
            Self::from_counts(self.m.dom().union(o.m.dom()), |t: T| self.zcount(t) + o.zcount(t))
        }

        pub open spec fn neg(self) -> Self {
            Self::from_counts(self.m.dom(), |t: T| -self.zcount(t))
        }

        pub open spec fn sub(self, o: Self) -> Self {
            self.add(o.neg())
        }

        /// The positive part.
        pub open spec fn pos(self) -> Self {
            Self::from_counts(self.m.dom(), |t: T| if self.zcount(t) > 0 { self.zcount(t) } else { 0 })
        }

        pub open spec fn nonneg(self) -> bool {
            forall|t: T| #[trigger] self.zcount(t) >= 0
        }

        /// The support, as a set.
        pub open spec fn support(self) -> Set<T> {
            self.m.dom()
        }
    }

    // -----------------------------------------------------------------
    // Counts of the constructions
    // -----------------------------------------------------------------

    pub proof fn lemma_zcount_empty<T>(t: T)
        ensures ZMset::<T>::empty().zcount(t) == 0,
    {
    }

    pub proof fn lemma_zcount_single<T>(t: T, n: int, u: T)
        ensures ZMset::<T>::single(t, n).zcount(u) == if u == t { n } else { 0 },
    {
    }

    pub proof fn lemma_zcount_from_counts<T>(cands: Set<T>, f: spec_fn(T) -> int, t: T)
        ensures ZMset::<T>::from_counts(cands, f).zcount(t) == if cands.contains(t) { f(t) } else { 0 },
    {
    }

    /// A non-zero count puts `t` in the domain.
    pub proof fn lemma_zcount_in_dom<T>(a: ZMset<T>, t: T)
        requires a.zcount(t) != 0,
        ensures a.m.dom().contains(t),
    {
    }

    pub proof fn lemma_zcount_add<T>(a: ZMset<T>, b: ZMset<T>, t: T)
        ensures a.add(b).zcount(t) == a.zcount(t) + b.zcount(t),
    {
        lemma_zcount_from_counts(a.m.dom().union(b.m.dom()), |t: T| a.zcount(t) + b.zcount(t), t);
        if a.zcount(t) + b.zcount(t) != 0 {
            if a.zcount(t) != 0 { lemma_zcount_in_dom(a, t); } else { lemma_zcount_in_dom(b, t); }
        }
    }

    pub proof fn lemma_zcount_neg<T>(a: ZMset<T>, t: T)
        ensures a.neg().zcount(t) == -a.zcount(t),
    {
        lemma_zcount_from_counts(a.m.dom(), |t: T| -a.zcount(t), t);
        if a.zcount(t) != 0 { lemma_zcount_in_dom(a, t); }
    }

    pub proof fn lemma_zcount_sub<T>(a: ZMset<T>, b: ZMset<T>, t: T)
        ensures a.sub(b).zcount(t) == a.zcount(t) - b.zcount(t),
    {
        lemma_zcount_add(a, b.neg(), t);
        lemma_zcount_neg(b, t);
    }

    pub proof fn lemma_zcount_pos<T>(a: ZMset<T>, t: T)
        ensures a.pos().zcount(t) == if a.zcount(t) > 0 { a.zcount(t) } else { 0 },
    {
        lemma_zcount_from_counts(a.m.dom(), |t: T| if a.zcount(t) > 0 { a.zcount(t) } else { 0 }, t);
        if a.zcount(t) > 0 { lemma_zcount_in_dom(a, t); }
    }

    // -----------------------------------------------------------------
    // Well-formedness and extensionality
    // -----------------------------------------------------------------

    pub proof fn lemma_empty_wf<T>()
        ensures ZMset::<T>::empty().wf(),
    {
    }

    pub proof fn lemma_single_wf<T>(t: T, n: int)
        ensures ZMset::<T>::single(t, n).wf(),
    {
    }

    pub proof fn lemma_from_counts_wf<T>(cands: Set<T>, f: spec_fn(T) -> int)
        ensures ZMset::<T>::from_counts(cands, f).wf(),
    {
    }

    pub proof fn lemma_add_wf<T>(a: ZMset<T>, b: ZMset<T>)
        ensures a.add(b).wf(),
    {
        lemma_from_counts_wf(a.m.dom().union(b.m.dom()), |t: T| a.zcount(t) + b.zcount(t));
    }

    pub proof fn lemma_neg_wf<T>(a: ZMset<T>)
        ensures a.neg().wf(),
    {
        lemma_from_counts_wf(a.m.dom(), |t: T| -a.zcount(t));
    }

    pub proof fn lemma_sub_wf<T>(a: ZMset<T>, b: ZMset<T>)
        ensures a.sub(b).wf(),
    {
        lemma_add_wf(a, b.neg());
    }

    pub proof fn lemma_pos_wf<T>(a: ZMset<T>)
        ensures a.pos().wf(),
    {
        lemma_from_counts_wf(a.m.dom(), |t: T| if a.zcount(t) > 0 { a.zcount(t) } else { 0 });
    }

    /// Two well-formed multisets with the same counts are equal.
    pub proof fn lemma_ext<T>(a: ZMset<T>, b: ZMset<T>)
        requires
            a.wf(),
            b.wf(),
            forall|t: T| #[trigger] a.zcount(t) == b.zcount(t),
        ensures a == b,
    {
        assert forall|t: T| a.m.dom().contains(t) <==> #[trigger] b.m.dom().contains(t) by {
            assert(a.zcount(t) == b.zcount(t));
        }
        assert forall|t: T| #[trigger] a.m.dom().contains(t) implies a.m[t] == b.m[t] by {
            assert(a.zcount(t) == b.zcount(t));
        }
        assert(a.m =~= b.m);
    }

    // -----------------------------------------------------------------
    // Algebra, by counts
    // -----------------------------------------------------------------

    pub proof fn lemma_add_comm<T>(a: ZMset<T>, b: ZMset<T>)
        ensures a.add(b) == b.add(a),
    {
        lemma_add_wf(a, b);
        lemma_add_wf(b, a);
        assert forall|t: T| #[trigger] a.add(b).zcount(t) == b.add(a).zcount(t) by {
            lemma_zcount_add(a, b, t);
            lemma_zcount_add(b, a, t);
        }
        lemma_ext(a.add(b), b.add(a));
    }

    pub proof fn lemma_add_assoc<T>(a: ZMset<T>, b: ZMset<T>, c: ZMset<T>)
        ensures a.add(b).add(c) == a.add(b.add(c)),
    {
        lemma_add_wf(a.add(b), c);
        lemma_add_wf(a, b.add(c));
        assert forall|t: T| #[trigger] a.add(b).add(c).zcount(t) == a.add(b.add(c)).zcount(t) by {
            lemma_zcount_add(a.add(b), c, t);
            lemma_zcount_add(a, b, t);
            lemma_zcount_add(a, b.add(c), t);
            lemma_zcount_add(b, c, t);
        }
        lemma_ext(a.add(b).add(c), a.add(b.add(c)));
    }

    pub proof fn lemma_add_empty<T>(a: ZMset<T>)
        requires a.wf(),
        ensures a.add(ZMset::<T>::empty()) == a,
    {
        lemma_add_wf(a, ZMset::<T>::empty());
        assert forall|t: T| #[trigger] a.add(ZMset::<T>::empty()).zcount(t) == a.zcount(t) by {
            lemma_zcount_add(a, ZMset::<T>::empty(), t);
        }
        lemma_ext(a.add(ZMset::<T>::empty()), a);
    }

    pub proof fn lemma_sub_self<T>(a: ZMset<T>)
        ensures a.sub(a) == ZMset::<T>::empty(),
    {
        lemma_sub_wf(a, a);
        assert forall|t: T| #[trigger] a.sub(a).zcount(t) == ZMset::<T>::empty().zcount(t) by {
            lemma_zcount_sub(a, a, t);
        }
        lemma_ext(a.sub(a), ZMset::<T>::empty());
    }

    /// `(a + b) - b == a` for well-formed `a`.
    pub proof fn lemma_add_sub_cancel<T>(a: ZMset<T>, b: ZMset<T>)
        requires a.wf(),
        ensures a.add(b).sub(b) == a,
    {
        lemma_sub_wf(a.add(b), b);
        assert forall|t: T| #[trigger] a.add(b).sub(b).zcount(t) == a.zcount(t) by {
            lemma_zcount_sub(a.add(b), b, t);
            lemma_zcount_add(a, b, t);
        }
        lemma_ext(a.add(b).sub(b), a);
    }

    // -----------------------------------------------------------------
    // Sums over an index range 0..n
    // -----------------------------------------------------------------

    /// `f(0) + ... + f(n-1)` (the empty multiset when `n <= 0`).
    pub open spec fn sum_range<T>(f: spec_fn(int) -> ZMset<T>, n: int) -> ZMset<T>
        decreases n,
    {
        if n <= 0 { ZMset::<T>::empty() } else { sum_range(f, n - 1).add(f(n - 1)) }
    }

    /// `g(0) + ... + g(n-1)` over the integers.
    pub open spec fn sum_int(g: spec_fn(int) -> int, n: int) -> int
        decreases n,
    {
        if n <= 0 { 0 } else { sum_int(g, n - 1) + g(n - 1) }
    }

    pub proof fn lemma_sum_range_wf<T>(f: spec_fn(int) -> ZMset<T>, n: int)
        ensures sum_range(f, n).wf(),
        decreases n,
    {
        if n <= 0 {
            lemma_empty_wf::<T>();
        } else {
            lemma_add_wf(sum_range(f, n - 1), f(n - 1));
        }
    }

    /// The count of a sum is the sum of the counts.
    pub proof fn lemma_zcount_sum_range<T>(f: spec_fn(int) -> ZMset<T>, n: int, t: T)
        ensures sum_range(f, n).zcount(t) == sum_int(|i: int| f(i).zcount(t), n),
        decreases n,
    {
        if n <= 0 {
        } else {
            lemma_zcount_sum_range(f, n - 1, t);
            lemma_zcount_add(sum_range(f, n - 1), f(n - 1), t);
        }
    }

    /// Two summands that agree on the range give the same sum.
    pub proof fn lemma_sum_int_congr(g: spec_fn(int) -> int, h: spec_fn(int) -> int, n: int)
        requires forall|i: int| 0 <= i < n ==> #[trigger] g(i) == h(i),
        ensures sum_int(g, n) == sum_int(h, n),
        decreases n,
    {
        if n <= 0 {
        } else {
            lemma_sum_int_congr(g, h, n - 1);
        }
    }

    /// Changing one summand by `d` changes the sum by `d`
    /// (Isabelle `Sum_eq_pick_changed_elem`).
    pub proof fn lemma_sum_int_pick_changed(g: spec_fn(int) -> int, h: spec_fn(int) -> int, n: int, p: int, d: int)
        requires
            0 <= p < n,
            h(p) == g(p) + d,
            forall|i: int| 0 <= i < n && i != p ==> #[trigger] h(i) == g(i),
        ensures sum_int(h, n) == sum_int(g, n) + d,
        decreases n,
    {
        if n - 1 == p {
            lemma_sum_int_congr(g, h, n - 1);
        } else {
            lemma_sum_int_pick_changed(g, h, n - 1, p, d);
        }
    }

    /// A positive sum has a positive summand (`sum_pos_ex_elem_pos`).
    pub proof fn lemma_sum_int_pos_ex(g: spec_fn(int) -> int, n: int)
        requires sum_int(g, n) > 0,
        ensures exists|i: int| 0 <= i < n && #[trigger] g(i) > 0,
        decreases n,
    {
        if n <= 0 {
        } else if g(n - 1) > 0 {
            assert(0 <= n - 1 < n && g(n - 1) > 0);
        } else {
            lemma_sum_int_pos_ex(g, n - 1);
        }
    }

    /// The sum of a pointwise sum is the sum of the sums.
    pub proof fn lemma_sum_int_add(g: spec_fn(int) -> int, h: spec_fn(int) -> int, n: int)
        ensures sum_int(|i: int| g(i) + h(i), n) == sum_int(g, n) + sum_int(h, n),
        decreases n,
    {
        if n <= 0 {
        } else {
            lemma_sum_int_add(g, h, n - 1);
        }
    }

    /// All summands non-negative gives a non-negative sum.
    pub proof fn lemma_sum_int_nonneg(g: spec_fn(int) -> int, n: int)
        requires forall|i: int| 0 <= i < n ==> #[trigger] g(i) >= 0,
        ensures sum_int(g, n) >= 0,
        decreases n,
    {
        if n <= 0 {
        } else {
            lemma_sum_int_nonneg(g, n - 1);
        }
    }

    pub proof fn lemma_sum_int_zero(n: int)
        ensures sum_int(|i: int| 0int, n) == 0,
        decreases n,
    {
        if n <= 0 {
        } else {
            lemma_sum_int_zero(n - 1);
        }
    }

    /// `sum (-g) == -(sum g)`.
    pub proof fn lemma_sum_int_neg(g: spec_fn(int) -> int, n: int)
        ensures sum_int(|i: int| g(i) * -1, n) == -sum_int(g, n),
        decreases n,
    {
        if n <= 0 {
        } else {
            lemma_sum_int_neg(g, n - 1);
        }
    }

    /// All summands non-positive gives a non-positive sum.
    pub proof fn lemma_sum_int_nonpos(g: spec_fn(int) -> int, n: int)
        requires forall|i: int| 0 <= i < n ==> #[trigger] g(i) <= 0,
        ensures sum_int(g, n) <= 0,
        decreases n,
    {
        if n <= 0 {
        } else {
            lemma_sum_int_nonpos(g, n - 1);
        }
    }

    pub proof fn lemma_sum_int_ge(g: spec_fn(int) -> int, h: spec_fn(int) -> int, n: int)
        requires forall|i: int| 0 <= i < n ==> #[trigger] h(i) >= g(i),
        ensures sum_int(h, n) >= sum_int(g, n),
        decreases n,
    {
        if n <= 0 {
        } else {
            lemma_sum_int_ge(g, h, n - 1);
        }
    }

    /// If `h >= g` pointwise and `h(p) >= g(p) + d`, the sums differ by at least `d`.
    pub proof fn lemma_sum_int_ge_pick(g: spec_fn(int) -> int, h: spec_fn(int) -> int, n: int, p: int, d: int)
        requires
            0 <= p < n,
            h(p) >= g(p) + d,
            forall|i: int| 0 <= i < n && i != p ==> #[trigger] h(i) >= g(i),
        ensures sum_int(h, n) >= sum_int(g, n) + d,
        decreases n,
    {
        if n - 1 == p {
            lemma_sum_int_ge(g, h, n - 1);
        } else {
            lemma_sum_int_ge_pick(g, h, n - 1, p, d);
        }
    }

    /// The sum of a sequence of multisets (`sum_list`), for the message queues.
    pub open spec fn sum_seq<T>(s: Seq<ZMset<T>>) -> ZMset<T>
        decreases s.len(),
    {
        if s.len() == 0 { ZMset::<T>::empty() } else { s[0].add(sum_seq(s.drop_first())) }
    }

    pub proof fn lemma_sum_seq_wf<T>(s: Seq<ZMset<T>>)
        ensures sum_seq(s).wf(),
        decreases s.len(),
    {
        if s.len() == 0 {
            lemma_empty_wf::<T>();
        } else {
            lemma_add_wf(s[0], sum_seq(s.drop_first()));
        }
    }

    /// A non-empty sequence sums to its head plus the sum of its tail.
    pub proof fn lemma_sum_seq_head_tail<T>(s: Seq<ZMset<T>>, t: T)
        requires s.len() > 0,
        ensures sum_seq(s).zcount(t) == s[0].zcount(t) + sum_seq(s.drop_first()).zcount(t),
    {
        lemma_zcount_add(s[0], sum_seq(s.drop_first()), t);
    }

    /// Appending a message adds its counts (`sum_list (xs @ [x])`).
    pub proof fn lemma_sum_seq_push<T>(s: Seq<ZMset<T>>, x: ZMset<T>, t: T)
        ensures sum_seq(s.push(x)).zcount(t) == sum_seq(s).zcount(t) + x.zcount(t),
        decreases s.len(),
    {
        if s.len() == 0 {
            assert(s.push(x).drop_first() =~= Seq::<ZMset<T>>::empty());
            lemma_zcount_add(s.push(x)[0], sum_seq(s.push(x).drop_first()), t);
            lemma_zcount_add(ZMset::<T>::empty(), x, t);
        } else {
            assert(s.push(x).drop_first() =~= s.drop_first().push(x));
            lemma_sum_seq_push(s.drop_first(), x, t);
            lemma_zcount_add(s.push(x)[0], sum_seq(s.push(x).drop_first()), t);
            lemma_zcount_add(s[0], sum_seq(s.drop_first()), t);
        }
    }

}

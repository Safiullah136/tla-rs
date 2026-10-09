//! Port of timely-dataflow `timely/src/progress/change_batch.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! A collection of updates of the form `(T, i64)`.

use crate::ports::timely::shims::serde::{Deserialize, Serialize};
use crate::ports::timely::shims::smallvec::SmallVec;
use vstd::prelude::*;
// [D3] the abstraction: the batch as a signed multiset, and the key laws compaction relies on
use crate::ports::timely::alpha::{zmset_of, zmset_step, abs_sum, abs_i64, key_sum, key_laws, canonical, sorted_le,
    clean_canonical, lemma_abs_sum_perm, lemma_key_sum_perm, lemma_abs_sum_push, lemma_zmset_of_push,
    lemma_abs_sum_pair, lemma_abs_sum_update, lemma_key_sum_update, lemma_sorted_only_last, lemma_filter_canonical,
    lemma_filter_nonzero_sums, lemma_zmset_of_ext, lemma_zmset_of_wf, lemma_zmset_of_add, lemma_abs_sum_add};
use crate::ports::timely::shims::smallvec::nonzero_delta;
use crate::protocol::Timely::zmset::{ZMset, lemma_add_comm, lemma_add_empty};
use vstd::std_specs::iter::IteratorSpec;

// [port, D2] The module is inside `verus!`: Verus discharges the exec-layer
// obligations (index bounds, arithmetic) of every function below. The edits
// are listed in docs/ghost-log/timely/port-audit.md §4.3; the view of a
// batch is the sequence of its (item, delta) pairs.
verus! {

/// A collection of updates of the form `(T, i64)`.
///
/// A `ChangeBatch` accumulates updates of the form `(T, i64)`, where it is capable of consolidating
/// the representation and removing elements whose `i64` field accumulates to zero.
///
/// The implementation is designed to be as lazy as possible, simply appending to a list of updates
/// until they are required. This means that several seemingly simple operations may be expensive, in
/// that they may provoke a compaction. I've tried to prevent exposing methods that allow surprisingly
/// expensive operations; all operations should take an amortized constant or logarithmic time.
// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
#[derive(Debug, Eq, PartialEq)]
pub struct ChangeBatch<T, const X: usize = 2> {
    // A list of updates to which we append.
    updates: SmallVec<[(T, i64); X]>,
    // The length of the prefix of `self.updates` known to be compact.
    clean: usize,
    // [D3] Ghost: every accumulation so far was within `i64` (sticky; see `exact`).
    exact: crate::ports::timely::shims::ghost::ExactFlag,
}

impl<T, const X: usize> View for ChangeBatch<T, X> {
    type V = Seq<(T, i64)>;
    closed spec fn view(&self) -> Seq<(T, i64)> {
        self.updates@
    }
}

impl<T, const X: usize> ChangeBatch<T, X> {
    /// [D2] The clean prefix is a prefix; [D3] while exact, the total magnitude fits an `i64`.
    pub closed spec fn wf(&self) -> bool {
        &&& self.clean <= self.updates@.len()
        &&& self.exact@ ==> abs_sum(self.updates@) <= i64::MAX
    }

    /// [D3] Every accumulation so far was within `i64`: the batch's entries fold to the
    /// multiset the operations describe (`zmset_of`). Set by `new` / `clear`, cleared for good
    /// by the first `update` / `extend` / `drain_into` whose magnitudes would not fit (finding
    /// D2-1: the original wraps there). The coupling's headroom assumption is that it stays set.
    pub closed spec fn exact(&self) -> bool {
        self.exact@
    }

    /// [D2] The `clean` field, for contracts (the field is private).
    pub closed spec fn spec_clean(&self) -> int {
        self.clean as int
    }

    /// [D2] `t` is the key of some entry of `s`.
    pub open spec fn key_in(s: Seq<(T, i64)>, t: T) -> bool {
        exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == t
    }

    /// [D2] Every key of `a` is a key of `b`: what compaction keeps (it merges and drops
    /// entries, never invents a key) and what `update` adds one key to.
    pub open spec fn keys_subset(a: Seq<(T, i64)>, b: Seq<(T, i64)>) -> bool {
        forall|i: int| 0 <= i < a.len() ==> Self::key_in(b, (#[trigger] a[i]).0)
    }

    pub proof fn lemma_keys_subset_trans(a: Seq<(T, i64)>, b: Seq<(T, i64)>, c: Seq<(T, i64)>)
        requires Self::keys_subset(a, b), Self::keys_subset(b, c),
        ensures Self::keys_subset(a, c),
    {
        assert forall|i: int| 0 <= i < a.len() implies Self::key_in(c, (#[trigger] a[i]).0) by {
            let j = choose|j: int| 0 <= j < b.len() && (#[trigger] b[j]).0 == a[i].0;
            assert(Self::key_in(c, b[j].0));
        }
    }

    /// Every element of `a` occurs in `b` (a permutation or a subsequence): the keys follow.
    pub proof fn lemma_contains_keys_subset(a: Seq<(T, i64)>, b: Seq<(T, i64)>)
        requires forall|i: int| 0 <= i < a.len() ==> b.contains(#[trigger] a[i]),
        ensures Self::keys_subset(a, b),
    {
        assert forall|i: int| 0 <= i < a.len() implies Self::key_in(b, (#[trigger] a[i]).0) by {
            let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
            assert((b[j]).0 == a[i].0);
        }
    }
}

impl<T: Clone, const X: usize> Clone for ChangeBatch<T, X> {
    fn clone(&self) -> (r: Self)
        ensures r@.len() == self@.len(), self.wf() ==> r.wf(), r.spec_clean() == self.spec_clean(),
    {
        // [D3] a clone's contents are unspecified (`Clone` of the elements), so it is not exact
        ChangeBatch { updates: self.updates.clone(), clean: self.clean, exact: crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(false)) }
    }
}

impl<T, const X: usize> ChangeBatch<T, X> {

    /// Allocates a new empty `ChangeBatch`.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::new();
    /// assert!(batch.is_empty());
    ///```
    pub fn new() -> (r: Self)
        ensures r@.len() == 0, r.wf(), r.spec_clean() == 0, r.exact(),
    {
        ChangeBatch {
            updates: SmallVec::new(),
            clean: 0,
            exact: crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(true)),
        }
    }

    /// Allocates a new empty `ChangeBatch` with space for `capacity` updates.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::with_capacity(10);
    /// assert!(batch.is_empty());
    ///```
    pub fn with_capacity(capacity: usize) -> (r: Self)
        ensures r@.len() == 0, r.wf(), r.spec_clean() == 0, r.exact(),
    {
        ChangeBatch {
            updates: SmallVec::with_capacity(capacity),
            clean: 0,
            exact: crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(true)),
        }
    }

    /// Returns `true` if the change batch is not guaranteed compact.
    pub fn is_dirty(&self) -> (r: bool)
        ensures r == (self@.len() > self.spec_clean()),
    {
        self.updates.len() > self.clean
    }

    /// Expose the internal vector of updates.
    pub fn unstable_internal_updates(&self) -> (r: &SmallVec<[(T, i64); X]>)
        ensures r@ == self@,
    { &self.updates }

    /// Expose the internal value of `clean`.
    pub fn unstable_internal_clean(&self) -> usize { self.clean }

    /// Clears the map.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::new_from(17, 1);
    /// batch.clear();
    /// assert!(batch.is_empty());
    ///```
    #[inline]
    pub fn clear(&mut self)
        ensures self@.len() == 0, self.wf(), self.spec_clean() == 0, self.exact(),
    {
        self.updates.clear();
        self.clean = 0;
        self.exact = crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(true));
    }
}

impl<T, const X: usize> ChangeBatch<T, X>
where
    T: Ord,
{
    /// [D3] The compacted prefix is in canonical form (keys strictly sorted), for a lawful key
    /// type. With `wf`, the invariant every method keeps; a fresh or cleared batch has it
    /// (`spec_clean() == 0`).
    pub open spec fn wf_ord(&self) -> bool {
        clean_canonical::<T>(self@, self.spec_clean())
    }

    /// [D3] The batch as a signed multiset: the fold of its entries.
    pub open spec fn zmset(&self) -> ZMset<T> {
        zmset_of(self@)
    }

    /// A fresh (or cleared) batch has `wf_ord`: nothing is compacted.
    pub proof fn lemma_fresh_wf_ord(&self)
        requires self.spec_clean() == 0,
        ensures self.wf_ord(),
    {
        assert(self@.take(0).len() == 0);
    }


    /// Allocates a new `ChangeBatch` with a single entry.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::new_from(17, 1);
    /// assert!(!batch.is_empty());
    ///```
    pub fn new_from(key: T, val: i64) -> (r: Self)
        ensures r.wf(), r.wf_ord(), r.exact() == (abs_i64(val) <= i64::MAX),
            r.exact() && key_laws::<T>() ==> zmset_of(r@) == zmset_step(ZMset::<T>::empty(), (key, val)),
            r.exact() ==> abs_sum(r@) <= abs_i64(val),
    {
        let mut result = ChangeBatch::new();
        result.update(key, val);
        result
    }

    /// Adds a new update, for `item` with `value`.
    ///
    /// This could be optimized to perform compaction when the number of "dirty" elements exceeds
    /// half the length of the list, which would keep the total footprint within reasonable bounds
    /// even under an arbitrary number of updates. This has a cost, and it isn't clear whether it
    /// is worth paying without some experimentation.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::new();
    /// batch.update(17, 1);
    /// assert!(!batch.is_empty());
    ///```
    #[inline]
    pub fn update(&mut self, item: T, value: i64)
        requires old(self).wf(), old(self).wf_ord(),
        ensures self.wf(), self.wf_ord(), Self::keys_subset(self@, old(self)@.push((item, value))),
            // [D3] one more entry in the multiset; exact while the magnitudes fit an `i64`
            self.exact() == (old(self).exact() && abs_sum(old(self)@) + abs_i64(value) <= i64::MAX),
            self.exact() && key_laws::<T>() ==> zmset_of(self@) == zmset_step(zmset_of(old(self)@), (item, value)),
            self.exact() ==> abs_sum(self@) <= abs_sum(old(self)@) + abs_i64(value),
    {
        let ghost still_exact = self.exact@ && abs_sum(self.updates@) + abs_i64(value) <= i64::MAX;
        self.exact = crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(still_exact));
        self.updates.push((item, value));
        proof {
            lemma_abs_sum_push(old(self).updates@, (item, value));
            lemma_zmset_of_push(old(self).updates@, (item, value));
            assert(self.updates@.take(self.clean as int) =~= old(self).updates@.take(self.clean as int));
        }
        self.maintain_bounds();
    }

    /// Performs a sequence of updates described by `iterator`.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::new_from(17, 1);
    /// batch.extend(vec![(17, -1)].into_iter());
    /// assert!(batch.is_empty());
    ///```
    #[inline]
    pub fn extend<I: Iterator<Item=(T, i64)>>(&mut self, iterator: I)
        requires old(self).wf(), old(self).wf_ord(),
        ensures self.wf(), self.wf_ord(),
            // for an iterator that obeys vstd's laws (the port's all do): no key but the old and the yielded
            iterator.obeys_prophetic_iter_laws()
                ==> Self::keys_subset(self@, old(self)@ + iterator.remaining()),
            // [D3] the multiset gains the yielded entries; exact while the magnitudes fit an `i64`
            // (the flag is set from the extended list: `remaining()` is prophetic and cannot be stored)
            self.exact() ==> old(self).exact(),
            iterator.obeys_prophetic_iter_laws()
                ==> self.exact() == (old(self).exact() && abs_sum(old(self)@ + iterator.remaining()) <= i64::MAX),
            iterator.obeys_prophetic_iter_laws() && self.exact() && key_laws::<T>()
                ==> zmset_of(self@) == zmset_of(old(self)@ + iterator.remaining()),
            iterator.obeys_prophetic_iter_laws() && self.exact()
                ==> abs_sum(self@) <= abs_sum(old(self)@ + iterator.remaining()),
    {
        self.updates.extend(iterator);
        let ghost still_exact = self.exact@ && abs_sum(self.updates@) <= i64::MAX;
        self.exact = crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(still_exact));
        proof { assert(self.updates@.take(self.clean as int) =~= old(self).updates@.take(self.clean as int)); }
        self.maintain_bounds();
    }

    /// Extracts the `Vec<(T, i64)>` from the map, consuming it.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let batch = ChangeBatch::<usize>::new_from(17, 1);
    /// assert_eq!(batch.into_inner().to_vec(), vec![(17, 1)]);
    ///```
    // [port, D2, T3] `mut self` is not accepted by Verus: rebound to a local.
    pub fn into_inner(self) -> (r: SmallVec<[(T, i64); X]>)
        requires self.wf(), self.wf_ord(),
        ensures
            key_laws::<T>() ==> canonical(r@),
            self.exact() && key_laws::<T>() ==> zmset_of(r@) == zmset_of(self@),
            self.exact() ==> abs_sum(r@) <= abs_sum(self@),
    {
        let mut this = self;
        this.compact();
        this.updates
    }

    /// Iterates over the contents of the map.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::new_from(17, 1);
    /// {   // scope allows borrow of `batch` to drop.
    ///     let mut iter = batch.iter();
    ///     assert_eq!(iter.next(), Some(&(17, 1)));
    ///     assert_eq!(iter.next(), None);
    /// }
    /// assert!(!batch.is_empty());
    ///```
    // [port, D2, T3] `'_` in a return type is not accepted by Verus: the lifetime is named.
    #[inline]
    pub fn iter<'a>(&'a mut self) -> (it: std::slice::Iter<'a, (T, i64)>)
        requires old(self).wf(), old(self).wf_ord(),
        ensures self.wf(), self.wf_ord(), Self::keys_subset(self@, old(self)@), self.exact() == old(self).exact(),
            // [D3] what is iterated: the compacted multiset, one entry per key
            key_laws::<T>() ==> canonical(self@),
            self.exact() && key_laws::<T>() ==> zmset_of(self@) == zmset_of(old(self)@),
            self.exact() ==> abs_sum(self@) <= abs_sum(old(self)@),
            // the iterator a `for` loop can run (vstd's slice iterator contract)
            vstd::std_specs::iter::IteratorSpec::remaining(&it) == self@.as_ref(),
            vstd::std_specs::iter::IteratorSpec::decrease(&it) is Some,
    {
        self.compact();
        self.updates.iter()
    }

    /// Drains the set of updates.
    ///
    /// This operation first compacts the set of updates so that the drained results
    /// have at most one occurrence of each item.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::new_from(17, 1);
    /// {   // scope allows borrow of `batch` to drop.
    ///     let mut iter = batch.drain();
    ///     assert_eq!(iter.next(), Some((17, 1)));
    ///     assert_eq!(iter.next(), None);
    /// }
    /// assert!(batch.is_empty());
    ///```
    // [port, D2, T3] `'_` in a return type is not accepted by Verus: the lifetime is named.
    #[inline]
    pub fn drain<'a>(&'a mut self) -> (d: crate::ports::timely::shims::smallvec::Drain<'a, [(T, i64); X]>)
        requires old(self).wf(), old(self).wf_ord(),
        ensures self@.len() == 0, self.wf(), self.wf_ord(), self.spec_clean() == 0, self.exact() == old(self).exact(),
            d.decrease() is Some, d.obeys_prophetic_iter_laws(),
            // what the drain yields: the compacted entries, whose keys are the old keys
            Self::keys_subset(d.remaining(), old(self)@),
            // [D3] the yielded entries are the old multiset, one entry per key
            key_laws::<T>() ==> canonical(d.remaining()),
            old(self).exact() && key_laws::<T>() ==> zmset_of(d.remaining()) == zmset_of(old(self)@),
            old(self).exact() ==> abs_sum(d.remaining()) <= abs_sum(old(self)@),
    {
        self.compact();
        self.clean = 0;
        self.updates.drain(..)
    }

    /// Returns `true` iff all keys have value zero.
    ///
    /// This method requires mutable access to `self` because it may need to compact the representation
    /// to determine if the batch of updates is indeed empty. We could also implement a weaker form of
    /// `is_empty` which just checks the length of `self.updates`, and which could confirm the absence of
    /// any updates, but could report false negatives if there are updates which would cancel.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::new_from(17, 1);
    /// batch.update(17, -1);
    /// assert!(batch.is_empty());
    ///```
    #[inline]
    pub fn is_empty(&mut self) -> (r: bool)
        requires old(self).wf(), old(self).wf_ord(),
        ensures self.wf(), self.wf_ord(), Self::keys_subset(self@, old(self)@), r ==> self@.len() == 0,
            self.exact() == old(self).exact(),
            // [D3] the multiset is kept; `true` means it is empty (`false` need not mean
            // non-empty: the shortcut, and a single zero entry, finding D3-1)
            self.exact() && key_laws::<T>() ==> zmset_of(self@) == zmset_of(old(self)@),
            self.exact() ==> abs_sum(self@) <= abs_sum(old(self)@),
            r && self.exact() && key_laws::<T>() ==> zmset_of(old(self)@) == ZMset::<T>::empty(),
    {
        if self.clean > self.updates.len() / 2 {
            false
        }
        else {
            self.compact();
            self.updates.is_empty()
        }
    }

    /// Number of compacted updates.
    ///
    /// This method requires mutable access to `self` because it may need to compact the
    /// representation to determine the number of actual updates.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch = ChangeBatch::<usize>::new_from(17, 1);
    /// batch.update(17, -1);
    /// batch.update(14, -1);
    /// assert_eq!(batch.len(), 1);
    ///```
    #[inline]
    pub fn len(&mut self) -> (n: usize)
        requires old(self).wf(), old(self).wf_ord(),
        ensures self.wf(), self.wf_ord(), n == self@.len(), Self::keys_subset(self@, old(self)@), self.exact() == old(self).exact(),
            key_laws::<T>() ==> canonical(self@),
            self.exact() && key_laws::<T>() ==> zmset_of(self@) == zmset_of(old(self)@),
            self.exact() ==> abs_sum(self@) <= abs_sum(old(self)@),
    {
        self.compact();
        self.updates.len()
    }

    /// Drains `self` into `other`.
    ///
    /// This method has similar a effect to calling `other.extend(self.drain())`, but has the
    /// opportunity to optimize this to a `::std::mem::swap(self, other)` when `other` is empty.
    /// As many uses of this method are to propagate updates, this optimization can be quite
    /// handy.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::ChangeBatch;
    ///
    /// let mut batch1 = ChangeBatch::<usize>::new_from(17, 1);
    /// let mut batch2 = ChangeBatch::new();
    /// batch1.drain_into(&mut batch2);
    /// assert!(batch1.is_empty());
    /// assert!(!batch2.is_empty());
    ///```
    #[inline]
    pub fn drain_into(&mut self, other: &mut ChangeBatch<T, X>) where T: Clone
        requires old(self).wf(), old(other).wf(), old(self).wf_ord(), old(other).wf_ord(),
        ensures self.wf(), other.wf(), self.wf_ord(), other.wf_ord(), self@.len() == 0,
            // [D3] `other` gains `self`'s multiset; exact while the magnitudes fit an `i64`
            // (both flags become the conjunction: the contents moved)
            other.exact() == (old(self).exact() && old(other).exact() && abs_sum(old(self)@) + abs_sum(old(other)@) <= i64::MAX),
            self.exact() == other.exact(),
            other.exact() && key_laws::<T>() ==> zmset_of(other@) == zmset_of(old(other)@).add(zmset_of(old(self)@)),
            other.exact() ==> abs_sum(other@) <= abs_sum(old(self)@) + abs_sum(old(other)@),
    {
        let ghost both = self.exact@ && other.exact@ && abs_sum(self.updates@) + abs_sum(other.updates@) <= i64::MAX;
        if other.updates.is_empty() {
            ::std::mem::swap(self, other);
            self.exact = crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(both));
            other.exact = crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(both));
            proof {
                lemma_zmset_of_wf(old(self).updates@);
                lemma_add_empty(zmset_of(old(self).updates@));
                lemma_add_comm(zmset_of(old(self).updates@), ZMset::<T>::empty());
            }
        }
        else {
            proof {
                lemma_abs_sum_add(old(other).updates@, old(self).updates@);
                lemma_zmset_of_add(old(other).updates@, old(self).updates@);
            }
            other.extend(self.updates.drain(..));
            self.clean = 0;
            self.exact = crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(both));
            other.exact = crate::ports::timely::shims::ghost::ExactFlag::set(Ghost(both));
        }
    }

    /// Compact the internal representation.
    ///
    /// This method sort `self.updates` and consolidates elements with equal item, discarding
    /// any whose accumulation is zero. It is optimized to only do this if the number of dirty
    /// elements is non-zero.
    #[inline]
    pub fn compact(&mut self)
        requires old(self).wf(), old(self).wf_ord(),
        ensures self.wf(), self.wf_ord(), self.spec_clean() == self@.len(), Self::keys_subset(self@, old(self)@),
            self.exact() == old(self).exact(),
            // [D3] canonical form, the same multiset (exactly, while the magnitudes fit an `i64`)
            key_laws::<T>() ==> canonical(self@),
            self.exact() && key_laws::<T>() ==> zmset_of(self@) == zmset_of(old(self)@),
            self.exact() ==> abs_sum(self@) <= abs_sum(old(self)@),
    {
        if self.clean < self.updates.len() && self.updates.len() > 1 {
            // [D2, T6] `sort_unstable_by(|x,y| x.0.cmp(&y.0))` is the shim's `sort_by_first_key`
            // (the same call inside; a permutation, sorted by `cmp`'s spec).
            self.updates.sort_by_first_key();
            proof { Self::lemma_contains_keys_subset(self.updates@, old(self).updates@); }
            let ghost sorted = self.updates@;
            proof {
                lemma_abs_sum_perm(sorted, old(self).updates@);
                assert forall|t: T| #[trigger] key_sum(sorted, t) == key_sum(old(self).updates@, t) by {
                    lemma_key_sum_perm(sorted, old(self).updates@, t);
                }
            }
            let n = self.updates.len();
            for i in 0 .. n - 1
                invariant n == self.updates@.len(), n > 1,
                    forall|j: int| 0 <= j < n ==> (#[trigger] self.updates@[j]).0 == sorted[j].0,
                    // [D3] the merge keeps every count and never grows the magnitudes (exactly,
                    // while they fit an `i64`); the first of two adjacent equal keys is zeroed
                    abs_sum(sorted) <= i64::MAX ==> abs_sum(self.updates@) <= abs_sum(sorted),
                    key_laws::<T>() && abs_sum(sorted) <= i64::MAX
                        ==> forall|t: T| #[trigger] key_sum(self.updates@, t) == key_sum(sorted, t),
                    key_laws::<T>() ==> forall|j: int| 0 <= j < i && (#[trigger] self.updates@[j]).0 == self.updates@[j + 1].0
                        ==> self.updates@[j].1 == 0,
            {
                if self.updates[i].0 == self.updates[i+1].0 {
                    let ghost cur = self.updates@;
                    proof { lemma_abs_sum_pair(cur, i as int, i + 1); }
                    // [port, D2, T8] `+=` on the accumulated delta can overflow i64 (the
                    // original wraps in release and panics in debug); the wrap is made
                    // explicit, so the port's release behaviour is the original's. A bound
                    // that rules the overflow out is the coupling's (D3), not this module's.
                    // [port, P-2, T34] `self.updates[k].1 = d` through `DerefMut` as `set_delta(k, d)`
                    // (the inline representation has no `DerefMut` to a `Vec`)
                    let d = crate::ports::timely::shims::num::wrapping_add_i64(self.updates[i+1].1, self.updates[i].1);
                    self.updates.set_delta(i+1, d);
                    let ghost mid = self.updates@;
                    self.updates.set_delta(i, 0);
                    proof {
                        let fin = self.updates@;
                        assert(mid == cur.update(i + 1, mid[i + 1]));
                        assert(fin == mid.update(i as int, fin[i as int]));
                        lemma_abs_sum_update(cur, i + 1, mid[i + 1]);
                        lemma_abs_sum_update(mid, i as int, fin[i as int]);
                        if key_laws::<T>() && abs_sum(sorted) <= i64::MAX {
                            assert forall|t: T| #[trigger] key_sum(fin, t) == key_sum(sorted, t) by {
                                lemma_key_sum_update(cur, i + 1, mid[i + 1], t);
                                lemma_key_sum_update(mid, i as int, fin[i as int], t);
                            }
                        }
                    }
                }
            }

            assert(Self::keys_subset(self.updates@, sorted));
            let ghost merged = self.updates@;
            proof {
                if key_laws::<T>() {
                    assert(sorted_le(merged));
                    lemma_sorted_only_last(merged);
                    lemma_filter_canonical(merged);
                }
            }
            // [D2] `retain(|x| x.1 != 0)` is the shim's `retain_nonzero` (the same call inside;
            // exactly the non-zero entries, in order).
            self.updates.retain_nonzero();
            proof {
                assert forall|i: int| 0 <= i < self.updates@.len() implies merged.contains(#[trigger] self.updates@[i]) by {
                    merged.lemma_filter_contains_rev(nonzero_delta::<T>(), self.updates@[i]);
                }
                Self::lemma_contains_keys_subset(self.updates@, merged);
                Self::lemma_keys_subset_trans(self.updates@, merged, sorted);
                Self::lemma_keys_subset_trans(self.updates@, sorted, old(self).updates@);
                assert forall|t: T| #[trigger] key_sum(self.updates@, t) == key_sum(merged, t) by {
                    lemma_filter_nonzero_sums(merged, t);
                }
                lemma_filter_nonzero_sums(merged, old(self).updates@[0].0);
                if key_laws::<T>() && abs_sum(old(self).updates@) <= i64::MAX {
                    assert forall|t: T| #[trigger] key_sum(self.updates@, t) == key_sum(old(self).updates@, t) by {
                        assert(key_sum(merged, t) == key_sum(sorted, t));
                    }
                    lemma_zmset_of_ext(self.updates@, old(self).updates@);
                }
            }
        } else {
            assert(Self::keys_subset(self.updates@, old(self).updates@));
            proof {
                if self.updates@.len() > 1 {
                    assert(self.updates@.take(self.clean as int) =~= self.updates@);
                }
            }
        }
        self.clean = self.updates.len();
        proof { assert(self.updates@.take(self.clean as int) =~= self.updates@); }
    }

    /// Maintain the bounds of pending (non-compacted) updates versus clean (compacted) data.
    /// This function tries to minimize work by only compacting if enough work has accumulated.
    fn maintain_bounds(&mut self)
        requires old(self).wf(), old(self).wf_ord(),
        ensures self.wf(), self.wf_ord(), Self::keys_subset(self@, old(self)@), self.exact() == old(self).exact(),
            self.exact() && key_laws::<T>() ==> zmset_of(self@) == zmset_of(old(self)@),
            self.exact() ==> abs_sum(self@) <= abs_sum(old(self)@),
    {
        // if we have more than 32 elements and at least half of them are not clean, compact
        if self.updates.len() > 32 && self.updates.len() >> 1 >= self.clean {
            self.compact()
        }
    }
}

impl<T, const X: usize> Default for ChangeBatch<T, X> {
    fn default() -> (r: Self)
        ensures r@.len() == 0, r.wf(), r.spec_clean() == 0, r.exact(),
    {
        Self::new()
    }
}

} // verus!

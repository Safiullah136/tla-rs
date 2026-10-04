//! Port of timely-dataflow `timely/src/progress/change_batch.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! A collection of updates of the form `(T, i64)`.

use crate::ports::timely::shims::serde::{Deserialize, Serialize};
use crate::ports::timely::shims::smallvec::SmallVec;
use vstd::prelude::*;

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
}

impl<T, const X: usize> View for ChangeBatch<T, X> {
    type V = Seq<(T, i64)>;
    closed spec fn view(&self) -> Seq<(T, i64)> {
        self.updates@
    }
}

impl<T, const X: usize> ChangeBatch<T, X> {
    /// [D2] The clean prefix is a prefix: the one fact the methods maintain.
    pub closed spec fn wf(&self) -> bool {
        self.clean <= self.updates@.len()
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
        ensures r@.len() == self@.len(), self.wf() ==> r.wf(),
    {
        ChangeBatch { updates: self.updates.clone(), clean: self.clean }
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
        ensures r@.len() == 0, r.wf(),
    {
        ChangeBatch {
            updates: SmallVec::new(),
            clean: 0,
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
        ensures r@.len() == 0, r.wf(),
    {
        ChangeBatch {
            updates: SmallVec::with_capacity(capacity),
            clean: 0,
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
        ensures self@.len() == 0, self.wf(),
    {
        self.updates.clear();
        self.clean = 0;
    }
}

impl<T, const X: usize> ChangeBatch<T, X>
where
    T: Ord,
{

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
        ensures r.wf(),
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
        requires old(self).wf(),
        ensures self.wf(), Self::keys_subset(self@, old(self)@.push((item, value))),
    {
        self.updates.push((item, value));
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
        requires old(self).wf(),
        ensures self.wf(),
            // for an iterator that obeys vstd's laws (the port's all do): no key but the old and the yielded
            vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&iterator)
                ==> Self::keys_subset(self@, old(self)@ + vstd::std_specs::iter::IteratorSpec::remaining(&iterator)),
    {
        self.updates.extend(iterator);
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
    pub fn into_inner(self) -> SmallVec<[(T, i64); X]>
        requires self.wf(),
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
        requires old(self).wf(),
        ensures self.wf(), Self::keys_subset(self@, old(self)@),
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
        requires old(self).wf(),
        ensures self@.len() == 0, self.wf(),
            vstd::std_specs::iter::IteratorSpec::decrease(&d) is Some,
            // what the drain yields: the compacted entries, whose keys are the old keys
            Self::keys_subset(vstd::std_specs::iter::IteratorSpec::remaining(&d), old(self)@),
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
        requires old(self).wf(),
        ensures self.wf(), Self::keys_subset(self@, old(self)@), r ==> self@.len() == 0,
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
        requires old(self).wf(),
        ensures self.wf(), n == self@.len(), Self::keys_subset(self@, old(self)@),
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
        requires old(self).wf(), old(other).wf(),
        ensures self.wf(), other.wf(), self@.len() == 0,
    {
        if other.updates.is_empty() {
            ::std::mem::swap(self, other);
        }
        else {
            other.extend(self.updates.drain(..));
            self.clean = 0;
        }
    }

    /// Compact the internal representation.
    ///
    /// This method sort `self.updates` and consolidates elements with equal item, discarding
    /// any whose accumulation is zero. It is optimized to only do this if the number of dirty
    /// elements is non-zero.
    #[inline]
    pub fn compact(&mut self)
        ensures self.wf(), self.spec_clean() == self@.len(), Self::keys_subset(self@, old(self)@),
    {
        if self.clean < self.updates.len() && self.updates.len() > 1 {
            // [D2, T6] `sort_unstable_by` is the shim's method (a permutation), the call verbatim.
            self.updates.sort_unstable_by(|x,y| x.0.cmp(&y.0));
            proof { Self::lemma_contains_keys_subset(self.updates@, old(self).updates@); }
            let ghost sorted = self.updates@;
            let n = self.updates.len();
            for i in 0 .. n - 1
                invariant n == self.updates@.len(), n > 1,
                    forall|j: int| 0 <= j < n ==> (#[trigger] self.updates@[j]).0 == sorted[j].0,
            {
                if self.updates[i].0 == self.updates[i+1].0 {
                    // [port, D2, T8] `+=` on the accumulated delta can overflow i64 (the
                    // original wraps in release and panics in debug); the wrap is made
                    // explicit, so the port's release behaviour is the original's. A bound
                    // that rules the overflow out is the coupling's (D3), not this module's.
                    self.updates[i+1].1 = crate::ports::timely::shims::num::wrapping_add_i64(self.updates[i+1].1, self.updates[i].1);
                    self.updates[i].1 = 0;
                }
            }

            assert(Self::keys_subset(self.updates@, sorted));
            let ghost merged = self.updates@;
            // [D2] `retain` is the shim's method (a subsequence), the call verbatim.
            self.updates.retain(|x| x.1 != 0);
            proof {
                Self::lemma_contains_keys_subset(self.updates@, merged);
                Self::lemma_keys_subset_trans(self.updates@, merged, sorted);
                Self::lemma_keys_subset_trans(self.updates@, sorted, old(self).updates@);
            }
        } else {
            assert(Self::keys_subset(self.updates@, old(self).updates@));
        }
        self.clean = self.updates.len();
    }

    /// Maintain the bounds of pending (non-compacted) updates versus clean (compacted) data.
    /// This function tries to minimize work by only compacting if enough work has accumulated.
    fn maintain_bounds(&mut self)
        requires old(self).wf(),
        ensures self.wf(), Self::keys_subset(self@, old(self)@),
    {
        // if we have more than 32 elements and at least half of them are not clean, compact
        if self.updates.len() > 32 && self.updates.len() >> 1 >= self.clean {
            self.compact()
        }
    }
}

impl<T, const X: usize> Default for ChangeBatch<T, X> {
    fn default() -> (r: Self)
        ensures r@.len() == 0, r.wf(),
    {
        Self::new()
    }
}

} // verus!

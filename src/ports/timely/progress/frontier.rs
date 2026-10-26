//! Port of timely-dataflow `timely/src/progress/frontier.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! Tracks minimal sets of mutually incomparable elements of a partial order.

use crate::ports::timely::shims::serde::{Deserialize, Serialize};
use crate::ports::timely::shims::smallvec::SmallVec;

use crate::ports::timely::progress::ChangeBatch;
use crate::ports::timely::order::{PartialOrder, TotalOrder};
use vstd::prelude::*;
// [D3] the abstraction: the antichain's updates as a multiset, its frontier as that multiset's frontier
use crate::ports::timely::alpha::{antichain_laws, key_laws, po_of, in_frontier, is_frontier_of, zmset_of, zmset_step, units,
    canonical, abs_sum, abs_i64, lemma_zmset_of_push, lemma_zmset_of_zcount, lemma_key_sum_absent, lemma_canonical_distinct,
    lemma_frontier_of_empty, lemma_frontier_keeps_nonpos, lemma_frontier_keeps_dominated, lemma_frontier_keeps_outside,
    lemma_frontier_insert, lemma_frontier_skip, lemma_is_frontier_of_same, lemma_frontier_mset_same, lemma_units_frontier_mset,
    lemma_zmset_of_wf, keys_among, lemma_keys_among_weaken, lemma_keys_among_push};
use crate::ports::timely::shims::ghost::clone_of;
use crate::protocol::Timely::zmset::{ZMset, lemma_add_assoc, lemma_add_comm, lemma_add_empty, lemma_sub_self, lemma_neg_wf};
use crate::protocol::Timely::propagate::{frontier_mset, frontier_changes};
use vstd::std_specs::iter::IteratorSpec;
use vstd::std_specs::cmp::OrdSpec;

// [port, D2] Inside `verus!` (ledger: docs/ghost-log/timely/port-audit.md §4.3).
// Views: an `Antichain` and an `AntichainRef` are their element sequences; a
// `MutableAntichain` is well-formed when its two change batches are.
verus! {

/// A set of mutually incomparable elements.
///
/// An antichain is a set of partially ordered elements, each of which is incomparable to the others.
/// This antichain implementation allows you to repeatedly introduce elements to the antichain, and
/// which will evict larger elements to maintain the *minimal* antichain, those incomparable elements
/// no greater than any other element.
///
/// Two antichains are equal if they contain the same set of elements, even if in different orders.
/// This can make equality testing quadratic, though linear in the common case that the sequences
/// are identical.
#[derive(Debug)]
pub struct Antichain<T> {
    elements: SmallVec<[T; 1]>
}

impl<T> View for Antichain<T> {
    type V = Seq<T>;
    closed spec fn view(&self) -> Seq<T> {
        self.elements@
    }
}

// [port, D3, T3] `xs.iter().any(|x| x.less_equal(time))` / `.any(|x| x.less_than(time))`: the
// slice iterator's `any` is std's own override (vstd's `Iterator::any` contract does not apply),
// so the two loops are spelled out once, with the contract the callers need.
/// [D4] The order's spec is a reflexive, transitive relation specified by `less_equal` (what the
/// antichain contracts need of `T`; `laws_hold` gives it for timestamps and summaries). Opaque:
/// transitivity instantiates without bound in a large context; revealed where a proof needs it.
#[verifier::opaque]
pub open spec fn order_po<T: PartialOrder>() -> bool {
    &&& <T as PartialOrder>::obeys_order_spec()
    &&& forall|a: T| #[trigger] a.spec_less_equal(&a)
    &&& forall|a: T, b: T, c: T| #[trigger] a.spec_less_equal(&b) && #[trigger] b.spec_less_equal(&c) ==> a.spec_less_equal(&c)
}

/// [D4] Some element of `cur` is at or below `s` (an inner existential, kept as its own function so
/// that quantifiers over it have ground triggers).
pub open spec fn dom_in<T: PartialOrder>(cur: Seq<T>, s: T) -> bool {
    exists|y: int| 0 <= y < cur.len() && (#[trigger] cur[y]).spec_less_equal(&s)
}

pub fn any_less_equal<T: PartialOrder<O>, O>(xs: &[T], time: &O) -> (r: bool)
    ensures <T as PartialOrder<O>>::obeys_order_spec()
        ==> r == exists|i: int| 0 <= i < xs@.len() && (#[trigger] xs@[i]).spec_less_equal(time),
{
    for i in 0..xs.len()
        invariant <T as PartialOrder<O>>::obeys_order_spec()
            ==> forall|j: int| 0 <= j < i ==> !(#[trigger] xs@[j]).spec_less_equal(time),
    {
        if xs[i].less_equal(time) {
            return true;
        }
    }
    false
}

pub fn any_less_than<T: PartialOrder<O>, O>(xs: &[T], time: &O) -> (r: bool)
    ensures <T as PartialOrder<O>>::obeys_order_spec()
        ==> r == exists|i: int| 0 <= i < xs@.len() && (#[trigger] xs@[i]).spec_less_than(time),
{
    for i in 0..xs.len()
        invariant <T as PartialOrder<O>>::obeys_order_spec()
            ==> forall|j: int| 0 <= j < i ==> !(#[trigger] xs@[j]).spec_less_than(time),
    {
        if xs[i].less_than(time) {
            return true;
        }
    }
    false
}

impl<T: PartialOrder> Antichain<T> {
    /// Updates the `Antichain` if the element is not greater than or equal to some present element.
    ///
    /// Returns `true` if element is added to the set
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::new();
    /// assert!(frontier.insert(2));
    /// assert!(!frontier.insert(3));
    ///```
    // [port, D4, T3] `self.elements.iter().any(|x| x.less_equal(&element))` as the helper loop
    // `any_less_equal`, `retain(|x| !element.less_equal(x))` as the shim's `retain_not_above`: the
    // same tests, so that the method can carry its contract (what `summarize_outputs` needs).
    pub fn insert(&mut self, element: T) -> (r: bool)
        ensures
            !r ==> self@ == old(self)@,
            <T as PartialOrder>::obeys_order_spec() ==> r == !(exists|i: int| 0 <= i < old(self)@.len() && (#[trigger] old(self)@[i]).spec_less_equal(&element)),
            <T as PartialOrder>::obeys_order_spec() && r ==> self@ == old(self)@.filter(|x: T| !element.spec_less_equal(&x)).push(element),
    {
        if !any_less_equal(self.elements.as_slice(), &element) {
            self.elements.retain_not_above(&element);
            self.elements.push(element);
            true
        }
        else {
            false
        }
    }

    /// Updates the `Antichain` if the element is not greater than or equal to some present element.
    ///
    /// Returns `true` if element is added to the set
    ///
    /// Accepts a reference to an element, which is cloned when inserting.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::new();
    /// assert!(frontier.insert_ref(&2));
    /// assert!(!frontier.insert(3));
    ///```
    /// [D4] What one `insert` does to domination (`prev` the elements before, `after` the elements
    /// after, `inserted` its result): every old element is still dominated, the element offered
    /// is dominated (by itself, or by what refused it), and nothing but old elements and the
    /// offered one is present.
    pub proof fn lemma_insert_dominates(prev: Seq<T>, after: Seq<T>, element: T, inserted: bool)
        requires
            order_po::<T>(),
            !inserted ==> after == prev && dom_in(prev, element),
            inserted ==> after == prev.filter(|x: T| !element.spec_less_equal(&x)).push(element),
        ensures
            forall|x: int| 0 <= x < prev.len() ==> dom_in(after, #[trigger] prev[x]),
            dom_in(after, element),
            forall|y: int| 0 <= y < after.len() ==> prev.contains(#[trigger] after[y]) || after[y] == element,
    {
        reveal(order_po);
        if inserted {
            let pred = |x: T| !element.spec_less_equal(&x);
            let f = prev.filter(pred);
            let last = after.len() - 1;
            assert(after[last] == element);
            assert forall|x: int| 0 <= x < prev.len() implies dom_in(after, #[trigger] prev[x]) by {
                if element.spec_less_equal(&prev[x]) {
                    assert(after[last].spec_less_equal(&prev[x]));
                } else {
                    prev.lemma_filter_contains(pred, x);
                    let y = choose|y: int| 0 <= y < f.len() && f[y] == prev[x];
                    assert(after[y] == prev[x]);
                    assert(after[y].spec_less_equal(&prev[x]));
                }
            }
            assert(after[last].spec_less_equal(&element));
            assert forall|y: int| 0 <= y < after.len() implies prev.contains(#[trigger] after[y]) || after[y] == element by {
                if y < f.len() {
                    prev.lemma_filter_contains_rev(pred, f[y]);
                }
            }
        } else {
            assert forall|x: int| 0 <= x < prev.len() implies dom_in(after, #[trigger] prev[x]) by {
                assert(after[x].spec_less_equal(&prev[x]));
            }
            assert forall|y: int| 0 <= y < after.len() implies prev.contains(#[trigger] after[y]) || after[y] == element by {}
        }
    }

    // [port, D4, T3 / T16] as `insert`; `element.clone()` as `clone_of` (G10).
    pub fn insert_ref(&mut self, element: &T) -> (r: bool) where T: Clone
        ensures
            !r ==> self@ == old(self)@,
            <T as PartialOrder>::obeys_order_spec() ==> r == !(exists|i: int| 0 <= i < old(self)@.len() && (#[trigger] old(self)@[i]).spec_less_equal(element)),
            <T as PartialOrder>::obeys_order_spec() && r ==> self@ == old(self)@.filter(|x: T| !element.spec_less_equal(&x)).push(*element),
    {
        if !any_less_equal(self.elements.as_slice(), element) {
            self.elements.retain_not_above(element);
            self.elements.push(crate::ports::timely::shims::ghost::clone_of(element));
            true
        }
        else {
            false
        }
    }

    /// Updates the `Antichain` if the element is not greater than or equal to some present element.
    /// If the antichain needs updating, it uses the `to_owned` closure to convert the element into
    /// a `T`.
    ///
    /// Returns `true` if element is added to the set
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::new();
    /// assert!(frontier.insert_with(&2, |x| *x));
    /// assert!(!frontier.insert(3));
    ///```
    pub fn insert_with<O: PartialOrder<T>, F: FnOnce(&O) -> T>(&mut self, element: &O, to_owned: F) -> bool where T: PartialOrder<O>
        requires to_owned.requires((element,)),
    {
        if !self.elements.iter().any(|x| x.less_equal(element)) {
            self.elements.retain(|x| !element.less_equal(x));
            self.elements.push(to_owned(element));
            true
        }
        else {
            false
        }
    }

    /// Reserves capacity for at least additional more elements to be inserted in the given `Antichain`
    pub fn reserve(&mut self, additional: usize) {
        self.elements.reserve(additional);
    }

    /// Performs a sequence of insertion and returns `true` iff any insertion does.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::new();
    /// assert!(frontier.extend(Some(3)));
    /// assert!(frontier.extend(vec![2, 5]));
    /// assert!(!frontier.extend(vec![3, 4]));
    ///```
    // [port, D2, T3] `IntoIterator` → `Iterator` (Verus does not resolve `IntoIterator::IntoIter`;
    // callers add `.into_iter()`), and the `for` over a generic iterator as `while let` (no measure).
    #[verifier::exec_allows_no_decreases_clause]
    pub fn extend<I: Iterator<Item=T>>(&mut self, iterator: I) -> bool {
        let mut added = false;
        let mut iterator = iterator;
        while let Some(element) = iterator.next() {
            added = self.insert(element) || added;
        }
        added
    }

    /// Returns `true` if any item in the antichain is strictly less than the argument.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::from_elem(2);
    /// assert!(frontier.less_than(&3));
    /// assert!(!frontier.less_than(&2));
    /// assert!(!frontier.less_than(&1));
    ///
    /// frontier.clear();
    /// assert!(!frontier.less_than(&3));
    ///```
    #[inline]
    pub fn less_than(&self, time: &T) -> (r: bool)
        ensures <T as PartialOrder>::obeys_order_spec() ==> r == exists|i: int| 0 <= i < self@.len() && (#[trigger] self@[i]).spec_less_than(time),
    {
        // [port, D3, T3] `self.elements.iter().any(|x| x.less_than(time))` as the helper loop
        let xs = self.elements.as_slice();
        let r = any_less_than(xs, time);
        proof {
            assert(xs@ == self@);
            if <T as PartialOrder>::obeys_order_spec() {
                assert(r == exists|i: int| 0 <= i < xs@.len() && (#[trigger] xs@[i]).spec_less_than(time));
            }
        }
        r
    }

    /// Returns `true` if any item in the antichain is less than or equal to the argument.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::from_elem(2);
    /// assert!(frontier.less_equal(&3));
    /// assert!(frontier.less_equal(&2));
    /// assert!(!frontier.less_equal(&1));
    ///
    /// frontier.clear();
    /// assert!(!frontier.less_equal(&3));
    ///```
    #[inline]
    pub fn less_equal(&self, time: &T) -> (r: bool)
        ensures <T as PartialOrder>::obeys_order_spec() ==> r == exists|i: int| 0 <= i < self@.len() && (#[trigger] self@[i]).spec_less_equal(time),
    {
        // [port, D3, T3] `self.elements.iter().any(|x| x.less_equal(time))` as the helper loop
        let xs = self.elements.as_slice();
        let r = any_less_equal(xs, time);
        proof {
            assert(xs@ == self@);
            if <T as PartialOrder>::obeys_order_spec() {
                assert(r == exists|i: int| 0 <= i < xs@.len() && (#[trigger] xs@[i]).spec_less_equal(time));
            }
        }
        r
    }

    /// Returns `true` if every element of `other` is greater or equal to some element of `self`.
    #[deprecated(since="0.12.0", note="please use `PartialOrder::less_equal` instead")]
    #[inline]
    pub fn dominates(&self, other: &Antichain<T>) -> bool {
        <Self as PartialOrder>::less_equal(self, other)
    }
}

} // verus!

// [port, D2] The std conversion traits stay outside `verus!` (their trait
// specs in vstd are not what the port needs); `.into_iter()` for T3.
impl<T: PartialOrder> std::iter::FromIterator<T> for Antichain<T> {
    fn from_iter<I>(iterator: I) -> Self
    where
        I: IntoIterator<Item=T>
    {
        let mut result = Self::new();
        result.extend(iterator.into_iter());
        result
    }
}

verus! {

impl<T> Antichain<T> {

    /// Creates a new empty `Antichain`.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::<u32>::new();
    ///```
    pub fn new() -> (r: Antichain<T>) ensures r@.len() == 0 { Antichain { elements: SmallVec::new() } }

    /// Creates a new empty `Antichain` with space for `capacity` elements.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::<u32>::with_capacity(10);
    ///```
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            elements: SmallVec::with_capacity(capacity),
        }
    }

    /// Creates a new singleton `Antichain`.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::from_elem(2);
    ///```
    pub fn from_elem(element: T) -> (r: Antichain<T>)
        ensures r@ == seq![element],
    {
        let mut elements = SmallVec::with_capacity(1);
        elements.push(element);
        Antichain { elements }
    }

    /// Clears the contents of the antichain.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::from_elem(2);
    /// frontier.clear();
    /// assert!(frontier.elements().is_empty());
    ///```
    pub fn clear(&mut self) ensures self@.len() == 0 { self.elements.clear() }

    /// Drains the elements, leaving the allocation for reuse.
    // [port, D2, T3] `'_` in a return type is not accepted by Verus: the lifetime is named.
    pub fn drain<'a>(&'a mut self) -> (d: crate::ports::timely::shims::smallvec::Drain<'a, [T; 1]>)
        ensures self@.len() == 0, vstd::std_specs::iter::IteratorSpec::decrease(&d) is Some,
    { self.elements.drain(..) }

    /// Sorts the elements so that comparisons between antichains can be made.
    pub fn sort(&mut self) where T: Ord { self.elements.sort() }

    /// Reveals the elements in the antichain.
    ///
    /// This method is redundant with `<Antichain<T> as Deref>`, but the method
    /// is in such broad use that we probably don't want to deprecate it without
    /// some time to fix all things.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::from_elem(2);
    /// assert_eq!(frontier.elements(), &[2]);
    ///```
    // [port, D2, T3] `&self[..]` (a `RangeFull` index through `Deref`) has no vstd spec: the slice itself.
    #[inline] pub fn elements(&self) -> (r: &[T]) ensures r@ == self@ { &self.elements }

    /// Reveals the elements in the antichain.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::Antichain;
    ///
    /// let mut frontier = Antichain::from_elem(2);
    /// assert_eq!(&*frontier.borrow(), &[2]);
    ///```
    #[inline] pub fn borrow<'a>(&'a self) -> (r: AntichainRef<'a, T>) ensures r@ == self@ { AntichainRef::new(&self.elements) }}

} // verus!

// [port, D2] Equality stays outside `verus!` (`zip` has no vstd spec; no
// verified code compares antichains).
impl<T: PartialEq> PartialEq for Antichain<T> {
    fn eq(&self, other: &Self) -> bool {
        // Lengths should be the same, with the option for fast acceptance if identical.
        self.elements().len() == other.elements().len() &&
        (
            self.elements().iter().zip(other.elements().iter()).all(|(t1,t2)| t1 == t2) ||
            self.elements().iter().all(|t1| other.elements().iter().any(|t2| t1.eq(t2)))
        )
    }
}

impl<T: Eq> Eq for Antichain<T> { }

verus! {

impl<T: PartialOrder> PartialOrder for Antichain<T> {
    // [D3] the intended order (every element of `other` is dominated); the exec runs iterator
    // closures, so this impl does not claim to obey it.
    open spec fn spec_less_equal(&self, other: &Self) -> bool {
        forall|j: int| #![trigger other@[j]] 0 <= j < other@.len() ==> exists|i: int| 0 <= i < self@.len() && (#[trigger] self@[i]).spec_less_equal(&other@[j])
    }
    open spec fn spec_less_than(&self, other: &Self) -> bool { false }
    open spec fn obeys_order_spec() -> bool { false }
    // [port, D3, T3] the trait's default body (the inherent `less_equal` takes a time, hence the path)
    fn less_than(&self, other: &Self) -> bool {
        <Self as PartialOrder>::less_equal(self, other) && self != other
    }
    fn less_equal(&self, other: &Self) -> bool {
        other.elements().iter().all(|t2| self.elements().iter().any(|t1| t1.less_equal(t2)))
    }
}

impl<T: Clone> Clone for Antichain<T> {
    fn clone(&self) -> (r: Self)
        ensures r@.len() == self@.len(),
    {
        Antichain { elements: self.elements.clone() }
    }
    // [port, D2] Verus does not support `clone_from`: the override is trusted (it reuses the buffer).
    #[verifier::external_body]
    fn clone_from(&mut self, source: &Self) {
        self.elements.clone_from(&source.elements)
    }
}

impl<T> Default for Antichain<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: TotalOrder> TotalOrder for Antichain<T> { }

impl<T: TotalOrder> Antichain<T> {
    /// Convert to the at most one element the antichain contains.
    // [port, D2, T3] `mut self` → a local; the `debug_assert!` is the precondition (prove-or-find).
    pub fn into_option(self) -> Option<T>
        requires self@.len() <= 1,
    {
        let mut this = self;
        debug_assert!(this.len() <= 1);
        this.elements.pop()
    }
    /// Return a reference to the at most one element the antichain contains.
    // [port, D2] the `debug_assert!` is the precondition (prove-or-find).
    pub fn as_option(&self) -> Option<&T>
        requires self@.len() <= 1,
    {
        debug_assert!(self.len() <= 1);
        self.elements.last()
    }
}

impl<T> ::std::ops::Deref for Antichain<T> {
    type Target = [T];
    fn deref(&self) -> (r: &[T])
        ensures r@ == self@,
    {
        &self.elements
    }
}

} // verus!

// [port, D2] Hashing and the std conversion traits stay outside `verus!`.
impl<T: Ord+std::hash::Hash> std::hash::Hash for Antichain<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let mut temp = self.elements.iter().collect::<Vec<_>>();
        temp.sort();
        for element in temp {
            element.hash(state);
        }
    }
}

impl<T: PartialOrder> From<Vec<T>> for Antichain<T> {
    fn from(vec: Vec<T>) -> Self {
        // TODO: We could reuse `vec` with some care.
        let mut temp = Antichain::new();
        for elem in vec.into_iter() { temp.insert(elem); }
        temp
    }
}

impl<T> From<Antichain<T>> for SmallVec<[T; 1]> {
    fn from(val: Antichain<T>) -> Self {
        val.elements
    }
}

impl<T> ::std::iter::IntoIterator for Antichain<T> {
    type Item = T;
    type IntoIter = crate::ports::timely::shims::smallvec::IntoIter<[T; 1]>;
    fn into_iter(self) -> Self::IntoIter {
        self.elements.into_iter()
    }
}

verus! {

/// An antichain based on a multiset whose elements frequencies can be updated.
///
/// The `MutableAntichain` maintains frequencies for many elements of type `T`, and exposes the set
/// of elements with positive count not greater than any other elements with positive count. The
/// antichain may both advance and retreat; the changes do not all need to be to elements greater or
/// equal to some elements of the frontier.
///
/// The type `T` must implement `PartialOrder` as well as `Ord`. The implementation of the `Ord` trait
/// is used to efficiently organize the updates for cancellation, and to efficiently determine the lower
/// bounds, and only needs to not contradict the `PartialOrder` implementation (that is, if `PartialOrder`
/// orders two elements, then so does the `Ord` implementation).
///
/// The `MutableAntichain` implementation is done with the intent that updates to it are done in batches,
/// and it is acceptable to rebuild the frontier from scratch when a batch of updates change it. This means
/// that it can be expensive to maintain a large number of counts and change few elements near the frontier.
// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
#[derive(Debug)]
pub struct MutableAntichain<T> {
    updates: ChangeBatch<T>,
    frontier: Vec<T>,
    changes: ChangeBatch<T>,
}

impl<T> MutableAntichain<T> {
    /// [D2] Both change batches are well-formed (what their methods require).
    pub closed spec fn wf(&self) -> bool {
        self.updates.wf() && self.changes.wf()
    }

    /// [D3] Everything is empty and exact: what `new` and `clear` leave, and what gives `wf_ord`
    /// and `tracks` for an ordered type (`lemma_fresh_wf_ord` / `lemma_fresh_tracks`; the bounds
    /// are not available here).
    pub closed spec fn fresh(&self) -> bool {
        &&& self.updates.spec_clean() == 0 && self.changes.spec_clean() == 0
        &&& self.updates@.len() == 0 && self.frontier@.len() == 0 && self.changes@.len() == 0
        &&& self.updates.exact() && self.changes.exact()
    }

    /// [D3] The pending frontier changes (the `changes` batch, drained by `update_iter`).
    pub closed spec fn spec_changes(&self) -> Seq<(T, i64)> {
        self.changes@
    }

    /// [D3] The batches' exactness flags (`ChangeBatch::exact`): the updates' multiset is the
    /// one the operations describe; the pending changes are the frontier deltas.
    pub closed spec fn updates_exact(&self) -> bool { self.updates.exact() }
    pub closed spec fn changes_exact(&self) -> bool { self.changes.exact() }

    /// [D2] The frontier, for contracts.
    pub closed spec fn spec_frontier(&self) -> Seq<T> {
        self.frontier@
    }

    /// [D3] The accumulated updates, for the view (the signed multiset they fold to).
    pub closed spec fn spec_updates(&self) -> Seq<(T, i64)> {
        self.updates@
    }
}

impl<T: Clone> Clone for MutableAntichain<T> {
    fn clone(&self) -> (r: Self)
        ensures self.wf() ==> r.wf(),
    {
        MutableAntichain { updates: self.updates.clone(), frontier: self.frontier.clone(), changes: self.changes.clone() }
    }
}

impl<T> MutableAntichain<T> {
    /// Creates a new empty `MutableAntichain`.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::MutableAntichain;
    ///
    /// let frontier = MutableAntichain::<usize>::new();
    /// assert!(frontier.is_empty());
    ///```
    #[inline]
    pub fn new() -> (r: MutableAntichain<T>)
        ensures r.wf(), r.fresh(), r.spec_frontier().len() == 0, r.spec_changes().len() == 0, r.spec_updates().len() == 0,
    {
        MutableAntichain {
            updates: ChangeBatch::new(),
            frontier:  Vec::new(),
            changes: ChangeBatch::new(),
        }
    }

    /// Removes all elements.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::MutableAntichain;
    ///
    /// let mut frontier = MutableAntichain::<usize>::new();
    /// frontier.clear();
    /// assert!(frontier.is_empty());
    ///```
    #[inline]
    pub fn clear(&mut self)
        ensures self.wf(), self.fresh(), self.spec_frontier().len() == 0, self.spec_changes().len() == 0, self.spec_updates().len() == 0,
    {
        self.updates.clear();
        self.frontier.clear();
        self.changes.clear();
    }

    /// Reveals the minimal elements with positive count.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::MutableAntichain;
    ///
    /// let mut frontier = MutableAntichain::<usize>::new();
    /// assert!(frontier.frontier().len() == 0);
    ///```
    // [port, D2, T3] `'_` in a return type is not accepted by Verus: the lifetime is named.
    #[inline]
    pub fn frontier<'a>(&'a self) -> (r: AntichainRef<'a, T>)
        ensures r@ == self.spec_frontier(),
    {
        AntichainRef::new(&self.frontier)
    }

    /// Creates a new singleton `MutableAntichain`.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::{AntichainRef, MutableAntichain};
    ///
    /// let mut frontier = MutableAntichain::from_elem(0u64);
    /// assert!(frontier.frontier() == AntichainRef::new(&[0u64]));
    ///```
    #[inline]
    pub fn from_elem(bottom: T) -> (r: MutableAntichain<T>)
    where
        T: Ord+Clone,
        ensures r.wf(), r.wf_ord(), r.spec_frontier() == seq![bottom], r.spec_changes().len() == 0,
            r.updates_exact(), r.changes_exact(),
            key_laws::<T>() ==> zmset_of(r.spec_updates()) == zmset_step(ZMset::<T>::empty(), (bottom, 1i64)),
    {
        // [port, D2, T3] `vec![bottom]` (a boxed-slice expansion) has no vstd spec: a push.
        let mut frontier = Vec::new();
        // [port, D3, T16] `.clone()` as the shim `clone_of` (G10: the clone is the value)
        frontier.push(clone_of(&bottom));
        MutableAntichain {
            updates: ChangeBatch::new_from(bottom, 1),
            frontier,
            changes: ChangeBatch::new(),
        }
    }

    /// Returns `true` if there are no elements in the `MutableAntichain`.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::MutableAntichain;
    ///
    /// let mut frontier = MutableAntichain::<usize>::new();
    /// assert!(frontier.is_empty());
    ///```
    #[inline]
    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self.spec_frontier().len() == 0),
    {
        self.frontier.is_empty()
    }

    /// Returns `true` if any item in the `MutableAntichain` is strictly less than the argument.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::MutableAntichain;
    ///
    /// let mut frontier = MutableAntichain::from_elem(1u64);
    /// assert!(!frontier.less_than(&0));
    /// assert!(!frontier.less_than(&1));
    /// assert!(frontier.less_than(&2));
    ///```
    #[inline]
    pub fn less_than<O>(&self, time: &O) -> bool
    where
        T: PartialOrder<O>,
    {
        self.frontier().less_than(time)
    }

    /// Returns `true` if any item in the `MutableAntichain` is less than or equal to the argument.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::MutableAntichain;
    ///
    /// let mut frontier = MutableAntichain::from_elem(1u64);
    /// assert!(!frontier.less_equal(&0));
    /// assert!(frontier.less_equal(&1));
    /// assert!(frontier.less_equal(&2));
    ///```
    #[inline]
    pub fn less_equal<O>(&self, time: &O) -> bool
    where
        T: PartialOrder<O>,
    {
        self.frontier().less_equal(time)
    }

    /// Applies updates to the antichain and enumerates any changes.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::{AntichainRef, MutableAntichain};
    ///
    /// let mut frontier = MutableAntichain::from_elem(1u64);
    /// let changes =
    /// frontier
    ///     .update_iter(vec![(1, -1), (2, 7)])
    ///     .collect::<Vec<_>>();
    ///
    /// assert!(frontier.frontier() == AntichainRef::new(&[2]));
    /// assert!(changes == vec![(1, -1), (2, 1)]);
    ///```
    // [port, D2, T3] `IntoIterator` → `Iterator` (callers add `.into_iter()`); the `for` over the
    // generic iterator as `while let` (no measure); `'_` named.
    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub fn update_iter<'a, I>(&'a mut self, updates: I) -> (d: crate::ports::timely::shims::smallvec::Drain<'a, [(T, i64); 2]>)
    where
        T: Clone + PartialOrder + Ord,
        I: Iterator<Item = (T, i64)>,
        requires old(self).wf(), old(self).wf_ord(), old(self).tracks(),
        ensures self.wf(), self.wf_ord(), self.tracks(), d.decrease() is Some, d.obeys_prophetic_iter_laws(),
            self.spec_changes().len() == 0,
            // [D3] exactness is sticky (the batches' rule over the yielded entries / the frontier deltas)
            self.updates_exact() ==> old(self).updates_exact(),
            self.changes_exact() ==> old(self).changes_exact(),
            // the updates' multiset gains the yielded entries
            updates.obeys_prophetic_iter_laws() && self.updates_exact() && antichain_laws::<T>()
                ==> zmset_of(self.spec_updates()) == zmset_of(old(self).spec_updates() + updates.remaining()),
            // the drained changes are the pending ones plus the frontier's delta
            updates.obeys_prophetic_iter_laws() && self.updates_exact() && self.changes_exact() && antichain_laws::<T>()
                ==> zmset_of(d.remaining()) == zmset_of(old(self).spec_changes()).add(
                        frontier_changes(po_of::<T>(), zmset_of(self.spec_updates()), zmset_of(old(self).spec_updates()))),
    {
        // track whether a rebuild is needed.
        let mut rebuild_required = false;
        let mut updates = updates;
        let ghost all = updates.remaining();
        let ghost obeys = updates.obeys_prophetic_iter_laws();
        let ghost fr0 = self.frontier@;
        let ghost ups0 = self.updates@;
        // [port, D3, T3] `while let Some(..) = updates.next()` as a `loop` with a `match`: Verus
        // keeps no exit information from a `while let`, and the proof needs "every entry was
        // yielded" afterwards (the loop's `ensures`).
        loop
            invariant self.wf(), self.wf_ord(),
                self.frontier@ == fr0, self.changes == old(self).changes,
                obeys == updates.obeys_prophetic_iter_laws(),
                obeys ==> updates.remaining().len() <= all.len() && updates.remaining() == all.skip(all.len() - updates.remaining().len()),
                self.updates.exact() ==> old(self).updates.exact(),
                // [D3] the processed entries are in the multiset
                obeys && self.updates.exact() && key_laws::<T>()
                    ==> zmset_of(self.updates@) == zmset_of(ups0 + all.take(all.len() - updates.remaining().len())),
                // while no rebuild is required, the frontier still lists the multiset's frontier
                !rebuild_required && antichain_laws::<T>() && self.updates.exact()
                    ==> is_frontier_of(fr0, zmset_of(self.updates@)),
            ensures obeys ==> updates.remaining().len() == 0,
        {
            let next = updates.next();
            if next.is_none() { break; }
            let (time, delta) = next.unwrap();
            let ghost before = self.updates@;
            // (the `while let` head has advanced the iterator: `k` counts this entry too)
            let ghost k = all.len() - updates.remaining().len();
            proof {
                if obeys {
                    assert(k >= 1);
                    assert(all.skip(k - 1).drop_first() =~= all.skip(k));
                    assert((time, delta) == all[k - 1]);
                    assert(all.take(k) =~= all.take(k - 1).push((time, delta)));
                    assert(ups0 + all.take(k) =~= (ups0 + all.take(k - 1)).push((time, delta)));
                    lemma_zmset_of_push(ups0 + all.take(k - 1), (time, delta));
                }
            }
            // If we do not yet require a rebuild, test whether we might require one
            // and set the flag in that case.
            if !rebuild_required {
                rebuild_required = self.requires_rebuild(&time, delta);
            }

            self.updates.update(time, delta);
            proof {
                if !rebuild_required && antichain_laws::<T>() && self.updates.exact() {
                    let m = zmset_of(before);
                    let po = po_of::<T>();
                    let beyond = exists|i: int| 0 <= i < fr0.len() && (#[trigger] fr0[i]).spec_less_than(&time);
                    let before_frontier = !(exists|i: int| 0 <= i < fr0.len() && (#[trigger] fr0[i]).spec_less_equal(&time));
                    assert(beyond || (delta < 0 && before_frontier));
                    if beyond {
                        let i = choose|i: int| 0 <= i < fr0.len() && (#[trigger] fr0[i]).spec_less_than(&time);
                        assert(fr0.contains(fr0[i]));
                        assert(in_frontier(m, fr0[i]));
                        assert(po.lt(fr0[i], time));
                        lemma_frontier_keeps_dominated(m, time, delta as int, fr0[i]);
                    } else {
                        assert forall|f: T| !(#[trigger] in_frontier(m, f) && po.le(f, time)) by {
                            if in_frontier(m, f) {
                                assert(fr0.contains(f));
                                let i = choose|i: int| 0 <= i < fr0.len() && fr0[i] == f;
                                assert(!fr0[i].spec_less_equal(&time));
                            }
                        }
                        lemma_frontier_keeps_outside(m, time, delta as int);
                    }
                    lemma_is_frontier_of_same(fr0, m, zmset_step(m, (time, delta)));
                }
            }
        }
        proof {
            if obeys {
                assert(updates.remaining().len() == 0);
                assert(all.take(all.len() - updates.remaining().len()) =~= all);
            }
        }

        let ghost ups1 = self.updates@;
        if rebuild_required {
            self.rebuild()
        }
        proof {
            if obeys && self.updates.exact() && self.changes.exact() && antichain_laws::<T>() {
                let po = po_of::<T>();
                let m_old = zmset_of(ups0);
                let m_new = zmset_of(self.updates@);
                assert(zmset_of(ups1) == m_new);
                lemma_units_frontier_mset(fr0, m_old);
                lemma_units_frontier_mset(self.frontier@, m_new);
                if rebuild_required {
                    // changes = old + units(fr0, -1) + units(frontier, 1) = old + (fm_new - fm_old)
                    let c0 = zmset_of(old(self).changes@);
                    let fm_old = frontier_mset(po, m_old);
                    let fm_new = frontier_mset(po, m_new);
                    lemma_add_assoc(c0, fm_old.neg(), fm_new);
                    lemma_add_comm(fm_old.neg(), fm_new);
                } else {
                    // the frontier is unchanged, and lists both multisets' frontiers
                    lemma_frontier_mset_same(fr0, m_new, m_old);
                    lemma_sub_self(frontier_mset(po, m_new));
                    lemma_zmset_of_wf(old(self).changes@);
                    lemma_add_empty(zmset_of(old(self).changes@));
                }
            }
        }
        self.changes.drain()
    }

    /// Tests whether applying `(time, delta)` will require a frontier rebuild.
    ///
    /// Factored out of [`Self::update_iter`] so it is generic only over `T` and not
    /// the iterator type, deduplicating the inlined `frontier.iter().any(...)` bodies
    /// across `update_iter` monomorphizations.
    fn requires_rebuild(&self, time: &T, delta: i64) -> (r: bool)
    where
        T: PartialOrder,
        ensures
            // [D3] no rebuild iff some frontier element is strictly below `time` (the update is
            // dominated), or the update is a removal at a `time` no frontier element is below
            <T as PartialOrder>::obeys_order_spec() ==> r == !(
                (exists|i: int| 0 <= i < self.frontier@.len() && (#[trigger] self.frontier@[i]).spec_less_than(time))
                || (delta < 0 && !(exists|i: int| 0 <= i < self.frontier@.len() && (#[trigger] self.frontier@[i]).spec_less_equal(time)))),
    {
        // Single-pass `for` loop (instead of two `Iterator::any` calls) avoids
        // monomorphizing `slice::Iter::any` over per-call-site closure types and
        // traverses `self.frontier` at most once.
        let mut beyond_frontier = false;
        let mut before_frontier = true;
        let ghost fr = self.frontier@;
        // [port, D3, T3] `for f in &self.frontier` as the named slice iterator (the loop's position
        // is what the contract above is proved from)
        for f in it: self.frontier.iter()
            invariant
                it.seq() == fr.as_ref(), it.index() <= fr.len(),
                <T as PartialOrder>::obeys_order_spec() ==> {
                    &&& beyond_frontier == exists|i: int| 0 <= i < it.index() && (#[trigger] fr[i]).spec_less_than(time)
                    &&& before_frontier == !(exists|i: int| 0 <= i < it.index() && (#[trigger] fr[i]).spec_less_equal(time))
                },
        {
            let ghost k = it.index();
            proof { assert(*f == fr[k]); }
            // [port, D3, T3] the early `break` as a guard (once both flags are set neither can
            // change, so the result is the same; Verus keeps no exit information from a `break`
            // out of a `for`)
            if !(beyond_frontier && !before_frontier) {
                if !beyond_frontier && f.less_than(time) {
                    beyond_frontier = true;
                }
                if before_frontier && f.less_equal(time) {
                    before_frontier = false;
                }
            }
        }
        !(beyond_frontier || (delta < 0 && before_frontier))
    }

    /// Rebuilds `self.frontier` from `self.updates`.
    ///
    /// This method is meant to be used for bulk updates to the frontier, and does more work than one might do
    /// for single updates, but is meant to be an efficient way to process multiple updates together. This is
    /// especially true when we want to apply very large numbers of updates.
    fn rebuild(&mut self)
    where
        T: Clone + PartialOrder + Ord,
        requires old(self).wf(), old(self).wf_ord(),
        ensures self.wf(), self.wf_ord(), self.tracks(),
            // [D3] the updates' multiset is kept (compaction), the frontier rebuilt from it, and
            // `changes` gains `-1` per old frontier element and `+1` per new one
            self.updates_exact() == old(self).updates_exact(),
            self.changes_exact() ==> old(self).changes_exact(),
            self.updates_exact() && key_laws::<T>() ==> zmset_of(self.spec_updates()) == zmset_of(old(self).spec_updates()),
            self.changes_exact() && key_laws::<T>() ==> zmset_of(self.spec_changes())
                == zmset_of(old(self).spec_changes()).add(zmset_of(units(old(self).spec_frontier(), -1i64))).add(zmset_of(units(self.spec_frontier(), 1i64))),
    {
        let ghost fr0 = self.frontier@;
        let ghost ch0 = self.changes@;
        // [port, D2, T3] `Vec::drain(..)` has no vstd spec: the shim's `drain_vec` (the same drain).
        for time in it: crate::ports::timely::shims::smallvec::drain_vec(&mut self.frontier)
            invariant self.updates.wf() && self.updates.wf_ord(), self.changes.wf() && self.changes.wf_ord(),
                self.updates == old(self).updates,
                it.seq() == fr0, it.index() <= fr0.len(),
                self.changes.exact() ==> old(self).changes.exact(),
                self.changes.exact() && key_laws::<T>() ==> zmset_of(self.changes@)
                    == zmset_of(ch0).add(zmset_of(units(fr0.take(it.index()), -1i64))),
        {
            let ghost k = it.index();
            proof { assert(time == fr0[k]); }
            self.changes.update(time, -1);
            proof {
                assert(units(fr0.take(k + 1), -1i64) =~= units(fr0.take(k), -1i64).push((time, -1i64)));
                lemma_zmset_of_push(units(fr0.take(k), -1i64), (time, -1i64));
                if self.changes.exact() && key_laws::<T>() {
                    lemma_add_assoc(zmset_of(ch0), zmset_of(units(fr0.take(k), -1i64)), ZMset::single(time, -1int));
                }
            }
        }
        proof { assert(fr0.take(fr0.len() as int) =~= fr0); assert(self.frontier@.len() == 0); }
        let ghost ch1 = self.changes@;
        let ghost ch1_exact = self.changes.exact();

        // build new frontier using strictly positive times.
        // as the times are sorted, we don't need to worry that we might displace frontier elements.
        // [port, D2, T3] `.filter(|x| x.1 > 0)` has no vstd spec: the test inside the loop.
        // [port, D3, T3] `self.updates.iter()` (= compact, then iterate) split in two so the
        // compacted list can be named by the invariant.
        self.updates.compact();
        let ghost ups = self.updates@;
        proof {
            // the empty frontier lists the empty multiset's frontier
            lemma_frontier_of_empty::<T>();
            assert(ups.take(0) =~= Seq::<(T, i64)>::empty());
            assert(self.frontier@ =~= Seq::<T>::empty());
        }
        for time in it: self.updates.unstable_internal_updates().iter()
            invariant self.changes.wf() && self.changes.wf_ord(), self.changes@ == ch1,
                self.updates@ == ups, self.updates.exact() == old(self).updates.exact(),
                it.seq() == ups.as_ref(), it.index() <= ups.len(),
                key_laws::<T>() ==> canonical(ups),
                // [D3] the frontier so far lists the frontier of the processed prefix …
                antichain_laws::<T>() && self.updates.exact()
                    ==> is_frontier_of(self.frontier@, zmset_of(ups.take(it.index()))),
                // … and consists of processed positive keys (hence below the current key by `Ord`)
                keys_among(self.frontier@, ups, it.index()),
        {
            let ghost k = it.index();
            let ghost fr = self.frontier@;
            let ghost m = zmset_of(ups.take(k));
            proof {
                assert(*time == ups[k]);
                assert(ups.take(k + 1) =~= ups.take(k).push(ups[k]));
                lemma_zmset_of_push(ups.take(k), ups[k]);
                if antichain_laws::<T>() && self.updates.exact() {
                    // the current key is new: canonical keys are distinct
                    assert(key_laws::<T>());
                    assert forall|j: int| 0 <= j < ups.take(k).len() implies (#[trigger] ups.take(k)[j]).0 != ups[k].0 by {
                        lemma_canonical_distinct(ups, j, k);
                    }
                    lemma_key_sum_absent(ups.take(k), ups[k].0);
                    lemma_zmset_of_zcount(ups.take(k), ups[k].0);
                    assert(m.zcount(ups[k].0) == 0);
                }
            }
            if time.1 > 0 {
                // [port, D3, T3] `self.frontier.iter().any(|f| f.less_equal(&time.0))` as the helper loop
                let dominated = any_less_equal(self.frontier.as_slice(), &time.0);
                if !dominated
                {
                    proof {
                        if antichain_laws::<T>() && self.updates.exact() {
                            assert forall|j: int| 0 <= j < fr.len() implies (#[trigger] fr[j]).cmp_spec(&time.0) == core::cmp::Ordering::Less by {
                                assert(keys_among(fr, ups, k));
                                assert(crate::ports::timely::alpha::positive_key(ups, k, fr[j]));
                                let i = choose|i: int| 0 <= i < k && (#[trigger] ups[i]).0 == fr[j] && ups[i].1 > 0;
                                assert(ups[i].0.cmp_spec(&ups[k].0) == core::cmp::Ordering::Less);
                            }
                            lemma_frontier_insert(m, fr, time.0, time.1 as int);
                        }
                        // the new frontier element is the current (positive) key
                        lemma_keys_among_push(fr, ups, k);
                    }
                    // [port, D3, T16] `.clone()` as the shim `clone_of` (G10: the clone is the value)
                    self.frontier.push(clone_of(&time.0));
                } else {
                    proof {
                        if antichain_laws::<T>() && self.updates.exact() {
                            let idx = choose|idx: int| 0 <= idx < fr.len() && (#[trigger] fr[idx]).spec_less_equal(&time.0);
                            lemma_frontier_skip(m, fr, time.0, time.1 as int, idx);
                        }
                        lemma_keys_among_weaken(fr, ups, k);
                    }
                }
            } else {
                proof {
                    if antichain_laws::<T>() && self.updates.exact() {
                        lemma_frontier_keeps_nonpos(m, time.0, time.1 as int);
                        lemma_is_frontier_of_same(fr, m, zmset_step(m, ups[k]));
                    }
                    lemma_keys_among_weaken(fr, ups, k);
                }
            }
            proof { assert(keys_among(self.frontier@, ups, k + 1)); }
        }
        proof { assert(ups.take(ups.len() as int) =~= ups); }

        let ghost fr1 = self.frontier@;
        for time in it: self.frontier.iter()
            invariant self.updates.wf() && self.updates.wf_ord(), self.changes.wf() && self.changes.wf_ord(),
                self.updates@ == ups, self.updates.exact() == old(self).updates.exact(), self.frontier@ == fr1,
                it.seq() == fr1.as_ref(), it.index() <= fr1.len(),
                self.changes.exact() ==> ch1_exact,
                self.changes.exact() && key_laws::<T>() ==> zmset_of(self.changes@)
                    == zmset_of(ch1).add(zmset_of(units(fr1.take(it.index()), 1i64))),
        {
            let ghost k = it.index();
            proof { assert(*time == fr1[k]); }
            // [port, D3, T16] `.clone()` as the shim `clone_of` (G10)
            self.changes.update(clone_of(time), 1);
            proof {
                assert(units(fr1.take(k + 1), 1i64) =~= units(fr1.take(k), 1i64).push((*time, 1i64)));
                lemma_zmset_of_push(units(fr1.take(k), 1i64), (*time, 1i64));
                if self.changes.exact() && key_laws::<T>() {
                    lemma_add_assoc(zmset_of(ch1), zmset_of(units(fr1.take(k), 1i64)), ZMset::single(*time, 1int));
                }
            }
        }
        proof { assert(fr1.take(fr1.len() as int) =~= fr1); }
    }

    /// Reports the count for a queried time.
    pub fn count_for<O>(&self, query_time: &O) -> i64
    where
        T: PartialEq<O>,
    {
        // [port, D2, T3] the `filter` / `map` / `sum` chain as a loop; [T8] the sum wraps as the
        // original's `sum()` does in release (the bound on counts is the coupling's, finding D2-1).
        let mut sum: i64 = 0;
        for td in self.updates.unstable_internal_updates().iter() {
            if td.0.eq(query_time) {
                sum = crate::ports::timely::shims::num::wrapping_add_i64(sum, td.1);
            }
        }
        sum
    }

    /// Reports the updates that form the frontier. Returns an iterator of timestamps and their frequency.
    ///
    /// Rebuilds the internal representation before revealing times and frequencies.
    // [port, D2, T3] `impl Iterator` in a return type is not accepted by Verus: the concrete iterator.
    pub fn updates<'a>(&'a mut self) -> (it: std::slice::Iter<'a, (T, i64)>)
    where
        T: Clone + PartialOrder + Ord,
        requires old(self).wf(), old(self).wf_ord(),
        ensures self.wf(), self.wf_ord(), self.tracks(),
            it.remaining() == self.spec_updates().as_ref(), it.decrease() is Some,
            key_laws::<T>() ==> canonical(self.spec_updates()),
            self.updates_exact() == old(self).updates_exact(),
            self.updates_exact() && key_laws::<T>() ==> zmset_of(self.spec_updates()) == zmset_of(old(self).spec_updates()),
            // [D3] the pending changes gain the frontier deltas, as `rebuild`'s (not drained here)
            self.changes_exact() ==> old(self).changes_exact(),
            self.changes_exact() && key_laws::<T>() ==> zmset_of(self.spec_changes())
                == zmset_of(old(self).spec_changes()).add(zmset_of(units(old(self).spec_frontier(), -1i64))).add(zmset_of(units(self.spec_frontier(), 1i64))),
    {
        self.rebuild();
        self.updates.iter()
    }
}

impl<T: Ord> MutableAntichain<T> {
    /// [D3] Both batches' compacted prefixes are canonical (the batches' `wf_ord`).
    pub closed spec fn wf_ord(&self) -> bool {
        self.updates.wf_ord() && self.changes.wf_ord()
    }

    /// A fresh antichain has `wf_ord` (nothing is compacted).
    pub proof fn lemma_fresh_wf_ord(&self)
        requires self.fresh(),
        ensures self.wf_ord(),
    {
    }
}

impl<T: PartialOrder + Ord> MutableAntichain<T> {
    /// [D3] The functional invariant: for a lawful element type, while the updates are exact,
    /// `frontier` lists (once each) the frontier of the updates' multiset: its minimal elements
    /// with positive count (`alpha::is_frontier_of`; the spec's `frontier`).
    pub closed spec fn tracks(&self) -> bool {
        antichain_laws::<T>() && self.updates.exact() ==> is_frontier_of(self.frontier@, zmset_of(self.updates@))
    }

    /// A fresh antichain tracks (the empty multiset has an empty frontier).
    pub proof fn lemma_fresh_tracks(&self)
        requires self.fresh(),
        ensures self.tracks(),
    {
        lemma_frontier_of_empty::<T>();
        assert(self.updates@ =~= Seq::<(T, i64)>::empty());
        assert(self.frontier@ =~= Seq::<T>::empty());
    }
}

impl<T> Default for MutableAntichain<T> {
    fn default() -> (r: Self)
        ensures r.wf(), r.fresh(),
    {
        Self::new()
    }
}

/// Extension trait for filtering time changes through antichains.
// [port, D7, T26] the supertrait `Iterator<Item = (T, i64)> + Sized` added, so that the method's
// contract can speak of the changes it filters (`update_iter`'s); the only impl is the blanket one
// over exactly such iterators, so no use changes.
pub trait MutableAntichainFilter<T: PartialOrder+Ord+Clone> : Iterator<Item = (T, i64)> + Sized {
    /// Filters time changes through an antichain.
    ///
    /// # Examples
    ///
    /// ```
    /// use timely::progress::frontier::{MutableAntichain, MutableAntichainFilter};
    ///
    /// let mut frontier = MutableAntichain::from_elem(1u64);
    /// let changes =
    /// vec![(1, -1), (2, 7)]
    ///     .filter_through(&mut frontier)
    ///     .collect::<Vec<_>>();
    ///
    /// assert!(changes == vec![(1, -1), (2, 1)]);
    /// ```
    // [port, D2, T3] `'_` named; the blanket impl is over `Iterator` (callers add `.into_iter()`).
    fn filter_through<'a>(self, antichain: &'a mut MutableAntichain<T>) -> (d: crate::ports::timely::shims::smallvec::Drain<'a, [(T,i64); 2]>)
        requires old(antichain).wf(), old(antichain).wf_ord(), old(antichain).tracks(),
        ensures antichain.wf(), antichain.wf_ord(), antichain.tracks(), vstd::std_specs::iter::IteratorSpec::decrease(&d) is Some,
            // [D7] `update_iter`'s contract: the updates' multiset gains the entries, exactness is sticky
            antichain.updates_exact() ==> old(antichain).updates_exact(),
            antichain.changes_exact() ==> old(antichain).changes_exact(),
            vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&self) && antichain.updates_exact() && antichain_laws::<T>()
                ==> zmset_of(antichain.spec_updates()) == zmset_of(old(antichain).spec_updates() + vstd::std_specs::iter::IteratorSpec::remaining(&self));
}

impl<T: PartialOrder+Ord+Clone, I: Iterator<Item=(T,i64)>> MutableAntichainFilter<T> for I {
    fn filter_through<'a>(self, antichain: &'a mut MutableAntichain<T>) -> crate::ports::timely::shims::smallvec::Drain<'a, [(T,i64); 2]> {
        antichain.update_iter(self)
    }
}

} // verus!

// [port, D2] The std conversion traits stay outside `verus!`; [T3] the
// `.map(|time| (time, 1))` closures become a materialized `Vec` of pairs
// (one `update_iter` call, as in the original), and `.into_iter()` is added.

impl<T: PartialOrder+Ord+Clone> From<Antichain<T>> for MutableAntichain<T> {
    fn from(antichain: Antichain<T>) -> Self {
        let mut result = MutableAntichain::new();
        let mut pairs = Vec::new();
        for time in antichain.into_iter() { pairs.push((time, 1)); }
        result.update_iter(pairs.into_iter());
        result
    }
}
impl<'a, T: PartialOrder+Ord+Clone> From<AntichainRef<'a, T>> for MutableAntichain<T> {
    fn from(antichain: AntichainRef<'a, T>) -> Self {
        let mut result = MutableAntichain::new();
        let mut pairs = Vec::new();
        for time in antichain.into_iter() { pairs.push((time.clone(), 1)); }
        result.update_iter(pairs.into_iter());
        result
    }
}

impl<T> std::iter::FromIterator<(T, i64)> for MutableAntichain<T>
where
    T: Clone + PartialOrder + Ord,
{
    fn from_iter<I>(iterator: I) -> Self
    where
        I: IntoIterator<Item=(T, i64)>,
    {
        let mut result = Self::new();
        result.update_iter(iterator.into_iter());
        result
    }
}

verus! {

/// A wrapper for elements of an antichain.
#[derive(Debug)]
pub struct AntichainRef<'a, T: 'a> {
    /// Elements contained in the antichain.
    frontier: &'a [T],
}

impl<'a, T: 'a> View for AntichainRef<'a, T> {
    type V = Seq<T>;
    closed spec fn view(&self) -> Seq<T> {
        self.frontier@
    }
}

impl<'a, T: 'a> Clone for AntichainRef<'a, T> {
    fn clone(&self) -> Self { *self }
}

impl<'a, T: 'a> Copy for AntichainRef<'a, T> { }

impl<'a, T: 'a> AntichainRef<'a, T> {
    /// Create a new `AntichainRef` from a reference to a slice of elements forming the frontier.
    ///
    /// This method does not check that this antichain has any particular properties, for example
    /// that there are no elements strictly less than other elements.
    pub fn new(frontier: &'a [T]) -> (r: Self)
        ensures r@ == frontier@,
    {
        Self {
            frontier,
        }
    }

    /// Constructs an owned antichain from the antichain reference.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::{Antichain, frontier::AntichainRef};
    ///
    /// let frontier = AntichainRef::new(&[1u64]);
    /// assert_eq!(frontier.to_owned(), Antichain::from_elem(1u64));
    ///```
    pub fn to_owned(&self) -> (r: Antichain<T>) where T: Clone
        ensures r@.len() == self@.len(),
    {
        // [port, D2, T3] `.into()` (the shim's `From<&[T]>`, outside `verus!`) as the shim's `from_slice`.
        Antichain {
            elements: SmallVec::from_slice(self.frontier)
        }
    }
}

impl<T> AntichainRef<'_, T> {

    /// Returns `true` if any item in the `AntichainRef` is strictly less than the argument.
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::AntichainRef;
    ///
    /// let frontier = AntichainRef::new(&[1u64]);
    /// assert!(!frontier.less_than(&0));
    /// assert!(!frontier.less_than(&1));
    /// assert!(frontier.less_than(&2));
    ///```
    #[inline]
    pub fn less_than<O>(&self, time: &O) -> (r: bool) where T: PartialOrder<O>
        ensures <T as PartialOrder<O>>::obeys_order_spec() ==> r == exists|i: int| 0 <= i < self@.len() && (#[trigger] self@[i]).spec_less_than(time),
    {
        // [port, D3, T3] `self.iter().any(|x| x.less_than(time))` as the helper loop (the
        // intermediate assertion carries the quantifier across the view equality)
        let r = any_less_than(self.frontier, time);
        proof {
            assert(self.frontier@ == self@);
            if <T as PartialOrder<O>>::obeys_order_spec() {
                assert(r == exists|i: int| 0 <= i < self.frontier@.len() && (#[trigger] self.frontier@[i]).spec_less_than(time));
            }
        }
        r
    }

    /// Returns `true` if any item in the `AntichainRef` is less than or equal to the argument.
    #[inline]
    ///
    /// # Examples
    ///
    ///```
    /// use timely::progress::frontier::AntichainRef;
    ///
    /// let frontier = AntichainRef::new(&[1u64]);
    /// assert!(!frontier.less_equal(&0));
    /// assert!(frontier.less_equal(&1));
    /// assert!(frontier.less_equal(&2));
    ///```
    pub fn less_equal<O>(&self, time: &O) -> (r: bool) where T: PartialOrder<O>
        ensures <T as PartialOrder<O>>::obeys_order_spec() ==> r == exists|i: int| 0 <= i < self@.len() && (#[trigger] self@[i]).spec_less_equal(time),
    {
        // [port, D3, T3] `self.iter().any(|x| x.less_equal(time))` as the helper loop
        let r = any_less_equal(self.frontier, time);
        proof {
            assert(self.frontier@ == self@);
            if <T as PartialOrder<O>>::obeys_order_spec() {
                assert(r == exists|i: int| 0 <= i < self.frontier@.len() && (#[trigger] self.frontier@[i]).spec_less_equal(time));
            }
        }
        r
    }
}

} // verus!

// [port, D2] Equality stays outside `verus!` (as for `Antichain`).
impl<T: PartialEq> PartialEq for AntichainRef<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        // Lengths should be the same, with the option for fast acceptance if identical.
        self.len() == other.len() &&
        (
            self.iter().zip(other.iter()).all(|(t1,t2)| t1 == t2) ||
            self.iter().all(|t1| other.iter().any(|t2| t1.eq(t2)))
        )
    }
}

impl<T: Eq> Eq for AntichainRef<'_, T> { }

verus! {

impl<T: PartialOrder> PartialOrder for AntichainRef<'_, T> {
    open spec fn spec_less_equal(&self, other: &Self) -> bool {
        forall|j: int| #![trigger other@[j]] 0 <= j < other@.len() ==> exists|i: int| 0 <= i < self@.len() && (#[trigger] self@[i]).spec_less_equal(&other@[j])
    }
    open spec fn spec_less_than(&self, other: &Self) -> bool { false }
    open spec fn obeys_order_spec() -> bool { false }
    // [port, D3, T3] the trait's default body (the inherent `less_equal` takes a time, hence the path)
    fn less_than(&self, other: &Self) -> bool {
        <Self as PartialOrder>::less_equal(self, other) && self != other
    }
    fn less_equal(&self, other: &Self) -> bool {
        other.iter().all(|t2| self.iter().any(|t1| t1.less_equal(t2)))
    }
}

impl<T: TotalOrder> TotalOrder for AntichainRef<'_, T> { }

impl<T: TotalOrder> AntichainRef<'_, T> {
    /// Return a reference to the at most one element the antichain contains.
    // [port, D2] the `debug_assert!` is the precondition (prove-or-find).
    pub fn as_option(&self) -> Option<&T>
        requires self@.len() <= 1,
    {
        debug_assert!(self.len() <= 1);
        self.frontier.last()
    }
}

impl<T> ::std::ops::Deref for AntichainRef<'_, T> {
    type Target = [T];
    fn deref(&self) -> (r: &[T])
        ensures r@ == self@,
    {
        self.frontier
    }
}

} // verus!

impl<'a, T: 'a> ::std::iter::IntoIterator for &'a AntichainRef<'a, T> {
    type Item = &'a T;
    type IntoIter = ::std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;

    #[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
    struct Elem(char, usize);

    impl PartialOrder for Elem {
        fn less_than(&self, other: &Self) -> bool { self.less_equal(other) && self != other }
        fn less_equal(&self, other: &Self) -> bool {
            self.0 <= other.0 && self.1 <= other.1
        }
    }

    #[test]
    fn antichain_hash() {
        let mut hashed = HashSet::new();
        hashed.insert(Antichain::from(vec![Elem('a', 2), Elem('b', 1)]));

        assert!(hashed.contains(&Antichain::from(vec![Elem('a', 2), Elem('b', 1)])));
        assert!(hashed.contains(&Antichain::from(vec![Elem('b', 1), Elem('a', 2)])));

        assert!(!hashed.contains(&Antichain::from(vec![Elem('a', 2)])));
        assert!(!hashed.contains(&Antichain::from(vec![Elem('a', 1)])));
        assert!(!hashed.contains(&Antichain::from(vec![Elem('b', 2)])));
        assert!(!hashed.contains(&Antichain::from(vec![Elem('a', 1), Elem('b', 2)])));
        assert!(!hashed.contains(&Antichain::from(vec![Elem('c', 3)])));
        assert!(!hashed.contains(&Antichain::from(vec![])));
    }

    #[test]
    fn mutable_compaction() {
        let mut mutable = MutableAntichain::new();
        mutable.update_iter(Some((7, 1)));
        mutable.update_iter(Some((7, 1)));
        mutable.update_iter(Some((7, 1)));
        mutable.update_iter(Some((7, 1)));
        mutable.update_iter(Some((7, 1)));
        mutable.update_iter(Some((7, 1)));
        mutable.update_iter(Some((8, 1)));
        mutable.update_iter(Some((8, 1)));
        mutable.update_iter(Some((8, 1)));
        mutable.update_iter(Some((8, 1)));
        mutable.update_iter(Some((8, 1)));
        for _ in 0 .. 1000 {
            mutable.update_iter(Some((9, 1)));
            mutable.update_iter(Some((9, -1)));
        }
        assert!(mutable.updates.unstable_internal_updates().len() <= 32);
    }
}

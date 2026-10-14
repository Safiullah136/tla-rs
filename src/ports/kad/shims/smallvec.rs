//! `smallvec`: `SmallVec<[T; N]>` as a `Vec<T>` (the inline storage for up to `N` elements is an
//! allocation optimization; contents and order are the same; T10 as in the Timely port). [K2] Inside
//! `verus!` as in the Timely port: reads go through `Deref` to vstd's `Vec` specs, writes through a
//! `DerefMut` whose contract is in the final style.
use std::ops::{Deref, DerefMut};
use vstd::prelude::*;

verus! {

/// The array type parameter of `SmallVec<[T; N]>`.
pub trait Array { type Item; }
impl<T, const N: usize> Array for [T; N] { type Item = T; }

pub struct SmallVec<A: Array> { v: Vec<A::Item> }

impl<A: Array> View for SmallVec<A> {
    type V = Seq<A::Item>;
    closed spec fn view(&self) -> Seq<A::Item> { self.v@ }
}

impl<A: Array> SmallVec<A> {
    pub fn new() -> (r: Self)
        ensures r@ == Seq::<A::Item>::empty(),
    { SmallVec { v: Vec::new() } }

    pub fn with_capacity(n: usize) -> (r: Self)
        ensures r@ == Seq::<A::Item>::empty(),
    { SmallVec { v: Vec::with_capacity(n) } }

    pub fn into_vec(self) -> (r: Vec<A::Item>)
        ensures r@ == self@,
    { self.v }

    // [K2] Inherent mutators, as the smallvec crate has them (method resolution picks them before
    // `Deref`). `no_unwind` lets a struct with a type invariant call them on its own field.
    #[verifier::external_body]
    pub fn remove(&mut self, index: usize) -> (r: A::Item)
        requires index < old(self)@.len(),
        ensures r == old(self)@[index as int], self@ == old(self)@.remove(index as int),
        no_unwind
    { self.v.remove(index) }

    #[verifier::external_body]
    pub fn shrink_to_fit(&mut self)
        ensures self@ == old(self)@,
        no_unwind
    { self.v.shrink_to_fit() }

    #[verifier::external_body]
    pub fn push(&mut self, value: A::Item)
        ensures self@ == old(self)@.push(value),
        no_unwind
    { self.v.push(value) }

    /// Writes slot `index` (the target of T3 rewrites of `*slot = value` found through `iter_mut`).
    #[verifier::external_body]
    pub fn set(&mut self, index: usize, value: A::Item)
        requires index < old(self)@.len(),
        ensures self@ == old(self)@.update(index as int, value),
        no_unwind
    { self.v[index] = value }
}

impl<A: Array> Deref for SmallVec<A> {
    type Target = Vec<A::Item>;
    fn deref(&self) -> (r: &Vec<A::Item>)
        ensures r@ == self@,
    { &self.v }
}
impl<A: Array> DerefMut for SmallVec<A> {
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn deref_mut(&mut self) -> (r: &mut Vec<A::Item>)
        ensures r@ == old(self)@, final(self)@ == final(r)@,
    { &mut self.v }
}
impl<T: Clone, const N: usize> Clone for SmallVec<[T; N]> {
    fn clone(&self) -> (r: Self)
        ensures
            r@.len() == self@.len(),
            forall|i: int| 0 <= i < self@.len() ==> cloned::<T>(self@[i], #[trigger] r@[i]),
    { SmallVec { v: self.v.clone() } }
}
impl<T, const N: usize> SmallVec<[T; N]> {
    /// The inline capacity `N` the crate would keep on the stack (signature-level).
    #[verifier::external_body]
    pub fn inline_size(&self) -> usize { N }
}
impl<A: Array> Default for SmallVec<A> {
    fn default() -> (r: Self)
        ensures r@ == Seq::<A::Item>::empty(),
    { SmallVec::new() }
}

} // verus!

impl<A: Array> std::fmt::Debug for SmallVec<A> where A::Item: std::fmt::Debug {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { self.v.fmt(f) }
}
impl<A: Array> PartialEq for SmallVec<A> where A::Item: PartialEq { fn eq(&self, o: &Self) -> bool { self.v == o.v } }
impl<A: Array> Eq for SmallVec<A> where A::Item: Eq {}
impl<A: Array> std::hash::Hash for SmallVec<A> where A::Item: std::hash::Hash {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) { self.v.hash(h) }
}
impl<A: Array> FromIterator<A::Item> for SmallVec<A> {
    fn from_iter<I: IntoIterator<Item = A::Item>>(iter: I) -> Self { SmallVec { v: iter.into_iter().collect() } }
}
impl<A: Array> Extend<A::Item> for SmallVec<A> {
    fn extend<I: IntoIterator<Item = A::Item>>(&mut self, iter: I) { self.v.extend(iter) }
}
impl<A: Array> IntoIterator for SmallVec<A> {
    type Item = A::Item;
    type IntoIter = std::vec::IntoIter<A::Item>;
    fn into_iter(self) -> Self::IntoIter { self.v.into_iter() }
}
impl<'a, A: Array> IntoIterator for &'a SmallVec<A> {
    type Item = &'a A::Item;
    type IntoIter = std::slice::Iter<'a, A::Item>;
    fn into_iter(self) -> Self::IntoIter { self.v.iter() }
}
impl<'a, A: Array> IntoIterator for &'a mut SmallVec<A> {
    type Item = &'a mut A::Item;
    type IntoIter = std::slice::IterMut<'a, A::Item>;
    fn into_iter(self) -> Self::IntoIter { self.v.iter_mut() }
}

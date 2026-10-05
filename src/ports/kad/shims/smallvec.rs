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
impl<A: Array> Default for SmallVec<A> {
    fn default() -> (r: Self)
        ensures r@ == Seq::<A::Item>::empty(),
    { SmallVec::new() }
}

} // verus!

/// The inline capacity `N` (kept apart from `Array`: an associated constant stays outside `verus!`).
pub trait Capacity { const CAPACITY: usize; }
impl<T, const N: usize> Capacity for [T; N] { const CAPACITY: usize = N; }
impl<A: Array + Capacity> SmallVec<A> {
    /// The inline capacity `N` the crate would keep on the stack.
    pub fn inline_size(&self) -> usize { A::CAPACITY }
}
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

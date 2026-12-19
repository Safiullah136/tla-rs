//! The port's `shims::smallvec` (src/ports/timely/shims.rs) as a crate, for
//! the T10 attribution build (scripts/bench/timely/origbench-vecsmall).
use std::ops::{Deref, DerefMut, RangeBounds};

/// The array type parameter of `SmallVec<[T; N]>`.
pub trait Array {
    type Item;
    fn into_vec(self) -> Vec<Self::Item>;
}

impl<T, const N: usize> Array for [T; N] {
    type Item = T;
    fn into_vec(self) -> Vec<T> {
        Vec::from(self)
    }
}

/// `smallvec::SmallVec<A>`, as a `Vec<A::Item>` (the inline storage is
/// the one thing lost: T10).
pub struct SmallVec<A: Array> {
    v: Vec<A::Item>,
}

impl<A: Array> SmallVec<A> {
    pub fn new() -> Self {
        SmallVec { v: Vec::new() }
    }
    pub fn with_capacity(capacity: usize) -> Self {
        SmallVec { v: Vec::with_capacity(capacity) }
    }
    pub fn from_buf(buf: A) -> Self {
        SmallVec { v: buf.into_vec() }
    }
    pub fn into_vec(self) -> Vec<A::Item> {
        self.v
    }
    pub fn drain<R: RangeBounds<usize>>(&mut self, range: R) -> Drain<'_, A> {
        Drain { inner: self.v.drain(range) }
    }
    // The three methods below are not part of the port's shim: timely's
    // `columnation` dependency (not the progress module) calls them. A Vec
    // never "spills", so `inline_size` is unbounded and `from_raw_parts`
    // is unreachable.
    pub fn inline_size(&self) -> usize {
        usize::MAX
    }
    pub fn spilled(&self) -> bool {
        false
    }
    pub unsafe fn from_raw_parts(_ptr: *mut A::Item, _length: usize, _capacity: usize) -> Self {
        unreachable!("a Vec-backed SmallVec never spills")
    }
}

impl<A: Array> Deref for SmallVec<A> {
    type Target = Vec<A::Item>;
    fn deref(&self) -> &Vec<A::Item> {
        &self.v
    }
}

impl<A: Array> DerefMut for SmallVec<A> {
    fn deref_mut(&mut self) -> &mut Vec<A::Item> {
        &mut self.v
    }
}

impl<A: Array> Default for SmallVec<A> {
    fn default() -> Self {
        Self::new()
    }
}

impl<A: Array> Clone for SmallVec<A>
where
    A::Item: Clone,
{
    fn clone(&self) -> Self {
        SmallVec { v: self.v.clone() }
    }
    fn clone_from(&mut self, source: &Self) {
        self.v.clone_from(&source.v)
    }
}

impl<A: Array> std::fmt::Debug for SmallVec<A>
where
    A::Item: std::fmt::Debug,
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.v.fmt(f)
    }
}

impl<A: Array> PartialEq for SmallVec<A>
where
    A::Item: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.v == other.v
    }
}

impl<A: Array> Eq for SmallVec<A> where A::Item: Eq {}

impl<A: Array> PartialOrd for SmallVec<A>
where
    A::Item: PartialOrd,
{
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        self.v.partial_cmp(&other.v)
    }
}

impl<A: Array> Ord for SmallVec<A>
where
    A::Item: Ord,
{
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.v.cmp(&other.v)
    }
}

impl<A: Array> std::hash::Hash for SmallVec<A>
where
    A::Item: std::hash::Hash,
{
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.v.hash(state)
    }
}

impl<A: Array> Extend<A::Item> for SmallVec<A> {
    fn extend<I: IntoIterator<Item = A::Item>>(&mut self, iter: I) {
        self.v.extend(iter)
    }
}

impl<A: Array> std::iter::FromIterator<A::Item> for SmallVec<A> {
    fn from_iter<I: IntoIterator<Item = A::Item>>(iter: I) -> Self {
        SmallVec { v: Vec::from_iter(iter) }
    }
}

impl<'a, A: Array> From<&'a [A::Item]> for SmallVec<A>
where
    A::Item: Clone,
{
    fn from(s: &'a [A::Item]) -> Self {
        SmallVec { v: s.to_vec() }
    }
}

impl<A: Array> IntoIterator for SmallVec<A> {
    type Item = A::Item;
    type IntoIter = IntoIter<A>;
    fn into_iter(self) -> IntoIter<A> {
        IntoIter { inner: self.v.into_iter() }
    }
}

impl<'a, A: Array> IntoIterator for &'a SmallVec<A> {
    type Item = &'a A::Item;
    type IntoIter = std::slice::Iter<'a, A::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.v.iter()
    }
}

/// `smallvec::Drain`.
pub struct Drain<'a, A: Array> {
    inner: std::vec::Drain<'a, A::Item>,
}

impl<'a, A: Array> Iterator for Drain<'a, A> {
    type Item = A::Item;
    fn next(&mut self) -> Option<A::Item> {
        self.inner.next()
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

/// `smallvec::IntoIter`.
pub struct IntoIter<A: Array> {
    inner: std::vec::IntoIter<A::Item>,
}

impl<A: Array> Iterator for IntoIter<A> {
    type Item = A::Item;
    fn next(&mut self) -> Option<A::Item> {
        self.inner.next()
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

// timely's `#[derive(Serialize, Deserialize)]` on the types holding a SmallVec
// (the port drops those derives: shim markers only); delegated to Vec's impls.
#[cfg(feature = "serde")]
impl<A: Array> serde::Serialize for SmallVec<A>
where
    A::Item: serde::Serialize,
{
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.v.serialize(serializer)
    }
}

#[cfg(feature = "serde")]
impl<'de, A: Array> serde::Deserialize<'de> for SmallVec<A>
where
    A::Item: serde::Deserialize<'de>,
{
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<A::Item>::deserialize(deserializer).map(|v| SmallVec { v })
    }
}

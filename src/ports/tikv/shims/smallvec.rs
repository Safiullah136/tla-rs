//! Shim for `smallvec` (T9-import, [T2-3]): `SmallVec<T>` as a `Vec` (upstream's `SmallVec<[T; N]>` inline array is a
//! layout matter; [T2-3b] the type is generic over the element, and in `verus!`); the `smallvec![]` macro is in
//! `macros.rs` (textual scope).
use vstd::prelude::*;

verus! {
pub struct SmallVec<T>(pub Vec<T>);
impl<T> SmallVec<T> {
    pub fn new() -> (r: Self)
        ensures r.0@.len() == 0,
    {
        SmallVec(Vec::new())
    }
    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self.0@.len() == 0),
    {
        self.0.len() == 0
    }
    pub fn len(&self) -> (r: usize)
        ensures r == self.0@.len(),
    {
        self.0.len()
    }
    pub fn push(&mut self, x: T)
        ensures self.0@ == old(self).0@.push(x),
    {
        self.0.push(x)
    }
}
} // verus!

impl<T> SmallVec<T> {
    pub fn iter(&self) -> std::slice::Iter<'_, T> { self.0.iter() }
}
impl<T> IntoIterator for SmallVec<T> {
    type Item = T; type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter { self.0.into_iter() }
}
impl<'a, T> IntoIterator for &'a SmallVec<T> {
    type Item = &'a T; type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter { self.0.iter() }
}

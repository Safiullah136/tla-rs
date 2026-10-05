//! `smallvec`: `SmallVec<[T; N]>` as a `Vec<T>` (the inline storage for up to `N` elements is an
//! allocation optimization; contents and order are the same; T10 as in the Timely port).
pub trait Array { type Item; const CAPACITY: usize; }
impl<T, const N: usize> Array for [T; N] { type Item = T; const CAPACITY: usize = N; }

pub struct SmallVec<A: Array>(Vec<A::Item>);
impl<A: Array> SmallVec<A> {
    pub fn new() -> Self { SmallVec(Vec::new()) }
    pub fn with_capacity(n: usize) -> Self { SmallVec(Vec::with_capacity(n)) }
    pub fn into_vec(self) -> Vec<A::Item> { self.0 }
    /// The inline capacity `N` the crate would keep on the stack.
    pub fn inline_size(&self) -> usize { A::CAPACITY }
}
impl<A: Array> Default for SmallVec<A> { fn default() -> Self { SmallVec::new() } }
impl<A: Array> Clone for SmallVec<A> where A::Item: Clone { fn clone(&self) -> Self { SmallVec(self.0.clone()) } }
impl<A: Array> std::fmt::Debug for SmallVec<A> where A::Item: std::fmt::Debug {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { self.0.fmt(f) }
}
impl<A: Array> PartialEq for SmallVec<A> where A::Item: PartialEq { fn eq(&self, o: &Self) -> bool { self.0 == o.0 } }
impl<A: Array> Eq for SmallVec<A> where A::Item: Eq {}
impl<A: Array> std::hash::Hash for SmallVec<A> where A::Item: std::hash::Hash {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) { self.0.hash(h) }
}
impl<A: Array> std::ops::Deref for SmallVec<A> { type Target = Vec<A::Item>; fn deref(&self) -> &Vec<A::Item> { &self.0 } }
impl<A: Array> std::ops::DerefMut for SmallVec<A> { fn deref_mut(&mut self) -> &mut Vec<A::Item> { &mut self.0 } }
impl<A: Array> FromIterator<A::Item> for SmallVec<A> {
    fn from_iter<I: IntoIterator<Item = A::Item>>(iter: I) -> Self { SmallVec(iter.into_iter().collect()) }
}
impl<A: Array> Extend<A::Item> for SmallVec<A> {
    fn extend<I: IntoIterator<Item = A::Item>>(&mut self, iter: I) { self.0.extend(iter) }
}
impl<A: Array> IntoIterator for SmallVec<A> {
    type Item = A::Item;
    type IntoIter = std::vec::IntoIter<A::Item>;
    fn into_iter(self) -> Self::IntoIter { self.0.into_iter() }
}
impl<'a, A: Array> IntoIterator for &'a SmallVec<A> {
    type Item = &'a A::Item;
    type IntoIter = std::slice::Iter<'a, A::Item>;
    fn into_iter(self) -> Self::IntoIter { self.0.iter() }
}
impl<'a, A: Array> IntoIterator for &'a mut SmallVec<A> {
    type Item = &'a mut A::Item;
    type IntoIter = std::slice::IterMut<'a, A::Item>;
    fn into_iter(self) -> Self::IntoIter { self.0.iter_mut() }
}

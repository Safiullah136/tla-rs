//! Shim for `smallvec` (T9-import, [T2-3]): `SmallVec<[T; N]>` as a `Vec` (the inline storage is a layout
//! matter); the `smallvec![]` macro is in `macros.rs` (textual scope).
pub trait Array { type Item; }
impl<T, const N: usize> Array for [T; N] { type Item = T; }
pub struct SmallVec<A: Array>(Vec<A::Item>);
impl<A: Array> SmallVec<A> {
    pub fn new() -> Self { SmallVec(Vec::new()) }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
    pub fn len(&self) -> usize { self.0.len() }
    pub fn iter(&self) -> std::slice::Iter<'_, A::Item> { self.0.iter() }
    pub fn push(&mut self, x: A::Item) { self.0.push(x) }
}
impl<A: Array> IntoIterator for SmallVec<A> {
    type Item = A::Item; type IntoIter = std::vec::IntoIter<A::Item>;
    fn into_iter(self) -> Self::IntoIter { self.0.into_iter() }
}
impl<'a, A: Array> IntoIterator for &'a SmallVec<A> {
    type Item = &'a A::Item; type IntoIter = std::slice::Iter<'a, A::Item>;
    fn into_iter(self) -> Self::IntoIter { self.0.iter() }
}

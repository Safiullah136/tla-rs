//! Shim for `crossbeam` (T9-import): `utils::CachePadded<T>`, the padding dropped (a `Deref` newtype).
pub mod utils {
    #[derive(Clone, Debug, Default)]
    pub struct CachePadded<T>(T);
    impl<T> CachePadded<T> {
        pub fn new(t: T) -> Self { CachePadded(t) }
        pub fn into_inner(self) -> T { self.0 }
    }
    impl<T> From<T> for CachePadded<T> { fn from(t: T) -> Self { CachePadded(t) } }
    impl<T> std::ops::Deref for CachePadded<T> { type Target = T; fn deref(&self) -> &T { &self.0 } }
    impl<T> std::ops::DerefMut for CachePadded<T> { fn deref_mut(&mut self) -> &mut T { &mut self.0 } }
}

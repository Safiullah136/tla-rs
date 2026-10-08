//! [K5 fork] the real crate (the port's shim stood in for it; its specifications are ghost and erased here), and the
//! shim's `set` (the port writes a slot through it, T3), as an extension trait.
pub use ::smallvec::*;

pub trait SmallVecSetK3<T> { fn set(&mut self, index: usize, value: T); }
impl<A: Array> SmallVecSetK3<A::Item> for SmallVec<A> {
    fn set(&mut self, index: usize, value: A::Item) { self[index] = value; }
}

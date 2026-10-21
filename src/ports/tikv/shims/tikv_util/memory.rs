//! `tikv_util::memory` (T9-import): the heap-size accounting trait and `vec_transmute`, as the pinned
//! source defines them for the types the ported code uses (the protobuf impls are left out).
use std::mem;

/// Transmute vec from one type to the other type.
///
/// # Safety
///
/// The two types should be with same memory layout.
#[inline]
pub unsafe fn vec_transmute<F, T>(from: Vec<F>) -> Vec<T> {
    debug_assert!(mem::size_of::<F>() == mem::size_of::<T>());
    debug_assert!(mem::align_of::<F>() == mem::align_of::<T>());
    let mut from = mem::ManuallyDrop::new(from);
    let (ptr, len, cap) = (from.as_mut_ptr(), from.len(), from.capacity());
    unsafe { Vec::from_raw_parts(ptr as _, len, cap) }
}

/// Query the number of bytes of an object.
pub trait HeapSize {
    fn approximate_heap_size(&self) -> usize { 0 }
    fn approximate_mem_size(&self) -> usize where Self: Sized { mem::size_of::<Self>() + self.approximate_heap_size() }
}

macro_rules! impl_zero_heap_size {
    ( $($typ: ty,)+ ) => { $( impl HeapSize for $typ { fn approximate_heap_size(&self) -> usize { 0 } } )+ };
}
impl_zero_heap_size! { bool, u8, u16, u32, u64, i8, i16, i32, i64, f32, f64, usize, isize, (), }

impl HeapSize for [u8] { fn approximate_heap_size(&self) -> usize { self.len() } }
impl HeapSize for str { fn approximate_heap_size(&self) -> usize { self.len() } }
impl HeapSize for String { fn approximate_heap_size(&self) -> usize { self.capacity() } }

impl<T: HeapSize> HeapSize for Vec<T> {
    fn approximate_heap_size(&self) -> usize {
        let cap_bytes = self.capacity() * mem::size_of::<T>();
        if self.is_empty() { cap_bytes } else {
            // Prefer an approximation of its internally owned data: the first element stands for all.
            cap_bytes + self.len() * self[0].approximate_heap_size()
        }
    }
}

impl<L: HeapSize, R: HeapSize> HeapSize for super::Either<L, R> {
    fn approximate_heap_size(&self) -> usize {
        match self { super::Either::Left(l) => l.approximate_heap_size(), super::Either::Right(r) => r.approximate_heap_size() }
    }
}

macro_rules! impl_tuple_heap_size {
    ( $($name:ident),+ ) => {
        impl<$( $name: HeapSize ),+> HeapSize for ( $( $name ),+ ) {
            fn approximate_heap_size(&self) -> usize {
                #[allow(non_snake_case)]
                let ( $( $name ),+ ) = self;
                0 $( + $name.approximate_heap_size() )+
            }
        }
    };
}
impl_tuple_heap_size!(A, B);
impl_tuple_heap_size!(A, B, C);

impl<T: HeapSize> HeapSize for Option<T> {
    fn approximate_heap_size(&self) -> usize { match self { Some(t) => t.approximate_heap_size(), None => 0 } }
}

impl<K: HeapSize, V: HeapSize> HeapSize for std::collections::HashMap<K, V> {
    fn approximate_heap_size(&self) -> usize {
        let cap_bytes = self.capacity() * (mem::size_of::<K>() + mem::size_of::<V>());
        if self.is_empty() { cap_bytes } else {
            let kv = self.iter().next().unwrap();
            cap_bytes + self.len() * (kv.0.approximate_heap_size() + kv.1.approximate_heap_size())
        }
    }
}

impl<T: HeapSize> HeapSize for Box<T> { fn approximate_heap_size(&self) -> usize { mem::size_of::<T>() + (**self).approximate_heap_size() } }
impl<T: HeapSize> HeapSize for std::sync::Arc<T> { fn approximate_heap_size(&self) -> usize { mem::size_of::<T>() + (**self).approximate_heap_size() } }

// [T2-3] the memory quota the scheduler's struct and the task name: a counter (the host's steps account against it)
use std::sync::atomic::{AtomicUsize, Ordering};
pub struct MemoryQuota { cap: AtomicUsize, used: AtomicUsize }
impl MemoryQuota {
    pub fn new(cap: usize) -> Self { MemoryQuota { cap: AtomicUsize::new(cap), used: AtomicUsize::new(0) } }
    pub fn capacity(&self) -> usize { self.cap.load(Ordering::Relaxed) }
    pub fn set_capacity(&self, cap: usize) { self.cap.store(cap, Ordering::Relaxed) }
    pub fn in_use(&self) -> usize { self.used.load(Ordering::Relaxed) }
    pub fn alloc_force(&self, bytes: usize) { self.used.fetch_add(bytes, Ordering::Relaxed); }
    pub fn free(&self, bytes: usize) { self.used.fetch_sub(bytes, Ordering::Relaxed); }
}
#[derive(Debug)]
pub struct MemoryQuotaExceeded;
/// An allocation owned against a quota (the task's; `Task::allocate` is not carried, so none is ever made here).
pub struct OwnedAllocated { _private: () }
impl std::fmt::Debug for OwnedAllocated {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str("OwnedAllocated") }
}

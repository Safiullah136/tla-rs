//! [port, own] The external crates the stream core and its support files use, as the smallest faithful surface:
//! `bytes` (a `Vec`-backed `Bytes`: the same contents and lengths, without reference counting), `rustc_hash`'s maps
//! (std's maps; iteration order is never relied on by the core) and `tinyvec`'s `TinyVec` (a `Vec`). The fork (the
//! performance and fidelity build) mounts the core into quinn and uses the real crates; these stand in for them only
//! in the verified build.

pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;
pub type FxHashSet<K> = std::collections::HashSet<K>;

/// `tinyvec::TinyVec<[T; N]>` as `Vec<T>`.
pub trait InlineArray {
    type Item;
}
impl<T, const N: usize> InlineArray for [T; N] {
    type Item = T;
}
pub type TinyVec<A> = Vec<<A as InlineArray>::Item>;

pub mod bytes {
    use std::ops::{Deref, RangeBounds, Bound};

    /// `bytes::Bytes`: an immutable byte sequence.
    #[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct Bytes(Vec<u8>);

    impl Bytes {
        pub fn new() -> Bytes { Bytes(Vec::new()) }
        pub fn from_static(data: &'static [u8]) -> Bytes { Bytes(data.to_vec()) }
        pub fn copy_from_slice(data: &[u8]) -> Bytes { Bytes(data.to_vec()) }
        pub fn len(&self) -> usize { self.0.len() }
        pub fn is_empty(&self) -> bool { self.0.is_empty() }
        /// The first `at` bytes; `self` keeps the rest (panics if `at > len`, as `bytes` does).
        pub fn split_to(&mut self, at: usize) -> Bytes {
            assert!(at <= self.0.len(), "split_to out of bounds");
            let rest = self.0.split_off(at);
            Bytes(std::mem::replace(&mut self.0, rest))
        }
        pub fn slice(&self, range: impl RangeBounds<usize>) -> Bytes {
            let lo = match range.start_bound() { Bound::Included(&n) => n, Bound::Excluded(&n) => n + 1, Bound::Unbounded => 0 };
            let hi = match range.end_bound() { Bound::Included(&n) => n + 1, Bound::Excluded(&n) => n, Bound::Unbounded => self.0.len() };
            Bytes(self.0[lo..hi].to_vec())
        }
    }

    impl From<Vec<u8>> for Bytes { fn from(v: Vec<u8>) -> Bytes { Bytes(v) } }
    impl From<&'static [u8]> for Bytes { fn from(v: &'static [u8]) -> Bytes { Bytes(v.to_vec()) } }
    impl Deref for Bytes { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } }
    impl AsRef<[u8]> for Bytes { fn as_ref(&self) -> &[u8] { &self.0 } }
    impl std::fmt::Debug for Bytes {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "b{:?}", self.0) }
    }

    /// `bytes::BytesMut`: a growable buffer that freezes into `Bytes`.
    #[derive(Clone, Default, PartialEq, Eq)]
    pub struct BytesMut(Vec<u8>);

    impl BytesMut {
        pub fn new() -> BytesMut { BytesMut(Vec::new()) }
        pub fn with_capacity(n: usize) -> BytesMut { BytesMut(Vec::with_capacity(n)) }
        pub fn len(&self) -> usize { self.0.len() }
        pub fn is_empty(&self) -> bool { self.0.is_empty() }
        pub fn extend_from_slice(&mut self, data: &[u8]) { self.0.extend_from_slice(data) }
        /// Everything written so far; `self` is left empty.
        pub fn split(&mut self) -> BytesMut { BytesMut(std::mem::take(&mut self.0)) }
        pub fn freeze(self) -> Bytes { Bytes(self.0) }
    }

    impl Deref for BytesMut { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } }

    /// `bytes::Buf`, the reading methods the codec uses.
    pub trait Buf {
        fn remaining(&self) -> usize;
        fn chunk(&self) -> &[u8];
        fn advance(&mut self, cnt: usize);
        fn has_remaining(&self) -> bool { self.remaining() > 0 }
        fn get_u8(&mut self) -> u8 { let b = self.chunk()[0]; self.advance(1); b }
        fn get_u16(&mut self) -> u16 { let mut b = [0u8; 2]; self.copy_to_slice(&mut b); u16::from_be_bytes(b) }
        fn get_u32(&mut self) -> u32 { let mut b = [0u8; 4]; self.copy_to_slice(&mut b); u32::from_be_bytes(b) }
        fn get_u64(&mut self) -> u64 { let mut b = [0u8; 8]; self.copy_to_slice(&mut b); u64::from_be_bytes(b) }
        fn copy_to_slice(&mut self, dst: &mut [u8]) {
            assert!(self.remaining() >= dst.len(), "copy_to_slice out of bounds");
            let n = dst.len();
            dst.copy_from_slice(&self.chunk()[..n]);
            self.advance(n);
        }
    }

    impl Buf for Bytes {
        fn remaining(&self) -> usize { self.0.len() }
        fn chunk(&self) -> &[u8] { &self.0 }
        fn advance(&mut self, cnt: usize) {
            assert!(cnt <= self.0.len(), "advance out of bounds");
            self.0.drain(..cnt);
        }
    }

    impl Buf for &[u8] {
        fn remaining(&self) -> usize { self.len() }
        fn chunk(&self) -> &[u8] { self }
        fn advance(&mut self, cnt: usize) { *self = &self[cnt..]; }
    }

    /// `bytes::BufMut`, the writing methods the codec uses (big-endian, as `bytes`).
    pub trait BufMut {
        fn put_slice(&mut self, src: &[u8]);
        fn put_u8(&mut self, n: u8) { self.put_slice(&[n]) }
        fn put_u16(&mut self, n: u16) { self.put_slice(&n.to_be_bytes()) }
        fn put_u32(&mut self, n: u32) { self.put_slice(&n.to_be_bytes()) }
        fn put_u64(&mut self, n: u64) { self.put_slice(&n.to_be_bytes()) }
    }

    impl BufMut for Vec<u8> {
        fn put_slice(&mut self, src: &[u8]) { self.extend_from_slice(src) }
    }
}

use vstd::prelude::*;

verus! {

/// [port, Q2] A `BTreeMap` holds finitely many entries (std; vstd's view does not state it).
pub proof fn axiom_btree_finite<K, V>(m: &std::collections::BTreeMap<K, V>)
    ensures m@.dom().finite(),
{
    admit();
}

} // verus!

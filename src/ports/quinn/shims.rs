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
    use vstd::prelude::*;

    verus! {

    /// `bytes::Bytes`: an immutable byte sequence, viewed as its contents. The methods the core calls are trusted
    /// for their specifications (the shim stands for the crate).
    #[verifier::external_body]
    pub struct Bytes(Vec<u8>);

    impl View for Bytes {
        type V = Seq<u8>;
        uninterp spec fn view(&self) -> Seq<u8>;
    }

    impl Bytes {
        #[verifier::external_body]
        pub fn new() -> (r: Bytes)
            ensures r@ == Seq::<u8>::empty(),
        { Bytes(Vec::new()) }

        #[verifier::external_body]
        pub fn len(&self) -> (r: usize)
            ensures r == self@.len(),
        { self.0.len() }

        #[verifier::external_body]
        pub fn is_empty(&self) -> (r: bool)
            ensures r == (self@.len() == 0),
        { self.0.is_empty() }

        /// The first `at` bytes; `self` keeps the rest (panics if `at > len`, as `bytes` does).
        #[verifier::external_body]
        pub fn split_to(&mut self, at: usize) -> (r: Bytes)
            requires at <= old(self)@.len(),
            ensures
                r@ == old(self)@.subrange(0, at as int),
                self@ == old(self)@.subrange(at as int, old(self)@.len() as int),
        {
            let rest = self.0.split_off(at);
            Bytes(std::mem::replace(&mut self.0, rest))
        }

        /// `Buf::advance`, as an inherent method so that the core's calls resolve to this specification.
        #[verifier::external_body]
        pub fn advance(&mut self, cnt: usize)
            requires cnt <= old(self)@.len(),
            ensures self@ == old(self)@.subrange(cnt as int, old(self)@.len() as int),
        {
            self.0.drain(..cnt);
        }
    }

    /// `bytes::BytesMut`: a growable buffer that freezes into `Bytes`.
    #[verifier::external_body]
    pub struct BytesMut(Vec<u8>);

    impl View for BytesMut {
        type V = Seq<u8>;
        uninterp spec fn view(&self) -> Seq<u8>;
    }

    impl BytesMut {
        #[verifier::external_body]
        pub fn with_capacity(n: usize) -> (r: BytesMut)
            ensures r@ == Seq::<u8>::empty(),
        { BytesMut(Vec::with_capacity(n)) }

        #[verifier::external_body]
        pub fn len(&self) -> (r: usize)
            ensures r == self@.len(),
        { self.0.len() }

        #[verifier::external_body]
        pub fn is_empty(&self) -> (r: bool)
            ensures r == (self@.len() == 0),
        { self.0.is_empty() }

        /// `extend_from_slice(&bytes)` with the `Bytes` given directly (the crate's takes `&[u8]`, reached through
        /// `Bytes`' `Deref`, which Verus does not follow); the same effect.
        #[verifier::external_body]
        pub fn extend_from_slice(&mut self, data: &Bytes)
            ensures self@ == old(self)@ + data@,
        { self.0.extend_from_slice(&data.0) }

        /// Everything written so far; `self` is left empty.
        #[verifier::external_body]
        pub fn split(&mut self) -> (r: BytesMut)
            ensures r@ == old(self)@, self@ == Seq::<u8>::empty(),
        { BytesMut(std::mem::take(&mut self.0)) }

        #[verifier::external_body]
        pub fn freeze(self) -> (r: Bytes)
            ensures r@ == self@,
        { Bytes(self.0) }
    }

    } // verus!

    impl Clone for Bytes { fn clone(&self) -> Bytes { Bytes(self.0.clone()) } }
    impl Default for Bytes { fn default() -> Bytes { Bytes(Vec::new()) } }
    impl PartialEq for Bytes { fn eq(&self, other: &Bytes) -> bool { self.0 == other.0 } }
    impl Eq for Bytes {}
    impl Bytes {
        pub fn from_static(data: &'static [u8]) -> Bytes { Bytes(data.to_vec()) }
        pub fn copy_from_slice(data: &[u8]) -> Bytes { Bytes(data.to_vec()) }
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

    impl Clone for BytesMut { fn clone(&self) -> BytesMut { BytesMut(self.0.clone()) } }
    impl Default for BytesMut { fn default() -> BytesMut { BytesMut(Vec::new()) } }
    impl BytesMut {
        pub fn new() -> BytesMut { BytesMut(Vec::new()) }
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
        fn advance(&mut self, cnt: usize) { Bytes::advance(self, cnt) }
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

/// [port, Q2] Snapshot of a stream map's keys, for `iter_mut` loops rewritten as a key snapshot plus `get_mut` (T3; as
/// raft-rs's `keys_of`). A trusted three-line loop.
#[verifier::external_body]
pub fn stream_keys_of<V>(m: &std::collections::HashMap<crate::ports::quinn::StreamId, V>)
    -> (out: Vec<crate::ports::quinn::StreamId>)
    ensures out@.to_set() == m@.dom(), out@.no_duplicates(), out.len() == m@.dom().len(),
{
    let mut out = Vec::with_capacity(m.len());
    for k in m.keys() {
        out.push(*k);
    }
    out
}

/// [port, Q2] A `BTreeMap` holds finitely many entries (std; vstd's view does not state it).
pub proof fn axiom_btree_finite<K, V>(m: &std::collections::BTreeMap<K, V>)
    ensures m@.dom().finite(),
{
    admit();
}

} // verus!

pub mod panic {
    use vstd::prelude::*;

    verus! {

    /// [port, Q2] What the shadowed panic family calls: unreachable in verified code (`requires false`).
    #[verifier::external_body]
    pub fn abort(msg: &str) -> !
        requires false,
    {
        // `std::` explicitly: mod.rs shadows `panic!` for the whole port.
        std::panic!("quinn-proto fatal: {}", msg)
    }

    } // verus!
}

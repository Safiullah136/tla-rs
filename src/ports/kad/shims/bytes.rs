//! `bytes`: `Bytes` and `BytesMut` as owned byte vectors (the crate's reference counting is a
//! representation choice; the contents and comparisons are the same). [K2] `Bytes` is inside `verus!`
//! with its contents as its view.
use vstd::prelude::*;

verus! {

#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bytes(Vec<u8>);

impl View for Bytes {
    type V = Seq<u8>;
    closed spec fn view(&self) -> Seq<u8> { self.0@ }
}

impl Bytes {
    #[verifier::external_body]
    pub fn copy_from_slice(data: &[u8]) -> (r: Bytes)
        ensures r@ == data@,
    { Bytes(data.to_vec()) }
}

impl vstd::std_specs::convert::FromSpecImpl<Vec<u8>> for Bytes {
    open spec fn obeys_from_spec() -> bool { false } // specified by its own `ensures`
    uninterp spec fn from_spec(v: Vec<u8>) -> Bytes;
}
impl From<Vec<u8>> for Bytes {
    fn from(v: Vec<u8>) -> (r: Bytes)
        ensures r@ == v@,
    { Bytes(v) }
}

} // verus!

impl Bytes {
    pub fn new() -> Bytes { Bytes(Vec::new()) }
    pub fn to_vec(&self) -> Vec<u8> { self.0.clone() }
    pub fn len(&self) -> usize { self.0.len() }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
}
impl From<Bytes> for Vec<u8> { fn from(b: Bytes) -> Vec<u8> { b.0 } }
impl std::ops::Deref for Bytes { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } }
impl AsRef<[u8]> for Bytes { fn as_ref(&self) -> &[u8] { &self.0 } }
impl std::borrow::Borrow<[u8]> for Bytes { fn borrow(&self) -> &[u8] { &self.0 } }
impl std::fmt::Debug for Bytes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "b{:?}", self.0) }
}

#[derive(Clone, Default, PartialEq, Eq, Hash, Debug)]
pub struct BytesMut(Vec<u8>);
impl BytesMut {
    pub fn new() -> BytesMut { BytesMut(Vec::new()) }
    pub fn with_capacity(n: usize) -> BytesMut { BytesMut(Vec::with_capacity(n)) }
    pub fn freeze(self) -> Bytes { Bytes::from(self.0) }
    pub fn extend_from_slice(&mut self, data: &[u8]) { self.0.extend_from_slice(data) }
    pub fn len(&self) -> usize { self.0.len() }
}
impl std::ops::Deref for BytesMut { type Target = Vec<u8>; fn deref(&self) -> &Vec<u8> { &self.0 } }
impl std::ops::DerefMut for BytesMut { fn deref_mut(&mut self) -> &mut Vec<u8> { &mut self.0 } }

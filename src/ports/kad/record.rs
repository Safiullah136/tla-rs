//! Port of rust-libp2p `protocols/kad/src/record.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2019 Parity Technologies (UK) Ltd.
//
// Permission is hereby granted, free of charge, to any person obtaining a
// copy of this software and associated documentation files (the "Software"),
// to deal in the Software without restriction, including without limitation
// the rights to use, copy, modify, merge, publish, distribute, sublicense,
// and/or sell copies of the Software, and to permit persons to whom the
// Software is furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
// OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
// DEALINGS IN THE SOFTWARE.

//! Records and record storage abstraction of the libp2p Kademlia DHT.

pub mod store;

use std::{
    borrow::Borrow,
    hash::{Hash, Hasher},
};

use crate::ports::kad::shims::bytes::Bytes;
use crate::ports::kad::shims::libp2p_core::{Multiaddr, multihash::Multihash};
use crate::ports::kad::shims::libp2p_identity::PeerId;
#[cfg(feature = "serde")]
use crate::ports::kad::shims::serde::{Deserialize, Serialize};
use crate::ports::kad::shims::web_time::Instant;
use vstd::prelude::*; // [port, K2] the verifier's prelude

verus! { // [port, K2] the record types are visible to the verifier

/// The (opaque) key of a record.
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
// [port, K3, T9-derive] `#[derive(Clone)]` -> the same clone, written out below with its contract
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Key(Bytes);

/// [port, K3-2b] Trusted (as `PeerId`'s `axiom_peer_id_key_model`): `Key`'s derived `Eq` and `Hash` are those of its
/// bytes, so it obeys vstd's key model for hash maps; keys with the same spec key are the same key (KG1 with the
/// bytes being the key).
pub broadcast proof fn axiom_key_key_model()
    ensures #[trigger] vstd::std_specs::hash::obeys_key_model::<Key>(),
{ admit(); }

pub broadcast proof fn axiom_key_view_injective(a: Key, b: Key)
    ensures #[trigger] crate::ports::kad::surface::views::key_view(a) == #[trigger] crate::ports::kad::surface::views::key_view(b) ==> a == b,
{ admit(); }

/// [fix, KAD-04, T9-call] `a == b` for keys: the derived `Eq` compares the bytes (as `axiom_key_key_model` trusts).
#[verifier::external_body]
pub fn key_eq(a: &Key, b: &Key) -> (r: bool)
    ensures r == (a@ == b@),
{
    a == b
}

impl Clone for Key { // [port, K3, T9-derive]
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        Key(self.0.clone())
    }
}

// [port, K2] a key's view is its bytes
impl View for Key {
    type V = Seq<u8>;
    closed spec fn view(&self) -> Seq<u8> { self.0@ }
}

impl Key {
    /// Creates a new key from the bytes of the input.
    #[verifier::external] // [port, K2] generic over `AsRef`, not called from verified code yet
    pub fn new<K: AsRef<[u8]>>(key: &K) -> Self {
        Key(Bytes::copy_from_slice(key.as_ref()))
    }

    /// Copies the bytes of the key into a new vector.
    #[verifier::external_body] // [port, K2] reads `Bytes` through `Deref` (a shim); no exec obligation
    pub fn to_vec(&self) -> (r: Vec<u8>)
        ensures r@ == self@,
    {
        Vec::from(&self.0[..])
    }
}

} // verus! [port, K2]

impl Borrow<[u8]> for Key {
    fn borrow(&self) -> &[u8] {
        &self.0[..]
    }
}

impl AsRef<[u8]> for Key {
    fn as_ref(&self) -> &[u8] {
        &self.0[..]
    }
}

verus! { // [port, K2]
// [port, K2] vstd's `From` extension: this impl is specified by its own `ensures`
impl vstd::std_specs::convert::FromSpecImpl<Vec<u8>> for Key {
    open spec fn obeys_from_spec() -> bool { false }
    uninterp spec fn from_spec(v: Vec<u8>) -> Key;
}
impl From<Vec<u8>> for Key {
    fn from(v: Vec<u8>) -> (r: Key)
        ensures r@ == v@, // [port, K2] contract
    {
        Key(Bytes::from(v))
    }
}
} // verus! [port, K2]

impl<const S: usize> From<Multihash<S>> for Key {
    fn from(m: Multihash<S>) -> Key {
        Key::from(m.to_bytes())
    }
}

verus! { // [port, K2]
/// A record stored in the DHT.
// [port, K3, T9-derive] `#[derive(Clone)]` -> the same field-wise clone, written out below with the
// contract that it copies the record (the derived one carries no specification)
#[derive(Debug, Eq, PartialEq)]
pub struct Record {
    /// Key of the record.
    pub key: Key,
    /// Value of the record.
    pub value: Vec<u8>,
    /// The (original) publisher of the record.
    pub publisher: Option<PeerId>,
    /// The expiration time as measured by a local, monotonic clock.
    pub expires: Option<Instant>,
}

impl Clone for Record { // [port, K3, T9-derive]
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        Record { key: self.key.clone(), value: self.value.clone(), publisher: self.publisher, expires: self.expires }
    }
}
} // verus! [port, K2]

impl Record {
    /// Creates a new record for insertion into the DHT.
    pub fn new<K>(key: K, value: Vec<u8>) -> Self
    where
        K: Into<Key>,
    {
        Record {
            key: key.into(),
            value,
            publisher: None,
            expires: None,
        }
    }
}

verus! { // [port, K2]
impl Record {
    /// Checks whether the record is expired w.r.t. the given `Instant`.
    pub fn is_expired(&self, now: Instant) -> (r: bool)
        ensures r == expired_at(self.expires, now), // [port, K2] contract
    {
        // [port, K2, T3] `self.expires.is_some_and(|t| now >= t)` -> the same test as a `match`
        match self.expires { Some(t) => now >= t, None => false }
    }
}

/// [port, K2] An optional deadline has passed at `now` (`None`: never).
pub open spec fn expired_at(expires: Option<Instant>, now: Instant) -> bool {
    match expires {
        Some(t) => crate::ports::kad::shims::web_time::ticks(now) >= crate::ports::kad::shims::web_time::ticks(t),
        None => false,
    }
}

/// A record stored in the DHT whose value is the ID of a peer
/// who can provide the value on-demand.
///
/// Note: Two [`ProviderRecord`]s as well as their corresponding hashes are
/// equal iff their `key` and `provider` fields are equal. See the [`Hash`] and
/// [`PartialEq`] implementations.
// [port, K3-2b, T9-derive] `#[derive(Clone)]` -> the same field-wise clone, written out below with the contract that
// it copies the record
#[derive(Debug)]
pub struct ProviderRecord {
    /// The key whose value is provided by the provider.
    pub key: Key,
    /// The provider of the value for the key.
    pub provider: PeerId,
    /// The expiration time as measured by a local, monotonic clock.
    pub expires: Option<Instant>,
    /// The known addresses that the provider may be listening on.
    pub addresses: Vec<Multiaddr>,
}
} // verus! [port, K2]

verus! { // [port, K3-2b, T9-derive]
impl Clone for ProviderRecord {
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        ProviderRecord { key: self.key.clone(), provider: self.provider, expires: self.expires, addresses: self.addresses.clone() }
    }
}
} // verus! [port, K3-2b]

impl Hash for ProviderRecord {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key.hash(state);
        self.provider.hash(state);
    }
}

impl PartialEq for ProviderRecord {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key && self.provider == other.provider
    }
}

impl Eq for ProviderRecord {}

verus! { // [port, K3]
/// [port, K3] The key a value converts into (`Into<Key>`).
pub uninterp spec fn into_key<K>(k: K) -> Key;

/// [port, K3] Trusted (std's `impl<T> From<T> for T`): a key converts into itself.
pub broadcast proof fn axiom_into_key_refl(k: Key)
    ensures #[trigger] into_key(k) == k,
{ admit(); }

impl ProviderRecord {
    /// Creates a new provider record for insertion into a `RecordStore`.
    #[verifier::external_body] // [port, K3] generic over `Into<Key>`; trusted for the key it converts
    pub fn new<K>(key: K, provider: PeerId, addresses: Vec<Multiaddr>) -> (r: Self)
    where
        K: Into<Key>,
        ensures r.provider == provider, r.expires is None, r.addresses == addresses, r.key == into_key(key),
    {
        ProviderRecord {
            key: key.into(),
            provider,
            expires: None,
            addresses,
        }
    }
}
} // verus! [port, K3]

verus! { // [port, K2]
impl ProviderRecord {
    /// Checks whether the provider record is expired w.r.t. the given `Instant`.
    pub fn is_expired(&self, now: Instant) -> (r: bool)
        ensures r == expired_at(self.expires, now), // [port, K2] contract
    {
        // [port, K2, T3] `self.expires.is_some_and(|t| now >= t)` -> the same test as a `match`
        match self.expires { Some(t) => now >= t, None => false }
    }
}
} // verus! [port, K2]

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use quickcheck::*;

    use super::*;
    use crate::ports::kad::SHA_256_MH;

    impl Arbitrary for Key {
        fn arbitrary(g: &mut Gen) -> Key {
            let hash: [u8; 32] = core::array::from_fn(|_| u8::arbitrary(g));
            Key::from(Multihash::<64>::wrap(SHA_256_MH, &hash).unwrap())
        }
    }

    impl Arbitrary for Record {
        fn arbitrary(g: &mut Gen) -> Record {
            Record {
                key: Key::arbitrary(g),
                value: Vec::arbitrary(g),
                publisher: if bool::arbitrary(g) {
                    Some(PeerId::random())
                } else {
                    None
                },
                expires: if bool::arbitrary(g) {
                    Some(Instant::now() + Duration::from_secs(g.gen_range(0..60)))
                } else {
                    None
                },
            }
        }
    }

    impl Arbitrary for ProviderRecord {
        fn arbitrary(g: &mut Gen) -> ProviderRecord {
            ProviderRecord {
                key: Key::arbitrary(g),
                provider: PeerId::random(),
                expires: if bool::arbitrary(g) {
                    Some(Instant::now() + Duration::from_secs(g.gen_range(0..60)))
                } else {
                    None
                },
                addresses: vec![],
            }
        }
    }
}

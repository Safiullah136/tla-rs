//! Port of rust-libp2p `protocols/kad/src/record/store.rs` (pinned: third_party/libp2p-kad.lock).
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

mod memory;

use std::borrow::Cow;

pub use memory::{MemoryStore, MemoryStoreConfig};
use crate::ports::kad::shims::thiserror::Error;

use super::*;
use crate::ports::kad::K_VALUE;

use vstd::prelude::*; // [port, K2]

verus! { // [port, K2] the error type is visible to the verifier
/// The result of an operation on a `RecordStore`.
pub type Result<T> = std::result::Result<T, Error>;

/// The possible errors of a `RecordStore` operation.
#[derive(Debug, Clone)]
pub enum Error {
    /// The store is at capacity w.r.t. the total number of stored records.
    MaxRecords,

    /// The store is at capacity w.r.t. the total number of stored provider records.
    MaxProvidedKeys,

    /// The store cannot store this value because it is too large.
    ValueTooLarge,

    /// [fix, KAD-07] The key's provider list is full and cannot take the local node's own provider record.
    /// (fork: #[error("the key's provider list cannot hold the local provider")])
    MaxProvidersPerKey,
}
} // verus! [port, K2]

verus! { // [port, K2] the store interface is visible to the verifier
/// Trait for types implementing a record store.
///
/// There are two types of records managed by a `RecordStore`:
///
///   1. Regular (value-)records. These records store an arbitrary value associated with a key which
///      is distributed to the closest nodes to the key in the Kademlia DHT as per the standard
///      Kademlia "push-model". These records are subject to re-replication and re-publication as
///      per the standard Kademlia protocol.
///
///   2. Provider records. These records associate the ID of a peer with a key who can supposedly
///      provide the associated value. These records are mere "pointers" to the data which may be
///      followed by contacting these providers to obtain the value. These records are specific to
///      the libp2p Kademlia specification and realise a "pull-model" for distributed content. Just
///      like a regular record, a provider record is distributed to the closest nodes to the key.
pub trait RecordStore {
    type RecordsIter<'a>: Iterator<Item = Cow<'a, Record>>
    where
        Self: 'a;
    type ProvidedIter<'a>: Iterator<Item = Cow<'a, ProviderRecord>>
    where
        Self: 'a;

    /// Gets a record from the store, given its key.
    fn get(&self, k: &Key) -> (r: Option<Cow<'_, Record>>)
        ensures // [port, K3] contract (KG5): the stored record, if any
            match r {
                Some(c) => self.records_view().contains_key(crate::ports::kad::surface::views::key_view(*k))
                    && crate::ports::kad::shims::std_specs::cow_rec(c) == self.records_view()[crate::ports::kad::surface::views::key_view(*k)],
                None => !self.records_view().contains_key(crate::ports::kad::surface::views::key_view(*k)),
            };

    /// [port, K3] The stored records, by the spec's key (KG5: the trait's contract).
    spec fn records_view(&self) -> Map<crate::protocol::Kademlia::types::Key, Record>;

    /// [port, K3] The rank of the node that owns the store (the local node).
    spec fn owner_rank(&self) -> crate::protocol::Kademlia::types::PeerId;

    /// [port, K3] The stored provider records, by the spec's key and the provider's rank.
    spec fn providers_view(&self) -> Map<(crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId), ProviderRecord>;

    /// Puts a record into the store.
    fn put(&mut self, r: Record) -> (res: Result<()>)
        ensures // [port, K3] contract (KG5): stored on success, unchanged on an error
            res is Ok ==> self.records_view() == old(self).records_view().insert(crate::ports::kad::surface::views::key_view(r.key), r),
            res is Err ==> self.records_view() == old(self).records_view(),
            self.providers_view() == old(self).providers_view(),
            self.owner_rank() == old(self).owner_rank();

    /// Removes the record with the given key from the store.
    fn remove(&mut self, k: &Key)
        ensures // [port, K3] contract (KG5)
            self.records_view() == old(self).records_view().remove(crate::ports::kad::surface::views::key_view(*k)),
            self.providers_view() == old(self).providers_view(),
            self.owner_rank() == old(self).owner_rank();

    /// Gets an iterator over all (value-) records currently stored.
    fn records(&self) -> Self::RecordsIter<'_>;

    /// Adds a provider record to the store.
    ///
    /// A record store only needs to store a number of provider records
    /// for a key corresponding to the replication factor and should
    /// store those records whose providers are closest to the key.
    fn add_provider(&mut self, record: ProviderRecord) -> (res: Result<()>)
        ensures // [port, K3] contract (KG5): on success the record is stored, or (as the doc comment above
                // allows) ignored; on an error nothing changes
            self.records_view() == old(self).records_view(),
            res is Err ==> self.providers_view() == old(self).providers_view(),
            res is Ok ==> self.providers_view() == old(self).providers_view()
                || self.providers_view() == old(self).providers_view().insert(
                    (crate::ports::kad::surface::views::key_view(record.key), crate::ports::kad::surface::views::peer_rank(record.provider)), record),
            // [port, K3] the owner's own record is kept on success ([fix, KAD-07] MemoryStore reports
            // `MaxProvidersPerKey` when the key's provider list is full; it dropped the record and reported `Ok`, KG12)
            res is Ok && crate::ports::kad::surface::views::peer_rank(record.provider) == self.owner_rank() ==>
                self.providers_view() == old(self).providers_view().insert(
                    (crate::ports::kad::surface::views::key_view(record.key), crate::ports::kad::surface::views::peer_rank(record.provider)), record),
            self.owner_rank() == old(self).owner_rank();

    /// Gets a copy of the stored provider records for the given key.
    fn providers(&self, key: &Key) -> (r: Vec<ProviderRecord>)
        ensures // [port, K3] contract (KG5): copies of the key's provider records, each provider once
            forall|i: int| 0 <= i < r@.len() ==> self.providers_view().contains_key((crate::ports::kad::surface::views::key_view(*key),
                crate::ports::kad::surface::views::peer_rank((#[trigger] r@[i]).provider)))
                && self.providers_view()[(crate::ports::kad::surface::views::key_view(*key), crate::ports::kad::surface::views::peer_rank(r@[i].provider))] == r@[i],
            r@.map_values(|p: ProviderRecord| crate::ports::kad::surface::views::peer_rank(p.provider)).no_duplicates();

    /// Gets an iterator over all stored provider records for which the
    /// node owning the store is itself the provider.
    fn provided(&self) -> Self::ProvidedIter<'_>;

    /// Removes a provider record from the store.
    fn remove_provider(&mut self, k: &Key, p: &PeerId)
        ensures // [port, K3] contract (KG5)
            self.records_view() == old(self).records_view(),
            self.providers_view() == old(self).providers_view().remove(
                (crate::ports::kad::surface::views::key_view(*k), crate::ports::kad::surface::views::peer_rank(*p))),
            self.owner_rank() == old(self).owner_rank();
}

} // verus! [port, K2]

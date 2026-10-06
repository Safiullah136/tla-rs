//! Port of rust-libp2p `protocols/kad/src/kbucket/entry.rs` (pinned: third_party/libp2p-kad.lock).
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

//! The `Entry` API for querying and modifying the entries of a `KBucketsTable`
//! representing the nodes participating in the Kademlia DHT.

pub(crate) use super::bucket::{AppliedPending, InsertResult, K_VALUE, Node};
pub use super::key::*;
use super::*;
use super::bucket::{key_rank, clone_keeps_rank}; // [port, K3]
use vstd::prelude::*; // [port, K3]

/// An immutable by-reference view of a bucket entry.
pub struct EntryRefView<'a, TPeerId, TVal> {
    /// The node represented by the entry.
    pub node: NodeRefView<'a, TPeerId, TVal>,
    /// The status of the node identified by the key.
    pub status: NodeStatus,
}

/// An immutable by-reference view of a `Node`.
pub struct NodeRefView<'a, TKey, TVal> {
    pub key: &'a TKey,
    pub value: &'a TVal,
}

impl<TKey, TVal> EntryRefView<'_, TKey, TVal> {
    pub fn to_owned(&self) -> EntryView<TKey, TVal>
    where
        TKey: Clone,
        TVal: Clone,
    {
        EntryView {
            node: Node {
                key: self.node.key.clone(),
                value: self.node.value.clone(),
            },
            status: self.status,
        }
    }
}

verus! { // [port, K3] the entry API: contracts on the bucket each entry lends (new-style `&mut` contracts)

/// A cloned, immutable view of an entry that is either present in a bucket
/// or pending insertion.
#[derive(Clone, Debug)]
pub struct EntryView<TKey, TVal> {
    /// The node represented by the entry.
    pub node: Node<TKey, TVal>,
    /// The status of the node.
    pub status: NodeStatus,
}

} // verus! [port, K3]

impl<TKey: AsRef<KeyBytes>, TVal> AsRef<KeyBytes> for EntryView<TKey, TVal> {
    fn as_ref(&self) -> &KeyBytes {
        self.node.key.as_ref()
    }
}

verus! { // [port, K3]

/// A reference into a single entry of a `KBucketsTable`.
#[derive(Debug)]
pub(crate) enum Entry<'a, TPeerId, TVal> {
    /// The entry is present in a bucket.
    Present(PresentEntry<'a, TPeerId, TVal>, NodeStatus),
    /// The entry is pending insertion in a bucket.
    Pending(PendingEntry<'a, TPeerId, TVal>, NodeStatus),
    /// The entry is absent and may be inserted.
    Absent(AbsentEntry<'a, TPeerId, TVal>),
}

/// The internal representation of the different states of an `Entry`,
/// referencing the associated key and bucket.
#[derive(Debug)]
pub(crate) struct EntryRef<'a, TKey, TVal> { // [port, K3, T-vis] `pub(crate)`: contracts name the lent bucket
    pub(crate) bucket: &'a mut KBucket<TKey, TVal>,
    pub(crate) key: &'a TKey,
}

impl<'a, TKey, TVal> Entry<'a, TKey, TVal> {
    /// [port, K3] The bucket the entry lends, as it is now.
    pub(crate) open spec fn lent(&self) -> KBucket<TKey, TVal> {
        match self { Entry::Present(e, _) => *e.0.bucket, Entry::Pending(e, _) => *e.0.bucket, Entry::Absent(e) => *e.0.bucket }
    }

    /// [port, K3] The variant is the place of key `k` in the spec's bucket `b`: an entry with its status, the
    /// pending candidate with its status, or neither.
    pub(crate) open spec fn place_of(&self, b: crate::protocol::Kademlia::types::Bucket, k: TKey) -> bool {
        match self {
            Entry::Present(e, st) => *e.0.key == k && b.entries.contains_key(key_rank(k))
                && b.entries[key_rank(k)] == (*st == NodeStatus::Connected),
            Entry::Pending(e, st) => *e.0.key == k && !b.entries.contains_key(key_rank(k))
                && (b.pending matches Some(pe) && pe.peer == key_rank(k) && pe.connected == (*st == NodeStatus::Connected)),
            Entry::Absent(e) => *e.0.key == k && !b.entries.contains_key(key_rank(k))
                && !(b.pending matches Some(pe) && pe.peer == key_rank(k)),
        }
    }
}

impl<'a, TKey, TVal> Entry<'a, TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{
    /// Creates a new `Entry` for a `Key`, encapsulating access to a bucket.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(super) fn new(bucket: &'a mut KBucket<TKey, TVal>, key: &'a TKey) -> (r: Self)
        requires old(bucket).wf(), // [port, K3] contract: the variant is the key's place in the bucket
        ensures
            r.lent() == *old(bucket),
            r.place_of(old(bucket).view_b(), *key),
            match r {
                Entry::Present(e, _) => *final(bucket) == *final(e.0.bucket),
                Entry::Pending(e, _) => *final(bucket) == *final(e.0.bucket),
                Entry::Absent(e) => *final(bucket) == *final(e.0.bucket),
            },
    {
        proof { bucket.lemma_view_dom(key_rank(*key)); }
        if let Some(pos) = bucket.position(key) {
            proof { bucket.lemma_status_view(pos); }
            let status = bucket.status(pos);
            Entry::Present(PresentEntry::new(bucket, key), status)
        } else if let Some(pending) = bucket.as_pending(key) {
            let status = pending.status();
            Entry::Pending(PendingEntry::new(bucket, key), status)
        } else {
            Entry::Absent(AbsentEntry::new(bucket, key))
        }
    }

    /// Creates an immutable by-reference view of the entry.
    ///
    /// Returns `None` if the entry is neither present in a bucket nor
    /// pending insertion into a bucket.
    #[verifier::external] // [port, K3] returns references into the bucket; not called from verified code
    pub(crate) fn view(&'a mut self) -> Option<EntryRefView<'a, TKey, TVal>> {
        match self {
            Entry::Present(entry, status) => Some(EntryRefView {
                node: NodeRefView {
                    key: entry.0.key,
                    value: entry.value(),
                },
                status: *status,
            }),
            Entry::Pending(entry, status) => Some(EntryRefView {
                node: NodeRefView {
                    key: entry.0.key,
                    value: entry.value(),
                },
                status: *status,
            }),
            _ => None,
        }
    }

    /// Returns the value associated with the entry.
    ///
    /// Returns `None` if the entry is absent from any bucket or refers to the
    /// local node.
    #[verifier::external] // [port, K3] not yet verified
    pub(crate) fn value(&mut self) -> Option<&mut TVal> {
        match self {
            Entry::Present(entry, _) => Some(entry.value()),
            Entry::Pending(entry, _) => Some(entry.value()),
            Entry::Absent(_) => None,
        }
    }
}

/// An entry present in a bucket.
#[derive(Debug)]
pub(crate) struct PresentEntry<'a, TKey, TVal>(pub(crate) EntryRef<'a, TKey, TVal>); // [port, K3, T-vis]
impl<'a, TKey, TVal> PresentEntry<'a, TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    fn new(bucket: &'a mut KBucket<TKey, TVal>, key: &'a TKey) -> (r: Self)
        ensures *r.0.bucket == *old(bucket), *r.0.key == *key, *final(bucket) == *final(r.0.bucket), // [port, K3]
    {
        PresentEntry(EntryRef { bucket, key })
    }

    /// Returns the value associated with the key.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn value(&mut self) -> (r: &mut TVal)
        requires // [port, K3] contract: the key is in the bucket, which discharges the `expect`
            old(self).0.bucket.wf(),
            old(self).0.bucket.view_b().entries.contains_key(key_rank(*old(self).0.key)),
        ensures
            *final(self).0.key == *old(self).0.key,
            final(self).0.bucket.keeps_keys(old(self).0.bucket),
            *final(old(self).0.bucket) == *final(final(self).0.bucket),
    {
        proof { self.0.bucket.lemma_view_dom(key_rank(*self.0.key)); }
        &mut self
            .0
            .bucket
            .get_mut(self.0.key)
            .expect("We can only build a PresentEntry if the entry is in the bucket; QED")
            .value
    }

    /// Sets the status of the entry to the provided [`NodeStatus`].
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn update(&mut self, status: NodeStatus)
        requires // [port, K3] contract
            old(self).0.bucket.wf(),
            old(self).0.bucket.view_b().entries.contains_key(key_rank(*old(self).0.key)),
        ensures
            *final(self).0.key == *old(self).0.key,
            final(self).0.bucket.wf(), final(self).0.bucket.cap() == old(self).0.bucket.cap(),
            final(self).0.bucket.view_b().entries
                == old(self).0.bucket.view_b().entries.insert(key_rank(*old(self).0.key), status == NodeStatus::Connected),
            final(self).0.bucket.view_b().pending == (if old(self).0.bucket.ranks()[0] == key_rank(*old(self).0.key)
                && status == NodeStatus::Connected { None } else { old(self).0.bucket.view_b().pending }),
            *final(old(self).0.bucket) == *final(final(self).0.bucket),
    {
        self.0.bucket.update(self.0.key, status);
    }

    /// Removes the entry from the bucket.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn remove(self) -> (r: EntryView<TKey, TVal>)
        requires // [port, K3] contract: the key is in the bucket, which discharges the `expect`
            self.0.bucket.wf(),
            self.0.bucket.view_b().entries.contains_key(key_rank(*self.0.key)),
        ensures
            final(self.0.bucket).wf(), final(self.0.bucket).cap() == old(self.0.bucket).cap(),
            final(self.0.bucket).view_b() == (crate::protocol::Kademlia::types::Bucket {
                entries: old(self.0.bucket).view_b().entries.remove(key_rank(*self.0.key)), ..old(self.0.bucket).view_b() }),
            key_rank(r.node.key) == key_rank(*self.0.key),
            (r.status == NodeStatus::Connected) == old(self.0.bucket).view_b().entries[key_rank(*self.0.key)],
    {
        let (node, status, _pos) = self
            .0
            .bucket
            .remove(self.0.key)
            .expect("We can only build a PresentEntry if the entry is in the bucket; QED");
        EntryView { node, status }
    }
}

/// An entry waiting for a slot to be available in a bucket.
#[derive(Debug)]
pub(crate) struct PendingEntry<'a, TKey, TVal>(pub(crate) EntryRef<'a, TKey, TVal>); // [port, K3, T-vis]
impl<'a, TKey, TVal> PendingEntry<'a, TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    fn new(bucket: &'a mut KBucket<TKey, TVal>, key: &'a TKey) -> (r: Self)
        ensures *r.0.bucket == *old(bucket), *r.0.key == *key, *final(bucket) == *final(r.0.bucket), // [port, K3]
    {
        PendingEntry(EntryRef { bucket, key })
    }

    /// Returns the value associated with the key.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn value(&mut self) -> (r: &mut TVal)
        requires // [port, K3] contract: the key is pending, which discharges the `expect`
            old(self).0.bucket.wf(),
            old(self).0.bucket.view_b().pending matches Some(pe) && pe.peer == key_rank(*old(self).0.key),
        ensures
            *final(self).0.key == *old(self).0.key,
            final(self).0.bucket.keeps_keys(old(self).0.bucket),
            *final(old(self).0.bucket) == *final(final(self).0.bucket),
    {
        self.0
            .bucket
            .pending_mut()
            .expect("We can only build a ConnectedPendingEntry if the entry is pending; QED")
            .value_mut()
    }

    /// Updates the status of the pending entry.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn update(self, status: NodeStatus) -> (r: PendingEntry<'a, TKey, TVal>)
        requires self.0.bucket.wf(), // [port, K3] contract
        ensures
            *r.0.key == *self.0.key,
            r.0.bucket.wf(), r.0.bucket.cap() == old(self.0.bucket).cap(),
            r.0.bucket.view_b() == (crate::protocol::Kademlia::types::Bucket {
                pending: match old(self.0.bucket).view_b().pending {
                    Some(pe) => Some(crate::protocol::Kademlia::types::PendingEntry { connected: status == NodeStatus::Connected, ..pe }),
                    None => None },
                ..old(self.0.bucket).view_b() }),
            *final(self.0.bucket) == *final(r.0.bucket),
    {
        self.0.bucket.update_pending(status);
        PendingEntry::new(self.0.bucket, self.0.key)
    }

    /// Removes the pending entry from the bucket.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn remove(self) -> (r: EntryView<TKey, TVal>)
        requires // [port, K3] contract: the key is pending, which discharges the `expect`
            self.0.bucket.wf(),
            self.0.bucket.view_b().pending matches Some(pe) && pe.peer == key_rank(*self.0.key),
        ensures
            final(self.0.bucket).wf(), final(self.0.bucket).cap() == old(self.0.bucket).cap(),
            final(self.0.bucket).view_b() == (crate::protocol::Kademlia::types::Bucket { pending: None, ..old(self.0.bucket).view_b() }),
            key_rank(r.node.key) == key_rank(*self.0.key),
            old(self.0.bucket).view_b().pending matches Some(pe) && (r.status == NodeStatus::Connected) == pe.connected,
    {
        let pending = self.0.bucket.remove_pending().expect(
            "We can only build a PendingEntry if the entry is pending insertion
                    into the bucket; QED",
        );
        let status = pending.status();
        let node = pending.into_node();
        EntryView { node, status }
    }
}

/// An entry that is not present in any bucket.
#[derive(Debug)]
pub(crate) struct AbsentEntry<'a, TKey, TVal>(pub(crate) EntryRef<'a, TKey, TVal>); // [port, K3, T-vis]
impl<'a, TKey, TVal> AbsentEntry<'a, TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    fn new(bucket: &'a mut KBucket<TKey, TVal>, key: &'a TKey) -> (r: Self)
        ensures *r.0.bucket == *old(bucket), *r.0.key == *key, *final(bucket) == *final(r.0.bucket), // [port, K3]
    {
        AbsentEntry(EntryRef { bucket, key })
    }

    /// Attempts to insert the entry into a bucket.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn insert(self, value: TVal, status: NodeStatus) -> (r: InsertResult<TKey>)
        requires // [port, K3] contract: the key is neither an entry nor the pending candidate, and cloning keeps it
            self.0.bucket.wf(),
            !self.0.bucket.view_b().entries.contains_key(key_rank(*self.0.key)),
            !(self.0.bucket.view_b().pending matches Some(pe) && pe.peer == key_rank(*self.0.key)),
            clone_keeps_rank::<TKey>(),
        ensures
            final(self.0.bucket).wf(),
            old(self.0.bucket).num_nodes() < old(self.0.bucket).cap() ==> r is Inserted,
            final(self.0.bucket).cap() == old(self.0.bucket).cap(),
            !(r is Pending) ==> final(self.0.bucket).spec_gnow() == old(self.0.bucket).spec_gnow(),
            r is Inserted ==> old(self.0.bucket).num_nodes() < old(self.0.bucket).cap(),
            r is Inserted ==> final(self.0.bucket).view_b() == (crate::protocol::Kademlia::types::Bucket {
                entries: old(self.0.bucket).view_b().entries.insert(key_rank(*self.0.key), status == NodeStatus::Connected),
                ..old(self.0.bucket).view_b() }),
            r is Full ==> final(self.0.bucket).view_b() == old(self.0.bucket).view_b(),
            r is Pending ==> {
                &&& status == NodeStatus::Connected && old(self.0.bucket).num_nodes() >= old(self.0.bucket).cap()
                &&& old(self.0.bucket).view_b().pending is None
                &&& final(self.0.bucket).view_b().entries == old(self.0.bucket).view_b().entries
                &&& (final(self.0.bucket).view_b().pending matches Some(pe) && pe.peer == key_rank(*self.0.key) && pe.connected
                    && pe.deadline == final(self.0.bucket).spec_gnow()
                        + crate::ports::kad::shims::web_time::dur_ticks(final(self.0.bucket).spec_pending_timeout()))
            },
    {
        self.0.bucket.insert(
            Node {
                key: self.0.key.clone(),
                value,
            },
            status,
        )
    }
}

} // verus! [port, K3]

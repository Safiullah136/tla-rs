//! Port of raft-rs `src/util.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

//! This module contains a collection of various tools to use to manipulate
//! and control messages and data associated with raft.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

use std::fmt;
use std::fmt::Write;

use crate::ports::raftrs::eraftpb::{Entry, Message};
use crate::ports::raftrs::HashSet;
use crate::ports::raftrs::shims::raft_proto::protocompat::*;
use vstd::prelude::*;

verus! {

broadcast use crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers; // [port, T7] the hasher's validity axiom

/// A number to represent that there is no limit.
pub const NO_LIMIT: u64 = u64::MAX;

/// Truncates the list of entries down to a specific byte-length of
/// all entries together.
///
/// # Examples
///
/// ```
/// use raft::{util::limit_size, prelude::*};
///
/// let template = {
///     let mut entry = Entry::default();
///     entry.data = "*".repeat(100).into_bytes().into();
///     entry
/// };
///
/// // Make a bunch of entries that are ~100 bytes long
/// let mut entries = vec![
///     template.clone(),
///     template.clone(),
///     template.clone(),
///     template.clone(),
///     template.clone(),
/// ];
///
/// assert_eq!(entries.len(), 5);
/// limit_size(&mut entries, Some(220));
/// assert_eq!(entries.len(), 2);
///
/// // `entries` will always have at least 1 Message
/// limit_size(&mut entries, Some(0));
/// assert_eq!(entries.len(), 1);
/// ```
pub fn limit_size<T: PbMessage + Clone>(entries: &mut Vec<T>, max: Option<u64>)
    ensures
        entries.len() <= old(entries).len(), entries@ == old(entries)@.subrange(0, entries.len() as int),
        // [port, A3] `max_size_per_msg == 0` (the gate) keeps exactly the first
        // entry once the second one has any size at all
        (max == Some(0u64) && old(entries).len() > 1 && old(entries)@[0].size_positive()) ==> entries.len() <= 1,
        old(entries).len() >= 1 ==> entries.len() >= 1,
{
    if entries.len() <= 1 {
        return;
    }
    let max = match max {
        None | Some(NO_LIMIT) => return,
        Some(max) => max,
    };

    // [port, T3] `iter().take_while(closure with captured mutable state).count()`
    // written as a loop with the same decisions: the first entry is always
    // kept, every later one only while the running size stays within `max`.
    // The running total saturates (T9): u64 overflow would take 2^32 entries
    // of 4 GiB each; the original's `+=` would wrap or panic there.
    let mut size: u64 = 0;
    let mut limit: usize = 0;
    while limit < entries.len()
        invariant
            limit <= entries.len(),
            entries@ == old(entries)@,
            (limit >= 1 && entries@[0].size_positive()) ==> size > 0,
            (max == 0 && entries@[0].size_positive()) ==> limit <= 1,
            limit == 0 ==> size == 0,
            entries@.len() > 1,
        ensures
            limit >= 1,
        decreases entries.len() - limit,
    {
        let e_size = entries[limit].compute_size() as u64;
        if size == 0 {
            size = size.saturating_add(e_size);
            limit += 1;
            continue;
        }
        size = size.saturating_add(e_size);
        if size <= max {
            limit += 1;
        } else {
            break;
        }
    }

    entries.truncate(limit);
}

/// Check whether the entry is continuous to the message.
/// i.e msg's next entry index should be equal to the index of the first entry in `ents`
pub fn is_continuous_ents(msg: &Message, ents: &[Entry]) -> bool
    requires msg.entries.len() > 0 ==> msg.entries@.last().index < u64::MAX,
{
    if !msg.entries.is_empty() && !ents.is_empty() {
        let expected_next_idx = msg.entries.last().unwrap().index + 1;
        return expected_next_idx == ents.first().unwrap().index;
    }
    true
}

// [port, T1] `FormatKeyValueList` / `format_kv_list` (slog key-value
// rendering for the `fatal!` panic message) removed with the logger.

/// Get the majority number of given nodes count.
#[inline]
pub fn majority(total: usize) -> (out: usize)
    ensures out == total / 2 + 1,
{
    (total / 2) + 1
}

/// A convenient struct that handles queries to both HashSet.
pub struct Union<'a> {
    first: &'a HashSet<u64>,
    second: &'a HashSet<u64>,
}

impl<'a> Union<'a> {
    /// [port, A2] The union as a spec set (the fields are private).
    pub closed spec fn ids_view(&self) -> Set<u64> {
        self.first@ + self.second@
    }

    /// Creates a union.
    pub fn new(first: &'a HashSet<u64>, second: &'a HashSet<u64>) -> Union<'a> {
        Union { first, second }
    }

    /// Checks if id shows up in either HashSet.
    #[inline]
    pub fn contains(&self, id: u64) -> bool {
        self.first.contains(&id) || self.second.contains(&id)
    }

    /// Returns an iterator iterates the distinct values in two sets.
    /// [port, T3] `first.union(second).cloned()` (iterator adapters) as a
    /// materialised Vec: every id of either set, each once, in `std`'s order
    /// (the larger set first, then the rest of the smaller one: what keeps the
    /// message order of a joint configuration identical to the original's,
    /// differential test cfg 7).
    #[verifier::external_body]
    pub fn iter(&self) -> (out: Vec<u64>)
        ensures out@.to_set() == self.ids_view(), out@.no_duplicates(),
    {
        let (big, small) = if self.first.len() >= self.second.len() { (self.first, self.second) } else { (self.second, self.first) }; // [port, T3] std's union order
        let mut out = Vec::with_capacity(big.len() + small.len());
        for id in big.iter() { out.push(*id); } // [port, T3]
        for id in small.iter() { if !big.contains(id) { out.push(*id); } }
        out
    }

    /// Checks if union is empty.
    pub fn is_empty(&self) -> bool {
        self.first.is_empty() && self.second.is_empty()
    }

    /// Gets the count of the union.
    ///
    /// The time complexity is O(n).
    pub fn len(&self) -> (n: usize)
        ensures n == self.ids_view().len(),
    {
        // [port, T3] `first.len() + second.len() - intersection().count()` == |first ∪ second|
        let ids = self.iter();
        proof { ids@.unique_seq_to_set(); }
        ids.len()
    }
}

/// Get the approximate size of entry
#[inline]
pub fn entry_approximate_size(e: &Entry) -> usize {
    //  message Entry {
    //      EntryType entry_type = 1;
    //      uint64 term = 2;
    //      uint64 index = 3;
    //      bytes data = 4;
    //      bytes context = 6;
    //      bool sync_log = 5;(Deprecated)
    // }
    // Each field has tag(1 byte) if it's not default value.
    // Tips: x bytes can represent a value up to 1 << x*7 - 1,
    // So 1 byte => 127, 2 bytes => 16383, 3 bytes => 2097151.
    // If entry_type is normal(default), in general, the size should
    // be tag(4) + term(1) + index(2) + data(2) + context(1) = 10.
    // If entry_type is conf change, in general, the size should be
    // tag(5) + entry_type(1) + term(1) + index(2) + data(1) + context(1) = 11.
    // We choose 12 in case of large index or large data for normal entry.
    // [port, T9] saturating: Verus demands overflow freedom; the sum only
    // saturates at physically impossible entry sizes.
    e.data.len().saturating_add(e.context.len()).saturating_add(12)
}

} // verus!

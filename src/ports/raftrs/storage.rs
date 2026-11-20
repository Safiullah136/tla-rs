//! Port of raft-rs `src/storage.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

//! Represents the storage trait and example implementation.
//!
//! The storage trait is used to house and eventually serialize the state of the system.
//! Custom implementations of this are normal and this is likely to be a key integration
//! point for your distributed storage.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

// Copyright 2015 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

use crate::ports::raftrs::shims::cmp;
// [port, T7] `std::sync::{Arc, RwLock, ..}` dropped: single-threaded port, no lock.
use crate::ports::raftrs::shims::vec_subrange_clone;
use vstd::prelude::*;

use crate::ports::raftrs::eraftpb::*;

use crate::ports::raftrs::errors::{Error, Result, StorageError};
use crate::ports::raftrs::util::limit_size;

verus! {


/// Holds both the hard state (commit index, vote leader, term) and the configuration state
/// (Current node IDs)
#[derive(Debug, Clone)]
pub struct RaftState {
    /// Contains the last meta information including commit index, the vote leader, and the vote term.
    pub hard_state: HardState,

    /// Records the current node IDs like `[1, 2, 3]` in the cluster. Every Raft node must have a
    /// unique ID in the cluster;
    pub conf_state: ConfState,
}

/// (hand-written: derived `Default` is external to Verus)
impl Default for RaftState {
    fn default() -> (out: RaftState)
        ensures out.hard_state == (HardState { term: 0, vote: 0, commit: 0 }),
    {
        RaftState { hard_state: HardState::default(), conf_state: ConfState::default() }
    }
}

impl RaftState {
    /// Create a new RaftState.
    pub fn new(hard_state: HardState, conf_state: ConfState) -> RaftState {
        RaftState {
            hard_state,
            conf_state,
        }
    }
    /// Indicates the `RaftState` is initialized or not.
    pub fn initialized(&self) -> bool {
        self.conf_state != ConfState::default()
    }
}

/// Records the context of the caller who calls entries() of Storage trait.
#[derive(Debug, Clone, Copy)]
pub struct GetEntriesContext(pub(crate) GetEntriesFor);

impl GetEntriesContext {
    /// Used for callers out of raft. Caller can customize if it supports async.
    pub fn empty(can_async: bool) -> Self {
        GetEntriesContext(GetEntriesFor::Empty(can_async))
    }

    /// Check if the caller's context support fetching entries asynchronously.
    pub fn can_async(&self) -> bool {
        match self.0 {
            GetEntriesFor::SendAppend { .. } => true,
            GetEntriesFor::Empty(can_async) => can_async,
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum GetEntriesFor {
    // for sending entries to followers
    SendAppend {
        /// the peer id to which the entries are going to send
        to: u64,
        /// the term when the request is issued
        term: u64,
        /// whether to exhaust all the entries
        aggressively: bool,
    },
    // for getting committed entries in a ready
    GenReady,
    // for getting entries to check pending conf when transferring leader
    TransferLeader,
    // for getting entries to check pending conf when forwarding commit index by vote messages
    CommitByVote,
    // It's not called by the raft itself
    Empty(bool),
}

/// Storage saves all the information about the current Raft implementation, including Raft Log,
/// commit index, the leader to vote for, etc.
///
/// If any Storage method returns an error, the raft instance will
/// become inoperable and refuse to participate in elections; the
/// application is responsible for cleanup and recovery in this case.
pub trait Storage {
    /// [port, A2] Storage well-formedness: the precondition of every accessor.
    /// The contracts below are what `RaftLog` relies on to be free of
    /// exec obligations (`unwrap`s, `first_index - 1`, `last_index + 1`).
    spec fn wf(&self) -> bool;

    /// The index the next `first_index()` / `last_index()` calls return.
    spec fn spec_first_index(&self) -> int;
    spec fn spec_last_index(&self) -> int;
    /// [A10] The index of the snapshot the store last applied (0 for a store that
    /// never applied one). It sits below `first_index` and is the one position below
    /// the stored window whose term the store still answers (`term`): raft-rs's
    /// `MemStorage` keeps that entry's term "for matching purpose" only there, and a
    /// store compacted past its snapshot answers `Compacted` at `first_index - 1`.
    spec fn spec_snapshot_index(&self) -> int;
    /// [A10] The configuration the store's snapshot carries (`RaftState::conf_state`:
    /// what the host stored after applying the configuration entries; host contract B42
    /// says it is the configuration at the persisted commit index).
    spec fn spec_conf_state(&self) -> ConfState;

    /// [port, A3] Content model (the α of the stored log): the term and the
    /// payload of the entry at `idx`, meaningful for
    /// `spec_first_index() <= idx <= spec_last_index()`; the term also at
    /// `spec_snapshot_index()`, the one position below the window the store
    /// answers for. `entries` and `term` are the two ways raft-rs reads it; their
    /// contracts below tie the returned values to these views. [A14 H3] The store
    /// models nothing it does not hold: a compacted position's entry is the spec
    /// log's, which the node's ghost log replays (`RaftLog::log_view_over`).
    spec fn spec_entry_term(&self, idx: int) -> int;
    spec fn spec_entry_data(&self, idx: int) -> Seq<u8>;
    /// [A9] and its type (a command or a configuration entry)
    spec fn spec_entry_type(&self, idx: int) -> EntryType;

    /// [port, A3] The hard state `initial_state` reports (the gated
    /// constructor checks it is the zero state: restart is not modeled).
    spec fn spec_hard_state(&self) -> HardState;

    /// [0b-0] The store serves in-range reads synchronously (never
    /// `LogTemporarilyUnavailable`). raft-rs aborts on that error when it
    /// gathers committed entries for a Ready, so a store that defers must
    /// stay outside the gate; `MemStorage` is synchronous.
    spec fn synchronous(&self) -> bool;

    /// `initial_state` is called when Raft is initialized. This interface will return a `RaftState`
    /// which contains `HardState` and `ConfState`.
    ///
    /// `RaftState` could be initialized or not. If it's initialized it means the `Storage` is
    /// created with a configuration, and its last index and term should be greater than 0.
    fn initial_state(&self) -> (r: Result<RaftState>)
        requires self.wf(),
        ensures r is Ok, r.unwrap().hard_state == self.spec_hard_state(),
            r.unwrap().conf_state.same_as(self.spec_conf_state()); // [A11] the stored configuration (what a restart rebuilds from)

    /// Returns a slice of log entries in the range `[low, high)`.
    /// max_size limits the total size of the log entries returned if not `None`, however
    /// the slice of entries returned will always have length at least 1 if entries are
    /// found in the range.
    ///
    /// Entries are supported to be fetched asynchronously depending on the context. Async is optional.
    /// Storage should check context.can_async() first and decide whether to fetch entries asynchronously
    /// based on its own implementation. If the entries are fetched asynchronously, storage should return
    /// LogTemporarilyUnavailable, and application needs to call `on_entries_fetched(context)` to trigger
    /// re-fetch of the entries after the storage finishes fetching the entries.
    ///
    /// # Panics
    ///
    /// Panics if `high` is higher than `Storage::last_index(&self) + 1`.
    fn entries(
        &self,
        low: u64,
        high: u64,
        max_size: impl Into<Option<u64>>,
        context: GetEntriesContext,
    ) -> (r: Result<Vec<Entry>>)
        requires self.wf(), low < high,
            // [0b-0] the range ends inside the log (raft-rs aborts on `high > last_index + 1`)
            high <= self.spec_last_index() + 1,
        // [port, A2] what a storage must deliver: a prefix of [low, high), contiguous from `low`;
        // [port, A3] whose contents are the stored entries
        ensures r is Ok ==> r.unwrap().len() <= high - low
            && forall|i: int| #![trigger r.unwrap()@[i]] 0 <= i < r.unwrap().len() ==>
                r.unwrap()@[i].index == low + i
                && r.unwrap()@[i].term as int == self.spec_entry_term(low + i)
                && r.unwrap()@[i].data@ == self.spec_entry_data(low + i)
                && r.unwrap()@[i].entry_type == self.spec_entry_type(low + i),
            // [port, A3] a range the store holds is served (or deferred by an
            // asynchronous store); it is never reported compacted or missing
            (self.spec_first_index() <= low && high <= self.spec_last_index() + 1) ==>
                (r is Ok || r == Err::<Vec<Entry>, Error>(Error::Store(StorageError::LogTemporarilyUnavailable))),
            // [0b-0] and a synchronous store serves it outright
            (self.synchronous() && self.spec_first_index() <= low && high <= self.spec_last_index() + 1) ==> r is Ok,
            // [port, A3] "entries returns at least one entry if any" (raft-rs's
            // documented contract: the size limit never empties the result)
            r is Ok ==> r.unwrap().len() >= 1;

    /// Returns the term of entry idx, which must be in the range
    /// [first_index()-1, last_index()]. The term of the entry before
    /// first_index is retained for matching purpose even though the
    /// rest of that entry may not be available.
    fn term(&self, idx: u64) -> (r: Result<u64>)
        requires self.wf(),
        ensures
            idx == 0 && r is Ok ==> r.unwrap() == 0,
            // [port, A3] inside the stored range the term is the stored entry's;
            // an uncompacted store answers for the dummy index 0 as well
            self.spec_first_index() <= idx <= self.spec_last_index() ==>
                r is Ok && r.unwrap() as int == self.spec_entry_term(idx as int),
            idx == 0 && self.spec_first_index() == 1 ==> r is Ok,
            // [A10] the snapshot's position is answered with the snapshot's term (the
            // history's entry there); any other position below the window is compacted
            idx == self.spec_snapshot_index() ==> r is Ok && (idx >= 1 ==> r.unwrap() as int == self.spec_entry_term(idx as int)),
            (idx < self.spec_first_index() && idx != self.spec_snapshot_index()) ==> r is Err,
            // [0b-0] the only errors are the two raft-rs tolerates (`RaftLog::term` aborts on any other)
            r is Err ==> (r.unwrap_err() is Store
                && (r.unwrap_err()->Store_0 is Compacted || r.unwrap_err()->Store_0 is Unavailable));

    /// Returns the index of the first log entry that is possible available via entries, which will
    /// always equal to `truncated index` plus 1.
    ///
    /// New created (but not initialized) `Storage` can be considered as truncated at 0 so that 1
    /// will be returned in this case.
    fn first_index(&self) -> (r: Result<u64>)
        requires self.wf(),
        ensures r is Ok, r.unwrap() == self.spec_first_index(), 1 <= r.unwrap(),
            // [A10] the snapshot sits below the window and inside the log
            0 <= self.spec_snapshot_index(), self.spec_snapshot_index() + 1 <= r.unwrap(),
            self.spec_snapshot_index() <= self.spec_last_index(),
            r.unwrap() <= self.spec_last_index() + 1;

    /// [A10] The index facts of a well-formed store, for proofs that make no call:
    /// the window starts inside the log, the snapshot sits below the window and
    /// inside the log.
    proof fn lemma_index_facts(&self)
        requires self.wf(),
        ensures
            1 <= self.spec_first_index(), self.spec_first_index() <= self.spec_last_index() + 1,
            0 <= self.spec_snapshot_index(), self.spec_snapshot_index() + 1 <= self.spec_first_index(),
            self.spec_snapshot_index() <= self.spec_last_index();

    /// The index of the last entry replicated in the `Storage`.
    fn last_index(&self) -> (r: Result<u64>)
        requires self.wf(),
        ensures r is Ok, r.unwrap() == self.spec_last_index(), r.unwrap() < u64::MAX;

    /// Returns the most recent snapshot.
    ///
    /// If snapshot is temporarily unavailable, it should return SnapshotTemporarilyUnavailable,
    /// so raft state machine could know that Storage needs some time to prepare
    /// snapshot and call snapshot later.
    /// A snapshot's index must not be less than the `request_index`.
    /// `to` indicates which peer is requesting the snapshot.
    /// [A10] The snapshot is the store's own: at the persisted hard state's commit index
    /// (raft-rs's `MemStorage` assumes every entry up to it was applied; the host
    /// contract B42 makes that so), with that entry's term and the store's configuration.
    /// [A14 H3] The ghost prefix is not the store's to give (it holds no compacted
    /// entry): `RaftLog::snapshot` sets it from the node's replayed log. A request above
    /// the commit index (`request_snapshot`, outside the gate) only bumps the index. The
    /// one refusal is "temporarily unavailable" (raft-rs aborts on any other error).
    /// `MemStorage` aborts on a commit below its snapshot or past its end: the requires.
    fn snapshot(&self, request_index: u64, to: u64) -> (r: Result<Snapshot>)
        requires self.wf(),
            self.spec_snapshot_index() <= self.spec_hard_state().commit <= self.spec_last_index(),
            // [A13] the commit's entry is still stored, or is the snapshot's position: raft-rs's
            // `snapshot` reads its term and panics otherwise (found by the conformance test)
            self.spec_hard_state().commit == self.spec_snapshot_index() || self.spec_first_index() <= self.spec_hard_state().commit,
        ensures
            r is Ok ==> {
                let s = r.unwrap();
                let commit = self.spec_hard_state().commit;
                &&& s.spec_metadata().index == (if commit >= request_index { commit } else { request_index })
                &&& (commit >= 1 ==> s.spec_metadata().term as int == self.spec_entry_term(commit as int))
                &&& (commit == 0 ==> s.spec_metadata().term == 0)
                &&& s.spec_metadata().conf_state is Some
                &&& s.spec_metadata().conf_state.unwrap().same_as(self.spec_conf_state())
            },
            r is Err ==> r.unwrap_err() == Error::Store(StorageError::SnapshotTemporarilyUnavailable);
}

/// [A22] A host compaction, on the interface: store `t` is store `s` after the host dropped
/// a front part of the stored window. What `MemStorageCore::compact` ensures (`MemStorageCore::compacted`,
/// `MemStorage::lemma_compacted`), stated on the trait's spec functions, since the raft core is verified
/// for any `T: Storage`. The window's start may only move up; the log's end, every entry still stored,
/// the snapshot's position and term, the hard state, the stored configuration and synchrony are kept.
pub open spec fn store_compacted<T: Storage>(s: T, t: T) -> bool {
    &&& t.wf()
    &&& s.spec_first_index() <= t.spec_first_index()
    &&& t.spec_last_index() == s.spec_last_index()
    &&& forall|idx: int| t.spec_first_index() <= idx <= t.spec_last_index() ==>
            #[trigger] t.spec_entry_term(idx) == s.spec_entry_term(idx)
            && t.spec_entry_data(idx) == s.spec_entry_data(idx)
            && t.spec_entry_type(idx) == s.spec_entry_type(idx)
    &&& t.spec_snapshot_index() == s.spec_snapshot_index()
    &&& t.spec_entry_term(t.spec_snapshot_index()) == s.spec_entry_term(s.spec_snapshot_index())
    &&& t.spec_hard_state() == s.spec_hard_state()
    &&& t.spec_conf_state() == s.spec_conf_state()
    &&& t.synchronous() == s.synchronous()
}

/// The Memory Storage Core instance holds the actual state of the storage struct. To access this
/// value, use the `rl` and `wl` functions on the main MemStorage implementation.
#[derive(Clone)] // [port, T7] `MemStorage: Clone` used to go through `Arc`
pub struct MemStorageCore {
    raft_state: RaftState,
    // entries[i] has raft log position i+snapshot.get_metadata().index
    entries: Vec<Entry>,
    // Metadata of the last snapshot received.
    snapshot_metadata: SnapshotMetadata,
    // If it is true, the next snapshot will return a
    // SnapshotTemporarilyUnavailable error.
    trigger_snap_unavailable: bool,
    // Peers that are fetching entries asynchronously.
    trigger_log_unavailable: bool,
    // Stores get entries context.
    get_entries_context: Option<GetEntriesContext>,
}

/// (hand-written: derived `Default` is external to Verus)
impl Default for MemStorageCore {
    fn default() -> (out: MemStorageCore)
        ensures out.wf(),
    {
        MemStorageCore {
            raft_state: RaftState::default(),
            entries: Vec::new(),
            snapshot_metadata: SnapshotMetadata::default(),
            trigger_snap_unavailable: false,
            trigger_log_unavailable: false,
            get_entries_context: None,
        }
    }
}

impl MemStorageCore {
    /// [port, A2] The log is a contiguous run of indices sitting after the
    /// snapshot, small enough for the `+ 1` / `- 1` index arithmetic raft-rs
    /// does on `first_index` / `last_index`.
    pub closed spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.entries.len() ==>
                #[trigger] self.entries[i].index == self.entries[0].index + i
        &&& self.entries.len() > 0 ==> self.entries[0].index > self.snapshot_metadata.index
        &&& self.entries.len() > 0 ==> self.entries[0].index + self.entries.len() <= u64::MAX
        &&& self.snapshot_metadata.index < u64::MAX
        // the dummy position 0 carries term 0
        &&& self.snapshot_metadata.index == 0 ==> self.snapshot_metadata.term == 0
    }

    pub closed spec fn spec_first_index(&self) -> int {
        if self.entries.len() > 0 { self.entries[0].index as int } else { self.snapshot_metadata.index + 1 }
    }

    pub closed spec fn spec_hard_state(&self) -> HardState { self.raft_state.hard_state }

    /// [A10] the snapshot the store last applied
    pub closed spec fn spec_snapshot_index(&self) -> int { self.snapshot_metadata.index as int }

    /// [A10] the configuration the host stored (`set_conf_state`)
    pub closed spec fn spec_conf_state(&self) -> ConfState { self.raft_state.conf_state }

    pub closed spec fn spec_last_index(&self) -> int {
        if self.entries.len() > 0 { self.entries[self.entries.len() - 1].index as int } else { self.snapshot_metadata.index as int }
    }

    /// [port, A3] the stored entry at `idx`, for `spec_first_index() <= idx <= spec_last_index()`;
    /// [A14 H3] the term also at the snapshot's position (raft-rs keeps it "for matching
    /// purpose"). Nothing is modeled below the window: the store holds nothing there.
    pub closed spec fn spec_in_window(&self, idx: int) -> bool {
        self.entries.len() > 0 && self.spec_first_index() <= idx <= self.spec_last_index()
    }
    pub closed spec fn spec_entry_term(&self, idx: int) -> int {
        if self.spec_in_window(idx) { self.entries[idx - self.entries[0].index].term as int }
        else if idx == self.snapshot_metadata.index { self.snapshot_metadata.term as int }
        else { 0 }
    }
    pub closed spec fn spec_entry_data(&self, idx: int) -> Seq<u8> {
        if self.spec_in_window(idx) { self.entries[idx - self.entries[0].index].data@ } else { Seq::<u8>::empty() }
    }
    pub closed spec fn spec_entry_type(&self, idx: int) -> EntryType {
        if self.spec_in_window(idx) { self.entries[idx - self.entries[0].index].entry_type } else { EntryType::EntryNormal }
    }

    /// Saves the current HardState.
    pub fn set_hardstate(&mut self, hs: HardState)
        ensures self.wf() == old(self).wf(),
    {
        self.raft_state.hard_state = hs;
    }

    /// Get the hard state.
    pub fn hard_state(&self) -> &HardState {
        &self.raft_state.hard_state
    }
}

} // verus!

impl MemStorageCore {
    /// Get the mut hard state.
    /// [port, A2] returns `&mut` into a field: outside the verified region
    /// (host/test convenience; raft-rs's core never calls it).
    pub fn mut_hard_state(&mut self) -> &mut HardState {
        &mut self.raft_state.hard_state
    }
}

verus! {

impl MemStorageCore {

    /// Commit to an index.
    ///
    /// # Panics
    ///
    /// Panics if there is no such entry in raft logs.
    pub fn commit_to(&mut self, index: u64) -> Result<()>
        requires old(self).wf(), old(self).spec_has_entry_at(index), // [0b-0] raft-rs aborts otherwise
        ensures self.wf(),
    {
        assert!(
            self.has_entry_at(index),
            "commit_to {index} but the entry does not exist"
        );

        let diff = (index - self.entries[0].index) as usize;
        self.raft_state.hard_state.commit = index;
        self.raft_state.hard_state.term = self.entries[diff].term;
        Ok(())
    }

    /// Saves the current conf state.
    pub fn set_conf_state(&mut self, cs: ConfState) {
        self.raft_state.conf_state = cs;
    }

    #[inline]
    /// [0b-0] The test hook that makes `entries` defer (`LogTemporarilyUnavailable`).
    pub closed spec fn spec_trigger_log_unavailable(&self) -> bool { self.trigger_log_unavailable }

    /// [0b-0] `has_entry_at` as a predicate (what `commit_to` requires).
    pub closed spec fn spec_has_entry_at(&self, index: u64) -> bool {
        self.entries.len() > 0 && self.spec_first_index() <= index <= self.spec_last_index()
    }

    fn has_entry_at(&self, index: u64) -> (r: bool)
        requires self.wf(),
        ensures r == self.spec_has_entry_at(index),
    {
        !self.entries.is_empty() && index >= self.first_index() && index <= self.last_index()
    }

    fn first_index(&self) -> (r: u64)
        requires self.wf(),
        ensures r == self.spec_first_index(), 1 <= r, r <= self.spec_last_index() + 1,
    {
        match self.entries.first() {
            Some(e) => e.index,
            None => self.snapshot_metadata.index + 1,
        }
    }

    fn last_index(&self) -> (r: u64)
        requires self.wf(),
        ensures r == self.spec_last_index(), r < u64::MAX,
    {
        match self.entries.last() {
            Some(e) => e.index,
            None => self.snapshot_metadata.index,
        }
    }

    /// Overwrites the contents of this Storage object with those of the given snapshot.
    ///
    /// # Panics
    ///
    /// Panics if the snapshot index is less than the storage's first index.
    /// [A10] The contract: the store is reset to the snapshot (its position with its
    /// term; the stored window is empty after it), the hard state's commit is the
    /// snapshot's index and its term at least the snapshot's. A snapshot below the
    /// stored window is refused (`SnapshotOutOfDate`) and changes nothing.
    /// [A16] Body verified (it was trusted until 2026-10-17).
    pub fn apply_snapshot(&mut self, mut snapshot: Snapshot) -> (r: Result<()>)
        requires old(self).wf(),
            snapshot.spec_metadata().index < u64::MAX,
            snapshot.prefix_ok(),
            snapshot.spec_metadata().index == 0 ==> snapshot.spec_metadata().term == 0,
        ensures
            self.wf(),
            r is Ok <==> old(self).spec_first_index() <= snapshot.spec_metadata().index,
            r is Err ==> *self == *old(self),
            r is Ok ==> {
                &&& self.spec_snapshot_index() == snapshot.spec_metadata().index
                &&& self.spec_entry_term(snapshot.spec_metadata().index as int) == snapshot.spec_metadata().term as int // [A14 H3]
                &&& self.spec_first_index() == snapshot.spec_metadata().index + 1
                &&& self.spec_last_index() == snapshot.spec_metadata().index
                &&& self.spec_hard_state().commit == snapshot.spec_metadata().index
                &&& self.spec_hard_state().term == (if old(self).spec_hard_state().term >= snapshot.spec_metadata().term { old(self).spec_hard_state().term } else { snapshot.spec_metadata().term })
                &&& self.spec_hard_state().vote == old(self).spec_hard_state().vote
                &&& self.spec_trigger_log_unavailable() == old(self).spec_trigger_log_unavailable()
            },
    {
        let mut meta = snapshot.take_metadata();
        let index = meta.index;

        if self.first_index() > index {
            return Err(Error::Store(StorageError::SnapshotOutOfDate));
        }

        self.snapshot_metadata = meta.clone();

        self.raft_state.hard_state.term = cmp::max(self.raft_state.hard_state.term, meta.term);
        self.raft_state.hard_state.commit = index;
        self.entries.clear();

        // Update conf states.
        self.raft_state.conf_state = meta.take_conf_state();
        Ok(())
    }

    /// [A10] The contract is `Storage::snapshot`'s for a request at 0: the snapshot at
    /// the hard state's commit, its term from the window or the snapshot metadata, the
    /// stored conf state. [A14 H3] The ghost prefix is left empty: `RaftLog::snapshot`
    /// sets it. The two aborts are the requires. [A16] Body verified (trusted until
    /// 2026-10-17): the metadata is built and set (T5: `mut_metadata()` returns a `&mut`),
    /// the `Ordering` match is an if-chain (T3: `u64::cmp` has no vstd spec).
    fn snapshot(&self) -> (s: Snapshot)
        requires self.wf(), self.spec_snapshot_index() <= self.spec_hard_state().commit <= self.spec_last_index(),
            self.spec_hard_state().commit == self.spec_snapshot_index() || self.spec_first_index() <= self.spec_hard_state().commit, // [A13] see the trait's `snapshot`
        ensures
            s.spec_metadata().index == self.spec_hard_state().commit,
            self.spec_hard_state().commit >= 1 ==> s.spec_metadata().term as int == self.spec_entry_term(self.spec_hard_state().commit as int),
            self.spec_hard_state().commit == 0 ==> s.spec_metadata().term == 0,
            s.spec_metadata().conf_state is Some,
            s.spec_metadata().conf_state.unwrap().same_as(self.spec_conf_state()),
    {
        let mut snapshot = Snapshot::default();

        // We assume all entries whose indexes are less than `hard_state.commit`
        // have been applied, so use the latest commit index to construct the snapshot.
        // TODO: This is not true for async ready.
        let mut meta = SnapshotMetadata::default(); // [port, T5 A16] was `snapshot.mut_metadata()`; set below
        meta.index = self.raft_state.hard_state.commit;
        // [port, T3 A16] `match meta.index.cmp(&self.snapshot_metadata.index)` as an if-chain
        meta.term = if meta.index == self.snapshot_metadata.index {
            self.snapshot_metadata.term
        } else if meta.index > self.snapshot_metadata.index {
            let offset = self.entries[0].index;
            self.entries[(meta.index - offset) as usize].term
        } else {
            panic!(
                "commit {} < snapshot_metadata.index {}",
                meta.index, self.snapshot_metadata.index
            );
        };

        meta.set_conf_state(self.raft_state.conf_state.clone());
        snapshot.set_metadata(meta);
        snapshot
    }

    /// [A22] `new` is `old` after a `compact`: the function's postcondition as one predicate
    /// (`compact` ensures it), so that `store_compacted` is tied to the verified body
    /// (`MemStorage::lemma_compacted`).
    pub open spec fn compacted(old: Self, new: Self) -> bool {
        &&& new.wf()
        &&& old.spec_first_index() <= new.spec_first_index()
        &&& new.spec_last_index() == old.spec_last_index()
        &&& forall|idx: int| new.spec_first_index() <= idx <= new.spec_last_index() ==>
                #[trigger] new.spec_entry_term(idx) == old.spec_entry_term(idx)
                && new.spec_entry_data(idx) == old.spec_entry_data(idx)
                && new.spec_entry_type(idx) == old.spec_entry_type(idx)
        &&& new.spec_snapshot_index() == old.spec_snapshot_index()
        &&& new.spec_entry_term(new.spec_snapshot_index()) == old.spec_entry_term(old.spec_snapshot_index())
        &&& new.spec_hard_state() == old.spec_hard_state()
        &&& new.spec_conf_state() == old.spec_conf_state()
        &&& new.spec_trigger_log_unavailable() == old.spec_trigger_log_unavailable()
    }

    /// Discards all log entries prior to compact_index.
    /// It is the application's responsibility to not attempt to compact an index
    /// greater than RaftLog.applied.
    ///
    /// # Panics
    ///
    /// Panics if `compact_index` is higher than `Storage::last_index(&self) + 1`.
    /// [A10] The contract: the stored window now starts at `compact_index` (or where
    /// it was, when that is later); the log's end, the entries still stored and the
    /// snapshot's position and term stay. The host compacts inside the log (at most up
    /// to its last entry: raft-rs's `MemStorage` would otherwise forget its end).
    /// [A16] Body verified (trusted until 2026-10-17); `drain(..offset)` through the
    /// `vec_drain_front` shim (T3).
    pub fn compact(&mut self, compact_index: u64) -> (r: Result<()>)
        requires old(self).wf(), compact_index <= old(self).spec_last_index(),
        ensures
            self.wf(), r is Ok,
            self.spec_first_index() == (if compact_index <= old(self).spec_first_index() { old(self).spec_first_index() } else { compact_index as int }),
            self.spec_last_index() == old(self).spec_last_index(),
            // [A14 H3] what is still stored reads as before
            forall|idx: int| self.spec_first_index() <= idx <= self.spec_last_index() ==>
                #[trigger] self.spec_entry_term(idx) == old(self).spec_entry_term(idx)
                && self.spec_entry_data(idx) == old(self).spec_entry_data(idx)
                && self.spec_entry_type(idx) == old(self).spec_entry_type(idx),
            self.spec_snapshot_index() == old(self).spec_snapshot_index(),
            self.spec_entry_term(self.spec_snapshot_index()) == old(self).spec_entry_term(old(self).spec_snapshot_index()),
            self.spec_hard_state() == old(self).spec_hard_state(),
            self.spec_trigger_log_unavailable() == old(self).spec_trigger_log_unavailable(),
            Self::compacted(*old(self), *self), // [A22] the same, as the predicate the node-level lemma reads
    {
        if compact_index <= self.first_index() {
            // Don't need to treat this case as an error.
            return Ok(());
        }

        if compact_index > self.last_index() + 1 {
            panic!(
                "compact not received raft logs: {}, last index: {}",
                compact_index,
                self.last_index()
            );
        }

        if let Some(entry) = self.entries.first() {
            let offset = compact_index - entry.index;
            crate::ports::raftrs::shims::vec_drain_front(&mut self.entries, offset as usize); // [port, T3 A16] `drain(..offset)`
        }
        Ok(())
    }

    /// Append the new entries to storage.
    ///
    /// # Panics
    ///
    /// Panics if `ents` contains compacted entries, or there's a gap between `ents` and the last
    /// received entry in the storage.
    pub fn append(&mut self, ents: &[Entry]) -> Result<()>
        requires
            old(self).wf(),
            // the caller hands over a contiguous run that fits the index space
            forall|i: int| 0 <= i < ents@.len() ==> #[trigger] ents@[i].index == ents@[0].index + i,
            ents@.len() > 0 ==> ents@[0].index + ents@.len() <= u64::MAX,
            // [0b-0] raft-rs's documented contract: no overwrite of compacted entries, no gap
            ents@.len() > 0 ==> old(self).spec_first_index() <= ents@[0].index && ents@[0].index <= old(self).spec_last_index() + 1,
        ensures
            self.wf(),
            // [port, A3] functional: the prefix below `ents[0].index` is kept, the rest is `ents`
            ents@.len() == 0 ==> *self == *old(self),
            ents@.len() > 0 ==> {
                &&& self.spec_first_index() == old(self).spec_first_index()
                &&& self.spec_last_index() == ents@[0].index + ents@.len() - 1
                &&& self.spec_snapshot_index() == old(self).spec_snapshot_index() // [A14 H3]
                &&& self.spec_entry_term(self.spec_snapshot_index()) == old(self).spec_entry_term(old(self).spec_snapshot_index())
                &&& forall|idx: int| old(self).spec_first_index() <= idx < ents@[0].index ==>
                    #[trigger] self.spec_entry_term(idx) == old(self).spec_entry_term(idx)
                    && self.spec_entry_data(idx) == old(self).spec_entry_data(idx)
                    && self.spec_entry_type(idx) == old(self).spec_entry_type(idx)
                &&& forall|i: int| 0 <= i < ents@.len() ==>
                    #[trigger] self.spec_entry_term(ents@[0].index + i) == ents@[i].term as int
                    && self.spec_entry_data(ents@[0].index + i) == ents@[i].data@
                    && self.spec_entry_type(ents@[0].index + i) == ents@[i].entry_type
            },
    {
        if ents.is_empty() {
            return Ok(());
        }
        if self.first_index() > ents[0].index {
            panic!(
                "overwrite compacted raft logs, compacted: {}, append: {}",
                self.first_index() - 1,
                ents[0].index,
            );
        }
        if self.last_index() + 1 < ents[0].index {
            panic!(
                "raft logs should be continuous, last index: {}, new appended: {}",
                self.last_index(),
                ents[0].index,
            );
        }

        // Remove all entries overwritten by `ents`.
        let diff = ents[0].index - self.first_index();
        let ghost e0 = self.entries@;
        let ghost first0 = self.spec_first_index();
        let ghost snap0 = self.snapshot_metadata;
        self.entries.truncate(diff as usize); // [port, T3] `drain(diff..)` == `truncate(diff)`
        self.entries.extend_from_slice(ents);
        proof {
            // The new log is the kept prefix followed by copies of `ents` (the
            // `cloned` relation of `extend_from_slice` preserves `index`), and
            // both halves are contiguous runs meeting at index `first0 + diff`.
            let d = diff as int;
            assert(d <= e0.len());
            assert(self.entries@.len() == d + ents@.len());
            assert(ents@[0].index == first0 + d);
            assert forall|i: int| 0 <= i < self.entries@.len()
                implies #[trigger] self.entries@[i].index == first0 + i by {
                if i < d {
                    assert(self.entries@[i] == e0[i]);
                } else {
                    assert(vstd::pervasive::cloned::<Entry>(ents@[i - d], self.entries@[i]));
                    assert(self.entries@[i].index == ents@[i - d].index);
                }
            }
            assert(self.entries@[0].index == first0);
            assert(self.spec_last_index() == ents@[0].index + ents@.len() - 1);
            // [A14 H3] the kept positions read as before, the new ones are `ents`
            assert forall|idx: int| first0 <= idx < ents@[0].index
                implies #[trigger] self.spec_entry_term(idx) == old(self).spec_entry_term(idx)
                    && self.spec_entry_data(idx) == old(self).spec_entry_data(idx)
                    && self.spec_entry_type(idx) == old(self).spec_entry_type(idx) by {
                let i = idx - first0;
                assert(0 <= i < d);
                assert(self.entries@[i] == e0[i]);
                assert(old(self).spec_in_window(idx) && self.spec_in_window(idx));
            }
            assert forall|i: int| 0 <= i < ents@.len()
                implies #[trigger] self.spec_entry_term(ents@[0].index + i) == ents@[i].term as int
                    && self.spec_entry_data(ents@[0].index + i) == ents@[i].data@
                    && self.spec_entry_type(ents@[0].index + i) == ents@[i].entry_type by {
                assert(vstd::pervasive::cloned::<Entry>(ents@[i], self.entries@[d + i]));
                assert(self.spec_in_window(ents@[0].index + i));
            }
            // the snapshot's position stays below the window, with its term
            assert(self.snapshot_metadata == snap0);
            assert(!self.spec_in_window(self.spec_snapshot_index()) && !old(self).spec_in_window(old(self).spec_snapshot_index()));
        }
        Ok(())
    }

    /// Commit to `idx` and set configuration to the given states. Only used for tests.
    pub fn commit_to_and_set_conf_states(&mut self, idx: u64, cs: Option<ConfState>) -> Result<()>
        requires old(self).wf(), old(self).spec_has_entry_at(idx),
        ensures self.wf(),
    {
        self.commit_to(idx)?;
        if let Some(cs) = cs {
            self.raft_state.conf_state = cs;
        }
        Ok(())
    }

    /// Trigger a SnapshotTemporarilyUnavailable error.
    pub fn trigger_snap_unavailable(&mut self) {
        self.trigger_snap_unavailable = true;
    }

    /// Set a LogTemporarilyUnavailable error.
    pub fn trigger_log_unavailable(&mut self, v: bool) {
        self.trigger_log_unavailable = v;
    }

    /// Take get entries context.
    pub fn take_get_entries_context(&mut self) -> Option<GetEntriesContext> {
        self.get_entries_context.take()
    }
}

/// `MemStorage` is a thread-safe but incomplete implementation of `Storage`, mainly for tests.
///
/// A real `Storage` should save both raft logs and applied data. However `MemStorage` only
/// contains raft logs. So you can call `MemStorage::append` to persist newly received unstable raft
/// logs and then access them with `Storage` APIs. The only exception is `Storage::snapshot`. There
/// is no data in `Snapshot` returned by `MemStorage::snapshot` because applied data is not stored
/// in `MemStorage`.
// [port, T7] The port is single-threaded: the core is owned directly
// (no `Arc<RwLock<_>>`); `rl`/`wl` hand out plain references.
#[derive(Clone)]
pub struct MemStorage {
    core: MemStorageCore,
}

impl Default for MemStorage {
    fn default() -> (out: MemStorage)
        ensures out.wf(),
    {
        MemStorage { core: MemStorageCore::default() }
    }
}

impl MemStorage {
    /// Returns a new memory storage value.
    pub fn new() -> (out: MemStorage)
        ensures out.wf(),
    {
        MemStorage {
            ..Default::default()
        }
    }

    /// Opens up a read lock on the storage and returns a guard handle. Use this
    /// with functions that don't require mutation.
    pub fn rl(&self) -> (out: &MemStorageCore)
        ensures *out == self.spec_core(),
    {
        &self.core
    }

    /// [port, A2] The core as seen by specifications (the field is private).
    pub closed spec fn spec_core(&self) -> MemStorageCore {
        self.core
    }

    /// [A22] A `MemStorage` whose core went through `compact` is a compacted store on the interface.
    pub proof fn lemma_compacted(s: Self, t: Self)
        requires MemStorageCore::compacted(s.spec_core(), t.spec_core()),
        ensures store_compacted(s, t),
    {
        assert forall|idx: int| t.spec_first_index() <= idx <= t.spec_last_index() implies
            #[trigger] t.spec_entry_term(idx) == s.spec_entry_term(idx)
            && t.spec_entry_data(idx) == s.spec_entry_data(idx)
            && t.spec_entry_type(idx) == s.spec_entry_type(idx) by {
            assert(t.spec_core().spec_entry_term(idx) == s.spec_core().spec_entry_term(idx));
        }
    }
}

} // verus!

impl MemStorage {
    /// Opens up a write lock on the storage and returns guard handle. Use this
    /// with functions that take a mutable reference to self.
    /// [port, A2] returns `&mut` into a field: outside the verified region
    /// (host/test use only; raft-rs's core never calls it).
    pub fn wl(&mut self) -> &mut MemStorageCore {
        &mut self.core
    }

    /// Create a new `MemStorage` with a given `Config`. The given `Config` will be used to
    /// initialize the storage.
    ///
    /// You should use the same input to initialize all nodes.
    pub fn new_with_conf_state<T>(conf_state: T) -> MemStorage
    where
        ConfState: From<T>,
    {
        let mut store = MemStorage::new(); // [port, T7] `initialize_with_conf_state` now takes `&mut self`
        store.initialize_with_conf_state(conf_state);
        store
    }

    /// Initialize a `MemStorage` with a given `Config`.
    ///
    /// You should use the same input to initialize all nodes.
    pub fn initialize_with_conf_state<T>(&mut self, conf_state: T)
    where
        ConfState: From<T>,
    {
        assert!(!self.initial_state().unwrap().initialized());
        let mut core = self.wl();
        // Setting initial state is very important to build a correct raft, as raft algorithm
        // itself only guarantees logs consistency. Typically, you need to ensure either all start
        // states are the same on all nodes, or new nodes always catch up logs by snapshot first.
        //
        // In practice, we choose the second way by assigning non-zero index to first index. Here
        // we choose the first way for historical reason and easier to write tests.
        core.raft_state.conf_state = ConfState::from(conf_state);
    }

}

verus! {

impl Storage for MemStorage {
    closed spec fn wf(&self) -> bool { self.core.wf() }
    closed spec fn spec_first_index(&self) -> int { self.core.spec_first_index() }
    closed spec fn spec_last_index(&self) -> int { self.core.spec_last_index() }
    closed spec fn spec_snapshot_index(&self) -> int { self.core.spec_snapshot_index() }
    closed spec fn spec_conf_state(&self) -> ConfState { self.core.spec_conf_state() }
    closed spec fn spec_entry_term(&self, idx: int) -> int { self.core.spec_entry_term(idx) }

    proof fn lemma_index_facts(&self) {
        // [A10] from the core's well-formedness: a non-empty window starts above the
        // snapshot and runs contiguously; an empty one leaves the log at the snapshot
        if self.core.entries.len() > 0 {
            assert(self.core.entries[self.core.entries.len() - 1].index == self.core.entries[0].index + (self.core.entries.len() - 1));
        }
    }
    closed spec fn spec_entry_data(&self, idx: int) -> Seq<u8> { self.core.spec_entry_data(idx) }
    closed spec fn spec_entry_type(&self, idx: int) -> EntryType { self.core.spec_entry_type(idx) }
    closed spec fn spec_hard_state(&self) -> HardState { self.core.spec_hard_state() }

    /// Implements the Storage trait.
    /// [port, T3] `raft_state.clone()` spelled field-wise: the derived Clone
    /// of RaftState carries no specification, the hand-written ConfState one does.
    fn initial_state(&self) -> (r: Result<RaftState>)
        ensures r is Ok, r.unwrap().hard_state == self.spec_hard_state(),
            r.unwrap().conf_state.same_as(self.spec_conf_state()), // [A11]
    {
        let core = self.rl();
        Ok(RaftState { hard_state: core.raft_state.hard_state, conf_state: core.raft_state.conf_state.clone() })
    }

    /// Implements the Storage trait.
    fn entries(
        &self,
        low: u64,
        high: u64,
        max_size: impl Into<Option<u64>>,
        context: GetEntriesContext,
    ) -> Result<Vec<Entry>> {
        let max_size = max_size.into();
        let core = self.rl(); // [port, T7] was `self.wl()` (needed only for the gated hook below)
        if low < core.first_index() {
            return Err(Error::Store(StorageError::Compacted));
        }

        if high > core.last_index() + 1 {
            panic!(
                "index out of bound (last: {}, high: {})",
                core.last_index() + 1,
                high
            );
        }

        if core.trigger_log_unavailable && context.can_async() {
            // [port, T9] gated test hook: the context is no longer recorded
            // (that needs interior mutability through `&self`).
            return Err(Error::Store(StorageError::LogTemporarilyUnavailable));
        }

        let offset = core.entries[0].index;
        let lo = (low - offset) as usize;
        let hi = (high - offset) as usize;
        let mut ents = vec_subrange_clone(&core.entries, lo, hi); // [port, T3] `[lo..hi].to_vec()`
        proof {
            assert forall|i: int| #![trigger ents@[i]] 0 <= i < ents.len() implies
                ents@[i].index == low + i
                && ents@[i].term as int == self.spec_entry_term(low + i)
                && ents@[i].data@ == self.spec_entry_data(low + i)
                && ents@[i].entry_type == self.spec_entry_type(low + i) by {
                assert(ents@[i] == core.entries@[lo + i]);
            }
        }
        limit_size(&mut ents, max_size);
        Ok(ents)
    }

    /// Implements the Storage trait.
    closed spec fn synchronous(&self) -> bool { !self.core.spec_trigger_log_unavailable() }

    fn term(&self, idx: u64) -> (r: Result<u64>)
        ensures
            idx == 0 && r is Ok ==> r.unwrap() == 0,
            self.spec_first_index() <= idx <= self.spec_last_index() ==>
                r is Ok && r.unwrap() as int == self.spec_entry_term(idx as int),
            idx == 0 && self.spec_first_index() == 1 ==> r is Ok,
    {
        let core = self.rl();
        if idx == core.snapshot_metadata.index {
            return Ok(core.snapshot_metadata.term);
        }

        let offset = core.first_index();
        if idx < offset {
            return Err(Error::Store(StorageError::Compacted));
        }

        if idx > core.last_index() {
            return Err(Error::Store(StorageError::Unavailable));
        }
        Ok(core.entries[(idx - offset) as usize].term)
    }

    /// Implements the Storage trait.
    fn first_index(&self) -> (r: Result<u64>)
        ensures r is Ok, r.unwrap() == self.spec_first_index(), 1 <= r.unwrap(),
            r.unwrap() <= self.spec_last_index() + 1,
    {
        Ok(self.rl().first_index())
    }

    /// Implements the Storage trait.
    fn last_index(&self) -> (r: Result<u64>)
        ensures r is Ok, r.unwrap() == self.spec_last_index(), r.unwrap() < u64::MAX,
    {
        Ok(self.rl().last_index())
    }

    /// Implements the Storage trait.
    /// [A10] Verified against the trait's contract (the core's body stays trusted).
    fn snapshot(&self, request_index: u64, _to: u64) -> (r: Result<Snapshot>) {
        let core = self.rl();
        if core.trigger_snap_unavailable {
            // [port, T9] gated test hook: the one-shot flag cannot be cleared through `&self`
            Err(Error::Store(StorageError::SnapshotTemporarilyUnavailable))
        } else {
            let mut snap = core.snapshot();
            if snap.get_metadata().index < request_index {
                snap.set_metadata_index(request_index); // [port, T3] `mut_metadata().index = ..` (the `&mut` is not modelled)
            }
            Ok(snap)
        }
    }
}

} // verus!

#[cfg(test)]
mod test {
    use std::panic::{self, AssertUnwindSafe};

    use crate::ports::raftrs::protocompat::*;

    use crate::ports::raftrs::eraftpb::{ConfState, Entry, Snapshot};
    use crate::ports::raftrs::errors::{Error as RaftError, StorageError};

    use super::{GetEntriesContext, MemStorage, Storage};

    fn new_entry(index: u64, term: u64) -> Entry {
        let mut e = Entry::default();
        e.term = term;
        e.index = index;
        e
    }

    fn size_of<T: PbMessage>(m: &T) -> u32 {
        m.compute_size()
    }

    fn new_snapshot(index: u64, term: u64, voters: Vec<u64>) -> Snapshot {
        let mut s = Snapshot::default();
        s.mut_metadata().index = index;
        s.mut_metadata().term = term;
        s.mut_metadata().mut_conf_state().voters = voters;
        s
    }

    #[test]
    fn test_storage_term() {
        let ents = vec![new_entry(3, 3), new_entry(4, 4), new_entry(5, 5)];
        let mut tests = vec![
            (2, Err(RaftError::Store(StorageError::Compacted))),
            (3, Ok(3)),
            (4, Ok(4)),
            (5, Ok(5)),
            (6, Err(RaftError::Store(StorageError::Unavailable))),
        ];

        for (i, (idx, wterm)) in tests.drain(..).enumerate() {
            let storage = MemStorage::new();
            storage.wl().entries = ents.clone();

            let t = storage.term(idx);
            if t != wterm {
                panic!("#{i}: expect res {wterm:?}, got {t:?}");
            }
        }
    }

    #[test]
    fn test_storage_entries() {
        let ents = vec![
            new_entry(3, 3),
            new_entry(4, 4),
            new_entry(5, 5),
            new_entry(6, 6),
        ];
        let max_u64 = u64::MAX;
        let mut tests = vec![
            (
                2,
                6,
                max_u64,
                Err(RaftError::Store(StorageError::Compacted)),
            ),
            (3, 4, max_u64, Ok(vec![new_entry(3, 3)])),
            (4, 5, max_u64, Ok(vec![new_entry(4, 4)])),
            (4, 6, max_u64, Ok(vec![new_entry(4, 4), new_entry(5, 5)])),
            (
                4,
                7,
                max_u64,
                Ok(vec![new_entry(4, 4), new_entry(5, 5), new_entry(6, 6)]),
            ),
            // even if maxsize is zero, the first entry should be returned
            (4, 7, 0, Ok(vec![new_entry(4, 4)])),
            // limit to 2
            (
                4,
                7,
                u64::from(size_of(&ents[1]) + size_of(&ents[2])),
                Ok(vec![new_entry(4, 4), new_entry(5, 5)]),
            ),
            (
                4,
                7,
                u64::from(size_of(&ents[1]) + size_of(&ents[2]) + size_of(&ents[3]) / 2),
                Ok(vec![new_entry(4, 4), new_entry(5, 5)]),
            ),
            (
                4,
                7,
                u64::from(size_of(&ents[1]) + size_of(&ents[2]) + size_of(&ents[3]) - 1),
                Ok(vec![new_entry(4, 4), new_entry(5, 5)]),
            ),
            // all
            (
                4,
                7,
                u64::from(size_of(&ents[1]) + size_of(&ents[2]) + size_of(&ents[3])),
                Ok(vec![new_entry(4, 4), new_entry(5, 5), new_entry(6, 6)]),
            ),
        ];
        for (i, (lo, hi, maxsize, wentries)) in tests.drain(..).enumerate() {
            let storage = MemStorage::new();
            storage.wl().entries = ents.clone();
            let e = storage.entries(lo, hi, maxsize, GetEntriesContext::empty(false));
            if e != wentries {
                panic!("#{i}: expect entries {wentries:?}, got {e:?}");
            }
        }
    }

    #[test]
    fn test_storage_last_index() {
        let ents = vec![new_entry(3, 3), new_entry(4, 4), new_entry(5, 5)];
        let storage = MemStorage::new();
        storage.wl().entries = ents;

        let wresult = Ok(5);
        let result = storage.last_index();
        if result != wresult {
            panic!("want {wresult:?}, got {result:?}");
        }

        storage.wl().append(&[new_entry(6, 5)]).unwrap();
        let wresult = Ok(6);
        let result = storage.last_index();
        if result != wresult {
            panic!("want {wresult:?}, got {result:?}");
        }
    }

    #[test]
    fn test_storage_first_index() {
        let ents = vec![new_entry(3, 3), new_entry(4, 4), new_entry(5, 5)];
        let storage = MemStorage::new();
        storage.wl().entries = ents;

        assert_eq!(storage.first_index(), Ok(3));
        storage.wl().compact(4).unwrap();
        assert_eq!(storage.first_index(), Ok(4));
    }

    #[test]
    fn test_storage_compact() {
        let ents = vec![new_entry(3, 3), new_entry(4, 4), new_entry(5, 5)];
        let mut tests = vec![(2, 3, 3, 3), (3, 3, 3, 3), (4, 4, 4, 2), (5, 5, 5, 1)];
        for (i, (idx, windex, wterm, wlen)) in tests.drain(..).enumerate() {
            let storage = MemStorage::new();
            storage.wl().entries = ents.clone();

            storage.wl().compact(idx).unwrap();
            let index = storage.first_index().unwrap();
            if index != windex {
                panic!("#{i}: want {windex}, index {index}");
            }
            let term = if let Ok(v) =
                storage.entries(index, index + 1, 1, GetEntriesContext::empty(false))
            {
                v.first().map_or(0, |e| e.term)
            } else {
                0
            };
            if term != wterm {
                panic!("#{i}: want {wterm}, term {term}");
            }
            let last = storage.last_index().unwrap();
            let len = storage
                .entries(index, last + 1, 100, GetEntriesContext::empty(false))
                .unwrap()
                .len();
            if len != wlen {
                panic!("#{i}: want {wlen}, term {len}");
            }
        }
    }

    #[test]
    fn test_storage_create_snapshot() {
        let ents = vec![new_entry(3, 3), new_entry(4, 4), new_entry(5, 5)];
        let nodes = vec![1, 2, 3];
        let mut conf_state = ConfState::default();
        conf_state.voters = nodes.clone();

        let unavailable = Err(RaftError::Store(
            StorageError::SnapshotTemporarilyUnavailable,
        ));
        let mut tests = vec![
            (4, Ok(new_snapshot(4, 4, nodes.clone())), 0),
            (5, Ok(new_snapshot(5, 5, nodes.clone())), 5),
            (5, Ok(new_snapshot(6, 5, nodes)), 6),
            (5, unavailable, 6),
        ];
        for (i, (idx, wresult, windex)) in tests.drain(..).enumerate() {
            let storage = MemStorage::new();
            storage.wl().entries = ents.clone();
            storage.wl().raft_state.hard_state.commit = idx;
            storage.wl().raft_state.hard_state.term = idx;
            storage.wl().raft_state.conf_state = conf_state.clone();

            if wresult.is_err() {
                storage.wl().trigger_snap_unavailable();
            }

            let result = storage.snapshot(windex, 0);
            if result != wresult {
                panic!("#{i}: want {wresult:?}, got {result:?}");
            }
        }
    }

    #[test]
    fn test_storage_append() {
        let ents = vec![new_entry(3, 3), new_entry(4, 4), new_entry(5, 5)];
        let mut tests = vec![
            (
                vec![new_entry(3, 3), new_entry(4, 4), new_entry(5, 5)],
                Some(vec![new_entry(3, 3), new_entry(4, 4), new_entry(5, 5)]),
            ),
            (
                vec![new_entry(3, 3), new_entry(4, 6), new_entry(5, 6)],
                Some(vec![new_entry(3, 3), new_entry(4, 6), new_entry(5, 6)]),
            ),
            (
                vec![
                    new_entry(3, 3),
                    new_entry(4, 4),
                    new_entry(5, 5),
                    new_entry(6, 5),
                ],
                Some(vec![
                    new_entry(3, 3),
                    new_entry(4, 4),
                    new_entry(5, 5),
                    new_entry(6, 5),
                ]),
            ),
            // overwrite compacted raft logs is not allowed
            (
                vec![new_entry(2, 3), new_entry(3, 3), new_entry(4, 5)],
                None,
            ),
            // truncate the existing entries and append
            (
                vec![new_entry(4, 5)],
                Some(vec![new_entry(3, 3), new_entry(4, 5)]),
            ),
            // direct append
            (
                vec![new_entry(6, 6)],
                Some(vec![
                    new_entry(3, 3),
                    new_entry(4, 4),
                    new_entry(5, 5),
                    new_entry(6, 6),
                ]),
            ),
        ];
        for (i, (entries, wentries)) in tests.drain(..).enumerate() {
            let storage = MemStorage::new();
            storage.wl().entries = ents.clone();
            let res = panic::catch_unwind(AssertUnwindSafe(|| storage.wl().append(&entries)));
            if let Some(wentries) = wentries {
                let _ = res.unwrap();
                let e = &storage.wl().entries;
                if *e != wentries {
                    panic!("#{i}: want {wentries:?}, entries {e:?}");
                }
            } else {
                res.unwrap_err();
            }
        }
    }

    #[test]
    fn test_storage_apply_snapshot() {
        let nodes = vec![1, 2, 3];
        let storage = MemStorage::new();

        // Apply snapshot successfully
        let snap = new_snapshot(4, 4, nodes.clone());
        storage.wl().apply_snapshot(snap).unwrap();

        // Apply snapshot fails due to StorageError::SnapshotOutOfDate
        let snap = new_snapshot(3, 3, nodes);
        storage.wl().apply_snapshot(snap).unwrap_err();
    }
}

//! Port of raft-rs `src/raft_log.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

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
use std::fmt::{Display, Formatter};

use crate::ports::raftrs::shims::slog::Logger;
use crate::ports::raftrs::shims::slog::{debug, info, trace};

use crate::ports::raftrs::config::Config;
use crate::ports::raftrs::eraftpb::{Entry, EntryType, Snapshot};
use crate::ports::raftrs::errors::{Error, Result, StorageError};
use crate::ports::raftrs::log_unstable::Unstable;
use crate::ports::raftrs::storage::{GetEntriesContext, GetEntriesFor, Storage};
use crate::ports::raftrs::util;
pub use crate::ports::raftrs::util::NO_LIMIT;
use vstd::prelude::*;
use crate::ports::raftrs::alpha::{ents_view, log_entry_of, is_conf_type};
use crate::protocol::Raft::types::LLogEntry;

verus! {

/// Raft log implementation
pub struct RaftLog<T: Storage> {
    /// Contains all stable entries since the last snapshot.
    pub store: T,

    /// Contains all unstable entries and snapshot.
    /// they will be saved into storage.
    pub unstable: Unstable,

    /// The highest log position that is known to be in stable storage
    /// on a quorum of nodes.
    ///
    /// Invariant: applied <= committed
    /// NOTE: this invariant can be break after restart if max_apply_unpersisted_log_limit > 0,
    /// but once the committed catches up with applied, it should never fall behind again.
    pub committed: u64,

    /// The highest log position that is known to be persisted in stable
    /// storage. It's used for limiting the upper bound of committed and
    /// persisted entries.
    ///
    /// Invariant: persisted < unstable.offset
    pub persisted: u64,

    /// The highest log position that the application has been instructed
    /// to apply to its state machine.
    ///
    /// Invariant: applied <= committed.
    /// NOTE:
    /// - this invariant can be break after restart if max_apply_unpersisted_log_limit > 0,
    ///   but once the committed catches up with applied, it should never fall behind again.
    /// - if `max_apply_unpersisted_log_limit` is 0, applied < persisted is also ensured
    ///   (if it is changed from >0 to 0, it is ensured after persisted catching up with applied).
    pub applied: u64,

    /// [A9] The static universe the log view ranks configuration entries
    /// in (ghost; bound to the node's universe at construction, `gate_base`).
    pub universe: Ghost<Set<u64>>,

    /// The maximum log gap between persisted and applied.
    ///
    /// NOTE: We force reset `max_apply_unpersisted_log_limit` value to 0 when
    /// raft role demote from leader currently to ensure only allow applying
    /// not persisted raft logs on leader.
    pub max_apply_unpersisted_log_limit: u64,
}

} // verus!

impl<T: Storage> Display for RaftLog<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "committed={}, persisted={}, applied={}, unstable.offset={}, unstable.entries.len()={}",
            self.committed,
            self.persisted,
            self.applied,
            self.unstable.offset,
            self.unstable.entries.len()
        )
    }
}

verus! {

impl<T: Storage> RaftLog<T> {
    /// [port, A2] Well-formedness: the storage and the unstable buffer are
    /// well-formed, the unstable buffer sits at or after the storage's first
    /// index, the three watermarks leave room for `+ 1`, and a pending
    /// snapshot is never ahead of `committed`.
    pub open spec fn wf(&self) -> bool {
        &&& self.store.wf()
        &&& self.unstable.wf()
        &&& self.unstable.offset >= self.store.spec_first_index()
        &&& self.committed + 1 >= self.store.spec_first_index()
        &&& self.committed < u64::MAX
        &&& self.persisted < u64::MAX
        &&& self.applied < u64::MAX
        &&& self.unstable.snapshot is Some ==>
                self.committed >= self.unstable.snapshot.unwrap().spec_metadata().index
        // [A10] a pending snapshot is at a real position (raft-rs `restore` fast-forwards
        // a snapshot at 0 instead of installing it)
        &&& self.unstable.snapshot is Some ==> self.unstable.snapshot.unwrap().spec_metadata().index >= 1
        // [port, A3] the unstable window starts at or before the store's end, and
        // an empty window sits exactly at it (what stable_entries leaves behind
        // once the host has persisted the window: see `persisted_window_matches`)
        &&& self.unstable.snapshot is None ==> self.unstable.offset <= self.store.spec_last_index() + 1
        &&& (self.unstable.snapshot is None && self.unstable.entries.len() == 0) ==>
                self.unstable.offset == self.store.spec_last_index() + 1
        // the commit index never runs past the log
        &&& self.committed <= self.spec_last_index()
        // [A10] when nothing above the dummy position `first_index - 1` is committed,
        // its term is known: the log was restored from that snapshot (pending, or the
        // store's). A host compaction keeps the applied entries (raft-rs's contract for
        // `compact`), so it never moves the window past the commit index.
        &&& self.committed < self.spec_first_index() ==> self.dummy_term_known()
    }

    // ---------------------------------------------------------------
    // [port, A3] α: the log as the spec reads it. raft-rs looks an index up
    // in the unstable window first and in the store otherwise; `log_view_over`
    // folds that rule over 1..=last_index into the spec's `Seq<LLogEntry>`.
    // [A10] A pending snapshot's ghost prefix answers for the positions it covers
    // (the store still holds the log the snapshot replaces).
    // [A14 H3] The store answers only for what it holds: its window, and the term
    // at its snapshot's position. A compacted position is read from `base`, the
    // spec log the node's ghost log replays. Under the coupling `base` is that
    // replay and `log_view_over(base) == base`: the equation says that what the
    // node holds agrees with the replay, and nothing about what no one holds.
    // ---------------------------------------------------------------

    pub open spec fn spec_term_at(&self, idx: int) -> int {
        if idx >= self.unstable.offset {
            self.unstable.entries[idx - self.unstable.offset].term as int
        } else if self.unstable.snapshot is Some {
            self.unstable.snapshot.unwrap().prefix@[idx - 1].term as int
        } else {
            self.store.spec_entry_term(idx)
        }
    }

    /// (the payload of a pending snapshot's prefix position is not held: the prefix is
    /// the spec's, `entry_view_at` reads it whole)
    pub open spec fn spec_data_at(&self, idx: int) -> Seq<u8> {
        if idx >= self.unstable.offset {
            self.unstable.entries[idx - self.unstable.offset].data@
        } else if self.unstable.snapshot is Some {
            arbitrary()
        } else {
            self.store.spec_entry_data(idx)
        }
    }

    /// [A9] the entry's type (a command or a configuration entry)
    pub open spec fn spec_type_at(&self, idx: int) -> EntryType {
        if idx >= self.unstable.offset {
            self.unstable.entries[idx - self.unstable.offset].entry_type
        } else if self.unstable.snapshot is Some {
            arbitrary()
        } else {
            self.store.spec_entry_type(idx)
        }
    }

    /// [A14 H3] The positions the node holds no entry of: below the store's window,
    /// unless a snapshot is pending (its prefix covers everything below its index).
    pub open spec fn compacted_floor(&self) -> int {
        if self.unstable.snapshot is Some { 0 } else { self.store.spec_first_index() - 1 }
    }

    /// [A14 H3] The entry at `idx` as the spec reads it, `base` answering below the
    /// floor; at the store's snapshot position the store still knows the term.
    pub open spec fn entry_view_at(&self, base: Seq<LLogEntry>, idx: int) -> LLogEntry {
        if idx <= self.compacted_floor() {
            if idx == self.store.spec_snapshot_index() {
                LLogEntry { term: self.store.spec_entry_term(idx), ..base[idx - 1] }
            } else {
                base[idx - 1]
            }
        } else if idx < self.unstable.offset && self.unstable.snapshot is Some {
            self.unstable.snapshot.unwrap().prefix@[idx - 1]
        } else {
            log_entry_of(self.universe@, self.spec_term_at(idx), self.spec_type_at(idx), self.spec_data_at(idx))
        }
    }

    pub open spec fn log_view_over(&self, base: Seq<LLogEntry>) -> Seq<LLogEntry> {
        Seq::new(self.spec_last_index() as nat, |k: int| self.entry_view_at(base, k + 1))
    }

    /// [A14 H3] The view reads `base` only below the floor: bases that agree there give one view.
    pub proof fn lemma_view_base(&self, b1: Seq<LLogEntry>, b2: Seq<LLogEntry>)
        requires forall|k: int| 0 <= k < self.compacted_floor() ==> #[trigger] b1[k] == b2[k],
        ensures self.log_view_over(b1) == self.log_view_over(b2),
    {
        assert(self.log_view_over(b1) =~= self.log_view_over(b2));
    }

    /// [A14 H3] Two logs with the same store, window and universe have the same view.
    pub proof fn lemma_view_same(a: Self, b: Self, base: Seq<LLogEntry>)
        requires a.store == b.store, a.unstable == b.unstable, a.universe == b.universe,
        ensures a.log_view_over(base) == b.log_view_over(base),
    {
        assert(a.log_view_over(base) =~= b.log_view_over(base));
    }

    /// [A14 H3] At a position whose term the node knows, the view's term is `spec_term_at`, whatever `base`.
    pub proof fn lemma_view_term(&self, base: Seq<LLogEntry>, idx: int)
        requires self.wf(), 1 <= idx <= self.spec_last_index(), self.term_known(idx),
        ensures self.log_view_over(base)[idx - 1].term == self.spec_term_at(idx),
    {
        if idx <= self.compacted_floor() {
            assert(self.unstable.snapshot is None);
            assert(idx == self.store.spec_first_index() - 1 && self.dummy_term_known());
        }
    }

    /// [A14 H3] At a position the node holds the entry of (inside the log from the first
    /// index on, and not under a pending snapshot's prefix), the view's entry is that entry.
    pub proof fn lemma_view_entry(&self, base: Seq<LLogEntry>, idx: int)
        requires self.wf(), self.spec_first_index() <= idx <= self.spec_last_index(),
        ensures self.log_view_over(base)[idx - 1] == log_entry_of(self.universe@, self.spec_term_at(idx), self.spec_type_at(idx), self.spec_data_at(idx)),
    {
        // under a pending snapshot the first index is the window's offset: no prefix position qualifies
        self.store.lemma_index_facts(); // the store's first index is at least 1
        assert(self.log_view_over(base)[idx - 1] == self.entry_view_at(base, idx));
        if self.unstable.snapshot is Some {
            assert(idx >= self.unstable.offset);
        } else {
            assert(idx > self.compacted_floor());
        }
    }

    /// [A14 H3] The view is a fixpoint on views: below the floor it copies the base, and the
    /// one correction it makes there (the term at the store's snapshot position) is the same
    /// made twice. So a base that is a view (the replay, under the coupling) is reproduced.
    pub broadcast proof fn lemma_view_idem(rl: Self, b: Seq<LLogEntry>)
        ensures #[trigger] rl.log_view_over(rl.log_view_over(b)) == rl.log_view_over(b),
    {
        let v = rl.log_view_over(b);
        assert forall|k: int| 0 <= k < rl.spec_last_index() implies #[trigger] rl.log_view_over(v)[k] == v[k] by {
            let idx = k + 1;
            if idx <= rl.compacted_floor() {
                if idx == rl.store.spec_snapshot_index() {
                    assert(v[k] == (LLogEntry { term: rl.store.spec_entry_term(idx), ..b[k] }));
                    assert(rl.log_view_over(v)[k] == (LLogEntry { term: rl.store.spec_entry_term(idx), ..v[k] }));
                }
            }
        }
        assert(rl.log_view_over(v) =~= v);
    }

    /// [A9] No configuration entry (by type) in the index interval (lo, hi].
    /// What raft-rs's `has_unapplied_conf_changes` scan decides.
    pub open spec fn no_conf_typed_in(&self, lo: int, hi: int) -> bool {
        forall|i: int| lo < i <= hi && i <= self.spec_last_index() ==> !is_conf_type(#[trigger] self.spec_type_at(i))
    }

    /// [A10] The dummy position `first_index - 1`: raft-rs's `term` answers there
    /// only when the position is the snapshot the log was last restored from (a
    /// pending one, or the store's); a store compacted past its snapshot answers
    /// `Compacted`, and `match_term` reads that as a mismatch.
    pub open spec fn dummy_term_known(&self) -> bool {
        if self.unstable.snapshot is Some { true }
        else { self.store.spec_first_index() - 1 == self.store.spec_snapshot_index() }
    }

    /// [A10] The positions whose term the code can look up: the log from its
    /// first index on, and the dummy position when it is a snapshot's.
    pub open spec fn term_known(&self, idx: int) -> bool {
        ||| self.spec_first_index() <= idx <= self.spec_last_index()
        ||| idx == self.spec_first_index() - 1 && self.dummy_term_known()
    }

    /// [A10] What `term(idx)` answers with `Ok`: a known position, or one outside
    /// `[first_index - 1, last_index]` (term 0, raft-rs's convention).
    pub open spec fn term_answered(&self, idx: int) -> bool {
        idx < self.spec_first_index() - 1 || idx > self.spec_last_index() || self.term_known(idx)
    }

    /// [A10] Where `match_term(idx, _)` decides `spec_match_term`: a known
    /// position, the dummy position 0, or a position past the end. (Between 1 and
    /// a compacted window `term` answers 0 by convention, which is no reading of
    /// the log; no in-gate caller asks there.)
    pub open spec fn match_exact(&self, idx: int) -> bool {
        idx == 0 || idx > self.spec_last_index() || self.term_known(idx)
    }

    /// What `match_term(idx, term)` decides (at a `match_exact` position): inside
    /// the log the entry's term, at index 0 and beyond the end the dummy term 0.
    pub open spec fn spec_match_term(&self, idx: int, term: int) -> bool {
        if 1 <= idx <= self.spec_last_index() { self.spec_term_at(idx) == term } else { term == 0 }
    }

    /// [A10] The host contract behind `stable_snap`: the store applied exactly the
    /// pending snapshot `Ready` handed it (it sits at the snapshot's position, with its
    /// term). [A14 H3] Nothing about the prefix: the store holds no entry of it.
    pub open spec fn persisted_snapshot_matches(&self) -> bool {
        self.unstable.snapshot is Some ==> {
            let p = self.unstable.snapshot.unwrap();
            &&& self.store.spec_snapshot_index() == p.spec_metadata().index
            &&& self.store.spec_entry_term(p.spec_metadata().index as int) == p.spec_metadata().term as int
        }
    }

    /// [A10] `wf` puts the commit index at or above the dummy position, and makes
    /// that position known when nothing above it is committed: every position from
    /// the commit index on is one `match_term` decides exactly.
    pub proof fn lemma_match_exact_from_commit(&self, idx: int)
        requires self.wf(), idx >= self.committed,
        ensures self.match_exact(idx), self.term_answered(idx),
            idx <= self.spec_last_index() ==> self.term_known(idx),
    {
    }

    /// The host contract behind `stable_entries`: the store holds the
    /// unstable window's entries (it persisted exactly what `Ready` handed it).
    pub open spec fn persisted_window_matches(&self) -> bool {
        forall|idx: int| self.unstable.offset <= idx < self.unstable.offset + self.unstable.entries.len() ==>
            #[trigger] self.store.spec_entry_term(idx) == self.unstable.entries[idx - self.unstable.offset].term as int
            && self.store.spec_entry_data(idx) == self.unstable.entries[idx - self.unstable.offset].data@
            && self.store.spec_entry_type(idx) == self.unstable.entries[idx - self.unstable.offset].entry_type
    }

    /// The indices `first_index()` / `last_index()` return.
    pub open spec fn spec_first_index(&self) -> int {
        if self.unstable.snapshot is Some { self.unstable.snapshot.unwrap().spec_metadata().index + 1 }
        else { self.store.spec_first_index() }
    }

    pub open spec fn spec_last_index(&self) -> int {
        if self.unstable.entries.len() > 0 { self.unstable.offset + self.unstable.entries.len() - 1 }
        else if self.unstable.snapshot is Some { self.unstable.snapshot.unwrap().spec_metadata().index as int }
        else { self.store.spec_last_index() }
    }

    /// Creates a new raft log with a given storage and tag.
    pub fn new(store: T, logger: Logger, cfg: &Config) -> (out: RaftLog<T>)
        requires store.wf(),
            // [A10] the store starts right after its snapshot (nothing compacted past
            // it): the commit index starts at the dummy position, whose term must be known
            store.spec_first_index() - 1 == store.spec_snapshot_index(),
        ensures
            out.wf(),
            out.store == store,
            out.unstable.entries@.len() == 0,
            out.unstable.snapshot is None,
            out.unstable.offset == store.spec_last_index() + 1,
            out.committed == store.spec_first_index() - 1,
            out.applied == store.spec_first_index() - 1,
            out.persisted == store.spec_last_index(),
    {
        let first_index = store.first_index().unwrap();
        let last_index = store.last_index().unwrap();

        // Initialize committed and applied pointers to the time of the last compaction.
        RaftLog {
            store,
            committed: first_index - 1,
            persisted: last_index,
            applied: first_index - 1,
            unstable: Unstable::new(last_index + 1, logger),
            max_apply_unpersisted_log_limit: cfg.max_apply_unpersisted_log_limit,
            universe: Ghost(Set::empty()),
        }
    }

    /// Grabs the term from the last entry.
    ///
    /// # Panics
    ///
    /// Panics if there are entries but the last term has been discarded.
    pub fn last_term(&self) -> (r: u64)
        requires self.wf(), // [0b-0][A10] `term(last_index)` is answered: the last position is committed or above the commit index
        ensures r as int == (if self.spec_last_index() == 0 { 0int } else { self.spec_term_at(self.spec_last_index()) }),
    {
        proof { self.lemma_match_exact_from_commit(self.spec_last_index()); }
        match self.term(self.last_index()) {
            Ok(t) => t,
            Err(e) => fatal!(
                self.unstable.logger,
                "unexpected error when getting the last term: {:?}",
                e
            ),
        }
    }

    /// Grab a read-only reference to the underlying storage.
    #[inline]
    pub fn store(&self) -> (out: &T)
        ensures *out == self.store,
    {
        &self.store
    }
}

} // verus!

impl<T: Storage> RaftLog<T> {
    /// Grab a mutable reference to the underlying storage.
    /// [port, A2] returns `&mut` into a field: outside the verified region
    /// (the host persists through it; raft-rs's core never calls it).
    #[inline]
    pub fn mut_store(&mut self) -> &mut T {
        &mut self.store
    }
}

verus! {

impl<T: Storage> RaftLog<T> {
    /// For a given index, finds the term associated with it.
    pub fn term(&self, idx: u64) -> (r: Result<u64>)
        requires self.wf(),
        ensures
            idx == 0 && r is Ok ==> r.unwrap() == 0,
            // [port, A3][A10] `term` reads α wherever the code can look a position up
            // (`term_answered`): term 0 outside `[first_index - 1, last_index]`, the
            // entry's term inside, `Compacted` at a dummy position the store forgot
            r is Ok <==> self.term_answered(idx as int),
            (r is Ok && idx >= 1 && self.term_known(idx as int)) ==> r.unwrap() as int == self.spec_term_at(idx as int),
            (r is Ok && !(idx >= 1 && self.term_known(idx as int))) ==> r.unwrap() == 0,
    {
        proof { self.store.lemma_index_facts(); }
        // the valid term range is [index of dummy entry, last index]
        let dummy_idx = self.first_index() - 1;
        if idx < dummy_idx || idx > self.last_index() {
            return Ok(0u64);
        }

        match self.unstable.maybe_term(idx) {
            Some(term) => Ok(term),
            // [port, T3] `Result::map_err(closure)` as a match
            _ => match self.store.term(idx) {
                Ok(t) => Ok(t),
                Err(e) => {
                    match e {
                        Error::Store(StorageError::Compacted)
                        | Error::Store(StorageError::Unavailable) => {}
                        _ => fatal!(self.unstable.logger, "unexpected error: {:?}", e),
                    }
                    Err(e)
                }
            },
        }
    }

    /// Returns th first index in the store that is available via entries
    ///
    /// # Panics
    ///
    /// Panics if the store doesn't have a first index.
    pub fn first_index(&self) -> (r: u64)
        requires self.wf(),
        ensures r == self.spec_first_index(), 1 <= r, r <= self.spec_last_index() + 1,
    {
        match self.unstable.maybe_first_index() {
            Some(idx) => idx,
            None => self.store.first_index().unwrap(),
        }
    }

    /// Returns the last index in the store that is available via entries.
    ///
    /// # Panics
    ///
    /// Panics if the store doesn't have a last index.
    pub fn last_index(&self) -> (r: u64)
        requires self.wf(),
        ensures r == self.spec_last_index(), r < u64::MAX,
    {
        match self.unstable.maybe_last_index() {
            Some(idx) => idx,
            None => self.store.last_index().unwrap(),
        }
    }

    /// Finds the index of the conflict.
    ///
    /// It returns the first index of conflicting entries between the existing
    /// entries and the given entries, if there are any.
    ///
    /// If there are no conflicting entries, and the existing entries contain
    /// all the given entries, zero will be returned.
    ///
    /// If there are no conflicting entries, but the given entries contains new
    /// entries, the index of the first new entry will be returned.
    ///
    /// An entry is considered to be conflicting if it has the same index but
    /// a different term.
    ///
    /// The first entry MUST have an index equal to the argument 'from'.
    /// The index of the given entries MUST be continuously increasing.
    pub fn find_conflict(&self, ents: &[Entry]) -> (r: u64)
        requires self.wf(), forall|k: int| 0 <= k < ents@.len() ==> (#[trigger] ents@[k]).index >= 1,
            // [A10] the entries sit at or above the window (a caller appends after prev >= committed)
            forall|k: int| 0 <= k < ents@.len() ==> (#[trigger] ents@[k]).index >= self.spec_first_index(),
        ensures
            r != 0 ==> exists|k: int| 0 <= k < ents@.len() && #[trigger] ents@[k].index == r,
            // [port, A3] r == 0: every entry already matches; otherwise r is the first that does not
            r == 0 ==> forall|k: int| 0 <= k < ents@.len() ==>
                self.spec_match_term((#[trigger] ents@[k]).index as int, ents@[k].term as int),
            r != 0 ==> exists|k: int| 0 <= k < ents@.len() && (#[trigger] ents@[k]).index == r
                && !self.spec_match_term(ents@[k].index as int, ents@[k].term as int)
                && forall|j: int| 0 <= j < k ==> self.spec_match_term((#[trigger] ents@[j]).index as int, ents@[j].term as int),
    {
        // [port, T3] `for e in ents` as an index loop (the returned index must be
        // traceable to a position in `ents` for `maybe_append`'s arithmetic)
        let mut k: usize = 0;
        while k < ents.len()
            invariant
                k <= ents.len(), self.wf(),
                forall|j: int| 0 <= j < ents@.len() ==> (#[trigger] ents@[j]).index >= 1,
                forall|j: int| 0 <= j < ents@.len() ==> (#[trigger] ents@[j]).index >= self.spec_first_index(),
                forall|j: int| 0 <= j < k ==> self.spec_match_term((#[trigger] ents@[j]).index as int, ents@[j].term as int),
            decreases ents.len() - k,
        {
            let e = &ents[k];
            proof { assert(self.match_exact(e.index as int)); } // [A10] at or above the window
            if !self.match_term(e.index, e.term) {
                proof {
                    {
                        let kk = k as int;
                        assert(ents@[kk].index == e.index);
                        assert(e.index != 0);
                        assert(!self.spec_match_term(ents@[kk].index as int, ents@[kk].term as int));
                        assert(exists|k: int| 0 <= k < ents@.len() && (#[trigger] ents@[k]).index == e.index
                            && !self.spec_match_term(ents@[k].index as int, ents@[k].term as int)
                            && forall|j: int| 0 <= j < k ==> self.spec_match_term((#[trigger] ents@[j]).index as int, ents@[j].term as int));
                    }
                }
                if e.index <= self.last_index() {
                    info!(
                        self.unstable.logger,
                        "found conflict at index {index}",
                        index = e.index;
                        "existing term" => self.term(e.index).unwrap_or(0),
                        "conflicting term" => e.term,
                    );
                }
                return e.index;
            }
            k += 1;
        }
        0
    }

    /// find_conflict_by_term takes an (`index`, `term`) pair (indicating a conflicting log
    /// entry on a leader/follower during an append) and finds the largest index in
    /// log with log.term <= `term` and log.index <= `index`. If no such index exists
    /// in the log, the log's first index is returned.
    ///
    /// The index provided MUST be equal to or less than self.last_index(). Invalid
    /// inputs log a warning and the input index is returned.
    ///
    /// Return (index, term)
    pub fn find_conflict_by_term(&self, index: u64, term: u64) -> (r: (u64, Option<u64>))
        requires self.wf(),
        ensures r.0 <= index,
            // [0b-0][A10] the scan answers (raft-rs's `handle_append_entries` aborts on
            // `None`) unless it walks down to a dummy position the store forgot: it stops
            // at the first position from `index` down whose term is at most `term`
            (index <= self.spec_last_index() && (index < self.spec_first_index() - 1 || self.dummy_term_known()
                || exists|k: int| self.spec_first_index() <= k <= index && #[trigger] self.spec_term_at(k) <= term)) ==> r.1 is Some,
    {
        let mut conflict_index = index;

        let last_index = self.last_index();
        if index > last_index {
            warn!(
                self.unstable.logger,
                "index({}) is out of range [0, last_index({})] in find_conflict_by_term",
                index,
                last_index,
            );
            return (index, None);
        }

        loop
            invariant self.wf(), conflict_index <= index, index <= last_index,
                last_index == self.spec_last_index(),
                // [A10] every position walked past is a known one whose term exceeds `term`
                forall|j: int| conflict_index < j <= index ==> self.term_known(j) && #[trigger] self.spec_term_at(j) > term,
            decreases conflict_index,
        {
            match self.term(conflict_index) {
                Ok(t) => {
                    if t > term {
                        // t > term >= 0 rules out position 0, whose term is 0
                        conflict_index -= 1
                    } else {
                        return (conflict_index, Some(t));
                    }
                }
                Err(_) => return (conflict_index, None),
            }
        }
    }

    /// Answers the question: Does this index belong to this term?
    pub fn match_term(&self, idx: u64, term: u64) -> (r: bool)
        requires self.wf(),
        ensures
            // [A10] exact wherever `term` reads α or answers 0 by raft-rs's convention
            // (`match_exact`); a dummy position the store forgot never matches
            self.match_exact(idx as int) ==> r == self.spec_match_term(idx as int, term as int),
            !self.term_answered(idx as int) ==> !r,
    {
        proof { self.store.lemma_index_facts(); }
        // [port, T3] `Result::map(closure).unwrap_or(false)` as a match
        match self.term(idx) { Ok(t) => t == term, Err(_) => false }
    }

    // TODO: revoke pub when there is a better way to append without proposals.
    /// Returns None if the entries cannot be appended. Otherwise,
    /// it returns Some((conflict_index, last_index)).
    ///
    /// # Panics
    ///
    /// Panics if it finds a conflicting index less than committed index.
    pub fn maybe_append(
        &mut self,
        idx: u64,
        term: u64,
        committed: u64,
        ents: &[Entry],
    ) -> (r: Option<(u64, u64)>)
        requires
            old(self).wf(),
            // "The first entry MUST have an index equal to the argument 'from'"
            // (+1, the documented contract of find_conflict/append), contiguous,
            // and within the index space.
            forall|i: int| 0 <= i < ents@.len() ==> #[trigger] ents@[i].index == idx + 1 + i,
            idx + 1 + ents@.len() <= u64::MAX,
            // [0b-0] raft-rs's contract: `handle_append_entries` answers a stale prev (`idx <
            // committed`) before ever calling this, so a conflict never lands below commit
            idx >= old(self).committed,
            // [0b-0] the message shape `step_pre` admits (B10/B16): real terms
            // everywhere but at the dummy position 0, so a "match" is never past the end
            idx > 0 ==> term > 0,
            idx == 0 ==> term == 0,
            forall|i: int| 0 <= i < ents@.len() ==> (#[trigger] ents@[i]).term > 0,
        ensures
            self.wf(),
            self.store == old(self).store,
            self.applied == old(self).applied,
            self.unstable.snapshot == old(self).unstable.snapshot,
            self.max_apply_unpersisted_log_limit == old(self).max_apply_unpersisted_log_limit, // [A10]
            // [port, A3] functional: reject when prev does not match; otherwise keep the
            // matching prefix, replace the tail from the first conflict, advance commit
            // ([A10] prev is at or above the commit index, so `match_term` decides α there)
            {
                &&& (r is None) == !old(self).spec_match_term(idx as int, term as int)
                &&& r is None ==> *self == *old(self)
                &&& self.universe == old(self).universe && self.applied == old(self).applied // [A9] the ghost universe, the apply cursor
                &&& r is Some ==> {
                    let conflict = r.unwrap().0 as int;
                    let lni = idx + ents@.len();
                    let to_commit = if committed < lni { committed as int } else { lni };
                    &&& r.unwrap().1 == lni
                    &&& self.committed == (if to_commit > old(self).committed { to_commit } else { old(self).committed as int })
                    &&& conflict == 0 ==> {
                        &&& forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == old(self).log_view_over(b)
                        &&& self.persisted == old(self).persisted
                        &&& self.unstable.offset == old(self).unstable.offset // [A10]
                        &&& forall|k: int| 0 <= k < ents@.len() ==>
                                old(self).spec_match_term((#[trigger] ents@[k]).index as int, ents@[k].term as int)
                    }
                    &&& conflict != 0 ==> {
                        &&& idx + 1 <= conflict <= lni
                        &&& conflict > old(self).committed
                        &&& forall|k: int| 0 <= k < conflict - idx - 1 ==>
                                old(self).spec_match_term((#[trigger] ents@[k]).index as int, ents@[k].term as int)
                        &&& !old(self).spec_match_term(conflict, ents@[conflict - idx - 1].term as int)
                        &&& self.spec_last_index() == lni
                        &&& forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == old(self).log_view_over(b).take(conflict - 1) + ents_view(self.universe@, ents@.skip(conflict - idx - 1))
                        &&& self.persisted == (if old(self).persisted > conflict - 1 { conflict - 1 } else { old(self).persisted as int })
                        // [A10] the window now starts at the conflict, or where it did
                        &&& self.unstable.offset == (if conflict <= old(self).unstable.offset { conflict } else { old(self).unstable.offset as int })
                    }
                }
            },
    {
        proof { self.lemma_match_exact_from_commit(idx as int); } // [A10]
        let ghost mut after: RaftLog<T> = *self; // [A14 H3] the log right after the append (this one when no entry moves)
        if self.match_term(idx, term) {
            proof {
                // [0b-0] prev sits inside the log: past the end only term 0 matches
                if idx as int > self.spec_last_index() { assert(term == 0); assert(false); }
            }
            let conflict_idx = self.find_conflict(ents);
            if conflict_idx == 0 {
                proof {
                    // [0b-0] every entry matched, so the last one sits inside the log
                    if ents@.len() > 0 {
                        let k = ents@.len() - 1;
                        assert(self.spec_match_term(ents@[k].index as int, ents@[k].term as int));
                        if ents@[k].index as int > self.spec_last_index() { assert(false); }
                    }
                }
            } else if conflict_idx <= self.committed {
                proof {
                    // [0b-0] every entry sits above `idx >= committed`
                    let k = choose|k: int| 0 <= k < ents@.len() && #[trigger] ents@[k].index == conflict_idx;
                    assert(ents@[k].index == idx + 1 + k);
                    assert(false);
                }
                fatal!(
                    self.unstable.logger,
                    "entry {} conflict with committed entry {}",
                    conflict_idx,
                    self.committed
                )
            } else {
                proof {
                    // [0b-0] the conflict is at or right after the end: the entries before it
                    // matched, and a match past the end would need term 0
                    let k = choose|k: int| 0 <= k < ents@.len() && (#[trigger] ents@[k]).index == conflict_idx
                        && !self.spec_match_term(ents@[k].index as int, ents@[k].term as int)
                        && forall|j: int| 0 <= j < k ==> self.spec_match_term((#[trigger] ents@[j]).index as int, ents@[j].term as int);
                    if k > 0 {
                        assert(self.spec_match_term(ents@[k - 1].index as int, ents@[k - 1].term as int));
                        if ents@[k - 1].index as int > self.spec_last_index() { assert(false); }
                    }
                    assert(conflict_idx as int <= self.spec_last_index() + 1);
                }
                let start = (conflict_idx - (idx + 1)) as usize;
                self.append(&ents[start..ents.len()]); // [port, T3] `[start..]`
                proof { after = *self; }
                // persisted should be decreased because entries are changed
                if self.persisted > conflict_idx - 1 {
                    self.persisted = conflict_idx - 1;
                }
            }
            let last_new_index = idx + ents.len() as u64;
            proof { assert(last_new_index as int <= self.spec_last_index()); } // [0b-0] both branches
            self.commit_to(cmp::min(committed, last_new_index));
            proof {
                // [A14 H3] neither `persisted` nor the commit moves an entry: the view is `append`'s, over any base
                if conflict_idx != 0 {
                    let c = conflict_idx as int;
                    let sub = ents@.subrange(c - idx - 1, ents@.len() as int);
                    assert(sub =~= ents@.skip(c - idx - 1));
                    assert forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == old(self).log_view_over(b).take(c - 1) + ents_view(self.universe@, ents@.skip(c - idx - 1)) by {
                        Self::lemma_view_same(*self, after, b);
                        assert(after.log_view_over(b) == old(self).log_view_over(b).take(c - 1) + ents_view(self.universe@, sub));
                    }
                } else {
                    assert forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == old(self).log_view_over(b) by {
                        Self::lemma_view_same(*self, after, b);
                    }
                }
            }
            return Some((conflict_idx, last_new_index));
        }
        None
    }

    /// Sets the last committed value to the passed in value.
    ///
    /// # Panics
    ///
    /// Panics if the index goes past the last index.
    pub fn commit_to(&mut self, to_commit: u64)
        requires old(self).wf(),
            // [0b-0] raft-rs aborts on a commit past the log; every in-gate caller has it below
            to_commit <= old(self).committed || to_commit <= old(self).spec_last_index(),
        ensures
            self.wf(), self.committed >= old(self).committed,
            *self == (RaftLog { committed: if to_commit > old(self).committed { to_commit } else { old(self).committed }, ..*old(self) }),
    {
        // never decrease commit
        if self.committed >= to_commit {
            return;
        }
        if self.last_index() < to_commit {
            fatal!(
                self.unstable.logger,
                "to_commit {} is out of range [last_index {}]",
                to_commit,
                self.last_index()
            )
        }
        self.committed = to_commit;
    }

    /// Advance the applied index to the passed in value.
    ///
    /// # Panics
    ///
    /// Panics if the value passed in is not new or known.
    #[deprecated = "Call raft::commit_apply(idx) instead. Joint Consensus requires an on-apply hook to
    finalize a configuration change. This will become internal API in future versions."]
    pub fn applied_to(&mut self, idx: u64)
        requires old(self).wf(),
            // [0b-0] raft-rs's contract: applied advances monotonically and never past commit;
            // [fix F1] or stays where it is (after a restart it may sit above commit)
            old(self).applied <= idx, idx <= old(self).committed || idx == old(self).applied,
        ensures self.wf(), *self == (RaftLog { applied: self.applied, ..*old(self) }),
            self.applied == (if idx == 0 { old(self).applied } else { idx }), // [0b-0]
    {
        // [fix F1] applying the applied index again changes nothing. After a restart the applied
        // index may lie above the commit index (`Config::applied`), and the first `advance`
        // passes it back.
        if idx == 0 || idx == self.applied {
            return;
        }
        // NOTE: here we must use `commmitted` instead of `min(committed, perssited + max_apply_unpersisted_log_limit)`
        // as the uppper bound because the `max_apply_unpersisted_log_limit` can be adjusted dynamically.
        if idx > self.committed || idx < self.applied {
            fatal!(
                self.unstable.logger,
                "applied({}) is out of range [prev_applied({}), committed({})]",
                idx,
                self.applied,
                self.committed,
            )
        }
        self.applied_to_unchecked(idx);
    }

    #[inline]
    pub(crate) fn applied_to_unchecked(&mut self, idx: u64)
        requires old(self).wf(), idx < u64::MAX,
        ensures self.wf(), *self == (RaftLog { applied: idx, ..*old(self) }),
    {
        self.applied = idx;
    }

    /// Returns the last applied index.
    pub fn applied(&self) -> u64 {
        self.applied
    }

    /// Clears the unstable entries and moves the stable offset up to the
    /// last index, if there is any.
    pub fn stable_entries(&mut self, index: u64, term: u64)
        requires
            old(self).wf(),
            // [port, A3] the host contract of `advance`: the window is non-empty, ends at
            // `index`, and the store now holds exactly it
            old(self).unstable.snapshot is None,
            old(self).unstable.entries.len() > 0,
            old(self).unstable.offset + old(self).unstable.entries.len() - 1 == index,
            old(self).store.spec_last_index() == index,
            old(self).unstable.entries@.last().term == term, // [0b-0] the term the host persisted
            old(self).persisted_window_matches(),
        ensures
            self.wf(),
            *self == (RaftLog { unstable: self.unstable, ..*old(self) }),
            self.unstable.snapshot == old(self).unstable.snapshot,
            self.spec_last_index() == old(self).spec_last_index(),
            forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == old(self).log_view_over(b),
            self.unstable.offset >= old(self).unstable.offset, // [A10]
    {
        self.unstable.stable_entries(index, term);
        proof {
            assert forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == old(self).log_view_over(b) by {
                assert(self.log_view_over(b) =~= old(self).log_view_over(b));
            }
        }
    }

    /// Clears the unstable snapshot.
    pub fn stable_snap(&mut self, index: u64)
        requires old(self).wf(),
            old(self).unstable.snapshot is Some, old(self).unstable.snapshot.unwrap().spec_metadata().index == index,
            // [A10] the host applied the snapshot (`persist_contract`): the store is the
            // snapshot's, starts right after it, holds its prefix, and ends at it unless
            // the Ready's entries went in behind it
            old(self).store.spec_snapshot_index() == index,
            old(self).store.spec_first_index() == index + 1,
            old(self).store.spec_last_index() >= index,
            old(self).unstable.entries.len() == 0 ==> old(self).store.spec_last_index() == index,
            old(self).persisted_snapshot_matches(),
        ensures self.wf(),
            *self == (RaftLog { unstable: self.unstable, ..*old(self) }),
            self.unstable.snapshot is None, self.unstable.offset == old(self).unstable.offset,
            self.unstable.entries == old(self).unstable.entries,
            // [A10] the log does not move. [A14 H3] The prefix's positions are now below
            // the floor: a base that agreed with the old view (the replay) still does, the
            // store answering the snapshot's term at its position
            self.spec_last_index() == old(self).spec_last_index(),
            forall|b: Seq<LLogEntry>| #[trigger] old(self).log_view_over(b) == b ==> self.log_view_over(b) == b,
            old(self).persisted_window_matches() ==> self.persisted_window_matches(),
    {
        self.unstable.stable_snap(index);
        proof {
            if old(self).persisted_window_matches() {
                assert forall|idx: int| self.unstable.offset <= idx < self.unstable.offset + self.unstable.entries.len() implies
                    #[trigger] self.store.spec_entry_term(idx) == self.unstable.entries[idx - self.unstable.offset].term as int
                    && self.store.spec_entry_data(idx) == self.unstable.entries[idx - self.unstable.offset].data@
                    && self.store.spec_entry_type(idx) == self.unstable.entries[idx - self.unstable.offset].entry_type by {
                    assert(old(self).store.spec_entry_term(idx) == old(self).unstable.entries[idx - old(self).unstable.offset].term as int);
                }
            }
            Self::lemma_stable_snap_view(*old(self), *self);
        }
    }

    /// [A14 H3] `stable_snap`'s effect on the view: the prefix's positions move below the
    /// floor, where the base answers; a base the old view reproduced (the replay) is
    /// reproduced still, the store answering the snapshot's term at its position.
    proof fn lemma_stable_snap_view(pre: Self, post: Self)
        requires pre.wf(), post.wf(),
            pre.unstable.snapshot is Some, post.unstable.snapshot is None,
            post == (RaftLog { unstable: post.unstable, ..pre }),
            post.unstable.offset == pre.unstable.offset, post.unstable.entries == pre.unstable.entries,
            pre.store.spec_snapshot_index() == pre.unstable.snapshot.unwrap().spec_metadata().index,
            pre.store.spec_first_index() == pre.unstable.snapshot.unwrap().spec_metadata().index + 1,
            pre.persisted_snapshot_matches(),
        ensures forall|b: Seq<LLogEntry>| #[trigger] pre.log_view_over(b) == b ==> post.log_view_over(b) == b,
    {
        let p = pre.unstable.snapshot.unwrap();
        let index = p.spec_metadata().index as int;
        assert(post.spec_last_index() == pre.spec_last_index());
        assert forall|b: Seq<LLogEntry>| #[trigger] pre.log_view_over(b) == b implies post.log_view_over(b) == b by {
            assert forall|k: int| 0 <= k < post.spec_last_index() implies #[trigger] post.log_view_over(b)[k] == b[k] by {
                let idx = k + 1;
                assert(pre.log_view_over(b)[k] == b[k]);
                if idx <= post.compacted_floor() {
                    assert(idx <= index && idx < pre.unstable.offset);
                    assert(b[k] == p.prefix@[k]);
                    if idx == post.store.spec_snapshot_index() {
                        assert(post.store.spec_entry_term(idx) == p.spec_metadata().term as int);
                        assert(b[k].term == p.spec_metadata().term as int);
                    }
                } else {
                    assert(post.entry_view_at(b, idx) == pre.entry_view_at(b, idx));
                }
            }
            assert(post.log_view_over(b) =~= b);
        }
    }

    /// Returns a reference to the unstable log.
    pub fn unstable(&self) -> &Unstable {
        &self.unstable
    }

    /// Returns slice of entries that are not persisted.
    pub fn unstable_entries(&self) -> (out: &[Entry])
        ensures out@ == self.unstable.entries@,
    {
        &self.unstable.entries
    }

    /// Returns the snapshot that are not persisted.
    pub fn unstable_snapshot(&self) -> (out: &Option<Snapshot>)
        ensures *out == self.unstable.snapshot,
    {
        &self.unstable.snapshot
    }

    /// Appends a set of entries to the unstable list.
    pub fn append(&mut self, ents: &[Entry]) -> (r: u64)
        requires
            old(self).wf(),
            forall|i: int| 0 <= i < ents@.len() ==> #[trigger] ents@[i].index == ents@[0].index + i,
            ents@.len() > 0 ==> ents@[0].index >= 1 && ents@[0].index + ents@.len() <= u64::MAX,
            // [0b-0] raft-rs aborts on an append that would truncate committed entries
            ents@.len() > 0 ==> ents@[0].index > old(self).committed,
            // [0b-0] and on one that leaves a gap past the end (the unstable bounds check)
            ents@.len() > 0 ==> ents@[0].index <= old(self).spec_last_index() + 1,
        ensures
            self.wf(),
            r == self.spec_last_index(),
            ents@.len() > 0 ==> self.spec_last_index() == ents@[0].index + ents@.len() - 1, // [0b-0]
            *self == (RaftLog { unstable: self.unstable, ..*old(self) }),
            self.unstable.snapshot == old(self).unstable.snapshot,
            ents@.len() == 0 ==> *self == *old(self),
            // [A10] the window's start after a truncation (raft-rs `truncate_and_append`)
            ents@.len() > 0 ==> self.unstable.offset == (if ents@[0].index <= old(self).unstable.offset { ents@[0].index } else { old(self).unstable.offset }),
            // [port, A3] functional: the log below `ents[0].index` is kept, then `ents`
            ents@.len() > 0 ==> {
                &&& self.spec_last_index() == ents@[0].index + ents@.len() - 1
                &&& forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == old(self).log_view_over(b).take(ents@[0].index - 1) + ents_view(self.universe@, ents@)
            },
    {
        trace!(
            self.unstable.logger,
            "Entries being appended to unstable list";
            "ents" => ?ents,
        );
        if ents.is_empty() {
            return self.last_index();
        }

        let after = ents[0].index - 1;
        if after < self.committed {
            fatal!(
                self.unstable.logger,
                "after {} is out of range [committed {}]",
                after,
                self.committed
            )
        }
        self.unstable.truncate_and_append(ents);
        proof {
            {
                let e0 = ents@[0].index as int;
                let n = ents@.len() as int;
                let off0 = old(self).unstable.offset as int;
                let off1 = self.unstable.offset as int;
                // the window now ends at ents' last index, so does the log
                assert(self.spec_last_index() == e0 + n - 1);
                // ents[0] sits inside the old log (truncate_and_append aborts otherwise)
                assert(e0 - 1 <= old(self).spec_last_index());
                assert(self.compacted_floor() == old(self).compacted_floor()); // [A14 H3] the store is untouched
                assert forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == old(self).log_view_over(b).take(e0 - 1) + ents_view(self.universe@, ents@) by {
                    let target = old(self).log_view_over(b).take(e0 - 1) + ents_view(self.universe@, ents@);
                    assert forall|k: int| #![trigger self.log_view_over(b)[k]] 0 <= k < self.spec_last_index() implies self.log_view_over(b)[k] == target[k] by {
                        let idx = k + 1;
                        if idx < e0 {
                            if idx >= off1 {
                                // kept prefix of the window (only reachable when ents start above the old offset)
                                assert(off1 == off0);
                                assert(self.unstable.entries@[idx - off1] == old(self).unstable.entries@[idx - off0]);
                            }
                            assert(self.spec_term_at(idx) == old(self).spec_term_at(idx));
                            assert(self.spec_data_at(idx) == old(self).spec_data_at(idx));
                            assert(self.spec_type_at(idx) == old(self).spec_type_at(idx));
                            assert(self.entry_view_at(b, idx) == old(self).entry_view_at(b, idx));
                        } else {
                            let j = idx - off1;
                            assert(j >= e0 - off1);
                            assert(self.unstable.entries@[j].term == ents@[idx - e0].term);
                            assert(self.unstable.entries@[j].data@ == ents@[idx - e0].data@);
                            assert(self.unstable.entries@[j].entry_type == ents@[idx - e0].entry_type);
                        }
                    }
                    assert(self.log_view_over(b) =~= target);
                }
            }
        }
        self.last_index()
    }

    /// Returns entries starting from a particular index and not exceeding a bytesize.
    pub fn entries(
        &self,
        idx: u64,
        max_size: impl Into<Option<u64>>,
        context: GetEntriesContext,
    ) -> (r: Result<Vec<Entry>>)
        requires self.wf(),
            idx <= self.spec_last_index() + 1, // [0b-0] the slice [idx, last] must be a range
        // [port, A2] entries [idx, last]: contiguous from `idx`, so every index is below u64::MAX
        ensures r is Ok ==> (r.unwrap().len() > 0 ==> idx + r.unwrap().len() <= self.spec_last_index() + 1)
            && self.spec_last_index() < u64::MAX
            && forall|i: int| 0 <= i < r.unwrap().len() ==> #[trigger] r.unwrap()@[i].index == idx + i
            && (forall|i: int| #![trigger r.unwrap()@[i]] 0 <= i < r.unwrap().len() ==>
                r.unwrap()@[i].term as int == self.spec_term_at(idx + i)
                && r.unwrap()@[i].data@ == self.spec_data_at(idx + i)
                && r.unwrap()@[i].entry_type == self.spec_type_at(idx + i)),
    {
        self.entries_opt(idx, max_size.into(), context)
    }

    /// [port, A3] `entries` with the size limit already resolved, so that the
    /// contract can speak about it: under the gate (`max_size_per_msg == 0`)
    /// at most one entry is returned, and an in-range read is served unless
    /// the store defers it.
    pub fn entries_opt(
        &self,
        idx: u64,
        max_size: Option<u64>,
        context: GetEntriesContext,
    ) -> (r: Result<Vec<Entry>>)
        requires self.wf(),
            idx <= self.spec_last_index() + 1, // [0b-0]
        ensures
            r is Ok ==> (r.unwrap().len() > 0 ==> idx + r.unwrap().len() <= self.spec_last_index() + 1),
            r is Ok ==> self.spec_last_index() < u64::MAX,
            r is Ok ==> forall|i: int| 0 <= i < r.unwrap().len() ==> #[trigger] r.unwrap()@[i].index == idx + i,
            r is Ok ==> forall|i: int| #![trigger r.unwrap()@[i]] 0 <= i < r.unwrap().len() ==>
                r.unwrap()@[i].term as int == self.spec_term_at(idx + i)
                && r.unwrap()@[i].data@ == self.spec_data_at(idx + i)
                && r.unwrap()@[i].entry_type == self.spec_type_at(idx + i),
            (r is Ok && max_size == Some(0u64) && idx >= 1) ==> r.unwrap().len() <= 1,
            // [A10] a read from inside the window is served unless the store defers it
            self.spec_first_index() <= idx ==>
                (r is Ok || r == Err::<Vec<Entry>, Error>(Error::Store(StorageError::LogTemporarilyUnavailable))),
            (r is Ok && idx <= self.spec_last_index()) ==> r.unwrap().len() >= 1,
            // [A10] a served read started inside the window (or past the end)
            r is Ok ==> (self.spec_first_index() <= idx || idx > self.spec_last_index()),
    {
        let last = self.last_index();
        if idx > last {
            let empty: Vec<Entry> = Vec::new();
            proof { assert(empty@.len() == 0); }
            return Ok(empty);
        }
        let r = self.slice_opt(idx, last + 1, max_size, context);
        proof {
            if r is Ok {
                assert forall|i: int| #![trigger r.unwrap()@[i]] 0 <= i < r.unwrap().len() implies
                    r.unwrap()@[i].term as int == self.spec_term_at(idx + i)
                    && r.unwrap()@[i].data@ == self.spec_data_at(idx + i)
                && r.unwrap()@[i].entry_type == self.spec_type_at(idx + i) by {
                    assert(r.unwrap()@[i].index == idx + i);
                }
            }
        }
        r
    }

}

} // verus!

// [port, A2] test-only helper: recursive without a measure and compares
// errors with `==`; outside the verified region.
impl<T: Storage> RaftLog<T> {
    /// Returns all the entries. Only used by tests.
    #[doc(hidden)]
    pub fn all_entries(&self) -> Vec<Entry> {
        let first_index = self.first_index();
        match self.entries(first_index, None, GetEntriesContext::empty(false)) {
            Err(e) => {
                // try again if there was a racing compaction
                if e == Error::Store(StorageError::Compacted) {
                    return self.all_entries();
                }
                fatal!(self.unstable.logger, "unexpected error: {:?}", e);
            }
            Ok(ents) => ents,
        }
    }

}

verus! {

impl<T: Storage> RaftLog<T> {
    /// Determines if the given (lastIndex,term) log is more up-to-date
    /// by comparing the index and term of the last entry in the existing logs.
    /// If the logs have last entry with different terms, then the log with the
    /// later term is more up-to-date. If the logs end with the same term, then
    /// whichever log has the larger last_index is more up-to-date. If the logs are
    /// the same, the given log is up-to-date.
    pub fn is_up_to_date(&self, last_index: u64, term: u64) -> (r: bool)
        requires self.wf(),
        // [port, A3] the spec's `candidate_log_ok` read on α
        ensures r == ({
            let my_last_term: int = if self.spec_last_index() == 0 { 0int } else { self.spec_term_at(self.spec_last_index()) };
            term as int > my_last_term || (term as int == my_last_term && last_index as int >= self.spec_last_index())
        }),
    {
        term > self.last_term() || (term == self.last_term() && last_index >= self.last_index())
    }

    /// Returns committed and persisted entries since max(`since_idx` + 1, first_index).
    pub fn next_entries_since(&self, since_idx: u64, max_size: Option<u64>) -> (r: Option<Vec<Entry>>)
        requires self.wf(), since_idx < u64::MAX,
            self.store.synchronous(), // [0b-0] raft-rs aborts if the store defers a committed read
        // [port, A2] committed entries only (so every index is below u64::MAX)
        ensures r is Some ==> forall|i: int| 0 <= i < r.unwrap().len() ==> #[trigger] r.unwrap()@[i].index <= self.committed,
            // [0b-0] and strictly after `since_idx` (`RawNode::gen_light_ready` asserts it)
            r is Some ==> forall|i: int| 0 <= i < r.unwrap().len() ==> #[trigger] r.unwrap()@[i].index > since_idx,
            // [A10] and applicable: at most `applied_index_upper_bound`
            r is Some ==> forall|i: int| 0 <= i < r.unwrap().len() ==> #[trigger] r.unwrap()@[i].index <= self.spec_apply_upper(),
            // [A26-1] a non-empty run of the log, contiguous, from the store's window on, with the log's contents
            r is Some ==> r.unwrap().len() >= 1,
            r is Some ==> forall|i: int| 0 <= i < r.unwrap().len() ==> #[trigger] r.unwrap()@[i].index == r.unwrap()@[0].index + i,
            r is Some ==> r.unwrap()@[0].index >= self.spec_first_index(),
            r is Some ==> forall|i: int| 0 <= i < r.unwrap().len() ==>
                (#[trigger] r.unwrap()@[i]).term as int == self.spec_term_at(r.unwrap()@[i].index as int)
                && r.unwrap()@[i].data@ == self.spec_data_at(r.unwrap()@[i].index as int)
                && r.unwrap()@[i].entry_type == self.spec_type_at(r.unwrap()@[i].index as int),
    {
        let offset = cmp::max(since_idx + 1, self.first_index());
        let high = self.applied_index_upper_bound() + 1;
        if high > offset {
            match self.slice(
                offset,
                high,
                max_size,
                GetEntriesContext(GetEntriesFor::GenReady),
            ) {
                Ok(vec) => return Some(vec),
                Err(e) => fatal!(self.unstable.logger, "{}", e),
            }
        }
        None
    }

    /// [A10] `applied_index_upper_bound`: the committed entries the node may apply (at
    /// most `max_apply_unpersisted_log_limit` beyond what is persisted).
    pub open spec fn spec_apply_upper(&self) -> int {
        let p = if self.persisted + self.max_apply_unpersisted_log_limit > u64::MAX { u64::MAX as int } else { self.persisted + self.max_apply_unpersisted_log_limit };
        if self.committed <= p { self.committed as int } else { p }
    }

    #[inline]
    fn applied_index_upper_bound(&self) -> (r: u64)
        requires self.wf(),
        ensures r <= self.committed, r as int == self.spec_apply_upper(),
    {
        // [port, T9] saturating: `persisted + limit` overflows for an absurd limit
        crate::ports::raftrs::shims::cmp::min(
            self.committed,
            self.persisted.saturating_add(self.max_apply_unpersisted_log_limit),
        )
    }

    /// Returns all the available entries for execution.
    /// If applied is smaller than the index of snapshot, it returns all committed
    /// entries after the index of snapshot.
    pub fn next_entries(&self, max_size: Option<u64>) -> Option<Vec<Entry>>
        requires self.wf(), self.store.synchronous(), // [0b-0]
    {
        self.next_entries_since(self.applied, max_size)
    }

    /// Returns whether there are committed and persisted entries since
    /// max(`since_idx` + 1, first_index).
    pub fn has_next_entries_since(&self, since_idx: u64) -> (r: bool)
        requires self.wf(), since_idx < u64::MAX,
        ensures r == (self.spec_apply_upper() + 1 > (if since_idx + 1 > self.spec_first_index() { since_idx + 1 } else { self.spec_first_index() })),
    {
        let offset = cmp::max(since_idx + 1, self.first_index());
        let high = self.applied_index_upper_bound() + 1;
        high > offset
    }

    /// Returns whether there are new entries.
    pub fn has_next_entries(&self) -> bool
        requires self.wf(),
    {
        self.has_next_entries_since(self.applied)
    }

    /// Returns the current snapshot
    /// [A10] The pending snapshot when there is one, else the store's. Either
    /// is a committed prefix of this log with that position's term and, as the
    /// ghost prefix, the log's entries up to it: what `LSendSnapshot` reads
    /// (`prepare_send_snapshot`). The store's hard state is one this node
    /// persisted (host contract B42): its commit lies between the store's
    /// snapshot and its end, below the unstable window and at most this node's.
    /// [A14 H3] `base`: the spec log the node's ghost log replays; the snapshot's ghost
    /// prefix is the view over it up to the snapshot's index (the store cannot give it:
    /// it holds no compacted entry).
    pub fn snapshot(&self, request_index: u64, to: u64, Ghost(base): Ghost<Seq<LLogEntry>>) -> (r: Result<Snapshot>)
        requires self.wf(),
            request_index == 0, // [A3] snapshot requests are gated (`pending_request_snapshot == INVALID_INDEX`)
            self.store.spec_snapshot_index() <= self.store.spec_hard_state().commit <= self.store.spec_last_index(),
            self.store.spec_hard_state().commit == self.store.spec_snapshot_index() || self.store.spec_first_index() <= self.store.spec_hard_state().commit, // [A13]
            self.store.spec_hard_state().commit < self.unstable.offset,
            self.store.spec_hard_state().commit <= self.committed,
        ensures
            r is Ok ==> {
                let s = r.unwrap();
                let index = s.spec_metadata().index as int;
                &&& s.prefix_ok()
                &&& index <= self.committed
                &&& index <= self.spec_last_index()
                &&& (index >= 1 ==> s.spec_metadata().term as int == self.spec_term_at(index))
                &&& s.prefix@ == self.log_view_over(base).take(index)
                &&& (if self.unstable.snapshot is Some {
                        let p = self.unstable.snapshot.unwrap();
                        &&& index == p.spec_metadata().index
                        &&& s.prefix == p.prefix
                        &&& (s.spec_metadata().conf_state is Some) == (p.spec_metadata().conf_state is Some)
                        &&& (p.spec_metadata().conf_state is Some ==>
                                s.spec_metadata().conf_state.unwrap().same_as(p.spec_metadata().conf_state.unwrap()))
                    } else {
                        &&& index == self.store.spec_hard_state().commit
                        &&& s.spec_metadata().conf_state is Some
                        &&& s.spec_metadata().conf_state.unwrap().same_as(self.store.spec_conf_state())
                    })
            },
            r is Err ==> r.unwrap_err() == Error::Store(StorageError::SnapshotTemporarilyUnavailable),
    {
        if let Some(snap) = self.unstable.snapshot.as_ref() {
            if snap.get_metadata().index >= request_index {
                let out = snap.clone();
                proof {
                    let index = out.spec_metadata().index as int;
                    let p = self.unstable.snapshot.unwrap();
                    assert(out.prefix@ == p.prefix@);
                    assert(index == p.spec_metadata().index);
                    assert(out.prefix_ok());
                    assert(index <= self.committed);
                    assert(index <= self.spec_last_index());
                    assert(index >= 1 ==> out.spec_metadata().term as int == self.spec_term_at(index));
                    assert forall|k: int| 0 <= k < index implies #[trigger] out.prefix@[k] == self.log_view_over(base).take(index)[k] by {
                        assert(k + 1 < self.unstable.offset);
                        assert(self.compacted_floor() == 0);
                    }
                    assert(out.prefix@ =~= self.log_view_over(base).take(index));
                }
                return Ok(out);
            }
        }
        // [A14 H3, port] the store's snapshot gets its ghost prefix here (`match` for the
        // ghost assignment; raft-rs returns the store's result as is)
        match self.store.snapshot(request_index, to) {
            Ok(snap) => {
                let mut snap = snap;
                let ghost index = snap.spec_metadata().index as int;
                snap.prefix = Ghost(self.log_view_over(base).take(index));
                proof {
                    assert(index == self.store.spec_hard_state().commit);
                    assert(index <= self.spec_last_index());
                    assert(snap.prefix@.len() == index);
                    if index >= 1 {
                        // the last position's term is the store's, held at its window or its snapshot's position
                        assert(snap.prefix@[index - 1] == self.entry_view_at(base, index));
                        assert(self.unstable.snapshot is None && index < self.unstable.offset);
                        if index <= self.compacted_floor() {
                            assert(index == self.store.spec_snapshot_index());
                        }
                        assert(snap.prefix@[index - 1].term == self.store.spec_entry_term(index));
                    }
                    assert(snap.prefix_ok());
                }
                Ok(snap)
            }
            Err(e) => Err(e),
        }
    }

    pub(crate) fn pending_snapshot(&self) -> (r: Option<&Snapshot>)
        ensures r.is_some() == self.unstable.snapshot.is_some(),
            r is Some ==> *r.unwrap() == self.unstable.snapshot.unwrap(),
    {
        self.unstable.snapshot.as_ref()
    }

    fn must_check_outofbounds(&self, low: u64, high: u64) -> (r: Option<Error>)
        requires self.wf(),
            // [0b-0] the two aborts (inverted range, past the end) are the caller's obligation;
            // a `low` below the first index is still answered with `Compacted`
            low <= high, high <= self.spec_last_index() + 1,
        ensures
            r is None ==> low <= high && self.spec_first_index() <= low && high <= self.spec_last_index() + 1,
            (low <= high && self.spec_first_index() <= low && high <= self.spec_last_index() + 1) ==> r is None,
    {
        if low > high {
            fatal!(self.unstable.logger, "invalid slice {} > {}", low, high)
        }
        let first_index = self.first_index();
        if low < first_index {
            return Some(Error::Store(StorageError::Compacted));
        }

        let length = self.last_index() + 1 - first_index;
        if low < first_index || high > first_index + length {
            fatal!(
                self.unstable.logger,
                "slice[{},{}] out of bound[{},{}]",
                low,
                high,
                first_index,
                self.last_index()
            )
        }
        None
    }

    /// Attempts to commit the index and term and returns whether it did.
    pub fn maybe_commit(&mut self, max_index: u64, term: u64) -> (r: bool)
        requires old(self).wf(),
            // [0b-0] a real term never matches past the end, so a match keeps `commit_to` in range
            term > 0,
        ensures
            self.wf(),
            r == (max_index > old(self).committed && old(self).spec_match_term(max_index as int, term as int)),
            *self == (RaftLog { committed: if r { max_index } else { old(self).committed }, ..*old(self) }),
    {
        // [port, T3] `a && b.is_ok_and(closure)` as nested ifs: the closure
        // becomes a match, and `term()` is only consulted when the first
        // conjunct holds, as the original's `&&` short-circuit does (it may
        // read the storage, and aborts on an unexpected storage error).
        if max_index > self.committed {
            proof { self.lemma_match_exact_from_commit(max_index as int); } // [A10]
            let term_matches = match self.term(max_index) { Ok(t) => t == term, Err(_) => false };
            if term_matches {
                debug!(
                    self.unstable.logger,
                    "committing index {index}",
                    index = max_index
                );
                proof { if max_index as int > self.spec_last_index() { assert(false); } } // [0b-0]
                self.commit_to(max_index);
                return true;
            }
        }
        false
    }

    /// Attempts to persist the index and term and returns whether it did.
    pub fn maybe_persist(&mut self, index: u64, term: u64) -> (r: bool)
        requires old(self).wf(),
        ensures self.wf(), r ==> index < u64::MAX && self.persisted == index,
            *self == (RaftLog { persisted: self.persisted, ..*old(self) }),
            r ==> index > old(self).persisted, !r ==> self.persisted == old(self).persisted, // [B45] the persisted index only grows
            // [port, A3] only positions below the unstable window persist, so inside the log
            r ==> index <= self.spec_last_index(),
            old(self).persisted < old(self).unstable.offset ==> self.persisted < self.unstable.offset, // [A10]
            // [B45, R2' (P3)] a raise checked the term: with no snapshot pending, the entry the view reads there
            // carries it; with one pending, the position sits below it, so at or below the commit index
            r && old(self).unstable.snapshot is None ==>
                forall|base: Seq<LLogEntry>| #[trigger] self.entry_view_at(base, index as int).term == term as int,
            r && old(self).unstable.snapshot is Some ==> index <= old(self).committed,
    {
        // It's possible that the term check can be passed but index is greater
        // than or equal to the first_update_index in some corner cases.
        // For example, there are 5 nodes, A B C D E.
        // 1. A is leader and it proposes some raft logs but only B receives these logs.
        // 2. B gets the Ready and the logs are persisted asynchronously.
        // 2. A crashes and C becomes leader after getting the vote from D and E.
        // 3. C proposes some raft logs and B receives these logs.
        // 4. C crashes and A restarts and becomes leader again after getting the vote from D and E.
        // 5. B receives the logs from A which are the same to the ones from step 1.
        // 6. The logs from Ready has been persisted on B so it calls on_persist_ready and comes to here.
        //
        // We solve this problem by not forwarding the persisted index. It's pretty intuitive
        // because the first_update_index means there are snapshot or some entries whose indexes
        // are greater than or equal to the first_update_index have not been persisted yet.
        let first_update_index = match &self.unstable.snapshot {
            Some(s) => s.get_metadata().index,
            None => self.unstable.offset,
        };
        // [port, T3] `a && b && c.is_ok_and(closure)` as nested ifs, keeping
        // the original's short-circuit: `store.term()` is only read when the
        // index is new and below the unstable window.
        if index > self.persisted && index < first_update_index {
            let stored_term_matches = match self.store.term(index) { Ok(t) => t == term, Err(_) => false };
            if stored_term_matches {
                proof {
                    // [B45, R2' (P3)] the store answered: inside its range, or at its snapshot's position
                    if self.unstable.snapshot is None {
                        assert(index >= 1);
                        assert(index <= self.store.spec_last_index());
                        assert(index >= self.store.spec_first_index() || index == self.store.spec_snapshot_index());
                        assert(self.store.spec_entry_term(index as int) == term as int);
                        assert forall|base: Seq<LLogEntry>| #[trigger] self.entry_view_at(base, index as int).term == term as int by {
                            if index as int <= self.compacted_floor() {
                                assert(index == self.store.spec_snapshot_index());
                            } else {
                                assert(self.spec_term_at(index as int) == self.store.spec_entry_term(index as int));
                            }
                        }
                    }
                }
                debug!(self.unstable.logger, "persisted index {}", index);
                self.persisted = index;
                return true;
            }
        }
        false
    }

    /// Attempts to persist the snapshot and returns whether it did.
    pub fn maybe_persist_snap(&mut self, index: u64) -> (r: bool)
        requires old(self).wf(),
            // [0b-0] raft-rs's contract (its two aborts): the persisted snapshot is committed
            // and sits below the unstable window
            index <= old(self).committed, index < old(self).unstable.offset,
        ensures self.wf(),
            // [A10] only the persisted position moves, and stays below the window
            *self == (RaftLog { persisted: self.persisted, ..*old(self) }),
            self.persisted == (if index > old(self).persisted { index } else { old(self).persisted }),
            old(self).persisted < old(self).unstable.offset ==> self.persisted < self.unstable.offset,
    {
        if index > self.persisted {
            // commit index should not be less than snapshot's index
            if index > self.committed {
                fatal!(
                    self.unstable.logger,
                    "snapshot's index {} > committed {}",
                    index,
                    self.committed,
                )
            }
            // All of the indexes of later entries must be greater than snapshot's index
            if index >= self.unstable.offset {
                fatal!(
                    self.unstable.logger,
                    "snapshot's index {} >= offset {}",
                    index,
                    self.unstable.offset,
                );
            }

            debug!(self.unstable.logger, "snapshot's persisted index {}", index);
            self.persisted = index;
            true
        } else {
            false
        }
    }

    // scan visits all log entries in the [lo, hi) range, returning them via the
    // given callback. The callback can be invoked multiple times, with consecutive
    // sub-ranges of the requested range. Returns up to page_size bytes worth of
    // entries at a time. May return more if a single entry size exceeds the limit.
    //
    // The entries in [lo, hi) must exist, otherwise scan() eventually returns an
    // error.
    //
    // If the callback returns false, scan terminates.
}

} // verus!

// [port, A2] `scan` takes an `FnMut` callback; the one verified caller
// (raft.rs) will spell the page loop out (T3). Outside the verified region.
impl<T: Storage> RaftLog<T> {
    pub(crate) fn scan<F>(
        &self,
        mut lo: u64,
        hi: u64,
        page_size: u64,
        context: GetEntriesContext,
        mut v: F,
    ) -> Result<()>
    where
        F: FnMut(Vec<Entry>) -> bool,
    {
        while lo < hi {
            let ents = self.slice(lo, hi, page_size, context)?;
            if ents.is_empty() {
                return Err(Error::Store(StorageError::Other(
                    format!("got 0 entries in [{lo}, {hi})").into(),
                )));
            }
            lo += ents.len() as u64;
            if !v(ents) {
                return Ok(());
            }
        }
        Ok(())
    }

}

verus! {

impl<T: Storage> RaftLog<T> {
    /// Grabs a slice of entries from the raft. Unlike a rust slice pointer, these are
    /// returned by value. The result is truncated to the max_size in bytes.
    pub fn slice(
        &self,
        low: u64,
        high: u64,
        max_size: impl Into<Option<u64>>,
        context: GetEntriesContext,
    ) -> (r: Result<Vec<Entry>>)
        requires self.wf(),
            // [0b-0] the range is inside the log (raft-rs aborts on an inverted or overlong slice)
            low <= high, high <= self.spec_last_index() + 1,
        // [port, A2] a prefix of [low, high), contiguous from `low` (feeds `prepare_send_entries`);
        // [port, A3] whose contents are α's
        ensures r is Ok ==> r.unwrap().len() <= high - low,
            r is Ok ==> forall|i: int| 0 <= i < r.unwrap().len() ==> #[trigger] r.unwrap()@[i].index == low + i,
            self.slice_contents_ok(low as int, r),
            // [0b-0] a synchronous store answers any range the log holds
            (self.store.synchronous() && self.spec_first_index() <= low) ==> r is Ok,
            (r is Ok && low < high) ==> r.unwrap().len() >= 1, // [0b-0] a non-empty range yields a page
    {
        self.slice_opt(low, high, max_size.into(), context)
    }

    /// [A9] The contents a slice hands back are the log's, position by position
    /// (one predicate for `slice` and `slice_opt`: the three-field clause does
    /// not transfer reliably by itself).
    pub open spec fn slice_contents_ok(&self, low: int, r: Result<Vec<Entry>>) -> bool {
        r is Ok ==> forall|i: int| #![trigger r.unwrap()@[i]] 0 <= i < r.unwrap().len() ==>
            r.unwrap()@[i].term as int == self.spec_term_at(low + i)
            && r.unwrap()@[i].data@ == self.spec_data_at(low + i)
            && r.unwrap()@[i].entry_type == self.spec_type_at(low + i)
    }

    /// [port, A3] `slice` with the size limit resolved (see `entries_opt`).
    pub fn slice_opt(
        &self,
        low: u64,
        high: u64,
        max_size: Option<u64>,
        context: GetEntriesContext,
    ) -> (r: Result<Vec<Entry>>)
        requires self.wf(),
            low <= high, high <= self.spec_last_index() + 1, // [0b-0]
        ensures r is Ok ==> r.unwrap().len() <= high - low
            && forall|i: int| 0 <= i < r.unwrap().len() ==> #[trigger] r.unwrap()@[i].index == low + i,
            self.slice_contents_ok(low as int, r),
            (r is Ok && max_size == Some(0u64) && low >= 1) ==> r.unwrap().len() <= 1,
            // [A10] a slice from inside the window is served unless the store defers it
            (self.spec_first_index() <= low <= high <= self.spec_last_index() + 1) ==>
                (r is Ok || r == Err::<Vec<Entry>, Error>(Error::Store(StorageError::LogTemporarilyUnavailable))),
            (r is Ok && low < high) ==> r.unwrap().len() >= 1,
            (self.store.synchronous() && self.spec_first_index() <= low) ==> r is Ok, // [0b-0]
            r is Ok ==> self.spec_first_index() <= low, // [A10] a served slice starts inside the window
    {
        if let Some(err) = self.must_check_outofbounds(low, high) {
            return Err(err);
        }

        let mut ents = vec![];
        if low == high {
            return Ok(ents);
        }

        if low < self.unstable.offset {
            let unstable_high = cmp::min(high, self.unstable.offset);
            match self.store.entries(low, unstable_high, max_size, context) {
                Err(e) => match e {
                    Error::Store(StorageError::Compacted)
                    | Error::Store(StorageError::LogTemporarilyUnavailable) => return Err(e),
                    Error::Store(StorageError::Unavailable) => fatal!(
                        self.unstable.logger,
                        "entries[{}:{}] is unavailable from storage",
                        low,
                        unstable_high,
                    ),
                    _ => fatal!(self.unstable.logger, "unexpected error: {:?}", e),
                },
                Ok(entries) => {
                    ents = entries;
                    if (ents.len() as u64) < unstable_high - low {
                        // [port, A3] the store applied the size limit; re-applying it
                        // is the identity for a store that follows `limit_size`'s rule
                        // and makes the one-entry bound checkable for any store
                        util::limit_size(&mut ents, max_size);
                        return Ok(ents);
                    }
                }
            }
        }

        if high > self.unstable.offset {
            let offset = self.unstable.offset;
            let unstable = self.unstable.slice(cmp::max(low, offset), high);
            let ghost n0 = ents@.len();
            let ghost lo2 = if low > offset { low } else { offset };
            ents.extend_from_slice(unstable);
            proof {
                // the stored prefix ends exactly where the unstable slice starts
                assert(lo2 == low + n0);
                assert forall|i: int| 0 <= i < ents@.len() implies #[trigger] ents@[i].index == low + i by {
                    if i >= n0 {
                        assert(vstd::pervasive::cloned::<Entry>(unstable@[i - n0], ents@[i]));
                        assert(unstable@[i - n0] == self.unstable.entries@[lo2 - offset + (i - n0)]);
                    }
                }
                {
                    // [A9] the contents (term, payload, type) position by position
                    assert forall|i: int| #![trigger ents@[i]] 0 <= i < ents@.len() implies
                        ents@[i].term as int == self.spec_term_at(low + i)
                        && ents@[i].data@ == self.spec_data_at(low + i)
                        && ents@[i].entry_type == self.spec_type_at(low + i) by {
                        if i >= n0 {
                            assert(vstd::pervasive::cloned::<Entry>(unstable@[i - n0], ents@[i]));
                            assert(unstable@[i - n0] == self.unstable.entries@[lo2 - offset + (i - n0)]);
                            assert(low + i >= offset);
                        } else {
                            assert(low + i < offset);
                        }
                    }
                }
            }
        }
        util::limit_size(&mut ents, max_size);
        Ok(ents)
    }

    /// Restores the current log from a snapshot.
    pub fn restore(&mut self, snapshot: Snapshot)
        requires
            old(self).wf(),
            snapshot.spec_metadata().index < u64::MAX,
            snapshot.spec_metadata().index == 0 ==> snapshot.spec_metadata().term == 0,
            snapshot.spec_metadata().index >= old(self).committed, // [0b-0] raft-rs asserts it
            snapshot.prefix_ok(), // [A10] the prefix the snapshot stands for
            snapshot.spec_metadata().index >= 1, // [A10] a real position (`Raft::restore` fast-forwards at 0)
        ensures self.wf(),
            // [A10] functional: the log becomes the snapshot's prefix, committed at its
            // end, the snapshot pending; persisted falls back to the old commit index
            self.store == old(self).store, self.applied == old(self).applied,
            self.universe == old(self).universe,
            self.max_apply_unpersisted_log_limit == old(self).max_apply_unpersisted_log_limit,
            self.committed == snapshot.spec_metadata().index,
            self.persisted == (if old(self).persisted > old(self).committed { old(self).committed } else { old(self).persisted }),
            self.unstable.snapshot == Some(snapshot),
            self.unstable.entries.len() == 0,
            self.unstable.offset == snapshot.spec_metadata().index + 1,
            self.spec_last_index() == snapshot.spec_metadata().index,
            self.spec_first_index() == snapshot.spec_metadata().index + 1,
            forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == snapshot.prefix@,
    {
        info!(
            self.unstable.logger,
            "log [{log}] starts to restore snapshot [index: {snapshot_index}, term: {snapshot_term}]",
            log = self.to_string(),
            snapshot_index = snapshot.get_metadata().index,
            snapshot_term = snapshot.get_metadata().term,
        );
        let index = snapshot.get_metadata().index;
        assert!(index >= self.committed, "{} < {}", index, self.committed);
        // If `persisted` is greater than `committed`, reset it to `committed`.
        // It's because only the persisted entries whose index are less than `committed` can be
        // considered the same as the data from snapshot.
        // Although there may be some persisted entries with greater index are also committed,
        // we can not judge them nor do we care about them because these entries can not be applied
        // thus the invariant which is `applied` <= min(`persisted`, `committed`) is satisfied.
        if self.persisted > self.committed {
            self.persisted = self.committed;
        }
        self.committed = index;
        self.unstable.restore(snapshot);
        proof {
            assert forall|b: Seq<LLogEntry>| #[trigger] self.log_view_over(b) == snapshot.prefix@ by {
                assert forall|k: int| #![trigger self.log_view_over(b)[k]] 0 <= k < self.spec_last_index()
                    implies self.log_view_over(b)[k] == snapshot.prefix@[k] by {
                    assert(k + 1 < self.unstable.offset);
                    assert(self.compacted_floor() == 0);
                }
                assert(self.log_view_over(b) =~= snapshot.prefix@);
            }
        }
    }

    /// Returns the committed index and its term.
    pub fn commit_info(&self) -> (r: (u64, u64))
        requires self.wf(), // [0b-0][A10] `term(committed)` is answered (`lemma_match_exact_from_commit`)
        ensures
            r.0 == self.committed,
            r.1 as int == (if self.committed == 0 { 0int } else { self.spec_term_at(self.committed as int) }),
    {
        proof { self.lemma_match_exact_from_commit(self.committed as int); }
        match self.term(self.committed) {
            Ok(t) => (self.committed, t),
            Err(e) => fatal!(
                self.unstable.logger,
                "last committed entry at {} is missing: {:?}",
                self.committed,
                e
            ),
        }
    }
}

} // verus!

#[cfg(test)]
mod test {
    use std::{
        cmp,
        panic::{self, AssertUnwindSafe},
    };

    use crate::ports::raftrs::config::Config;
    use crate::ports::raftrs::default_logger;
    use crate::ports::raftrs::eraftpb;
    use crate::ports::raftrs::errors::{Error, StorageError};
    use crate::ports::raftrs::protocompat::*;
    use crate::ports::raftrs::raft_log::{self, RaftLog};
    use crate::ports::raftrs::storage::{GetEntriesContext, MemStorage};
    use crate::ports::raftrs::NO_LIMIT;

    fn new_entry(index: u64, term: u64) -> eraftpb::Entry {
        let mut e = eraftpb::Entry::default();
        e.term = term;
        e.index = index;
        e
    }

    fn new_snapshot(meta_index: u64, meta_term: u64) -> eraftpb::Snapshot {
        let mut meta = eraftpb::SnapshotMetadata::default();
        meta.index = meta_index;
        meta.term = meta_term;
        let mut snapshot = eraftpb::Snapshot::default();
        snapshot.set_metadata(meta);
        snapshot
    }

    #[test]
    fn test_find_conflict() {
        let l = default_logger();
        let previous_ents = vec![new_entry(1, 1), new_entry(2, 2), new_entry(3, 3)];
        let tests = vec![
            // no conflict, empty ent
            (vec![], 0),
            (vec![], 0),
            // no conflict
            (vec![new_entry(1, 1), new_entry(2, 2), new_entry(3, 3)], 0),
            (vec![new_entry(2, 2), new_entry(3, 3)], 0),
            (vec![new_entry(3, 3)], 0),
            // no conflict, but has new entries
            (
                vec![
                    new_entry(1, 1),
                    new_entry(2, 2),
                    new_entry(3, 3),
                    new_entry(4, 4),
                    new_entry(5, 4),
                ],
                4,
            ),
            (
                vec![
                    new_entry(2, 2),
                    new_entry(3, 3),
                    new_entry(4, 4),
                    new_entry(5, 4),
                ],
                4,
            ),
            (vec![new_entry(3, 3), new_entry(4, 4), new_entry(5, 4)], 4),
            (vec![new_entry(4, 4), new_entry(5, 4)], 4),
            // conflicts with existing entries
            (vec![new_entry(1, 4), new_entry(2, 4)], 1),
            (vec![new_entry(2, 1), new_entry(3, 4), new_entry(4, 4)], 2),
            (
                vec![
                    new_entry(3, 1),
                    new_entry(4, 2),
                    new_entry(5, 4),
                    new_entry(6, 4),
                ],
                3,
            ),
        ];
        for (i, &(ref ents, wconflict)) in tests.iter().enumerate() {
            let store = MemStorage::new();
            let mut raft_log = RaftLog::new(store, l.clone(), &Config::default());
            raft_log.append(&previous_ents);
            let gconflict = raft_log.find_conflict(ents);
            if gconflict != wconflict {
                panic!("#{i}: conflict = {gconflict}, want {wconflict}")
            }
        }
    }

    #[test]
    fn test_is_up_to_date() {
        let previous_ents = vec![new_entry(1, 1), new_entry(2, 2), new_entry(3, 3)];
        let store = MemStorage::new();
        let mut raft_log = RaftLog::new(store, default_logger(), &Config::default());
        raft_log.append(&previous_ents);
        let tests = vec![
            // greater term, ignore lastIndex
            (raft_log.last_index() - 1, 4, true),
            (raft_log.last_index(), 4, true),
            (raft_log.last_index() + 1, 4, true),
            // smaller term, ignore lastIndex
            (raft_log.last_index() - 1, 2, false),
            (raft_log.last_index(), 2, false),
            (raft_log.last_index() + 1, 2, false),
            // equal term, lager lastIndex wins
            (raft_log.last_index() - 1, 3, false),
            (raft_log.last_index(), 3, true),
            (raft_log.last_index() + 1, 3, true),
        ];
        for (i, &(last_index, term, up_to_date)) in tests.iter().enumerate() {
            let g_up_to_date = raft_log.is_up_to_date(last_index, term);
            if g_up_to_date != up_to_date {
                panic!("#{i}: uptodate = {g_up_to_date}, want {up_to_date}");
            }
        }
    }

    #[test]
    fn test_append() {
        let l = default_logger();
        let previous_ents = vec![new_entry(1, 1), new_entry(2, 2)];
        let tests = [
            (vec![], 2, vec![new_entry(1, 1), new_entry(2, 2)], 3),
            (
                vec![new_entry(3, 2)],
                3,
                vec![new_entry(1, 1), new_entry(2, 2), new_entry(3, 2)],
                3,
            ),
            // conflicts with index 1
            (vec![new_entry(1, 2)], 1, vec![new_entry(1, 2)], 1),
            // conflicts with index 2
            (
                vec![new_entry(2, 3), new_entry(3, 3)],
                3,
                vec![new_entry(1, 1), new_entry(2, 3), new_entry(3, 3)],
                2,
            ),
        ];
        for (i, &(ref ents, windex, ref wents, wunstable)) in tests.iter().enumerate() {
            let store = MemStorage::new();
            store.wl().append(&previous_ents).expect("append failed");
            let mut raft_log = RaftLog::new(store, l.clone(), &Config::default());
            let index = raft_log.append(ents);
            if index != windex {
                panic!("#{i}: last_index = {index}, want {windex}");
            }
            match raft_log.entries(1, None, GetEntriesContext::empty(false)) {
                Err(e) => panic!("#{i}: unexpected error {e}"),
                Ok(ref g) if g != wents => panic!("#{}: logEnts = {:?}, want {:?}", i, &g, &wents),
                _ => {
                    let goff = raft_log.unstable.offset;
                    if goff != wunstable {
                        panic!("#{i}: unstable = {goff}, want {wunstable}");
                    }
                }
            }
        }
    }

    #[test]
    fn test_compaction_side_effects() {
        let last_index = 1000u64;
        let unstable_index = 750u64;
        let last_term = last_index;
        let storage = MemStorage::new();
        for i in 1..=unstable_index {
            storage
                .wl()
                .append(&[new_entry(i, i)])
                .expect("append failed");
        }
        let mut raft_log = RaftLog::new(storage, default_logger(), &Config::default());
        for i in unstable_index..last_index {
            raft_log.append(&[new_entry(i + 1, i + 1)]);
        }
        assert!(
            raft_log.maybe_commit(last_index, last_term),
            "maybe_commit return false"
        );

        let offset = 500u64;
        raft_log.store.wl().compact(offset).expect("compact failed");

        assert_eq!(last_index, raft_log.last_index());

        for j in offset..=raft_log.last_index() {
            assert_eq!(j, raft_log.term(j).expect(""));
            if !raft_log.match_term(j, j) {
                panic!("match_term({j}) = false, want true");
            }
        }

        {
            let unstable_ents = raft_log.unstable_entries();
            assert_eq!(last_index - unstable_index, unstable_ents.len() as u64);
            assert_eq!(unstable_index + 1, unstable_ents[0].index);
        }

        let mut prev = raft_log.last_index();
        raft_log.append(&[new_entry(prev + 1, prev + 1)]);
        assert_eq!(prev + 1, raft_log.last_index());

        prev = raft_log.last_index();
        let ents = raft_log
            .entries(prev, None, GetEntriesContext::empty(false))
            .expect("unexpected error");
        assert_eq!(1, ents.len());
    }

    #[test]
    fn test_term_with_unstable_snapshot() {
        let storagesnapi = 10064;
        let unstablesnapi = storagesnapi + 5;
        let store = MemStorage::new();
        store
            .wl()
            .apply_snapshot(new_snapshot(storagesnapi, 1))
            .expect("apply failed.");
        let mut raft_log = RaftLog::new(store, default_logger(), &Config::default());
        raft_log.restore(new_snapshot(unstablesnapi, 1));
        assert_eq!(raft_log.committed, unstablesnapi);
        assert_eq!(raft_log.persisted, storagesnapi);

        let tests = [
            // cannot get term from storage
            (storagesnapi, 0),
            // cannot get term from the gap between storage ents and unstable snapshot
            (storagesnapi + 1, 0),
            (unstablesnapi - 1, 0),
            // get term from unstable snapshot index
            (unstablesnapi, 1),
        ];

        for (i, &(index, w)) in tests.iter().enumerate() {
            let term = raft_log.term(index).expect("");
            if term != w {
                panic!("#{i}: at = {term}, want {w}");
            }
        }
    }

    #[test]
    fn test_term() {
        let offset = 100u64;
        let num = 100u64;

        let store = MemStorage::new();
        store
            .wl()
            .apply_snapshot(new_snapshot(offset, 1))
            .expect("apply failed.");
        let mut raft_log = RaftLog::new(store, default_logger(), &Config::default());
        for i in 1..num {
            raft_log.append(&[new_entry(offset + i, i)]);
        }

        let tests = [
            (offset - 1, 0),
            (offset, 1),
            (offset + num / 2, num / 2),
            (offset + num - 1, num - 1),
            (offset + num, 0),
        ];

        for (i, &(index, w)) in tests.iter().enumerate() {
            let term = raft_log.term(index).expect("");
            if term != w {
                panic!("#{i}: at = {term}, want {w}");
            }
        }
    }

    #[test]
    fn test_log_restore() {
        let (index, term) = (1000u64, 1000u64);
        let store = MemStorage::new();
        store
            .wl()
            .apply_snapshot(new_snapshot(index, term))
            .expect("apply failed.");
        let entries = vec![new_entry(index + 1, term), new_entry(index + 2, term + 1)];
        store.wl().append(&entries).expect("");
        let raft_log = RaftLog::new(store, default_logger(), &Config::default());

        assert_eq!(raft_log.all_entries(), entries);
        assert_eq!(index + 1, raft_log.first_index());
        assert_eq!(index, raft_log.committed);
        assert_eq!(index + 2, raft_log.persisted);
        assert_eq!(index + 3, raft_log.unstable.offset);

        assert_eq!(term, raft_log.term(index).unwrap());
        assert_eq!(term, raft_log.term(index + 1).unwrap());
        assert_eq!(term + 1, raft_log.term(index + 2).unwrap());
    }

    #[test]
    fn test_maybe_persist_with_snap() {
        let l = default_logger();
        let (snap_index, snap_term) = (5u64, 2u64);
        // persisted_index, persisted_term, new_entries, wpersisted
        let tests = vec![
            (snap_index + 1, snap_term, vec![], snap_index),
            (snap_index, snap_term, vec![], snap_index),
            (snap_index - 1, snap_term, vec![], snap_index),
            (snap_index + 1, snap_term + 1, vec![], snap_index),
            (snap_index, snap_term + 1, vec![], snap_index),
            (snap_index - 1, snap_term + 1, vec![], snap_index),
            (
                snap_index + 1,
                snap_term,
                vec![new_entry(snap_index + 1, snap_term)],
                snap_index + 1,
            ),
            (
                snap_index,
                snap_term,
                vec![new_entry(snap_index + 1, snap_term)],
                snap_index,
            ),
            (
                snap_index - 1,
                snap_term,
                vec![new_entry(snap_index + 1, snap_term)],
                snap_index,
            ),
            (
                snap_index + 1,
                snap_term + 1,
                vec![new_entry(snap_index + 1, snap_term)],
                snap_index,
            ),
            (
                snap_index,
                snap_term + 1,
                vec![new_entry(snap_index + 1, snap_term)],
                snap_index,
            ),
            (
                snap_index - 1,
                snap_term + 1,
                vec![new_entry(snap_index + 1, snap_term)],
                snap_index,
            ),
        ];

        for (i, &(stablei, stablet, ref new_ents, wpersist)) in tests.iter().enumerate() {
            let store = MemStorage::new();
            store
                .wl()
                .apply_snapshot(new_snapshot(snap_index, snap_term))
                .expect("");
            let mut raft_log = RaftLog::new(store, l.clone(), &Config::default());
            assert_eq!(raft_log.persisted, snap_index);
            raft_log.append(new_ents);
            let unstable = raft_log.unstable_entries().to_vec();
            if let Some(e) = unstable.last() {
                raft_log.stable_entries(e.get_index(), e.get_term());
                raft_log.mut_store().wl().append(&unstable).expect("");
            }
            let is_changed = raft_log.persisted != wpersist;
            assert_eq!(raft_log.maybe_persist(stablei, stablet), is_changed);
            if raft_log.persisted != wpersist {
                panic!(
                    "#{}: persisted = {}, want {}",
                    i, raft_log.persisted, wpersist
                );
            }
        }

        let mut raft_log = RaftLog::new(MemStorage::new(), default_logger(), &Config::default());
        raft_log.restore(new_snapshot(100, 1));
        assert_eq!(raft_log.unstable.offset, 101);
        raft_log.append(&[new_entry(101, 1)]);
        assert_eq!(raft_log.term(101), Ok(1));
        // 101 == offset, should not forward persisted
        assert!(!raft_log.maybe_persist(101, 1));
        raft_log.append(&[new_entry(102, 1)]);
        assert_eq!(raft_log.term(102), Ok(1));
        // 102 > offset, should not forward persisted
        assert!(!raft_log.maybe_persist(102, 1));
    }

    // TestUnstableEnts ensures unstableEntries returns the unstable part of the
    // entries correctly.
    #[test]
    fn test_unstable_ents() {
        let l = default_logger();
        let previous_ents = vec![new_entry(1, 1), new_entry(2, 2)];
        let tests = [(3, vec![]), (1, previous_ents.clone())];

        for (i, &(unstable, ref wents)) in tests.iter().enumerate() {
            // append stable entries to storage
            let store = MemStorage::new();
            store
                .wl()
                .append(&previous_ents[..(unstable - 1)])
                .expect("");

            // append unstable entries to raftlog
            let mut raft_log = RaftLog::new(store, l.clone(), &Config::default());
            raft_log.append(&previous_ents[(unstable - 1)..]);

            let ents = raft_log.unstable_entries().to_vec();
            if let Some(e) = ents.last() {
                raft_log.stable_entries(e.get_index(), e.get_term());
            }
            if &ents != wents {
                panic!("#{i}: unstableEnts = {ents:?}, want {wents:?}");
            }
            let w = previous_ents[previous_ents.len() - 1].index + 1;
            let g = raft_log.unstable.offset;
            if g != w {
                panic!("#{i}: unstable = {g}, want {w}");
            }
        }
    }

    #[test]
    fn test_has_next_ents_and_next_ents() {
        let l = default_logger();
        let ents = [
            new_entry(4, 1),
            new_entry(5, 1),
            new_entry(6, 1),
            new_entry(7, 1),
        ];
        // applied, persisted, committed, expect_entries
        let tests = vec![
            (0, 3, 3, None),
            (0, 3, 4, None),
            (0, 4, 6, Some(&ents[..1])),
            (0, 6, 4, Some(&ents[..1])),
            (0, 5, 5, Some(&ents[..2])),
            (0, 5, 7, Some(&ents[..2])),
            (0, 7, 5, Some(&ents[..2])),
            (3, 4, 3, None),
            (3, 5, 5, Some(&ents[..2])),
            (3, 6, 7, Some(&ents[..3])),
            (3, 7, 6, Some(&ents[..3])),
            (4, 5, 5, Some(&ents[1..2])),
            (4, 5, 7, Some(&ents[1..2])),
            (4, 7, 5, Some(&ents[1..2])),
            (4, 7, 7, Some(&ents[1..4])),
            (5, 5, 5, None),
            (5, 7, 7, Some(&ents[2..4])),
            (7, 7, 7, None),
        ];
        for (i, &(applied, persisted, committed, ref expect_entries)) in tests.iter().enumerate() {
            let store = MemStorage::new();
            store.wl().apply_snapshot(new_snapshot(3, 1)).expect("");
            let mut raft_log = RaftLog::new(store, l.clone(), &Config::default());
            raft_log.append(&ents);
            let unstable = raft_log.unstable_entries().to_vec();
            if let Some(e) = unstable.last() {
                raft_log.stable_entries(e.get_index(), e.get_term());
                raft_log.mut_store().wl().append(&unstable).expect("");
            }
            raft_log.maybe_persist(persisted, 1);
            assert_eq!(
                persisted, raft_log.persisted,
                "#{}: persisted = {}, want {}",
                i, raft_log.persisted, persisted
            );
            raft_log.maybe_commit(committed, 1);
            assert_eq!(
                committed, raft_log.committed,
                "#{}: committed = {}, want {}",
                i, raft_log.committed, committed
            );
            #[allow(deprecated)]
            raft_log.applied_to(applied);

            let expect_has_next = expect_entries.is_some();
            let actual_has_next = raft_log.has_next_entries();
            if actual_has_next != expect_has_next {
                panic!("#{i}: hasNext = {actual_has_next}, want {expect_has_next}");
            }

            let next_entries = raft_log.next_entries(None);
            if next_entries != expect_entries.map(|n| n.to_vec()) {
                panic!("#{i}: next_entries = {next_entries:?}, want {expect_entries:?}");
            }
        }

        let ents = [
            new_entry(4, 1),
            new_entry(5, 1),
            new_entry(6, 1),
            new_entry(7, 1),
            new_entry(8, 1),
            new_entry(9, 1),
            new_entry(10, 1),
        ];
        const UNLIMITED: u64 = u32::MAX as u64;
        let tests = vec![
            (0, 3, 3, 0, None),
            (0, 3, 4, 0, None),
            (0, 3, 4, UNLIMITED, Some(&ents[..1])),
            (0, 4, 6, 0, Some(&ents[..1])),
            (0, 4, 6, 2, Some(&ents[..3])),
            (0, 4, 6, 6, Some(&ents[..3])),
            (0, 4, 10, 0, Some(&ents[..1])),
            (0, 4, 10, 2, Some(&ents[..3])),
            (0, 4, 10, 6, Some(&ents)),
            (0, 4, 10, 7, Some(&ents)),
            (0, 6, 4, 0, Some(&ents[..1])),
            (0, 6, 4, UNLIMITED, Some(&ents[..1])),
            (0, 5, 5, 0, Some(&ents[..2])),
            (3, 4, 3, UNLIMITED, None),
            (3, 5, 5, UNLIMITED, Some(&ents[..2])),
            (3, 6, 7, UNLIMITED, Some(&ents[..4])),
            (3, 7, 6, UNLIMITED, Some(&ents[..3])),
            (4, 5, 5, UNLIMITED, Some(&ents[1..2])),
            (4, 5, 5, UNLIMITED, Some(&ents[1..2])),
            (4, 5, 7, UNLIMITED, Some(&ents[1..4])),
            (4, 5, 9, UNLIMITED, Some(&ents[1..6])),
            (4, 5, 10, UNLIMITED, Some(&ents[1..])),
            (4, 7, 5, UNLIMITED, Some(&ents[1..2])),
            (4, 7, 7, 0, Some(&ents[1..4])),
            (5, 5, 5, 0, None),
            (5, 7, 7, UNLIMITED, Some(&ents[2..4])),
            (7, 7, 7, UNLIMITED, None),
            // test applied can be bigger than `persisted + limit`(when limit is changed)
            (8, 6, 8, 0, None),
        ];
        for (i, &(applied, persisted, committed, limit, ref expect_entries)) in
            tests.iter().enumerate()
        {
            let store = MemStorage::new();
            store.wl().apply_snapshot(new_snapshot(3, 1)).expect("");
            let mut raft_log = RaftLog::new(store, l.clone(), &Config::default());
            raft_log.max_apply_unpersisted_log_limit = limit;
            raft_log.append(&ents);
            let unstable = raft_log.unstable_entries().to_vec();
            if let Some(e) = unstable.last() {
                raft_log.stable_entries(e.get_index(), e.get_term());
                raft_log.mut_store().wl().append(&unstable).expect("");
            }
            raft_log.maybe_persist(persisted, 1);
            assert_eq!(
                persisted, raft_log.persisted,
                "#{}: persisted = {}, want {}",
                i, raft_log.persisted, persisted
            );
            raft_log.maybe_commit(committed, 1);
            assert_eq!(
                committed, raft_log.committed,
                "#{}: committed = {}, want {}",
                i, raft_log.committed, committed
            );
            #[allow(deprecated)]
            raft_log.applied_to(applied);

            let expect_has_next = expect_entries.is_some();
            let actual_has_next = raft_log.has_next_entries();
            if actual_has_next != expect_has_next {
                panic!("#{i}: hasNext = {actual_has_next}, want {expect_has_next}");
            }

            let next_entries = raft_log.next_entries(None);
            if next_entries != expect_entries.map(|n| n.to_vec()) {
                panic!("#{i}: next_entries = {next_entries:?}, want {expect_entries:?}");
            }
        }
    }

    #[test]
    fn test_slice() {
        let (offset, num) = (100u64, 100u64);
        let (last, half) = (offset + num, offset + num / 2);
        let halfe = new_entry(half, half);

        let halfe_size = u64::from(halfe.compute_size());

        let store = MemStorage::new();
        store
            .wl()
            .apply_snapshot(new_snapshot(offset, 0))
            .expect("");
        for i in 1..(num / 2) {
            store
                .wl()
                .append(&[new_entry(offset + i, offset + i)])
                .expect("");
        }
        let mut raft_log = RaftLog::new(store, default_logger(), &Config::default());
        for i in (num / 2)..num {
            raft_log.append(&[new_entry(offset + i, offset + i)]);
        }

        let tests = vec![
            // test no limit
            (offset - 1, offset + 1, raft_log::NO_LIMIT, vec![], false),
            (offset, offset + 1, raft_log::NO_LIMIT, vec![], false),
            (
                half - 1,
                half + 1,
                raft_log::NO_LIMIT,
                vec![new_entry(half - 1, half - 1), new_entry(half, half)],
                false,
            ),
            (
                half,
                half + 1,
                raft_log::NO_LIMIT,
                vec![new_entry(half, half)],
                false,
            ),
            (
                last - 1,
                last,
                raft_log::NO_LIMIT,
                vec![new_entry(last - 1, last - 1)],
                false,
            ),
            (last, last + 1, raft_log::NO_LIMIT, vec![], true),
            // test limit
            (
                half - 1,
                half + 1,
                0,
                vec![new_entry(half - 1, half - 1)],
                false,
            ),
            (
                half - 1,
                half + 1,
                halfe_size + 1,
                vec![new_entry(half - 1, half - 1)],
                false,
            ),
            (
                half - 2,
                half + 1,
                halfe_size + 1,
                vec![new_entry(half - 2, half - 2)],
                false,
            ),
            (
                half - 1,
                half + 1,
                halfe_size * 2,
                vec![new_entry(half - 1, half - 1), new_entry(half, half)],
                false,
            ),
            (
                half - 1,
                half + 2,
                halfe_size * 3,
                vec![
                    new_entry(half - 1, half - 1),
                    new_entry(half, half),
                    new_entry(half + 1, half + 1),
                ],
                false,
            ),
            (
                half,
                half + 2,
                halfe_size,
                vec![new_entry(half, half)],
                false,
            ),
            (
                half,
                half + 2,
                halfe_size * 2,
                vec![new_entry(half, half), new_entry(half + 1, half + 1)],
                false,
            ),
        ];

        for (i, &(from, to, limit, ref w, wpanic)) in tests.iter().enumerate() {
            let res = panic::catch_unwind(AssertUnwindSafe(|| {
                raft_log.slice(from, to, Some(limit), GetEntriesContext::empty(false))
            }));
            if res.is_err() ^ wpanic {
                panic!("#{}: panic = {}, want {}: {:?}", i, true, false, res);
            }
            if res.is_err() {
                continue;
            }
            let slice_res = res.unwrap();
            if from <= offset && slice_res != Err(Error::Store(StorageError::Compacted)) {
                let err = slice_res.err();
                panic!("#{}: err = {:?}, want {}", i, err, StorageError::Compacted);
            }
            if from > offset && slice_res.is_err() {
                panic!("#{}: unexpected error {}", i, slice_res.unwrap_err());
            }
            if let Ok(ref g) = slice_res {
                if g != w {
                    panic!("#{i}: from {from} to {to} = {g:?}, want {w:?}");
                }
            }
        }
    }

    fn ents_size(ents: &[eraftpb::Entry]) -> u64 {
        let mut size = 0;
        for ent in ents {
            size += ent.compute_size() as u64;
        }
        size
    }

    #[test]
    fn test_scan() {
        let offset = 47;
        let num = 20;
        let last = offset + num;
        let half = offset + num / 2;
        let entries = |from, to| {
            let mut ents = vec![];
            for i in from..to {
                ents.push(new_entry(i, i));
            }
            ents
        };
        let entry_size = ents_size(&entries(half, half + 1));

        let store = MemStorage::new();
        store.wl().apply_snapshot(new_snapshot(offset, 0)).unwrap();
        store.wl().append(&entries(offset + 1, half)).unwrap();
        let mut raft_log = RaftLog::new(store, default_logger(), &Config::default());
        raft_log.append(&entries(half, last));

        // Test that scan() returns the same entries as slice(), on all inputs.
        for page_size in [0, 1, 10, 100, entry_size, entry_size + 1] {
            for lo in offset + 1..last {
                for hi in lo..=last {
                    let mut got = vec![];
                    raft_log
                        .scan(lo, hi, page_size, GetEntriesContext::empty(false), |e| {
                            assert!(
                                e.len() == 1 || ents_size(&e) < page_size,
                                "{} {} {}",
                                e.len(),
                                ents_size(&e),
                                page_size
                            );
                            got.extend(e);
                            true
                        })
                        .unwrap();
                    let want = raft_log
                        .slice(lo, hi, NO_LIMIT, GetEntriesContext::empty(false))
                        .unwrap();
                    assert_eq!(
                        got, want,
                        "scan() and slice() mismatch on [{lo}, {hi}) @ {page_size}"
                    );
                }
            }
        }

        // Test that the callback early return.
        let mut iters = 0;
        raft_log
            .scan(offset + 1, half, 0, GetEntriesContext::empty(false), |_| {
                iters += 1;
                if iters == 2 {
                    return false;
                }
                true
            })
            .unwrap();
        assert_eq!(iters, 2);

        // Test that we max out the limit, and not just always return a single entry.
        // NB: this test works only because the requested range length is even.
        raft_log
            .scan(
                offset + 1,
                offset + 11,
                entry_size * 2,
                GetEntriesContext::empty(false),
                |e| {
                    assert_eq!(e.len(), 2);
                    assert_eq!(entry_size * 2, ents_size(&e));
                    true
                },
            )
            .unwrap();
    }

    /// `test_log_maybe_append` ensures:
    /// If the given (index, term) matches with the existing log:
    ///     1. If an existing entry conflicts with a new one (same index
    ///     but different terms), delete the existing entry and all that
    ///     follow it and decrease the persisted
    ///     2. Append any new entries not already in the log
    /// If the given (index, term) does not match with the existing log:
    ///     return false
    #[test]
    fn test_log_maybe_append() {
        let l = default_logger();
        let previous_ents = vec![new_entry(1, 1), new_entry(2, 2), new_entry(3, 3)];
        let (last_index, last_term, commit, persist) = (3u64, 3u64, 1u64, 3u64);

        let tests = vec![
            // not match: term is different
            (
                last_term - 1,
                last_index,
                last_index,
                vec![new_entry(last_index + 1, 4)],
                None,
                commit,
                persist,
                false,
            ),
            // not match: index out of bound
            (
                last_term,
                last_index + 1,
                last_index,
                vec![new_entry(last_index + 2, 4)],
                None,
                commit,
                persist,
                false,
            ),
            // match with the last existing entry
            (
                last_term,
                last_index,
                last_index,
                vec![],
                Some(last_index),
                last_index,
                persist,
                false,
            ),
            // do not increase commit higher than lastnewi
            (
                last_term,
                last_index,
                last_index + 1,
                vec![],
                Some(last_index),
                last_index,
                persist,
                false,
            ),
            // commit up to the commit in the message
            (
                last_term,
                last_index,
                last_index - 1,
                vec![],
                Some(last_index),
                last_index - 1,
                persist,
                false,
            ),
            // commit do not decrease
            (
                last_term,
                last_index,
                0,
                vec![],
                Some(last_index),
                commit,
                persist,
                false,
            ),
            // commit do not decrease
            (0, 0, last_index, vec![], Some(0), commit, persist, false),
            (
                last_term,
                last_index,
                last_index,
                vec![new_entry(last_index + 1, 4)],
                Some(last_index + 1),
                last_index,
                persist,
                false,
            ),
            (
                last_term,
                last_index,
                last_index + 1,
                vec![new_entry(last_index + 1, 4)],
                Some(last_index + 1),
                last_index + 1,
                persist,
                false,
            ),
            // do not increase commit higher than lastnewi
            (
                last_term,
                last_index,
                last_index + 2,
                vec![new_entry(last_index + 1, 4)],
                Some(last_index + 1),
                last_index + 1,
                persist,
                false,
            ),
            (
                last_term,
                last_index,
                last_index + 2,
                vec![new_entry(last_index + 1, 4), new_entry(last_index + 2, 4)],
                Some(last_index + 2),
                last_index + 2,
                persist,
                false,
            ),
            // match with the the entry in the middle
            (
                last_term - 1,
                last_index - 1,
                last_index,
                vec![new_entry(last_index, 4)],
                Some(last_index),
                last_index,
                cmp::min(last_index - 1, persist),
                false,
            ),
            (
                last_term - 2,
                last_index - 2,
                last_index,
                vec![new_entry(last_index - 1, 4)],
                Some(last_index - 1),
                last_index - 1,
                cmp::min(last_index - 2, persist),
                false,
            ),
            // conflict with existing committed entry
            (
                last_term - 3,
                last_index - 3,
                last_index,
                vec![new_entry(last_index - 2, 4)],
                Some(last_index - 2),
                last_index - 2,
                cmp::min(last_index - 3, persist),
                true,
            ),
            (
                last_term - 2,
                last_index - 2,
                last_index,
                vec![new_entry(last_index - 1, 4), new_entry(last_index, 4)],
                Some(last_index),
                last_index,
                cmp::min(last_index - 2, persist),
                false,
            ),
            (
                last_term - 2,
                last_index - 2,
                last_index + 2,
                vec![
                    new_entry(last_index - 1, last_term - 1),
                    new_entry(last_index, 4),
                    new_entry(last_index + 1, 4),
                ],
                Some(last_index + 1),
                last_index + 1,
                cmp::min(last_index - 1, persist),
                false,
            ),
        ];

        for (i, &(log_term, index, committed, ref ents, wlasti, wcommit, wpersist, wpanic)) in
            tests.iter().enumerate()
        {
            let store = MemStorage::new();
            let mut raft_log = RaftLog::new(store, l.clone(), &Config::default());
            raft_log.append(&previous_ents);
            raft_log.committed = commit;
            raft_log.persisted = persist;
            let res = panic::catch_unwind(AssertUnwindSafe(|| {
                raft_log
                    .maybe_append(index, log_term, committed, ents)
                    .map(|(_, last_idx)| last_idx)
            }));
            if res.is_err() ^ wpanic {
                panic!("#{}: panic = {}, want {}", i, res.is_err(), wpanic);
            }
            if res.is_err() {
                continue;
            }
            let glasti = res.unwrap();
            let gcommitted = raft_log.committed;
            let gpersisted = raft_log.persisted;
            if glasti != wlasti {
                panic!("#{i}: lastindex = {glasti:?}, want {wlasti:?}");
            }
            if gcommitted != wcommit {
                panic!("#{i}: committed = {gcommitted}, want {wcommit}");
            }
            if gpersisted != wpersist {
                panic!("#{i}: persisted = {gpersisted}, want {wpersist}");
            }
            let ents_len = ents.len() as u64;
            if glasti.is_some() && ents_len != 0 {
                let (from, to) = (
                    raft_log.last_index() - ents_len + 1,
                    raft_log.last_index() + 1,
                );
                let gents = raft_log
                    .slice(from, to, None, GetEntriesContext::empty(false))
                    .expect("");
                if &gents != ents {
                    panic!("#{i}: appended entries = {gents:?}, want {ents:?}");
                }
            }
        }
    }

    #[test]
    fn test_commit_to() {
        let l = default_logger();
        let previous_ents = vec![new_entry(1, 1), new_entry(2, 2), new_entry(3, 3)];
        let previous_commit = 2u64;
        let tests = [
            (3, 3, false),
            (1, 2, false), // never decrease
            (4, 0, true),  // commit out of range -> panic
        ];
        for (i, &(commit, wcommit, wpanic)) in tests.iter().enumerate() {
            let store = MemStorage::new();
            let mut raft_log = RaftLog::new(store, l.clone(), &Config::default());
            raft_log.append(&previous_ents);
            raft_log.committed = previous_commit;
            let has_panic =
                panic::catch_unwind(AssertUnwindSafe(|| raft_log.commit_to(commit))).is_err();
            if has_panic ^ wpanic {
                panic!("#{i}: panic = {has_panic}, want {wpanic}")
            }
            if !has_panic && raft_log.committed != wcommit {
                let actual_committed = raft_log.committed;
                panic!("#{i}: committed = {actual_committed}, want {wcommit}");
            }
        }
    }

    // TestCompaction ensures that the number of log entries is correct after compactions.
    #[test]
    fn test_compaction() {
        let l = default_logger();
        let tests = [
            // out of upper bound
            (1000, vec![1001u64], vec![0usize], true),
            (
                1000,
                vec![300, 500, 800, 900],
                vec![700, 500, 200, 100],
                false,
            ),
            // out of lower bound
            (1000, vec![300, 299], vec![700, 700], false),
        ];

        for (i, &(index, ref compact, ref wleft, should_panic)) in tests.iter().enumerate() {
            let store = MemStorage::new();
            for i in 1u64..index {
                store.wl().append(&[new_entry(i, 0)]).expect("");
            }
            let mut raft_log = RaftLog::new(store, l.clone(), &Config::default());
            raft_log.maybe_commit(index - 1, 0);
            let committed = raft_log.committed;
            #[allow(deprecated)]
            raft_log.applied_to(committed);

            for (j, idx) in compact.iter().enumerate() {
                let res =
                    panic::catch_unwind(AssertUnwindSafe(|| raft_log.store.wl().compact(*idx)));
                if !(should_panic ^ res.is_ok()) {
                    panic!("#{i}: should_panic: {should_panic}, but got: {res:?}");
                }
                if !should_panic {
                    let l = raft_log.all_entries().len();
                    if l != wleft[j] {
                        panic!("#{}.{} len = {}, want {}", i, j, l, wleft[j]);
                    }
                }
            }
        }
    }

    #[test]
    fn test_is_outofbounds() {
        let (offset, num) = (100u64, 100u64);
        let store = MemStorage::new();
        store
            .wl()
            .apply_snapshot(new_snapshot(offset, 0))
            .expect("");
        let mut raft_log = RaftLog::new(store, default_logger(), &Config::default());
        for i in 1u64..=num {
            raft_log.append(&[new_entry(i + offset, 0)]);
        }
        let first = offset + 1;
        let tests = [
            (first - 2, first + 1, false, true),
            (first - 1, first + 1, false, true),
            (first, first, false, false),
            (first + num / 2, first + num / 2, false, false),
            (first + num - 1, first + num - 1, false, false),
            (first + num, first + num, false, false),
            (first + num, first + num + 1, true, false),
            (first + num + 1, first + num + 1, true, false),
        ];

        for (i, &(lo, hi, wpanic, w_err_compacted)) in tests.iter().enumerate() {
            let res =
                panic::catch_unwind(AssertUnwindSafe(|| raft_log.must_check_outofbounds(lo, hi)));
            if res.is_err() ^ wpanic {
                panic!(
                    "#{}: panic = {}, want {}: {:?}",
                    i,
                    res.is_err(),
                    wpanic,
                    res
                );
            }
            if res.is_err() {
                continue;
            }
            let check_res = res.unwrap();
            if w_err_compacted && check_res != Some(Error::Store(StorageError::Compacted)) {
                panic!(
                    "#{}: err = {:?}, want {}",
                    i,
                    check_res,
                    StorageError::Compacted
                );
            }
            if !w_err_compacted && check_res.is_some() {
                panic!("#{i}: unexpected err {check_res:?}")
            }
        }
    }

    #[test]
    fn test_restore_snap() {
        let store = MemStorage::new();
        store.wl().apply_snapshot(new_snapshot(100, 1)).expect("");
        let mut raft_log = RaftLog::new(store, default_logger(), &Config::default());
        assert_eq!(raft_log.committed, 100);
        assert_eq!(raft_log.persisted, 100);
        raft_log.restore(new_snapshot(200, 1));
        assert_eq!(raft_log.committed, 200);
        assert_eq!(raft_log.persisted, 100);

        for i in 201..210 {
            raft_log.append(&[new_entry(i, 1)]);
        }
        raft_log
            .mut_store()
            .wl()
            .apply_snapshot(new_snapshot(200, 1))
            .expect("");
        raft_log.stable_snap(200);
        let unstable = raft_log.unstable_entries().to_vec();
        raft_log.stable_entries(209, 1);
        raft_log.mut_store().wl().append(&unstable).expect("");
        raft_log.maybe_persist(209, 1);
        assert_eq!(raft_log.persisted, 209);

        raft_log.restore(new_snapshot(205, 1));
        assert_eq!(raft_log.committed, 205);
        // persisted should reset to previous commit index(200)
        assert_eq!(raft_log.persisted, 200);

        // use smaller commit index, should panic
        assert!(
            panic::catch_unwind(AssertUnwindSafe(|| raft_log.restore(new_snapshot(204, 1))))
                .is_err()
        );
    }
}

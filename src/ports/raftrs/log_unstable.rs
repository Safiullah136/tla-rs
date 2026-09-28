//! Port of raft-rs `src/log_unstable.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

//! A representation of not-yet-committed log entries and state.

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

use crate::ports::raftrs::eraftpb::{Entry, Snapshot};
use crate::ports::raftrs::util::entry_approximate_size;
use crate::ports::raftrs::shims::slog::Logger;
use vstd::prelude::*;

verus! {

const SHRINK_KEEP_CAPACITY: usize = 64;
const SHRINK_EMPTY_CAPACITY_THRESHOLD: usize = 256;
const SHRINK_RATIO: usize = 2;
const SHRINK_RESERVED_SIZE_RATIO: usize = 2;

/// Unstable contains "unstable" log entries and snapshot state that has
/// not yet been written to Storage.
///
/// The `unstable.entries[i]` has raft log position `i+unstable.offset`.
/// Note that `unstable.offset` may be less than the highest log
/// position in storage; this means that the next write to storage
/// might need to truncate the log before persisting unstable.entries.
#[derive(Debug)]
pub struct Unstable {
    /// The incoming unstable snapshot, if any.
    pub snapshot: Option<Snapshot>,

    /// All entries that have not yet been written to storage.
    pub entries: Vec<Entry>,

    /// The size of entries.
    pub entries_size: usize,

    /// The offset from the vector index.
    pub offset: u64,

    /// The tag to use when logging.
    pub logger: Logger,
}

impl Unstable {
    /// [port, A2] The unstable entries are the contiguous run starting at
    /// `offset`, with room for the `+ 1` steps raft-rs takes on the last
    /// index and on the snapshot index.
    pub open spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.entries.len() ==> #[trigger] self.entries[i].index == self.offset + i
        &&& self.offset + self.entries.len() <= u64::MAX
        &&& self.snapshot is Some ==> self.snapshot.unwrap().spec_metadata().index < u64::MAX
        // raft-rs keeps the unstable log right after its pending snapshot
        &&& self.snapshot is Some ==> self.offset == self.snapshot.unwrap().spec_metadata().index + 1
        // log indices start at 1; the dummy position 0 carries term 0
        &&& self.offset >= 1
        &&& self.snapshot is Some && self.snapshot.unwrap().spec_metadata().index == 0
                ==> self.snapshot.unwrap().spec_metadata().term == 0
        // [A10] a pending snapshot carries the log prefix it stands for (the ghost
        // its sender attached): the entries at 1..=index, the last with its term
        &&& self.snapshot is Some ==> self.snapshot.unwrap().prefix_ok()
    }

    /// Creates a new log of unstable entries.
    pub fn new(offset: u64, logger: Logger) -> (out: Unstable)
        requires offset >= 1,
        ensures out.wf(), out.offset == offset, out.entries.len() == 0, out.snapshot is None,
    {
        Unstable {
            offset,
            snapshot: None,
            entries: vec![],
            entries_size: 0,
            logger,
        }
    }

    /// Returns the index of the first possible entry in entries
    /// if it has a snapshot.
    pub fn maybe_first_index(&self) -> (r: Option<u64>)
        requires self.wf(),
        ensures r == (if self.snapshot is Some { Some((self.snapshot.unwrap().spec_metadata().index + 1) as u64) } else { None::<u64> }),
    {
        // [port, T3] `Option::map(closure)` as a match
        match self.snapshot.as_ref() {
            Some(snap) => Some(snap.get_metadata().index + 1),
            None => None,
        }
    }

    /// Returns the last index if it has at least one unstable entry or snapshot.
    pub fn maybe_last_index(&self) -> (r: Option<u64>)
        requires self.wf(),
        ensures r == (if self.entries.len() > 0 { Some((self.offset + self.entries.len() - 1) as u64) }
                      else if self.snapshot is Some { Some(self.snapshot.unwrap().spec_metadata().index) }
                      else { None::<u64> }),
    {
        match self.entries.len() {
            // [port, T3] `Option::map(closure)` as a match
            0 => match self.snapshot.as_ref() { Some(snap) => Some(snap.get_metadata().index), None => None },
            len => Some(self.offset + len as u64 - 1),
        }
    }

    /// Returns the term of the entry at index idx, if there is any.
    pub fn maybe_term(&self, idx: u64) -> (r: Option<u64>)
        requires self.wf(),
        ensures
            idx == 0 && r is Some ==> r.unwrap() == 0,
            // [port, A3] the unstable window answers for its own entries and nothing beyond it
            self.offset <= idx < self.offset + self.entries.len() ==> r == Some(self.entries@[idx - self.offset].term),
            idx >= self.offset + self.entries.len() ==> r is None,
            self.snapshot is None && idx < self.offset ==> r is None,
            // [A10] below the window a pending snapshot answers for its own position only
            self.snapshot is Some && idx < self.offset ==>
                r == (if idx == self.snapshot.unwrap().spec_metadata().index { Some(self.snapshot.unwrap().spec_metadata().term) } else { None::<u64> }),
    {
        if idx < self.offset {
            let snapshot = self.snapshot.as_ref()?;
            let meta = snapshot.get_metadata();
            if idx == meta.index {
                Some(meta.term)
            } else {
                None
            }
        } else {
            // [port, T3] `Option::and_then(closure)` as a match
            match self.maybe_last_index() {
                Some(last) => {
                    if idx > last {
                        return None;
                    }
                    Some(self.entries[(idx - self.offset) as usize].term)
                }
                None => None,
            }
        }
    }

    /// Release the backing buffer of `entries` to further reduce memory usage.
    ///
    /// This is only suitable when the raft group is idle and unlikely to
    /// propose new entries soon. Frequent release and reallocation of the
    /// buffer can hurt performance.
    pub fn release_entry_buffer(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        if self.entries.is_empty() && self.entries.capacity() > 0 {
            self.entries = vec![];
        }
    }

    /// Try to shrink the capacity of `entries` when the entry count drops
    /// to reduce memory usage.
    fn maybe_shrink_entries(&mut self)
        ensures
            self.entries@ == old(self).entries@, self.offset == old(self).offset,
            self.snapshot == old(self).snapshot, self.entries_size == old(self).entries_size,
    {
        let len = self.entries.len();
        let cap = self.entries.capacity();
        if cap <= SHRINK_EMPTY_CAPACITY_THRESHOLD {
            return;
        }

        // [port, T9] allocation heuristics: the products saturate (Verus demands
        // overflow freedom; unreachable in practice), `max` spelled out
        let t = if len > usize::MAX / SHRINK_RESERVED_SIZE_RATIO { usize::MAX } else { len * SHRINK_RESERVED_SIZE_RATIO };
        let target = if t > SHRINK_KEEP_CAPACITY { t } else { SHRINK_KEEP_CAPACITY };
        let target2 = if target > usize::MAX / SHRINK_RATIO { usize::MAX } else { target * SHRINK_RATIO };
        if cap >= target2 {
            self.entries.shrink_to(target);
        }
    }

    /// Clears the unstable entries and moves the stable offset up to the
    /// last index, if there is any.
    pub fn stable_entries(&mut self, index: u64, term: u64)
        requires old(self).wf(),
            // [0b-0] raft-rs's contract (the three aborts below): the snapshot was stabled
            // first, and (index, term) is the window's last entry
            old(self).snapshot is None,
            old(self).entries.len() > 0,
            old(self).entries@.last().index == index,
            old(self).entries@.last().term == term,
        ensures
            self.wf(), self.offset >= old(self).offset, self.snapshot == old(self).snapshot,
            // [port, A3] the window is emptied and moves past the entries it held
            self.entries@.len() == 0,
            self.offset == old(self).offset + old(self).entries.len(),
    {
        // The snapshot must be stabled before entries
        assert!(self.snapshot.is_none());
        if let Some(entry) = self.entries.last() {
            if entry.get_index() != index || entry.get_term() != term {
                fatal!(
                    self.logger,
                    "the last one of unstable.slice has different index {} and term {}, expect {} {}",
                    entry.get_index(),
                    entry.get_term(),
                    index,
                    term
                );
            }
            self.offset = entry.get_index() + 1;
            self.entries.clear();
            self.entries_size = 0;
            self.maybe_shrink_entries();
        } else {
            fatal!(
                self.logger,
                "unstable.slice is empty, expect its last one's index and term are {} and {}",
                index,
                term
            );
        }
    }

    /// Clears the unstable snapshot.
    pub fn stable_snap(&mut self, index: u64)
        requires old(self).wf(),
            // [0b-0] raft-rs's contract: a pending snapshot at exactly this index
            old(self).snapshot is Some,
            old(self).snapshot.unwrap().spec_metadata().index == index,
        ensures self.wf(), self.offset == old(self).offset, self.snapshot is None, self.entries == old(self).entries,
    {
        if let Some(snap) = &self.snapshot {
            if snap.get_metadata().index != index {
                fatal!(
                    self.logger,
                    "unstable.snap has different index {}, expect {}",
                    snap.get_metadata().index,
                    index
                );
            }
            self.snapshot = None;
        } else {
            fatal!(
                self.logger,
                "unstable.snap is none, expect a snapshot with index {}",
                index
            );
        }
    }

    /// From a given snapshot, restores the snapshot to self, but doesn't unpack.
    pub fn restore(&mut self, snap: Snapshot)
        requires
            old(self).wf(),
            snap.spec_metadata().index < u64::MAX,
            snap.spec_metadata().index == 0 ==> snap.spec_metadata().term == 0,
            snap.prefix_ok(), // [A10]
        ensures self.wf(), self.offset == snap.spec_metadata().index + 1, self.snapshot == Some(snap),
            self.entries.len() == 0,
    {
        self.entries.clear();
        self.entries_size = 0;
        self.maybe_shrink_entries();
        self.offset = snap.get_metadata().index + 1;
        self.snapshot = Some(snap);
    }

    /// Append entries to unstable, truncate local block first if overlapped.
    ///
    /// # Panics
    ///
    /// Panics if truncate logs to the entry before snapshot
    pub fn truncate_and_append(&mut self, ents: &[Entry])
        requires
            old(self).wf(),
            ents@.len() > 0,
            forall|i: int| 0 <= i < ents@.len() ==> #[trigger] ents@[i].index == ents@[0].index + i,
            ents@[0].index + ents@.len() <= u64::MAX,
            ents@[0].index >= 1,
            // with a pending snapshot nothing lands below it (RaftLog checks `after < committed`)
            old(self).snapshot is Some ==> ents@[0].index >= old(self).offset,
            // [0b-0] ents start inside or right after the window (the bounds check aborts otherwise)
            ents@[0].index <= old(self).offset + old(self).entries.len(),
        ensures
            self.wf(),
            self.snapshot == old(self).snapshot,
            self.offset == (if ents@[0].index <= old(self).offset { ents@[0].index } else { old(self).offset }),
            self.entries.len() > 0,
            // [port, A3] functional: the kept prefix (entries below `ents[0].index`), then `ents`;
            // ents start inside or right after the old window (the bounds check aborts otherwise)
            ents@[0].index <= old(self).offset + old(self).entries.len(),
            self.entries@.len() == (ents@[0].index - self.offset) + ents@.len(),
            forall|j: int| 0 <= j < ents@[0].index - self.offset ==> #[trigger] self.entries@[j] == old(self).entries@[j],
            forall|j: int| ents@[0].index - self.offset <= j < self.entries@.len() ==>
                #[trigger] self.entries@[j].term == ents@[j - (ents@[0].index - self.offset)].term
                && self.entries@[j].data@ == ents@[j - (ents@[0].index - self.offset)].data@
                && self.entries@[j].entry_type == ents@[j - (ents@[0].index - self.offset)].entry_type
                && self.entries@[j].index == ents@[j - (ents@[0].index - self.offset)].index,
    {
        let after = ents[0].index;
        if after == self.offset + self.entries.len() as u64 {
            // after is the next index in the self.entries, append directly
        } else if after <= self.offset {
            // The log is being truncated to before our current offset
            // portion, so set the offset and replace the entries
            self.offset = after;
            self.entries.clear();
            self.entries_size = 0;
            self.maybe_shrink_entries();
        } else {
            // truncate to after and copy to self.entries then append
            let off = self.offset;
            self.must_check_outofbounds(off, after);
            // [port, T3] `for e in &self.entries[k..]` (RangeFrom) as an index loop;
            // [port, T9] `entries_size` bookkeeping saturates (see entry_approximate_size)
            let mut k = (after - off) as usize;
            while k < self.entries.len()
                invariant k <= self.entries.len(), self.entries == old(self).entries, self.offset == old(self).offset, self.snapshot == old(self).snapshot,
                decreases self.entries.len() - k,
            {
                self.entries_size = self.entries_size.saturating_sub(entry_approximate_size(&self.entries[k]));
                k += 1;
            }
            self.entries.truncate((after - off) as usize);
            self.maybe_shrink_entries();
        }
        let ghost pre = self.entries@;
        proof {
            // in every branch the kept prefix is a prefix of the old entries
            assert(pre.len() == after - self.offset);
            assert forall|j: int| 0 <= j < pre.len() implies #[trigger] pre[j] == old(self).entries@[j] by {}
        }
        self.entries.extend_from_slice(ents);
        proof {
            assert forall|j: int| pre.len() <= j < self.entries@.len() implies
                #[trigger] self.entries@[j].term == ents@[j - pre.len()].term
                && self.entries@[j].data@ == ents@[j - pre.len()].data@
                && self.entries@[j].entry_type == ents@[j - pre.len()].entry_type
                && self.entries@[j].index == ents@[j - pre.len()].index by {
                assert(vstd::pervasive::cloned::<Entry>(ents@[j - pre.len()], self.entries@[j]));
            }
            // kept prefix (contiguous from offset) followed by clones of `ents`
            // (contiguous from `after == offset + prefix.len()`)
            assert(self.entries@.len() == pre.len() + ents@.len());
            assert(ents@[0].index == self.offset + pre.len());
            assert forall|i: int| 0 <= i < self.entries@.len()
                implies #[trigger] self.entries@[i].index == self.offset + i by {
                if i < pre.len() {
                    assert(self.entries@[i] == pre[i]);
                } else {
                    assert(vstd::pervasive::cloned::<Entry>(ents@[i - pre.len()], self.entries@[i]));
                    assert(self.entries@[i].index == ents@[i - pre.len()].index);
                }
            }
        }
        // [port, T3] `ents.iter().map(entry_approximate_size).sum()` as a loop
        let mut total: usize = 0;
        let mut j: usize = 0;
        while j < ents.len()
            invariant j <= ents.len(),
            decreases ents.len() - j,
        {
            total = total.saturating_add(entry_approximate_size(&ents[j]));
            j += 1;
        }
        self.entries_size = self.entries_size.saturating_add(total);
    }

    /// Returns a slice of entries between the high and low.
    ///
    /// # Panics
    ///
    /// Panics if the `lo` or `hi` are out of bounds.
    /// Panics if `lo > hi`.
    pub fn slice(&self, lo: u64, hi: u64) -> (out: &[Entry])
        requires self.wf(), lo <= hi, self.offset <= lo, hi <= self.offset + self.entries.len(),
        ensures
            out@ == self.entries@.subrange(lo - self.offset, hi - self.offset),
            self.offset <= lo, lo <= hi, hi <= self.offset + self.entries.len(),
    {
        self.must_check_outofbounds(lo, hi);
        let l = lo as usize;
        let h = hi as usize;
        let off = self.offset as usize;
        &self.entries[l - off..h - off]
    }

    /// Asserts the `hi` and `lo` values against each other and against the
    /// entries themselves.
    pub fn must_check_outofbounds(&self, lo: u64, hi: u64)
        requires self.wf(),
            // [0b-0] the check's two aborts are the caller's obligation
            lo <= hi, self.offset <= lo, hi <= self.offset + self.entries.len(),
        ensures lo <= hi, self.offset <= lo, hi <= self.offset + self.entries.len(),
    {
        if lo > hi {
            fatal!(self.logger, "invalid unstable.slice {} > {}", lo, hi)
        }
        let upper = self.offset + self.entries.len() as u64;
        if lo < self.offset || hi > upper {
            fatal!(
                self.logger,
                "unstable.slice[{}, {}] out of bound[{}, {}]",
                lo,
                hi,
                self.offset,
                upper
            )
        }
    }
}

} // verus!

#[cfg(test)]
mod test {
    use crate::ports::raftrs::eraftpb::{Entry, Snapshot, SnapshotMetadata};
    use crate::ports::raftrs::log_unstable::{
        Unstable, SHRINK_EMPTY_CAPACITY_THRESHOLD, SHRINK_KEEP_CAPACITY, SHRINK_RATIO,
        SHRINK_RESERVED_SIZE_RATIO,
    };
    use crate::ports::raftrs::util::entry_approximate_size;

    fn new_entry(index: u64, term: u64) -> Entry {
        let mut e = Entry::default();
        e.term = term;
        e.index = index;
        e
    }

    fn new_snapshot(index: u64, term: u64) -> Snapshot {
        let mut snap = Snapshot::default();
        let mut meta = SnapshotMetadata::default();
        meta.index = index;
        meta.term = term;
        snap.set_metadata(meta);
        snap
    }

    #[test]
    fn test_maybe_first_index() {
        // entry, offset, snap, wok, windex,
        let tests = vec![
            // no snapshot
            (Some(new_entry(5, 1)), 5, None, false, 0),
            (None, 0, None, false, 0),
            // has snapshot
            (Some(new_entry(5, 1)), 5, Some(new_snapshot(4, 1)), true, 5),
            (None, 5, Some(new_snapshot(4, 1)), true, 5),
        ];

        for (e, offset, snapshot, wok, windex) in tests {
            let mut entries_size = 0;
            let mut entries = vec![];
            if let Some(entry) = e {
                entries_size = entry_approximate_size(&entry);
                entries = vec![entry];
            }
            let u = Unstable {
                entries,
                entries_size,
                offset,
                snapshot,
                logger: crate::ports::raftrs::default_logger(),
            };
            let index = u.maybe_first_index();
            match index {
                None => assert!(!wok),
                Some(index) => assert_eq!(index, windex),
            }
        }
    }

    #[test]
    fn test_maybe_last_index() {
        // entry, offset, snap, wok, windex,
        let tests = vec![
            (Some(new_entry(5, 1)), 5, None, true, 5),
            (Some(new_entry(5, 1)), 5, Some(new_snapshot(4, 1)), true, 5),
            // last in snapshot
            (None, 5, Some(new_snapshot(4, 1)), true, 4),
            // empty unstable
            (None, 0, None, false, 0),
        ];

        for (e, offset, snapshot, wok, windex) in tests {
            let mut entries_size = 0;
            let mut entries = vec![];
            if let Some(entry) = e {
                entries_size = entry_approximate_size(&entry);
                entries = vec![entry];
            }
            let u = Unstable {
                entries,
                entries_size,
                offset,
                snapshot,
                logger: crate::ports::raftrs::default_logger(),
            };
            let index = u.maybe_last_index();
            match index {
                None => assert!(!wok),
                Some(index) => assert_eq!(index, windex),
            }
        }
    }

    #[test]
    fn test_maybe_term() {
        // entry, offset, snap, index, wok, wterm
        let tests = vec![
            // term from entries
            (Some(new_entry(5, 1)), 5, None, 5, true, 1),
            (Some(new_entry(5, 1)), 5, None, 6, false, 0),
            (Some(new_entry(5, 1)), 5, None, 4, false, 0),
            (
                Some(new_entry(5, 1)),
                5,
                Some(new_snapshot(4, 1)),
                5,
                true,
                1,
            ),
            (
                Some(new_entry(5, 1)),
                5,
                Some(new_snapshot(4, 1)),
                6,
                false,
                0,
            ),
            // term from snapshot
            (
                Some(new_entry(5, 1)),
                5,
                Some(new_snapshot(4, 1)),
                4,
                true,
                1,
            ),
            (
                Some(new_entry(5, 1)),
                5,
                Some(new_snapshot(4, 1)),
                3,
                false,
                0,
            ),
            (None, 5, Some(new_snapshot(4, 1)), 5, false, 0),
            (None, 5, Some(new_snapshot(4, 1)), 4, true, 1),
            (None, 0, None, 5, false, 0),
        ];

        for (e, offset, snapshot, index, wok, wterm) in tests {
            let mut entries_size = 0;
            let mut entries = vec![];
            if let Some(entry) = e {
                entries_size = entry_approximate_size(&entry);
                entries = vec![entry];
            }
            let u = Unstable {
                entries,
                entries_size,
                offset,
                snapshot,
                logger: crate::ports::raftrs::default_logger(),
            };
            let term = u.maybe_term(index);
            match term {
                None => assert!(!wok),
                Some(term) => assert_eq!(term, wterm),
            }
        }
    }

    #[test]
    fn test_restore() {
        let mut u = Unstable {
            entries: vec![new_entry(5, 1)],
            entries_size: entry_approximate_size(&new_entry(5, 1)),
            offset: 5,
            snapshot: Some(new_snapshot(4, 1)),
            logger: crate::ports::raftrs::default_logger(),
        };

        let s = new_snapshot(6, 2);
        u.restore(s.clone());

        assert_eq!(u.offset, s.get_metadata().index + 1);
        assert!(u.entries.is_empty());
        assert_eq!(u.entries_size, 0);
        assert_eq!(u.snapshot.unwrap(), s);
    }

    #[test]
    fn test_stable_snapshot_and_entries() {
        let ents = vec![new_entry(5, 1), new_entry(5, 2), new_entry(6, 3)];
        let entries_size = ents.iter().map(entry_approximate_size).sum::<usize>();
        let mut u = Unstable {
            entries: ents.clone(),
            entries_size,
            offset: 5,
            snapshot: Some(new_snapshot(4, 1)),
            logger: crate::ports::raftrs::default_logger(),
        };
        assert_eq!(ents, u.entries);
        u.stable_snap(4);
        u.stable_entries(6, 3);
        assert!(u.entries.is_empty());
        assert_eq!(u.entries_size, 0);
        assert_eq!(u.offset, 7);
    }

    #[test]
    fn test_truncate_and_append() {
        // entries, offset, snap, to_append, woffset, wentries
        let tests = vec![
            // replace to the end
            (
                vec![new_entry(5, 1)],
                5,
                None,
                vec![new_entry(6, 1), new_entry(7, 1)],
                5,
                vec![new_entry(5, 1), new_entry(6, 1), new_entry(7, 1)],
            ),
            // replace to unstable entries
            (
                vec![new_entry(5, 1)],
                5,
                None,
                vec![new_entry(5, 2), new_entry(6, 2)],
                5,
                vec![new_entry(5, 2), new_entry(6, 2)],
            ),
            (
                vec![new_entry(5, 1)],
                5,
                None,
                vec![new_entry(4, 2), new_entry(5, 2), new_entry(6, 2)],
                4,
                vec![new_entry(4, 2), new_entry(5, 2), new_entry(6, 2)],
            ),
            // truncate existing entries and append
            (
                vec![new_entry(5, 1), new_entry(6, 1), new_entry(7, 1)],
                5,
                None,
                vec![new_entry(6, 2)],
                5,
                vec![new_entry(5, 1), new_entry(6, 2)],
            ),
            (
                vec![new_entry(5, 1), new_entry(6, 1), new_entry(7, 1)],
                5,
                None,
                vec![new_entry(7, 2), new_entry(8, 2)],
                5,
                vec![
                    new_entry(5, 1),
                    new_entry(6, 1),
                    new_entry(7, 2),
                    new_entry(8, 2),
                ],
            ),
        ];

        for (entries, offset, snapshot, to_append, woffset, wentries) in tests {
            let entries_size = entries.iter().map(entry_approximate_size).sum::<usize>();
            let mut u = Unstable {
                entries,
                entries_size,
                offset,
                snapshot,
                logger: crate::ports::raftrs::default_logger(),
            };
            u.truncate_and_append(&to_append);
            assert_eq!(u.offset, woffset);
            assert_eq!(u.entries, wentries);
            let entries_size = wentries.iter().map(entry_approximate_size).sum::<usize>();
            assert_eq!(u.entries_size, entries_size);
        }
    }

    #[test]
    fn test_maybe_shrink_entries() {
        let mut entries = Vec::with_capacity(SHRINK_EMPTY_CAPACITY_THRESHOLD + 1);
        entries.resize_with(SHRINK_EMPTY_CAPACITY_THRESHOLD + 1, || new_entry(5, 1));
        let entries_size = entries.iter().map(entry_approximate_size).sum::<usize>();
        let mut u = Unstable {
            entries,
            entries_size,
            offset: 5,
            snapshot: None,
            logger: crate::ports::raftrs::default_logger(),
        };

        let grown_capacity = u.entries.capacity();
        assert!(grown_capacity > SHRINK_EMPTY_CAPACITY_THRESHOLD);

        let last = u.entries.last().cloned().unwrap();
        u.stable_entries(last.index, last.term);
        assert!(u.entries.is_empty());
        assert_eq!(u.entries.capacity(), SHRINK_KEEP_CAPACITY);

        u.entries = (0..grown_capacity)
            .map(|i| new_entry(i as u64 + 5, 1))
            .collect::<Vec<_>>();
        u.entries_size = u.entries.iter().map(entry_approximate_size).sum::<usize>();
        let shrunk_len = u.entries.len() / (SHRINK_RATIO * SHRINK_RESERVED_SIZE_RATIO);
        u.entries.truncate(shrunk_len);
        u.entries_size = u.entries.iter().map(entry_approximate_size).sum::<usize>();
        u.maybe_shrink_entries();
        assert!(
            u.entries.capacity()
                <= (shrunk_len * SHRINK_RESERVED_SIZE_RATIO).max(SHRINK_KEEP_CAPACITY)
                    * SHRINK_RATIO
        );
    }
}

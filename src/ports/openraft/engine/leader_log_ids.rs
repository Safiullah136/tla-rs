//! Port of openraft `openraft/src/engine/leader_log_ids.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;

use crate::ports::openraft::LogId;
use crate::ports::openraft::engine::leader_log_ids_iter::LeaderLogIdsIter;
use crate::ports::openraft::log_id::ref_log_id::RefLogId;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// A non-empty range of log IDs belonging to a Leader.
///
/// This struct represents a contiguous range of log IDs that share the same
/// committed leader ID. It provides efficient access to the first and last
/// log IDs, and can be iterated over to produce all log IDs in the range.
///
/// The range is `[first, last]` (both inclusive).
/// This struct always represents a non-empty range; use `Option<LeaderLogIds>`
/// when an empty range is needed.
#[derive(Debug, Copy, PartialEq, Eq)]
pub struct LeaderLogIds<CLID>
where CLID: RaftCommittedLeaderId
{
    pub committed_leader_id: CLID,

    /// First index (inclusive).
    pub first: u64,

    /// Last index (inclusive).
    pub last: u64,
}

#[verifier::external]
impl<CLID> fmt::Display for LeaderLogIds<CLID>
where CLID: RaftCommittedLeaderId
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:[{}, {}]", self.committed_leader_id, self.first, self.last)
    }
}

impl<CLID> LeaderLogIds<CLID>
where CLID: RaftCommittedLeaderId
{
    /// Create a new log ID range `[first, last]`.
    pub(crate) fn new(committed_leader_id: CLID, first: u64, last: u64) -> (r: Self)
        requires first <= last,
        ensures r.committed_leader_id == committed_leader_id, r.first == first, r.last == last,
    {
        crate::ports::openraft::shims::verus_glue::debug_assert!(first <= last, "first {} must be <= last {}", first, last);
        Self {
            committed_leader_id,
            first,
            last,
        }
    }

    pub(crate) fn new_single(log_id: LogId<CLID>) -> (r: Self)
        ensures r.committed_leader_id == log_id.leader_id, r.first == log_id.index, r.last == log_id.index,
    {
        let index = log_id.index();
        Self {
            committed_leader_id: *log_id.committed_leader_id(),
            first: index,
            last: index,
        }
    }

    /// Returns the first log ID in the range.
    #[allow(dead_code)]
    pub(crate) fn first_log_id(&self) -> (r: LogId<CLID>)
        ensures r.leader_id == self.committed_leader_id, r.index == self.first,
    {
        LogId::<CLID>::new(self.committed_leader_id, self.first)
    }

    /// Returns a reference to the first log ID in the range.
    pub(crate) fn first_ref(&self) -> (r: RefLogId<'_, CLID>)
        ensures *r.leader_id == self.committed_leader_id, r.index == self.first,
    {
        RefLogId::new(&self.committed_leader_id, self.first)
    }

    /// Returns the last log ID in the range.
    #[allow(dead_code)]
    pub(crate) fn last_log_id(&self) -> (r: LogId<CLID>)
        ensures r.leader_id == self.committed_leader_id, r.index == self.last,
    {
        LogId::<CLID>::new(self.committed_leader_id, self.last)
    }

    /// Returns a reference to the last log ID in the range.
    pub(crate) fn last_ref(&self) -> (r: RefLogId<'_, CLID>)
        ensures *r.leader_id == self.committed_leader_id, r.index == self.last,
    {
        RefLogId::new(&self.committed_leader_id, self.last)
    }

    /// Returns the log ID at the specified index.
    ///
    /// # Panics
    /// Panics if `index` is out of range `[first, last]`.
    #[allow(dead_code)]
    pub(crate) fn get(&self, index: u64) -> LogId<CLID>
        requires self.first <= index <= self.last,
    {
        crate::ports::openraft::shims::verus_glue::debug_assert!(
            index >= self.first && index <= self.last,
            "index {} out of range [{}, {}]",
            index,
            self.first,
            self.last
        );
        LogId::<CLID>::new(self.committed_leader_id, index)
    }

    /// Returns a reference to the log ID at the specified index.
    ///
    /// # Panics
    /// Panics if `index` is out of range `[first, last]`.
    #[allow(dead_code)]
    pub(crate) fn ref_at(&self, index: u64) -> RefLogId<'_, CLID>
        requires self.first <= index <= self.last,
    {
        crate::ports::openraft::shims::verus_glue::debug_assert!(
            index >= self.first && index <= self.last,
            "index {} out of range [{}, {}]",
            index,
            self.first,
            self.last
        );
        RefLogId::new(&self.committed_leader_id, index)
    }

    /// Returns the number of log IDs in the range.
    #[allow(dead_code)]
    pub(crate) fn len(&self) -> usize {
        if self.first > self.last {
            0
        } else {
            crate::ports::openraft::shims::verus_glue::succ(self.last - self.first) as usize
        }
    }
}

impl<CLID> IntoIterator for LeaderLogIds<CLID>
where CLID: RaftCommittedLeaderId
{
    type Item = LogId<CLID>;
    type IntoIter = LeaderLogIdsIter<CLID>;

    fn into_iter(self) -> Self::IntoIter {
        LeaderLogIdsIter::new(
            self.committed_leader_id,
            self.first,
            crate::ports::openraft::shims::verus_glue::succ(self.last), // half-open: [start, end)
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ports::openraft::engine::testing::UtClid;
    use crate::ports::openraft::engine::testing::log_id;

    fn committed_leader_id(term: u64, node_id: u64) -> UtClid {
        *log_id(term, node_id, 0).committed_leader_id()
    }

    #[test]
    fn test_single_element() {
        // [5, 5] is a single element range
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 2), 5, 5);
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.len(), 1);
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.first_log_id(), log_id(1, 2, 5));
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.last_log_id(), log_id(1, 2, 5));
    }

    #[test]
    fn test_multiple_elements() {
        // [10, 14] is 5 elements
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(2, 3), 10, 14);
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.len(), 5);
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.first_log_id(), log_id(2, 3, 10));
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.last_log_id(), log_id(2, 3, 14));
    }

    #[test]
    fn test_iterator() {
        // [5, 7] is 3 elements: 5, 6, 7
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 2), 5, 7);
        let ids: Vec<_> = range.into_iter().collect();
        crate::ports::openraft::shims::verus_glue::assert_eq!(ids, vec![log_id(1, 2, 5), log_id(1, 2, 6), log_id(1, 2, 7)]);
    }

    #[test]
    fn test_double_ended_iterator() {
        // [5, 7] is 3 elements: 5, 6, 7
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 2), 5, 7);
        let mut iter = range.into_iter();

        crate::ports::openraft::shims::verus_glue::assert_eq!(iter.next_back(), Some(log_id(1, 2, 7)));
        crate::ports::openraft::shims::verus_glue::assert_eq!(iter.next(), Some(log_id(1, 2, 5)));
        crate::ports::openraft::shims::verus_glue::assert_eq!(iter.next(), Some(log_id(1, 2, 6)));
        crate::ports::openraft::shims::verus_glue::assert!(iter.next().is_none());
        crate::ports::openraft::shims::verus_glue::assert!(iter.next_back().is_none());
    }

    #[test]
    fn test_clone_iter() {
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 2), 5, 7);
        let iter1 = range.into_iter();
        let iter2 = iter1.clone();

        let ids1: Vec<_> = iter1.collect();
        let ids2: Vec<_> = iter2.collect();
        crate::ports::openraft::shims::verus_glue::assert_eq!(ids1, vec![log_id(1, 2, 5), log_id(1, 2, 6), log_id(1, 2, 7)]);
        crate::ports::openraft::shims::verus_glue::assert_eq!(ids1, ids2);
    }

    #[test]
    fn test_iterator_starting_at_zero() {
        // Edge case: range starting at index 0
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 2), 0, 2);
        let mut iter = range.into_iter();

        // Consume from back first to test the edge case
        crate::ports::openraft::shims::verus_glue::assert_eq!(iter.next_back(), Some(log_id(1, 2, 2)));
        crate::ports::openraft::shims::verus_glue::assert_eq!(iter.next_back(), Some(log_id(1, 2, 1)));
        crate::ports::openraft::shims::verus_glue::assert_eq!(iter.next_back(), Some(log_id(1, 2, 0)));

        // Iterator should be exhausted
        crate::ports::openraft::shims::verus_glue::assert!(iter.next_back().is_none());
        crate::ports::openraft::shims::verus_glue::assert!(iter.next().is_none());
    }

    #[test]
    fn test_single_element_at_zero() {
        // Edge case: single element at index 0
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 2), 0, 0);
        let mut iter = range.into_iter();

        crate::ports::openraft::shims::verus_glue::assert_eq!(iter.next_back(), Some(log_id(1, 2, 0)));
        crate::ports::openraft::shims::verus_glue::assert!(iter.next_back().is_none());
        crate::ports::openraft::shims::verus_glue::assert!(iter.next().is_none());
    }

    #[test]
    fn test_new_single() {
        let range = LeaderLogIds::<UtClid>::new_single(log_id(1, 2, 5));
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.len(), 1);
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.first_log_id(), log_id(1, 2, 5));
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.last_log_id(), log_id(1, 2, 5));
    }

    #[test]
    #[verifier::external_body]
    fn test_display() {
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 1), 5, 7);
        crate::ports::openraft::shims::verus_glue::assert_eq!(format!("{}", range), "T1-N1:[5, 7]");
    }

    #[test]
    fn test_first_ref() {
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 2), 5, 10);
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.first_ref().into_log_id(), log_id(1, 2, 5));
    }

    #[test]
    fn test_last_ref() {
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 2), 5, 10);
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.last_ref().into_log_id(), log_id(1, 2, 10));
    }

    #[test]
    fn test_ref_at() {
        let range = LeaderLogIds::<UtClid>::new(committed_leader_id(1, 2), 5, 10);

        crate::ports::openraft::shims::verus_glue::assert_eq!(range.ref_at(5).into_log_id(), log_id(1, 2, 5));
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.ref_at(7).into_log_id(), log_id(1, 2, 7));
        crate::ports::openraft::shims::verus_glue::assert_eq!(range.ref_at(10).into_log_id(), log_id(1, 2, 10));
    }
}

// [O3, T16] the derived `Clone` written out as the copy it is, with its specification (Verus specifies
// no derived `Clone` of a generic type)
impl<CLID> Clone for LeaderLogIds<CLID>
where CLID: RaftCommittedLeaderId
{
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        *self
    }
}

} // verus!

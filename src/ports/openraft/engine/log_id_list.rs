//! Port of openraft `openraft/src/engine/log_id_list.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::ops::RangeInclusive;

use crate::ports::openraft::LogId;
use crate::ports::openraft::RaftLogReader;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::StorageError;
use crate::ports::openraft::engine::leader_log_ids::LeaderLogIds;
use crate::ports::openraft::log_id::option_raft_log_id_ext::OptionRaftLogIdExt;
use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
use crate::ports::openraft::log_id::raft_log_id_ext::RaftLogIdExt;
use crate::ports::openraft::log_id::ref_log_id::RefLogId;
use crate::ports::openraft::storage::RaftLogReaderExt;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

/// Efficient storage for log ids.
///
/// It stores the last purged log id separately, and the last log id of each leader.
/// Each leader has exactly one entry in `key_log_ids` (their last log id).
///
/// For example, given logs from Leader1: 1-3, Leader2: 4-6, Leader3: 7-8, purged at 0:
/// - `purged` = Some(log_id(0))
/// - `key_log_ids` = [log_id(1,3), log_id(2,6), log_id(3,8)]
#[derive(Debug, Clone)]
#[derive(PartialEq, Eq)]
pub struct LogIdList<CLID>
where CLID: RaftCommittedLeaderId
{
    /// The last purged log id, if any logs have been purged.
    pub purged: Option<LogId<CLID>>,

    /// The last log id of each leader. Each leader has exactly one entry.
    pub key_log_ids: Vec<LogId<CLID>>,
}

impl<CLID> Default for LogIdList<CLID>
where CLID: RaftCommittedLeaderId
{
    fn default() -> Self {
        Self {
            purged: None,
            key_log_ids: Vec::new(),
        }
    }
}

impl<CLID> LogIdList<CLID>
where CLID: RaftCommittedLeaderId
{
    /// Helper function to push a log entry, replacing last entry if same leader.
    ///
    /// When the same leader appears multiple times due to range subdivision in the binary
    /// search, we keep only the entry with the greatest index (the true last of that leader).
    ///
    /// The binary search guarantees logs are processed in non-decreasing index order,
    /// so we can simply replace when we see the same leader again.
    fn push_key_log_id(res: &mut Vec<LogId<CLID>>, log_id: LogId<CLID>)
        requires forall|i: int, j: int| #![trigger res[i], res[j]] 0 <= i < res.len() - 1 && j == i + 1 ==> res[i].index < res[j].index, res.len() > 0 ==> res[res.len() - 1].index < log_id.index, crate::ports::openraft::shims::verus_glue::clid_ok::<CLID>(), res.len() > 0 ==> <LogId<CLID> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&log_id, &res[res.len() - 1]) == Some(core::cmp::Ordering::Greater),
        ensures res.len() > 0, res[res.len() - 1] == log_id,
            forall|i: int, j: int| #![trigger res[i], res[j]] 0 <= i < res.len() - 1 && j == i + 1 ==> res[i].index < res[j].index,
            old(res).len() > 0 ==> res[0].index >= old(res)[0].index, old(res).len() == 0 ==> res[0] == log_id,
            if old(res).len() > 0 && old(res)@.last().leader_id == log_id.leader_id { res@ == old(res)@.update(old(res).len() - 1, log_id) } else { res@ == old(res)@.push(log_id) },
    {
        let n = res.len();
        if n > 0 {
        if res[n - 1].committed_leader_id() == log_id.committed_leader_id() {
            // Same leader: replace with the newer entry (which has greater or equal index)
            crate::ports::openraft::shims::verus_glue::debug_assert!(
                log_id.index() >= res[n - 1].index(),
                "Binary search invariant violated: expected log_id.index({}) >= last_ent.index({})",
                log_id.index(),
                res[n - 1].index()
            );
            res.set(n - 1, log_id);
            return;
        }
        }

        // Different leader or empty result: push new entry
        res.push(log_id);
    }

    /// Create a new `LogIdList`.
    ///
    /// It stores the last purged log id and the last log id of each leader.
    ///
    /// - `purged`: The last purged log id, if any logs have been purged.
    /// - `key_log_ids`: The last log id of each leader. Each leader has exactly one entry.
    pub fn new(purged: Option<LogId<CLID>>, key_log_ids: Vec<LogId<CLID>>) -> Self {
        Self {
            purged,
            key_log_ids,
        }
    }

    /// Get the last purged log id, if any.
    pub fn purged(&self) -> Option<&LogId<CLID>> {
        self.purged.as_ref()
    }

    /// Get the first log index (purged.index + 1, or 0 if nothing purged).
    pub(crate) fn first_index(&self) -> (r: u64)
        ensures r == <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.purged),
    {
        self.purged.next_index()
    }

    /// Extends a list of `log_id` that are proposed by the same leader.
    ///
    /// The log ids in the input have to be continuous.
    pub(crate) fn extend_from_same_leader(&mut self, new_ids: LeaderLogIds<CLID>)
        requires self.wf(), match self.last_spec() { None => true, Some(l) => l.index < new_ids.first }, crate::ports::openraft::shims::verus_glue::clid_ok::<CLID>(), new_ids.first <= new_ids.last, match self.last_spec() { None => true, Some(l) => <LogId<CLID> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&LogId { leader_id: new_ids.committed_leader_id, index: new_ids.first }, &l) == Some(core::cmp::Ordering::Greater) },
        ensures self.wf(), self.last_spec() == Some(LogId { leader_id: new_ids.committed_leader_id, index: new_ids.last }), self.purged == old(self).purged,
            self.keeps_leaders(*old(self)), self.new_range_at(old(self).last_index_view(), new_ids.last as int, new_ids.committed_leader_id),   // [O4] the leaders at the indices
            old(self).last_spec() is Some ==> self.at_view(0) == old(self).at_view(0),   // [O4-4] the initialization entry stays
            crate::ports::openraft::coupling::view::appended_view(*old(self), *self, LogId { leader_id: new_ids.committed_leader_id, index: new_ids.last }),   // [contract audit, B row 15] every id, as stated
    {
        proof { reveal(LogIdList::wf); }
        // [O2, T4] the ids of one leader are a range `[first, last]`: its first and last elements
        // (the original walked them as a double-ended iterator; empty when `first > last`)
        let first = new_ids.first_log_id();
        let last = new_ids.last_log_id();
        let ghost s0 = *self;   // [O4]
        let ghost lg = last;   // [O4]
        if first.index() <= last.index() {
            self.append(first.clone());

            if last != first {
                self.append(last);
            }
            proof {   // [O4] the two appends are one append of `last` (a leader keeps one key)
                let k0 = s0.key_log_ids@;
                if k0.len() > 0 && k0.last().leader_id == lg.leader_id { assert(self.key_log_ids@ =~= k0.update(k0.len() - 1, lg)); }
                else { assert(self.key_log_ids@ =~= k0.push(lg)); }
            }
        }
        proof {   // [O4]
            s0.lemma_append_leaders(*self, lg);
            crate::ports::openraft::coupling::view::lemma_append_view(s0, *self, lg); reveal(crate::ports::openraft::coupling::view::appended_view);   // [O4-4]
            assert(s0 == *old(self));
            assert(lg.index == new_ids.last && lg.leader_id == new_ids.committed_leader_id);
        }
    }

    /// Extends with a list of `log_id`.
    #[verifier::spinoff_prover]
    #[verifier::loop_isolation(false)]
    pub(crate) fn extend<LID>(&mut self, new_ids: Vec<LID>)
    where LID: RaftLogId<CommittedLeaderId = CLID>
        requires
            crate::ports::openraft::shims::verus_glue::clid_ok::<CLID>(),
            self.wf(), new_ids.len() > 0 ==> match self.last_spec() { None => true, Some(l) => l.index < crate::ports::openraft::log_id::log_id_of(new_ids[0]).index },
            forall|i: int, j: int| #![trigger new_ids[i], new_ids[j]] 0 < i < new_ids.len() && j == i - 1 ==> crate::ports::openraft::log_id::log_id_of(new_ids[j]).index < crate::ports::openraft::log_id::log_id_of(new_ids[i]).index,
            new_ids.len() > 0 ==> match self.last_spec() { None => true, Some(l) => <LogId<CLID> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::log_id::log_id_of(new_ids[0]), &l) == Some(core::cmp::Ordering::Greater) },
            forall|i: int| 0 < i < new_ids.len() ==> <LogId<CLID> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::log_id::log_id_of(#[trigger] new_ids[i]), &crate::ports::openraft::log_id::log_id_of(new_ids[i - 1])) == Some(core::cmp::Ordering::Greater),
        ensures self.wf(), self.purged == old(self).purged, new_ids.len() > 0 ==> self.last_spec() == Some(crate::ports::openraft::log_id::log_id_of(new_ids[new_ids.len() - 1])), new_ids.len() == 0 ==> *self == *old(self),
            crate::ports::openraft::coupling::view::consecutive_after(*old(self), new_ids@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x))) ==> crate::ports::openraft::coupling::view::extended_view(*old(self), *self, new_ids@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x))),   // [O4-4]
    {
        let ghost ids = new_ids@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x));   // [O4-4]
        proof { crate::ports::openraft::coupling::view::lemma_extended_empty(*self, ids); }   // [O4-4]
        // [O3, T3] the by-value `for` written as an index loop, so that the position carries the invariant
        for i in 0..new_ids.len()
            invariant
                i == 0 ==> self.last_spec() == old(self).last_spec(),
                i > 0 ==> self.last_spec() == Some(crate::ports::openraft::log_id::log_id_of(new_ids[i - 1])),
                self.wf(), self.purged == old(self).purged, i == 0 ==> *self == *old(self),
                ids == new_ids@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x)), ids.len() == new_ids.len(),
                crate::ports::openraft::coupling::view::consecutive_after(*old(self), ids) ==> crate::ports::openraft::coupling::view::extended_view(*old(self), *self, ids.take(i as int)),   // [O4-4]
        {
            let ghost mid = *self;   // [O4-4]
            let x = new_ids[i].to_log_id();   // [O4-4, T3] the appended id named for the proof
            proof { assert(ids[i as int] == crate::ports::openraft::log_id::log_id_of(new_ids@[i as int])); assert(x == ids[i as int]); }   // [O4-4]
            self.append(x);
            proof { if crate::ports::openraft::coupling::view::consecutive_after(*old(self), ids) { crate::ports::openraft::coupling::view::lemma_extend_iter(*old(self), mid, *self, ids, i as int); } }   // [O4-4]
        }
        proof { assert(ids.take(new_ids.len() as int) =~= ids); }   // [O4-4]
    }

    /// Append a new `log_id`.
    ///
    /// With last-per-leader storage:
    /// - If same leader as the last entry, replace the last entry
    /// - If different leader, push a new entry
    #[verifier::spinoff_prover]
    pub(crate) fn append(&mut self, new_log_id: LogId<CLID>)
        requires self.wf(), match self.last_spec() { None => true, Some(l) => l.index < new_log_id.index }, crate::ports::openraft::shims::verus_glue::clid_ok::<CLID>(), match self.last_spec() { None => true, Some(l) => <LogId<CLID> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&new_log_id, &l) == Some(core::cmp::Ordering::Greater) },
        ensures self.last_spec() == Some(new_log_id), self.purged == old(self).purged, self.key_log_ids.len() > 0, self.wf(),
            crate::ports::openraft::coupling::view::appended_view(*old(self), *self, new_log_id),   // [O4-4]
            if old(self).key_log_ids.len() > 0 && old(self).key_log_ids@.last().leader_id == new_log_id.leader_id { self.key_log_ids@ == old(self).key_log_ids@.update(old(self).key_log_ids.len() - 1, new_log_id) } else { self.key_log_ids@ == old(self).key_log_ids@.push(new_log_id) },
    {
        proof { assert(forall|i: int, j: int| #![trigger self.key_log_ids[i], self.key_log_ids[j]] 0 <= i < self.key_log_ids.len() - 1 && j == i + 1 ==> self.key_log_ids[i].index < self.key_log_ids[j].index) by { reveal(LogIdList::wf); } }
        if let Some(last) = self.last() {
            crate::ports::openraft::shims::verus_glue::debug_assert!(new_log_id > *last, "new_log_id: {}, last: {}", new_log_id, last);
        }
        Self::push_key_log_id(&mut self.key_log_ids, new_log_id);
        proof { assert(self.wf()) by { reveal(LogIdList::wf); } }   // [O3] the purged id stays below the first key
        proof { reveal(LogIdList::wf); crate::ports::openraft::coupling::view::lemma_append_view(*old(self), *self, new_log_id); }   // [O4-4]
    }

    /// Delete log ids from `at`, inclusive.
    ///
    /// With last-per-leader storage:
    /// - Entry at position i covers a range starting after entry[i-1] (or purged+1 for i=0)
    /// - If truncation point is within an entry's range, update that entry to (at-1)
    // leader_id: Copy is feature gated
    #[allow(clippy::clone_on_copy)]
    pub(crate) fn truncate(&mut self, at: u64)
        ensures (old(self).wf() && old(self).last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && match old(self).purged { Some(p) => p.index < at, None => true }) ==> (self.wf() && self.purged == old(self).purged
            && (forall|j: int| #![trigger self.at_view(j)] j < at ==> self.at_view(j) == old(self).at_view(j))
            && (forall|j: int| #![trigger self.at_view(j)] j >= at ==> self.at_view(j) is None)
            && (at as int <= old(self).last_index_view() ==> (self.last_index_view() == at - 1 || (self.key_log_ids.len() == 0 && self.purged is None)))
            && ((at >= 1 && at as int <= old(self).last_index_view()) ==> self.last_index_view() == at - 1)),   // [O4-4]
    {
        proof { reveal(LogIdList::wf); }   // [O4-4]
        let ghost pre = *self;   // [O4-4]
        // Special case: truncate everything from index 0
        if at == 0 {
            self.key_log_ids.clear();
            return;
        }

        let res = crate::ports::openraft::shims::verus_glue::binary_search_by_index(&self.key_log_ids, at);

        let i = match res {
            Ok(i) => i, // Exact match at entry i
            Err(i) => {
                if i == self.key_log_ids.len() {
                    proof { if pre.wf() && pre.last_index_view() < u64::MAX { if self.key_log_ids.len() > 0 { assert(self.key_log_ids@[self.key_log_ids.len() - 1].index < at); } } }   // [O4-4] every key is below `at`
                    return; // Beyond all entries, nothing to truncate
                }
                i // Entry i has index > at
            }
        };

        // Entry at position i has index >= at.
        // Determine the start index of entry i's range.
        //
        // The index since which will be removed if no push.
        let end_after_truncate = if i == 0 {
            self.first_index()
        } else {
            crate::ports::openraft::shims::verus_glue::succ(self.key_log_ids[i - 1].index())
        };

        // If (at-1) is within entry i's range, keep a truncated version
        if at > end_after_truncate {
            let truncated_leader = self.key_log_ids[i].committed_leader_id().clone();
            self.key_log_ids.truncate(i);
            self.key_log_ids.push(LogId::<CLID>::new(truncated_leader, at - 1));
            proof { if crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() { assert(self.key_log_ids@ =~= pre.key_log_ids@.take(i as int).push(LogId { leader_id: pre.key_log_ids@[i as int].leader_id, index: (at - 1) as u64 })); } }   // [O4-4]
        } else {
            // Truncation is before or at entry i's start, remove it entirely
            self.key_log_ids.truncate(i);
            proof { assert(self.key_log_ids@ =~= pre.key_log_ids@.take(i as int)); }   // [O4-4]
        }
        proof {   // [O4-4]
            if pre.wf() && pre.last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && (match pre.purged { Some(p) => p.index < at, None => true }) {
                assert(crate::ports::openraft::coupling::view::keys_ascend(pre.key_log_ids@));
                assert forall|j: int| 0 <= j < i implies (#[trigger] pre.key_log_ids@[j]).index < at by {
                    if res is Ok { crate::ports::openraft::coupling::view::lemma_seq_ascend(pre.key_log_ids@, j, i as int); }
                }
                crate::ports::openraft::coupling::view::lemma_truncate_view(pre, *self, at as int, i as int);
            }
        }
    }

    /// Purge log ids up to the log with index `upto_index`, inclusive.
    ///
    /// With last-per-leader storage:
    /// - Set the `purged` field to `upto`
    /// - Remove entries whose last index <= upto.index
    pub(crate) fn purge(&mut self, upto: &LogId<CLID>)
        requires crate::ports::openraft::shims::verus_glue::clid_ok::<CLID>(),
        ensures (old(self).wf() && old(self).last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && (upto.index as int) <= old(self).last_index_view() && old(self).at_view(upto.index as int) == Some(*upto)) ==> (self.wf() && self.purged == Some(*upto)
            && (forall|j: int| #![trigger self.at_view(j)] j >= upto.index ==> self.at_view(j) == old(self).at_view(j))
            && (forall|j: int| #![trigger self.at_view(j)] j < upto.index ==> self.at_view(j) is None)
            && self.last_index_view() == old(self).last_index_view()),   // [O4-5] a purge to a held id
            (old(self).wf() && old(self).last_index_view() < u64::MAX && (old(self).purged matches Some(p) && upto.index <= p.index)) ==> *self == *old(self),
            (crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && ((upto.index as int) > old(self).last_index_view() || old(self).last_spec() is None)) ==> (self.purged == Some(*upto) && self.key_log_ids@.len() == 0),   // [O4-5] past the last id   // [O4-5] nothing below the purged id
    {
        proof { reveal(LogIdList::wf); }
        let ghost pre = *self;   // [O4-5]
        let upto_index = upto.index();

        // When installing snapshot it may need to purge across the `last_log_id`.
        if upto_index >= self.last().next_index() {
            proof {   // [O4-5] a target at or below the purged id lies below the last id
                if pre.wf() && pre.last_index_view() < u64::MAX && (pre.purged matches Some(p) && upto.index <= p.index) {
                    if pre.key_log_ids.len() > 1 { crate::ports::openraft::coupling::view::lemma_seq_ascend(pre.key_log_ids@, 0, pre.key_log_ids.len() - 1); }
                    if pre.key_log_ids.len() > 0 { assert(pre.key_log_ids@[pre.key_log_ids.len() - 1] == pre.key_log_ids@.last()); assert(pre.key_log_ids[pre.key_log_ids.len() - 1].index >= pre.key_log_ids[0].index); }
                    assert(pre.last_index_view() >= pre.purged.unwrap().index as int);
                }
            }
            // [fix, F-O5] upstream asserted `Some(upto) > self.last()` here. A snapshot whose last included entry
            // belongs to an older term can reach past uncommitted entries of a newer term, which it replaces; its log
            // id is then the smaller one. The index order the purge needs is the branch's condition.
            self.purged = Some(upto.clone());
            self.key_log_ids.clear();
            return;
        }

        // Already purged further - nothing to do
        if upto_index < self.first_index() {
            proof { if (pre.wf() && pre.last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && (upto.index as int) <= pre.last_index_view() && pre.at_view(upto.index as int) == Some(*upto)) { assert(pre.purged == Some(*upto)); } }   // [O4-5] only the purged id is held below the first index
            return;
        }

        // Find entries that are completely purged (last_index <= upto.index)
        let res = crate::ports::openraft::shims::verus_glue::binary_search_by_index(&self.key_log_ids, upto_index);

        match res {
            Ok(i) => {
                // Exact match: entries 0..=i are purged
                self.key_log_ids = self.key_log_ids.split_off(i + 1);
            }
            Err(i) => {
                // upto.index is between entries: entries 0..i are purged
                self.key_log_ids = self.key_log_ids.split_off(i);
            }
        }

        self.purged = Some(upto.clone());
        proof {   // [O4-5]
            if (pre.wf() && pre.last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && (upto.index as int) <= pre.last_index_view() && pre.at_view(upto.index as int) == Some(*upto)) {
                let ks = pre.key_log_ids@;
                assert(crate::ports::openraft::coupling::view::keys_ascend(ks));
                let k: int = match res { Ok(i) => i as int + 1, Err(i) => i as int };
                assert forall|x: int| 0 <= x < k implies (#[trigger] ks[x]).index <= upto.index by {
                    if let Ok(i) = res { if x < i { crate::ports::openraft::coupling::view::lemma_seq_ascend(ks, x, i as int); } }
                }
                assert forall|x: int| k <= x < ks.len() implies (#[trigger] ks[x]).index > upto.index by {
                    match res {
                        Ok(i) => { crate::ports::openraft::coupling::view::lemma_seq_ascend(ks, i as int, x); }
                        Err(i) => { if x > i { crate::ports::openraft::coupling::view::lemma_seq_ascend(ks, i as int, x); } }
                    }
                }
                assert(self.key_log_ids@ =~= ks.subrange(k, ks.len() as int));
                crate::ports::openraft::coupling::view::lemma_purge_view(pre, *self, *upto, k);
            }
        }
    }

    /// Get the log id at the specified index.
    pub fn get(&self, index: u64) -> Option<LogId<CLID>> {
        self.ref_at(index).map(|r| r.into_log_id())
    }

    /// Get the log id at the specified index in a [`RefLogId`].
    ///
    /// With last-per-leader storage, each entry represents a range:
    /// - Entry at i covers indices from `(key_log_ids[i-1].index + 1)` to `key_log_ids[i].index`
    /// - Entry at 0 covers indices from `(purged.index + 1)` to `key_log_ids[0].index`
    ///
    /// Returns the `purged` log id if the index equals the purged index.
    #[allow(clippy::clone_on_copy)]
    pub(crate) fn ref_at(&self, index: u64) -> (r: Option<RefLogId<'_, CLID>>)
        ensures (self.wf() && self.last_index_view() < u64::MAX) ==> match r { Some(x) => self.at_view(index as int) == Some(crate::ports::openraft::log_id::log_id_of(x)), None => self.at_view(index as int) is None },   // [O4-4]
    {
        proof { reveal(LogIdList::wf); }   // [O4-4]
        // Handle purged range
        // index < next_index() implies purged is Some (otherwise next_index() returns 0)
        if index < self.first_index() {
            let purged = self.purged.as_ref().unwrap_glue();
            return if index == purged.index() {
                Some(purged.to_ref())
            } else {
                None // Index is before the first available log
            };
        }

        proof { assert(self.wf() ==> crate::ports::openraft::shims::verus_glue::index_ascends(self.key_log_ids@)); }   // [O4-4]
        let res = crate::ports::openraft::shims::verus_glue::binary_search_by_index(&self.key_log_ids, index);

        // With last-per-leader, find the entry whose range contains the index
        let i = match res {
            Ok(i) => i, // Exact match
            Err(i) => {
                // i is the first entry where last_index > target
                // This entry's leader contains the target index
                if i >= self.key_log_ids.len() {
                    proof { if self.wf() && self.last_index_view() < u64::MAX { if self.key_log_ids.len() > 0 { assert(self.key_log_ids@[self.key_log_ids.len() - 1].index < index); } if let Some(p) = self.purged { assert(p.index < index); } if self.key_log_ids.len() > 0 { assert(self.last_index_view() < index); } } }   // [O4-4] every key is below `index`: beyond the last
                    return None; // Index beyond last log
                }
                i
            }
        };

        // Validate: index must be within the range of entry i
        let range_start = if i == 0 {
            self.first_index()
        } else {
            crate::ports::openraft::shims::verus_glue::succ(self.key_log_ids[i - 1].index())
        };

        proof {   // [O4-4] the key found is the first at or above `index`, so it covers it
            if self.wf() {
                assert forall|j: int| 0 <= j < i implies (#[trigger] self.key_log_ids@[j]).index < index by {
                    if res is Ok { crate::ports::openraft::coupling::view::lemma_seq_ascend(self.key_log_ids@, j, i as int); }
                }
                if i > 0 { assert(self.key_log_ids@[i - 1].index < index); }
                crate::ports::openraft::coupling::view::lemma_leader_in_search(self.key_log_ids@, index as int, i as int);
                if i < self.key_log_ids.len() - 1 { crate::ports::openraft::coupling::view::lemma_seq_ascend(self.key_log_ids@, i as int, self.key_log_ids.len() - 1); }
            }
        }
        if index < range_start {
            return None;
        }

        Some(RefLogId::new(self.key_log_ids[i].committed_leader_id(), index))
    }

    /// Get the first log id as a `RefLogId`.
    ///
    /// The first log index is `purged.index + 1` (or 0 if nothing purged).
    /// The leader comes from the first entry in `key_log_ids`.
    pub(crate) fn first(&self) -> Option<RefLogId<'_, CLID>> {
        let first_key = self.key_log_ids.first()?;
        let first_index = self.first_index();
        Some(RefLogId::new(first_key.committed_leader_id(), first_index))
    }

    /// Get the last log id, if any.
    pub fn last(&self) -> (r: Option<&LogId<CLID>>)
        ensures match r { Some(x) => self.last_spec() == Some(*x), None => self.last_spec() is None },
    {
        self.key_log_ids.last().or(self.purged.as_ref())
    }

    pub(crate) fn last_ref(&self) -> (r: Option<RefLogId<'_, CLID>>)
        ensures r is Some == self.last_spec() is Some, r is Some ==> crate::ports::openraft::log_id::log_id_of(r.unwrap()) == self.last_spec().unwrap(),
    {
        match self.last() { Some(x) => Some(x.to_ref()), None => None }   // [O3, T3] `Option::map` with a closure (no postcondition)
    }

    #[allow(dead_code)]
    pub(crate) fn last_committed_leader_id(&self) -> Option<&CLID> {
        self.last().map(|x| x.committed_leader_id())
    }

    // This method will only be used under feature tokio-rt
    #[cfg_attr(not(feature = "tokio-rt"), allow(dead_code))]
    pub(crate) fn key_log_ids(&self) -> &[LogId<CLID>] {
        &self.key_log_ids
    }

    /// Returns key log ids appended by the last leader.
    ///
    /// With last-per-leader storage, the first index of the last leader is:
    /// - If there's a previous entry: previous_entry.index + 1
    /// - Otherwise: purged.index + 1 (or 0 if nothing purged)
    ///
    /// If key_log_ids is empty but purged is Some, returns the purged log info.
    ///
    /// Note that the 0-th log does not belong to any leader (but a membership log to initialize a
    /// cluster), but this method does not differentiate between them.
    pub(crate) fn by_last_leader(&self) -> (r: Option<LeaderLogIds<CLID>>)
        requires crate::ports::openraft::shims::verus_glue::clid_ok::<CLID>(), self.wf(),
        ensures match r { None => self.last_spec() is None, Some(l) => self.last_spec() is Some && l.committed_leader_id == self.last_spec().unwrap().leader_id && l.last == self.last_spec().unwrap().index && l.first <= l.last
            && self.at_view(l.first as int) == Some(LogId { leader_id: l.committed_leader_id, index: l.first }) },   // [O4-7] the run's first index is the last leader's
    {
        proof { reveal(LogIdList::wf); }
        let last = self.last()?;
        let l = self.key_log_ids.len();

        let first_index = if l == 0 {
            // No entries in key_log_ids, last is from purged
            last.index()
        } else if l == 1 {
            // Only one entry: first index is purged.index + 1 or 0
            self.first_index()
        } else {
            // Previous entry's index + 1
            crate::ports::openraft::shims::verus_glue::succ(self.key_log_ids[l - 2].index())
        };

        proof {   // [O3] the list is well formed: the previous key id lies below the last, the purged id below the first
            if l >= 2 { assert(self.key_log_ids[l - 2].index < self.key_log_ids[l - 1].index); }
            if l == 1 { if let Some(p) = self.purged { assert(p.index < self.key_log_ids[0].index); } }
        }
        proof {   // [O4-7] the run's first index lies past the previous key: it is the last leader's
            if l >= 2 {
                if l > 2 { self.lemma_keys_ascend(0, l as int - 2); }
                assert(crate::ports::openraft::coupling::view::leader_in(self.key_log_ids@, first_index as int) == self.key_log_ids@.last().leader_id);
            }
        }
        Some(LeaderLogIds::new(
            *last.committed_leader_id(),
            first_index,
            last.index(),
        ))
    }
}

// [O3] the list's last id in specifications (`last()`), and its well-formedness: the key log ids are
// strictly ascending (by the log-id order) and above the purged id
impl<CLID> LogIdList<CLID>
where CLID: RaftCommittedLeaderId
{
    pub open spec fn last_spec(&self) -> Option<LogId<CLID>> {
        if self.key_log_ids.len() > 0 { Some(self.key_log_ids[self.key_log_ids.len() - 1]) } else { self.purged }
    }

    /// [O3] Well formed: the key log ids' indices strictly ascend and lie above the purged id's. (The
    /// leader-monotone half, needed for truncation, returns with O4's log view; S row 27.)
    #[verifier::opaque]
    pub open spec fn wf(&self) -> bool {
        &&& forall|i: int, j: int| #![trigger self.key_log_ids[i], self.key_log_ids[j]] 0 <= i < self.key_log_ids.len() - 1 && j == i + 1 ==> self.key_log_ids[i].index < self.key_log_ids[j].index
        &&& match self.purged {
            None => true,
            Some(p) => self.key_log_ids.len() > 0 ==> p.index < self.key_log_ids[0].index,
        }
    }
}

} // verus!

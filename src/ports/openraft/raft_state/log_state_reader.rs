//! Port of openraft `openraft/src/raft_state/log_state_reader.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::LogId;
use crate::ports::openraft::log_id::option_raft_log_id_ext::OptionRaftLogIdExt;
use crate::ports::openraft::log_id::option_ref_log_id_ext::OptionRefLogIdExt;
use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
use crate::ports::openraft::log_id::raft_log_id_ext::RaftLogIdExt;
use crate::ports::openraft::log_id::ref_log_id::RefLogId;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// APIs to get significant log ids reflecting the raft state.
///
/// See: [`log_pointers`](`crate::ports::openraft::docs::data::log_pointers`).
pub trait LogStateReader<CLID>
where CLID: RaftCommittedLeaderId
{
    /// Get previous log id, i.e., the log id at index - 1
    fn prev_log_id(&self, index: u64) -> (r: Option<LogId<CLID>>)
        ensures (self.reader_ok() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>()) ==> r == (if index == 0 { None } else { self.ref_view((index - 1) as u64) }),   // [contract audit, B row 15]
    {
        if index == 0 { None } else { self.get_log_id(index - 1) }
    }

    /// Return if a log id exists.
    ///
    /// It assumes a committed log will always get positive return value, according to raft spec.
    fn has_log_id(&self, log_id: impl RaftLogId<CommittedLeaderId = CLID>) -> (r: bool)
        requires
            crate::ports::openraft::shims::verus_glue::clid_ok::<CLID>(),
            // [B row, S4] an id below the local commit index is at most the committed id (the committed prefix is in every log)
            log_id.index_spec() < <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.committed_spec()) ==> <Option<LogId<CLID>> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(crate::ports::openraft::log_id::log_id_of(log_id)), &self.committed_spec()) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),
        ensures   // [O4-4] below the commit, or the log id at its index
            (self.reader_ok() && crate::ports::openraft::shims::verus_glue::eq_is_structural::<CLID>()) ==> r == (log_id.index_spec() < <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.committed_spec()) || self.ref_view(log_id.index_spec()) == Some(crate::ports::openraft::log_id::log_id_of(log_id))),
    {
        if log_id.index() < self.committed().next_index() {
            crate::ports::openraft::shims::verus_glue::debug_assert!(Some(log_id.to_ref()) <= self.committed().to_ref());
            return true;
        }

        // The local log id exists at the index and is same as the input.
        if let Some(local) = self.ref_log_id(log_id.index()) {
            log_id.to_ref() == local
        } else {
            false
        }
    }

    fn get_log_id(&self, index: u64) -> (r: Option<LogId<CLID>>)
        ensures (self.reader_ok() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>()) ==> r == self.ref_view(index),   // [O4-4]
    {
        self.ref_log_id(index).to_log_id()
    }

    /// Get the log id at the specified index.
    ///
    /// It will return `last_purged_log_id` if index is at the last purged index.
    /// If the log at the specified index is smaller than `last_purged_log_id`, or greater than
    /// `last_log_id`, it returns None.
    /// [O4-4] The log id at `index`, as the reader states it, and when the reader is well formed.
    spec fn ref_view(&self, index: u64) -> Option<LogId<CLID>>;
    spec fn reader_ok(&self) -> bool;

    fn ref_log_id(&self, index: u64) -> (r: Option<RefLogId<'_, CLID>>)
        ensures self.reader_ok() ==> match r { Some(x) => self.ref_view(index) == Some(crate::ports::openraft::log_id::log_id_of(x)), None => self.ref_view(index) is None };   // [O4-4]

    /// The last known log id in the store.
    ///
    /// The range of all stored log ids are `(last_purged_log_id(), last_log_id()]`, left open right
    /// close.
    /// [O3] the last log id in specifications
    spec fn last_log_id_spec(&self) -> Option<LogId<CLID>>;

    fn last_log_id(&self) -> (r: Option<&LogId<CLID>>)
        ensures match r { Some(x) => self.last_log_id_spec() == Some(*x), None => self.last_log_id_spec() is None };

    /// The last known committed log id, i.e., the id of the log that is accepted by a quorum of
    /// voters.
    spec fn committed_spec(&self) -> Option<LogId<CLID>>;

    fn committed(&self) -> (r: Option<&LogId<CLID>>)
        ensures match r { Some(x) => self.committed_spec() == Some(*x), None => self.committed_spec() is None };

    /// The last known applied log id, i.e., the id of the log that is applied to state machine.
    ///
    /// This is actually happened io-state which might fall behind committed log id.
    spec fn io_applied_spec(&self) -> Option<LogId<CLID>>;

    fn io_applied(&self) -> (r: Option<&LogId<CLID>>)
        ensures match r { Some(x) => self.io_applied_spec() == Some(*x), None => self.io_applied_spec() is None };

    /// The last log id in the last persisted snapshot.
    ///
    /// This is actually happened io-state which might fall behind `Self::snapshot_last_log_id()`.
    spec fn io_snapshot_last_log_id_spec(&self) -> Option<LogId<CLID>>;

    fn io_snapshot_last_log_id(&self) -> (r: Option<&LogId<CLID>>)
        ensures match r { Some(x) => self.io_snapshot_last_log_id_spec() == Some(*x), None => self.io_snapshot_last_log_id_spec() is None };

    /// The last known purged log id, inclusive.
    ///
    /// This is actually purged log id from storage.
    spec fn io_purged_spec(&self) -> Option<LogId<CLID>>;

    fn io_purged(&self) -> (r: Option<&LogId<CLID>>)
        ensures match r { Some(x) => self.io_purged_spec() == Some(*x), None => self.io_purged_spec() is None };

    /// Return the last log id the snapshot includes.
    spec fn snapshot_last_log_id_spec(&self) -> Option<LogId<CLID>>;

    fn snapshot_last_log_id(&self) -> (r: Option<&LogId<CLID>>)
        ensures match r { Some(x) => self.snapshot_last_log_id_spec() == Some(*x), None => self.snapshot_last_log_id_spec() is None };

    /// Return the log id it wants to purge up to.
    ///
    /// Logs may not be able to be purged at once because they are in use by replication tasks.
    spec fn purge_upto_spec(&self) -> Option<LogId<CLID>>;

    fn purge_upto(&self) -> (r: Option<&LogId<CLID>>)
        ensures match r { Some(x) => self.purge_upto_spec() == Some(*x), None => self.purge_upto_spec() is None };

    /// The greatest log id that has been purged after being applied to state machine, i.e., the
    /// oldest known log id.
    ///
    /// The range of log entries that exist in storage is `(last_purged_log_id(), last_log_id()]`,
    /// left open and right close.
    ///
    /// `last_purged_log_id == last_log_id` means there is no log entry in the storage.
    spec fn last_purged_log_id_spec(&self) -> Option<LogId<CLID>>;

    fn last_purged_log_id(&self) -> (r: Option<&LogId<CLID>>)
        ensures match r { Some(x) => self.last_purged_log_id_spec() == Some(*x), None => self.last_purged_log_id_spec() is None };
}

} // verus!

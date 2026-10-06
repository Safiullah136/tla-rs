//! Port of openraft `openraft/src/log_id/option_raft_log_id_ext.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
use crate::ports::openraft::log_id::raft_log_id_ext::RaftLogIdExt;
use crate::ports::openraft::log_id::ref_log_id::RefLogId;
use vstd::prelude::*;

verus! {

/// This helper trait extracts information from an `Option<T>` where T impls [`RaftLogId`].
pub trait OptionRaftLogIdExt<T>
where T: RaftLogId
{
    /// Returns the log index if it is not a `None`.
    fn index(&self) -> Option<u64>;

    /// Returns the next log index.
    ///
    /// If self is `None`, it returns 0.
    fn next_index(&self) -> u64;

    /// Returns the leader id that proposed this log id.
    ///
    /// In standard raft, committed leader id is just `term`.
    #[allow(dead_code)]
    fn committed_leader_id(&self) -> Option<&T::CommittedLeaderId>;

    /// Converts this `Option<T: RaftLogId>` into a reference-based log ID.
    ///
    /// Returns `Some(RefLogId)` if `self` is `Some(T)`, `None` otherwise.
    fn to_ref(&self) -> Option<RefLogId<'_, T::CommittedLeaderId>>;
}

impl<T> OptionRaftLogIdExt<T> for Option<T>
where T: RaftLogId
{
    fn index(&self) -> Option<u64> {
        self.as_ref().map(|x| x.index())
    }

    fn next_index(&self) -> u64 {
        match self {
            None => 0,
            Some(log_id) => crate::ports::openraft::shims::verus_glue::succ(log_id.index()),
        }
    }

    fn committed_leader_id(&self) -> Option<&T::CommittedLeaderId> {
        self.as_ref().map(|x| x.committed_leader_id())
    }

    fn to_ref(&self) -> Option<RefLogId<'_, T::CommittedLeaderId>> {
        self.as_ref().map(|x| x.to_ref())
    }
}

} // verus!

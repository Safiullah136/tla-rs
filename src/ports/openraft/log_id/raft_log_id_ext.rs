//! Port of openraft `openraft/src/log_id/raft_log_id_ext.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::LogId;
use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
use crate::ports::openraft::log_id::ref_log_id::RefLogId;
use vstd::prelude::*;

verus! {

pub trait RaftLogIdExt: RaftLogId {
    /// Creates a new owned [`LogId`] from this log ID implementation.
    ///
    /// [`LogId`]: crate::ports::openraft::log_id::LogId
    fn to_log_id(&self) -> (r: LogId<Self::CommittedLeaderId>)
        ensures r == crate::ports::openraft::log_id::log_id_of(*self),
    {
        self.to_ref().into_log_id()
    }

    /// Creates a reference view of this log ID implementation via a [`RefLogId`].
    fn to_ref(&self) -> (r: RefLogId<'_, Self::CommittedLeaderId>)
        ensures *r.leader_id == self.leader_id_spec(), r.index == self.index_spec(),
    {
        RefLogId {
            leader_id: self.committed_leader_id(),
            index: self.index(),
        }
    }
}

impl<T> RaftLogIdExt for T where T: RaftLogId {}

} // verus!

//! Port of openraft `openraft/src/entry/raft_entry_ext.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::log_id::ref_log_id::RefLogId;
use vstd::prelude::*;

verus! {

pub trait RaftEntryExt: RaftEntry {
    /// Returns a lightweight [`RefLogId`] that contains the log id information.
    fn ref_log_id(&self) -> (r: RefLogId<'_, Self::CommittedLeaderId>)
        ensures *r.leader_id == self.log_id_spec().leader_id, r.index == self.log_id_spec().index,
    {
        let (leader_id, index) = self.log_id_parts();
        RefLogId::new(leader_id, index)
    }
}

impl<T> RaftEntryExt for T where T: RaftEntry {}

} // verus!

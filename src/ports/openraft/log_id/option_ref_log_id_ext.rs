//! Port of openraft `openraft/src/log_id/option_ref_log_id_ext.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::LogId;
use crate::ports::openraft::log_id::ref_log_id::RefLogId;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

pub trait OptionRefLogIdExt<CLID>
where CLID: RaftCommittedLeaderId
{
    /// Creates a new owned [`LogId`] from the reference log ID.
    ///
    /// [`LogId`]: crate::ports::openraft::log_id::LogId
    fn to_log_id(&self) -> Option<LogId<CLID>>;
}

impl<CLID> OptionRefLogIdExt<CLID> for Option<RefLogId<'_, CLID>>
where CLID: RaftCommittedLeaderId
{
    fn to_log_id(&self) -> Option<LogId<CLID>> {
        self.as_ref().map(|r| LogId::new(r.leader_id.clone(), r.index))
    }
}

} // verus!

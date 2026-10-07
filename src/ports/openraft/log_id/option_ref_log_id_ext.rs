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
    spec fn owned_spec(&self) -> Option<LogId<CLID>>;   // [O4-4]
    fn to_log_id(&self) -> (r: Option<LogId<CLID>>)
        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() ==> r == self.owned_spec();   // [O4-4]
}

impl<CLID> OptionRefLogIdExt<CLID> for Option<RefLogId<'_, CLID>>
where CLID: RaftCommittedLeaderId
{
    open spec fn owned_spec(&self) -> Option<LogId<CLID>> { match *self { Some(x) => Some(crate::ports::openraft::log_id::log_id_of(x)), None => None } }   // [O4-4]

    fn to_log_id(&self) -> (r: Option<LogId<CLID>>)
        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() ==> r == self.owned_spec(),
    {
        match self.as_ref() { Some(r) => Some(LogId::new(r.leader_id.clone(), r.index)), None => None }   // [O4-4, T3] `Option::map` with a closure written as a match
    }
}

} // verus!

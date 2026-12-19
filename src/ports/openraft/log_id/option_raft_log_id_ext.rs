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
    spec fn index_spec(&self) -> Option<u64>;

    fn index(&self) -> (r: Option<u64>)
        ensures r == self.index_spec();

    /// Returns the next log index.
    ///
    /// If self is `None`, it returns 0.
    spec fn next_index_spec(&self) -> u64;

    fn next_index(&self) -> (r: u64)
        ensures r == self.next_index_spec();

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
    open spec fn index_spec(&self) -> Option<u64> { match self { None => None, Some(x) => Some(x.index_spec()) } }

    open spec fn next_index_spec(&self) -> u64 { match self { None => 0, Some(x) => crate::ports::openraft::shims::verus_glue::succ_spec(x.index_spec()) } }

    fn index(&self) -> (r: Option<u64>)
        ensures r == self.index_spec(),
    {
        match self.as_ref() { None => None, Some(x) => Some(x.index()) }
    }

    fn next_index(&self) -> (r: u64)
        ensures r == self.next_index_spec(),
    {
        match self {
            None => 0,
            Some(log_id) => crate::ports::openraft::shims::verus_glue::succ(log_id.index()),
        }
    }

    fn committed_leader_id(&self) -> Option<&T::CommittedLeaderId> {
        self.as_ref().map(|x| x.committed_leader_id())
    }

    fn to_ref(&self) -> (r: Option<RefLogId<'_, T::CommittedLeaderId>>)
        ensures r is Some == self is Some, r is Some ==> crate::ports::openraft::log_id::log_id_of(r.unwrap()) == crate::ports::openraft::log_id::log_id_of(self.unwrap()),
    {
        match self.as_ref() { None => None, Some(x) => Some(x.to_ref()) }
    }
}

} // verus!

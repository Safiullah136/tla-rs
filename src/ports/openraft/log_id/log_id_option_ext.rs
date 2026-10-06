//! Port of openraft `openraft/src/log_id/log_id_option_ext.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.


use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
use vstd::prelude::*;

verus! {

/// This helper trait extracts information from an `Option<LogId>`.
pub trait LogIdOptionExt {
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
}

impl<T> LogIdOptionExt for Option<T>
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
}

} // verus!

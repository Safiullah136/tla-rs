//! Port of openraft `openraft/src/log_id/raft_log_id.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;


use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// Log id is the globally unique identifier of a log entry.
///
/// Equal log id means the same log entry.
pub trait RaftLogId
where Self: Eq + Clone + fmt::Debug
{
    /// The committed leader ID type used by this log ID.
    type CommittedLeaderId: RaftCommittedLeaderId;

    /// Creates a log id proposed by a committed leader `leader_id` at the given index.
    // This is only used internally
    #[allow(dead_code)]
    /// [O3] The log id's parts in specifications; `constructible`: whether `new` is available (not for
    /// the reference forms, which abort).
    spec fn constructible() -> bool;

    spec fn leader_id_spec(&self) -> Self::CommittedLeaderId;

    spec fn index_spec(&self) -> u64;

    fn new(leader_id: Self::CommittedLeaderId, index: u64) -> (r: Self)
        requires Self::constructible(),
        ensures r.leader_id_spec() == leader_id, r.index_spec() == index;

    /// Returns a reference to the leader id that proposed this log id.
    ///
    /// When a `LeaderId` is committed, some of its data can be discarded.
    /// For example, a leader id in standard raft is `(term, node_id)`, but a log id does not have
    /// to store the `node_id`, because in standard raft there is at most one leader that can be
    /// established.
    fn committed_leader_id(&self) -> (r: &Self::CommittedLeaderId)
        ensures *r == self.leader_id_spec();

    /// Returns the index of the log id.
    fn index(&self) -> (r: u64)
        ensures r == self.index_spec();

    /// Returns the parts of this log ID as a tuple of (committed_leader_id, index).
    fn log_id_parts(&self) -> (&Self::CommittedLeaderId, u64) {
        (self.committed_leader_id(), self.index())
    }
}

impl<T> RaftLogId for &T
where T: RaftLogId
{
    type CommittedLeaderId = T::CommittedLeaderId;

    open spec fn constructible() -> bool { false }

    open spec fn leader_id_spec(&self) -> T::CommittedLeaderId { <T as RaftLogId>::leader_id_spec(*self) }

    open spec fn index_spec(&self) -> u64 { <T as RaftLogId>::index_spec(*self) }

    fn new(_leader_id: Self::CommittedLeaderId, _index: u64) -> Self {
        proof { assert(Self::constructible()); }   // [O3] the precondition is false: unreachable
        crate::ports::openraft::shims::verus_glue::unreachable!("This method should not be called on a reference.")
    }

    fn committed_leader_id(&self) -> (r: &Self::CommittedLeaderId)
        ensures *r == self.leader_id_spec(),
    {
        T::committed_leader_id(self)
    }

    fn index(&self) -> (r: u64)
        ensures r == self.index_spec(),
    {
        T::index(self)
    }
}

} // verus!

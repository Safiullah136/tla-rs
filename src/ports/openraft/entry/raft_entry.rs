//! Port of openraft `openraft/src/entry/raft_entry.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt::Debug;
use std::fmt::Display;


use crate::ports::openraft::Membership;
use crate::ports::openraft::base::OptionalFeatures;
use crate::ports::openraft::base::finalized::Final;
use crate::ports::openraft::entry::RaftPayload;
use crate::ports::openraft::log_id::LogId;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// Defines operations on an entry.
pub trait RaftEntry
where Self: OptionalFeatures + Debug + Display
{
    /// The committed leader ID type used in log IDs.
    type CommittedLeaderId: RaftCommittedLeaderId;

    /// The payload stored in log entries.
    type Payload: RaftPayload;

    /// Create a new log entry with a log ID and configured payload.
    /// [OCH-5] The payload an entry carries.
    spec fn payload_spec(&self) -> Self::Payload;

    fn new(log_id: LogId<Self::CommittedLeaderId>, payload: Self::Payload) -> (r: Self) where Self: Sized
        ensures <Self as RaftEntry>::log_id_spec(&r) == log_id,
            <Self as RaftEntry>::payload_spec(&r) == payload,   // [OCH-5] the entry carries the payload it was built with
            r.has_membership_spec() == payload.has_membership_spec(), r.membership_spec() == payload.membership_spec();   // [O8-3]

    /// Returns references to the components of this entry's log ID: the committed leader ID and
    /// index.
    ///
    /// The returned tuple contains:
    /// - A reference to the committed leader ID that proposed this log entry.
    /// - The index position of this entry in the log.
    ///
    /// Note: Although these components constitute a `LogId`, this method returns them separately
    /// rather than as a reference to `LogId`. This allows implementations to store these
    /// components directly without requiring a `LogId` field in their data structure.
    /// [O3] the entry's log id in specifications
    spec fn log_id_spec(&self) -> LogId<Self::CommittedLeaderId>;

    fn log_id_parts(&self) -> (r: (&Self::CommittedLeaderId, u64))
        ensures *r.0 == <Self as RaftEntry>::log_id_spec(self).leader_id, r.1 == <Self as RaftEntry>::log_id_spec(self).index;

    /// Set the log ID of this entry.
    fn set_log_id(&mut self, new: LogId<Self::CommittedLeaderId>);

    /// Return `Some(Membership)` if this entry contains a membership payload.
    /// [O8-3] The entry carries a membership, and which, in specifications.
    spec fn has_membership_spec(&self) -> bool;

    spec fn membership_spec(&self) -> Membership<<Self::Payload as RaftPayload>::NodeId, <Self::Payload as RaftPayload>::Node>;

    fn get_membership(
        &self,
    ) -> (r: Option<Membership<<Self::Payload as RaftPayload>::NodeId, <Self::Payload as RaftPayload>::Node>>)
        ensures r is Some == self.has_membership_spec(), r matches Some(m) ==> crate::ports::openraft::coupling::member::mem_same(m, self.membership_spec());

    /// Create a new blank log entry.
    fn new_blank(log_id: LogId<Self::CommittedLeaderId>) -> Self
    where Self: Final + Sized {
        Self::new(log_id, Self::Payload::blank())
    }

    /// Create a new normal log entry that contains application data.
    fn new_normal(log_id: LogId<Self::CommittedLeaderId>, data: <Self::Payload as RaftPayload>::D) -> Self
    where Self: Final + Sized {
        Self::new(log_id, Self::Payload::normal(data))
    }

    /// Create a new membership log entry.
    ///
    /// The returned instance must return `Some()` for `Self::get_membership()`.
    fn new_membership(
        log_id: LogId<Self::CommittedLeaderId>,
        m: Membership<<Self::Payload as RaftPayload>::NodeId, <Self::Payload as RaftPayload>::Node>,
    ) -> Self
    where
        Self: Final + Sized,
    {
        Self::new(log_id, Self::Payload::membership(m))
    }

    /// Returns the `LogId` of this entry.
    fn log_id(&self) -> (r: LogId<Self::CommittedLeaderId>)
    where Self: Final
        ensures r == <Self as RaftEntry>::log_id_spec(self),
    {
        let (leader_id, index) = self.log_id_parts();
        LogId::new(*leader_id, index)
    }

    /// Returns the index of this log entry.
    fn index(&self) -> (r: u64)
    where Self: Final
        ensures r == <Self as RaftEntry>::log_id_spec(self).index,
    {
        self.log_id_parts().1
    }
}

} // verus!

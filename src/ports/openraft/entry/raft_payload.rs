//! Port of openraft `openraft/src/entry/raft_payload.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt::Debug;
use std::fmt::Display;


use crate::ports::openraft::AppData;
use crate::ports::openraft::Membership;
use crate::ports::openraft::base::OptionalFeatures;
use crate::ports::openraft::node::Node;
use crate::ports::openraft::node::NodeId;
use vstd::prelude::*;

verus! {

/// Defines operations for constructing and inspecting an entry payload.
pub trait RaftPayload
where Self: OptionalFeatures + Debug + Display + Sized + 'static
{
    /// Application-specific data stored in the payload.
    type D: AppData;

    /// The node ID type used in memberships.
    type NodeId: NodeId;

    /// The node type used in memberships.
    type Node: Node;

    /// Create a blank payload.
    ///
    /// OpenRaft uses a new blank payload as the base of a membership-change entry when the
    /// application does not supply a payload.
    /// [O4] What `blank` returns, in specifications.
    spec fn blank_spec() -> Self;

    fn blank() -> (r: Self)
        ensures r == Self::blank_spec();

    /// Replace the normal application data in this payload.
    fn with_normal(self, data: Self::D) -> Self;

    /// Replace the membership in this payload.
    ///
    /// OpenRaft calls this method for every physical membership-change entry. An implementation
    /// may preserve other application fields.
    fn with_membership(self, membership: Membership<Self::NodeId, Self::Node>) -> (r: Self)
        ensures r.has_membership_spec(), r.membership_spec() == membership;   // [O8-3]

    /// Return `Some(Membership)` if the entry payload contains a membership payload.
    /// [O8-3] The payload carries a membership, and which, in specifications.
    spec fn has_membership_spec(&self) -> bool;

    spec fn membership_spec(&self) -> Membership<Self::NodeId, Self::Node>;

    fn get_membership(&self) -> (r: Option<Membership<Self::NodeId, Self::Node>>)
        ensures r is Some == self.has_membership_spec(), r matches Some(m) ==> crate::ports::openraft::coupling::member::mem_same(m, self.membership_spec());

    /// Create a payload containing normal application data.
    fn normal(data: Self::D) -> Self {
        let payload = Self::blank();
        payload.with_normal(data)
    }

    /// Create a payload containing a membership.
    fn membership(membership: Membership<Self::NodeId, Self::Node>) -> (r: Self)
        ensures r.has_membership_spec(), r.membership_spec() == membership,   // [O8-3]
    {
        let payload = Self::blank();
        payload.with_membership(membership)
    }
}

} // verus!

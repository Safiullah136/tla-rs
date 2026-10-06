//! Port of openraft `openraft/src/errors/membership_error.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.


use crate::ports::openraft::errors::ChangeMembershipError;
use crate::ports::openraft::errors::EmptyMembership;
use crate::ports::openraft::errors::LearnerNotFound;
use crate::ports::openraft::errors::NodeNotFound;
use crate::ports::openraft::node::NodeId;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// Errors occur when building a [`Membership`].
///
/// [`Membership`]: crate::ports::openraft::membership::Membership
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum MembershipError<NID>
where NID: NodeId
{
    /// The membership configuration is empty.
    EmptyMembership(EmptyMembership),

    /// A required node was not found.
    NodeNotFound(NodeNotFound<NID>),
}

/// Translate a membership validation failure into a rejected change request.
///
/// The two enums overlap, but they describe different layers: [`MembershipError`] says a
/// membership value is invalid, while [`ChangeMembershipError`] says a caller's request was
/// refused. Embedding one in the other would collapse that distinction and, worse, lose the
/// specific advice below.
///
/// `NodeNotFound` deliberately becomes `LearnerNotFound`. The only way membership validation
/// reports a missing node is a voter with no `Node` entry, which means the caller tried to promote
/// a node it never added. `LearnerNotFound` says exactly that, whereas `NodeNotFound` would only
/// say the node is missing. The `operation` field dropped in the process is always
/// `Operation::None` on this path, so nothing diagnostic is lost.
impl<CLID, NID> From<MembershipError<NID>> for ChangeMembershipError<CLID, NID>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
{
    fn from(me: MembershipError<NID>) -> Self {
        match me {
            MembershipError::EmptyMembership(e) => ChangeMembershipError::EmptyMembership(e),
            MembershipError::NodeNotFound(e) => {
                ChangeMembershipError::LearnerNotFound(LearnerNotFound { node_id: e.node_id })
            }
        }
    }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl<CLID, NID> vstd::std_specs::convert::FromSpecImpl<MembershipError<NID>> for ChangeMembershipError<CLID, NID>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: MembershipError<NID>) -> Self { arbitrary() }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl<NID> vstd::std_specs::convert::FromSpecImpl<EmptyMembership> for MembershipError<NID>
where NID: NodeId
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: EmptyMembership) -> Self { arbitrary() }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl<NID> vstd::std_specs::convert::FromSpecImpl<NodeNotFound<NID>> for MembershipError<NID>
where NID: NodeId
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: NodeNotFound<NID>) -> Self { arbitrary() }
}


// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

#[verifier::external]
impl<NID> std::fmt::Display for MembershipError<NID>
where NID: NodeId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EmptyMembership(e) => std::fmt::Display::fmt(e, f),
            Self::NodeNotFound(e) => std::fmt::Display::fmt(e, f),
        }
    }
}

impl<NID> std::error::Error for MembershipError<NID> where NID: NodeId {}

impl<NID> From<EmptyMembership> for MembershipError<NID>
where NID: NodeId
{
    fn from(e: EmptyMembership) -> Self {
        Self::EmptyMembership(e)
    }
}

impl<NID> From<NodeNotFound<NID>> for MembershipError<NID>
where NID: NodeId
{
    fn from(e: NodeNotFound<NID>) -> Self {
        Self::NodeNotFound(e)
    }
}

} // verus!

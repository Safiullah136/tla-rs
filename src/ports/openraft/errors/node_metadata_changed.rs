//! Port of openraft `openraft/src/errors/node_metadata_changed.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.


use crate::ports::openraft::node::NodeId;
use vstd::prelude::*;

verus! {

/// The proposed membership changes the `Node` of a node id that the cluster already knows.
///
/// A direct membership append refuses to update node metadata, because replacing the address of a
/// node that is already a voter can split the cluster into two groups that talk to different
/// machines under one node id. Adding a new node id and removing an existing one stay allowed.
///
/// An intentional metadata update remains a separate [`ChangeMembers::SetNodes`] operation.
///
/// [`ChangeMembers::SetNodes`]: crate::ports::openraft::ChangeMembers::SetNodes
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct NodeMetadataChanged<NID>
where NID: NodeId
{
    /// The node id whose proposed `Node` differs from the one in the current membership.
    pub node_id: NID,
}


// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

#[verifier::external]
impl<NID> std::fmt::Display for NodeMetadataChanged<NID>
where NID: NodeId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // node_metadata_changed.rs:17
        write!(f, "proposed membership changes the metadata of existing node {}", self.node_id)
    }
}

impl<NID> std::error::Error for NodeMetadataChanged<NID> where NID: NodeId {}

} // verus!

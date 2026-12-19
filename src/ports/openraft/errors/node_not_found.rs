//! Port of openraft `openraft/src/errors/node_not_found.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.


use crate::ports::openraft::errors::Operation;
use crate::ports::openraft::node::NodeId;
use vstd::prelude::*;

verus! {

/// Error indicating a node was not found in the cluster.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct NodeNotFound<NID>
where NID: NodeId
{
    /// The node ID that was not found.
    pub node_id: NID,
    /// The operation that was being attempted when the node was not found.
    pub operation: Operation,
}

impl<NID> NodeNotFound<NID>
where NID: NodeId
{
    /// Create a new NodeNotFound error.
    pub fn new(node_id: NID, operation: Operation) -> Self {
        Self { node_id, operation }
    }
}


// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

#[verifier::external]
impl<NID> std::fmt::Display for NodeNotFound<NID>
where NID: NodeId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // node_not_found.rs:10
        write!(f, "Node {} not found when: ({})", self.node_id, self.operation)
    }
}

impl<NID> std::error::Error for NodeNotFound<NID> where NID: NodeId {}

} // verus!

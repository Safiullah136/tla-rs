//! Port of openraft `openraft/src/vote/leader_id/raft_leader_id.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt::Debug;
use std::fmt::Display;

use crate::ports::openraft::NodeId;
use crate::ports::openraft::base::OptionalFeatures;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use crate::ports::openraft::vote::RaftTerm;
use vstd::prelude::*;

verus! {

/// A Leader identifier in an OpenRaft cluster.
///
/// In OpenRaft, a `LeaderId` represents either:
/// - A granted leader that received votes from a quorum (a `Leader` in standard Raft)
/// - A non-granted leader, i.e., candidate (a `Candidate` in standard Raft)
///
/// The identity of the leader remains the same in both cases. Whether it is granted by a quorum
/// is determined by the `committed` field in [`Vote`].
///
/// # Partial Ordering
///
/// [`RaftLeaderId`] implements `PartialOrd` but not `Ord`. Because to be compatible with standard
/// Raft, in which a `LeaderId` or `CandidateId` is a tuple of `(term, node_id)`: Two such IDs
/// with the same term but different node IDs (e.g., `(1,2)` and `(1,3)`) have no defined ordering -
/// neither can overwrite the other.
///
/// Note: We require `impl PartialOrd<Self::Committed> for Self` but not
/// `impl PartialOrd<Self> for Self::Committed`. This is because in standard Raft,
/// `CommittedLeaderId` is typically just a `u64` term number, and we cannot implement
/// external traits for primitive types.
///
/// [`Vote`]: crate::ports::openraft::vote::Vote
pub trait RaftLeaderId
where
    Self: OptionalFeatures + PartialOrd + Eq + Clone + Copy + Debug + Display + 'static,
    Self: PartialOrd<Self::Committed>,
{
    /// The term type used by this leader ID.
    type Term: RaftTerm;

    /// The node ID type used by this leader ID.
    type NodeId: NodeId;

    /// The committed version of this leader ID.
    ///
    /// A simple implementation of this trait would return `Self` as the committed version.
    type Committed: RaftCommittedLeaderId;

    /// Create a new leader ID for the given term and node.
    fn new(term: Self::Term, node_id: Self::NodeId) -> (r: Self)
        ensures <Self as RaftLeaderId>::term_spec(&r) == term, <Self as RaftLeaderId>::node_id_spec(&r) == node_id;

    /// Get the term number of this leader
    /// [O3] the term in specifications
    spec fn term_spec(&self) -> Self::Term;

    fn term(&self) -> (r: Self::Term)
        ensures r == <Self as RaftLeaderId>::term_spec(self);

    /// Get the node ID of this leader
    /// [O3] the node id in specifications
    spec fn node_id_spec(&self) -> Self::NodeId;

    fn node_id(&self) -> (r: &Self::NodeId)
        ensures *r == <Self as RaftLeaderId>::node_id_spec(self);

    /// Convert this leader ID to a committed leader ID.
    ///
    /// This is used when it has been granted by a quorum.
    /// [O3] `to_committed` in specifications
    spec fn to_committed_spec(&self) -> Self::Committed;

    fn to_committed(&self) -> (r: Self::Committed)
        ensures r == <Self as RaftLeaderId>::to_committed_spec(self);
}

/// Extension methods for [`RaftLeaderId`].
///
/// This trait is implemented for all types that implement [`RaftLeaderId`].
pub trait RaftLeaderIdExt: RaftLeaderId {
    /// Create a LeaderId with default Term and specified Node ID
    fn new_with_default_term(node_id: Self::NodeId) -> Self {
        Self::new(Self::Term::default(), node_id)
    }

    /// Create a new committed leader ID.
    fn new_committed(term: Self::Term, node_id: Self::NodeId) -> Self::Committed {
        Self::new(term, node_id).to_committed()
    }

    /// Get the node ID of this leader as an owned value.
    fn to_node_id(&self) -> Self::NodeId {
        self.node_id().clone()
    }
}

impl<T> RaftLeaderIdExt for T where T: RaftLeaderId {}

} // verus!

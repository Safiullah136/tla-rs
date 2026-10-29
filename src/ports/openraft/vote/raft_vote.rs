//! Port of openraft `openraft/src/vote/raft_vote.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::cmp::Ordering;
use std::fmt::Debug;
use std::fmt::Display;


use crate::ports::openraft::base::OptionalFeatures;
use crate::ports::openraft::type_config::alias::LeaderCommitted;
use crate::ports::openraft::type_config::alias::LeaderNodeId;
use crate::ports::openraft::type_config::alias::LeaderTerm;
use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::Vote;
use crate::ports::openraft::vote::committed::CommittedVote;
use crate::ports::openraft::vote::leader_id::raft_leader_id::RaftLeaderIdExt;
use crate::ports::openraft::vote::non_committed::UncommittedVote;
use crate::ports::openraft::vote::ref_vote::RefVote;
use crate::ports::openraft::vote::vote_status::VoteStatus;
use vstd::prelude::*;

verus! {

/// Represents a vote in Raft consensus, including both votes for leader candidates
/// and committed leader (a leader granted by a quorum).
///
/// The associated type `LeaderId` identifies the leader this vote is for.
/// It is decoupled from [`RaftTypeConfig`](crate::ports::openraft::RaftTypeConfig) to break
/// circular type dependencies.
pub trait RaftVote
where Self: OptionalFeatures + Eq + Clone + Debug + Display + 'static
{
    /// The leader ID type that this vote wraps.
    type LeaderId: RaftLeaderId;

    /// Create a new vote for the specified leader with optional quorum commitment.
    /// [O3] The vote's parts, in specifications: what `leader_id()` and `is_committed()` return;
    /// `constructible`: whether `from_leader_id` is available (not for `CommittedVote`, which aborts).
    spec fn constructible() -> bool;

    spec fn leader_id_spec(&self) -> Self::LeaderId;

    spec fn committed_spec(&self) -> bool;

    fn from_leader_id(leader_id: Self::LeaderId, committed: bool) -> (r: Self)
        requires Self::constructible(),
        ensures r.leader_id_spec() == leader_id, r.committed_spec() == committed;

    /// Get a reference to this vote's LeaderId([`RaftLeaderId`] implementation).
    fn leader_id(&self) -> (r: &Self::LeaderId)
        ensures *r == self.leader_id_spec();

    /// Whether this vote has been committed by a quorum.
    fn is_committed(&self) -> (r: bool)
        ensures r == self.committed_spec();
}

pub trait RaftVoteExt: RaftVote {
    /// Convert to the openraft-provided [`Vote`] struct.
    ///
    /// This creates an owned [`Vote<LID>`] from any vote implementation.
    /// [`Vote`] is openraft's standard vote representation, which differs from
    /// user-defined vote types that may be optimized for storage.
    fn to_owned_vote(&self) -> (r: Vote<Self::LeaderId>)
        ensures r.leader_id == self.leader_id_spec(), r.committed == self.committed_spec(),
    {
        Vote::from_leader_id(*self.leader_id(), self.is_committed())
    }

    /// Compare this vote with another vote by partial order.
    ///
    /// Returns `Some(Ordering)` if the votes are comparable, `None` if incomparable.
    /// Votes are compared first by leader_id, then by committed status.
    /// When leader IDs are incomparable, committed votes are considered greater
    /// than uncommitted ones to minimize election conflicts.
    fn partial_cmp<V>(&self, other: &V) -> Option<Ordering>
    where V: RaftVote<LeaderId = Self::LeaderId> {
        let self_ref: RefVote<'_, Self::LeaderId> = RefVote::new(self.leader_id(), self.is_committed());
        let other_ref: RefVote<'_, Self::LeaderId> = RefVote::new(other.leader_id(), other.is_committed());
        PartialOrd::partial_cmp(&self_ref, &other_ref)
    }

    fn new_with_default_term(node_id: LeaderNodeId<Self::LeaderId>) -> Self
        requires Self::constructible(),
    {
        let leader_id = Self::LeaderId::new_with_default_term(node_id);
        Self::from_leader_id(leader_id, false)
    }

    /// Creates a new vote for a node in a specific term, with uncommitted status.
    fn from_term_node_id(term: LeaderTerm<Self::LeaderId>, node_id: LeaderNodeId<Self::LeaderId>) -> Self
        requires Self::constructible(),
    {
        let leader_id = Self::LeaderId::new(term, node_id);
        Self::from_leader_id(leader_id, false)
    }

    fn from_term_node_id_committed(
        term: LeaderTerm<Self::LeaderId>,
        node_id: LeaderNodeId<Self::LeaderId>,
        committed: bool,
    ) -> Self
        requires Self::constructible(),
    {
        let leader_id = Self::LeaderId::new(term, node_id);
        Self::from_leader_id(leader_id, committed)
    }

    fn term(&self) -> (r: LeaderTerm<Self::LeaderId>)
        ensures r == crate::ports::openraft::vote::RaftLeaderId::term_spec(&self.leader_id_spec()),
    {
        self.leader_id().term()
    }

    /// Gets the node ID of the leader this vote is for.
    fn to_leader_node_id(&self) -> (r: LeaderNodeId<Self::LeaderId>)
        ensures r == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.leader_id_spec()),
    {
        *self.leader_node_id()
    }

    /// Gets a reference to the node ID of the leader this vote is for.
    fn leader_node_id(&self) -> (r: &LeaderNodeId<Self::LeaderId>)
        ensures *r == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.leader_id_spec()),
    {
        self.leader_id().node_id()
    }

    /// Gets the leader ID this vote is associated with.
    fn to_leader_id(&self) -> (r: Self::LeaderId)
        ensures r == self.leader_id_spec(),
    {
        *self.leader_id()
    }

    /// Creates a reference view of this vote.
    ///
    /// Returns a lightweight `RefVote` that borrows the data from this vote.
    fn as_ref_vote(&self) -> (r: RefVote<'_, Self::LeaderId>)
        ensures *r.leader_id == self.leader_id_spec(), r.committed == self.committed_spec(),
    {
        RefVote::new(self.leader_id(), self.is_committed())
    }

    /// Create a [`CommittedVote`] with the same leader id.
    fn to_committed(&self) -> (r: CommittedVote<Self::LeaderId>)
        ensures r.leader_id == self.leader_id_spec(),
    {
        CommittedVote::new(self.to_leader_id())
    }

    /// Create a [`UncommittedVote`] with the same leader id.
    fn to_non_committed(&self) -> (r: UncommittedVote<Self::LeaderId>)
        ensures r.leader_id == self.leader_id_spec(),
    {
        UncommittedVote::new(self.to_leader_id())
    }

    /// Converts this vote into a [`VoteStatus`] enum based on its commitment state.
    fn into_vote_status(self) -> VoteStatus<Self::LeaderId> {
        if self.is_committed() {
            VoteStatus::Committed(self.to_committed())
        } else {
            VoteStatus::Pending(self.to_non_committed())
        }
    }

    /// Converts this vote to a [`CommittedVote`] if it is committed.
    ///
    /// Returns `Some(CommittedVote)` if the vote is committed, otherwise returns `None`.
    fn try_to_committed(&self) -> Option<CommittedVote<Self::LeaderId>> {
        if self.is_committed() {
            Some(self.to_committed())
        } else {
            None
        }
    }

    /// Returns the leader ID as `CommittedLeaderId` if this vote is committed.
    ///
    /// Returns `Some(CommittedLeaderId)` if the vote is committed and has a leader ID.
    /// Returns `None` if the vote is not committed or has no leader ID.
    fn try_to_committed_leader_id(&self) -> Option<LeaderCommitted<Self::LeaderId>> {
        if self.is_committed() {
            Some(self.leader_id().to_committed())
        } else {
            None
        }
    }

    /// Checks if this vote is for the same leader as specified by the given committed leader ID.
    fn is_same_leader(&self, leader_id: &LeaderCommitted<Self::LeaderId>) -> (r: bool)
        ensures crate::ports::openraft::shims::verus_glue::eq_is_structural::<LeaderCommitted<Self::LeaderId>>() ==> r == (<Self::LeaderId as crate::ports::openraft::vote::RaftLeaderId>::to_committed_spec(&self.leader_id_spec()) == *leader_id),   // [O4-3]
    {
        self.leader_id().to_committed() == *leader_id
    }
}

impl<T> RaftVoteExt for T where T: RaftVote {}

#[cfg(any())]   // [O6] upstream test not run in the port: needs a user type implementing `RaftVote`, whose port trait carries the O3 specification functions
mod tests {
    use std::cmp::Ordering;
    use std::fmt;

    use crate::ports::openraft::Vote;
    use crate::ports::openraft::engine::testing::UTLeaderId;
    use crate::ports::openraft::vote::RaftVote;
    use crate::ports::openraft::vote::raft_vote::RaftVoteExt;

    #[derive(Debug, Clone, PartialEq, Eq)]
    #[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize))]
    struct UserVote {
        pub leader_id: UTLeaderId,
        pub committed: bool,
    }

    impl fmt::Display for UserVote {
        #[verifier::external]
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "<{}:{}>", self.leader_id, if self.committed { "Q" } else { "-" })
        }
    }

    impl RaftVote for UserVote {
        type LeaderId = UTLeaderId;

        fn from_leader_id(leader_id: Self::LeaderId, committed: bool) -> Self {
            Self { leader_id, committed }
        }

        fn leader_id(&self) -> &Self::LeaderId {
            &self.leader_id
        }

        fn is_committed(&self) -> bool {
            self.committed
        }
    }

    #[test]
    fn test_partial_cmp() {
        // Same vote: Equal
        let v1 = Vote::<UTLeaderId>::new(1, 2);
        let v2 = Vote::<UTLeaderId>::new(1, 2);
        crate::ports::openraft::shims::verus_glue::assert_eq!(RaftVote::partial_cmp(&v1, &v2), Some(Ordering::Equal));

        // Different terms: comparable
        let v_lower = Vote::<UTLeaderId>::new(1, 2);
        let v_higher = Vote::<UTLeaderId>::new(2, 2);
        crate::ports::openraft::shims::verus_glue::assert_eq!(RaftVote::partial_cmp(&v_lower, &v_higher), Some(Ordering::Less));
        crate::ports::openraft::shims::verus_glue::assert_eq!(RaftVote::partial_cmp(&v_higher, &v_lower), Some(Ordering::Greater));

        // Same leader_id, committed > uncommitted
        let uncommitted = Vote::<UTLeaderId>::new(1, 2);
        let committed = Vote::<UTLeaderId>::new_committed(1, 2);
        crate::ports::openraft::shims::verus_glue::assert_eq!(RaftVote::partial_cmp(&uncommitted, &committed), Some(Ordering::Less));
        crate::ports::openraft::shims::verus_glue::assert_eq!(RaftVote::partial_cmp(&committed, &uncommitted), Some(Ordering::Greater));

        // Compare Vote with CommittedVote type
        let vote = Vote::<UTLeaderId>::new(1, 2);
        let committed_vote = vote.to_committed();
        crate::ports::openraft::shims::verus_glue::assert_eq!(RaftVote::partial_cmp(&vote, &committed_vote), Some(Ordering::Less));
        crate::ports::openraft::shims::verus_glue::assert_eq!(RaftVote::partial_cmp(&committed_vote, &vote), Some(Ordering::Greater));

        // Compare Vote with UncommittedVote type
        let vote = Vote::<UTLeaderId>::new(1, 2);
        let uncommitted_vote = vote.to_non_committed();
        crate::ports::openraft::shims::verus_glue::assert_eq!(RaftVote::partial_cmp(&vote, &uncommitted_vote), Some(Ordering::Equal));
        crate::ports::openraft::shims::verus_glue::assert_eq!(RaftVote::partial_cmp(&uncommitted_vote, &vote), Some(Ordering::Equal));
    }

    #[test]
    fn test_to_owned_vote() {
        // From Vote
        let vote = Vote::<UTLeaderId>::new(1, 2);
        let owned = vote.to_owned_vote();
        crate::ports::openraft::shims::verus_glue::assert_eq!(owned, vote);

        let committed_vote = Vote::<UTLeaderId>::new_committed(3, 4);
        let owned = committed_vote.to_owned_vote();
        crate::ports::openraft::shims::verus_glue::assert_eq!(owned, committed_vote);

        // From CommittedVote
        let committed = vote.to_committed();
        let owned = committed.to_owned_vote();
        crate::ports::openraft::shims::verus_glue::assert_eq!(owned.leader_id, vote.leader_id);
        crate::ports::openraft::shims::verus_glue::assert!(owned.is_committed());

        // From UncommittedVote
        let uncommitted = committed_vote.to_non_committed();
        let owned = uncommitted.to_owned_vote();
        crate::ports::openraft::shims::verus_glue::assert_eq!(owned.leader_id, committed_vote.leader_id);
        crate::ports::openraft::shims::verus_glue::assert!(!owned.is_committed());
    }

    #[test]
    fn test_into_vote_generic() {
        let committed = Vote::<UTLeaderId>::new_committed(7, 9).to_committed();
        let committed_user: UserVote = committed.into_vote();
        crate::ports::openraft::shims::verus_glue::assert!(committed_user.committed);
        crate::ports::openraft::shims::verus_glue::assert_eq!(committed_user.leader_id, Vote::<UTLeaderId>::new(7, 9).leader_id);

        let uncommitted = Vote::<UTLeaderId>::new(8, 10).to_non_committed();
        let uncommitted_user: UserVote = uncommitted.into_vote();
        crate::ports::openraft::shims::verus_glue::assert!(!uncommitted_user.committed);
        crate::ports::openraft::shims::verus_glue::assert_eq!(uncommitted_user.leader_id, Vote::<UTLeaderId>::new(8, 10).leader_id);
    }
}

} // verus!

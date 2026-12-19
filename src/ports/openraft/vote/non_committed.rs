//! Port of openraft `openraft/src/vote/non_committed.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;

use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::Vote;
use crate::ports::openraft::vote::leader_id::raft_leader_id::RaftLeaderIdExt;
use crate::ports::openraft::vote::ref_vote::RefVote;
use vstd::prelude::*;

verus! {

/// Represents a non-committed Vote that has **NOT** been granted by a quorum.
///
/// The inner `Vote`'s attribute `committed` is always set to `false`
#[derive(Debug, Copy)]
#[derive(PartialEq, Eq)]
#[derive(PartialOrd)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct UncommittedVote<LID>
where LID: RaftLeaderId
{
    pub leader_id: LID,
}

impl<LID> Default for UncommittedVote<LID>
where
    LID: RaftLeaderId,
    LID::NodeId: Default,
{
    fn default() -> Self {
        Self {
            leader_id: LID::new_with_default_term(LID::NodeId::default()),
        }
    }
}

impl<LID> UncommittedVote<LID>
where LID: RaftLeaderId
{
    pub(crate) fn new(leader_id: LID) -> (r: Self)
        ensures r.leader_id == leader_id,
    {
        Self { leader_id }
    }

    /// Convert to the user-facing vote type.
    pub(crate) fn into_vote<V: RaftVote<LeaderId = LID>>(self) -> (r: V)
        requires V::constructible(),
        ensures r.leader_id_spec() == self.leader_id, !r.committed_spec(),
    {
        V::from_leader_id(self.leader_id, false)
    }

    pub(crate) fn into_internal_vote(self) -> (r: Vote<LID>)
        ensures r.leader_id == self.leader_id, r.committed == false,
    {
        Vote::from_leader_id(self.leader_id, false)
    }
}

impl<LID> RaftVote for UncommittedVote<LID>
where LID: RaftLeaderId
{
    type LeaderId = LID;

    open spec fn constructible() -> bool { false }   // [O3] `from_leader_id` ignores `committed`: not built through the generic path (as `CommittedVote`)

    open spec fn leader_id_spec(&self) -> LID { self.leader_id }

    open spec fn committed_spec(&self) -> bool { false }

    fn from_leader_id(leader_id: LID, _committed: bool) -> (r: Self)
        ensures r.leader_id_spec() == leader_id, r.committed_spec() == _committed,
    {
        proof { assert(Self::constructible()); }   // [O3] the precondition is false: unreachable
        Self { leader_id }
    }

    fn leader_id(&self) -> &LID {
        &self.leader_id
    }

    fn is_committed(&self) -> bool {
        false
    }
}

#[verifier::external]
impl<LID> fmt::Display for UncommittedVote<LID>
where LID: RaftLeaderId
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ref_vote = RefVote::new(&self.leader_id, false);
        ref_vote.fmt(f)
    }
}

// [O3] The derived order (std's `derive(PartialOrd)`: lexicographic over the fields; trusted)
impl<LID> vstd::std_specs::cmp::PartialOrdSpecImpl<UncommittedVote<LID>> for UncommittedVote<LID>
where LID: RaftLeaderId
{
    open spec fn obeys_partial_cmp_spec() -> bool { <LID as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() }
    open spec fn partial_cmp_spec(&self, other: &UncommittedVote<LID>) -> Option<core::cmp::Ordering> {
        <LID as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.leader_id, &other.leader_id)
    }
}

// [O3, T16] the derived `Clone` written out as the copy it is, with its specification (Verus specifies
// no derived `Clone` of a generic type)
impl<LID> Clone for UncommittedVote<LID>
where LID: RaftLeaderId
{
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        *self
    }
}

// [O3] The derived equality (std's `derive(PartialEq)`: field-wise; trusted)
impl<LID> vstd::std_specs::cmp::PartialEqSpecImpl<UncommittedVote<LID>> for UncommittedVote<LID>
where LID: RaftLeaderId
{
    open spec fn obeys_eq_spec() -> bool { <LID as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec() }
    open spec fn eq_spec(&self, other: &UncommittedVote<LID>) -> bool {
        <LID as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.leader_id, &other.leader_id)
    }
}

} // verus!

//! Port of openraft `openraft/src/vote/committed.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::cmp::Ordering;
use std::fmt;

use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use crate::ports::openraft::vote::Vote;
use crate::ports::openraft::vote::leader_id::raft_leader_id::RaftLeaderIdExt;
use crate::ports::openraft::vote::ref_vote::RefVote;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

/// Represents a committed Vote that has been accepted by a quorum.
///
/// The inner `Vote`'s attribute `committed` is always set to `true`
#[derive(Debug, Copy)]
#[derive(PartialEq, Eq)]
#[derive(PartialOrd)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct CommittedVote<LID>
where LID: RaftLeaderId
{
    pub leader_id: LID,
}

impl<LID> Default for CommittedVote<LID>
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

/// The `CommittedVote` is totally ordered.
///
/// Because:
/// - any two quorums have common elements,
/// - and the `CommittedVote` is accepted by a quorum,
/// - and a `Vote` is granted if it is greater than the old one.
#[allow(clippy::derive_ord_xor_partial_ord)]
impl<LID> Ord for CommittedVote<LID>
where LID: RaftLeaderId
{
    // [O3] trusted: total only when the leader-id order is total (openraft's own assumption, stated in
    // the comment above; the adv leader id of this type configuration is totally ordered), which the
    // generic `unwrap` cannot show for a partial `LID`
    #[verifier::external_body]
    fn cmp(&self, other: &Self) -> Ordering {
        let self_ref = RefVote::new(&self.leader_id, true);
        let other_ref = RefVote::new(&other.leader_id, true);
        self_ref.partial_cmp(&other_ref).unwrap_glue()
    }
}

impl<LID> CommittedVote<LID>
where LID: RaftLeaderId
{
    pub(crate) fn new(leader_id: LID) -> (r: Self)
        ensures r.leader_id == leader_id,
    {
        Self { leader_id }
    }

    pub(crate) fn committed_leader_id(&self) -> (r: LID::Committed)
        ensures r == self.leader_id.to_committed_spec(),
    {
        self.leader_id().to_committed()
    }

    #[allow(dead_code)]
    pub(crate) fn node_id(&self) -> &LID::NodeId {
        self.leader_id.node_id()
    }

    /// Convert to the user-facing vote type.
    pub(crate) fn into_vote<V: RaftVote<LeaderId = LID>>(self) -> (r: V)
        requires V::constructible(),
        ensures r.leader_id_spec() == self.leader_id, r.committed_spec(),
    {
        V::from_leader_id(self.leader_id, true)
    }

    pub(crate) fn into_internal_vote(self) -> (r: Vote<LID>)
        ensures r.leader_id == self.leader_id, r.committed == true,
    {
        Vote::from_leader_id(self.leader_id, true)
    }
}

#[verifier::external]
impl<LID> fmt::Display for CommittedVote<LID>
where LID: RaftLeaderId
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ref_vote = RefVote::new(&self.leader_id, true);
        ref_vote.fmt(f)
    }
}

impl<LID> RaftVote for CommittedVote<LID>
where LID: RaftLeaderId
{
    type LeaderId = LID;

    open spec fn constructible() -> bool { false }

    open spec fn leader_id_spec(&self) -> LID { self.leader_id }

    open spec fn committed_spec(&self) -> bool { true }

    fn from_leader_id(_leader_id: LID, _committed: bool) -> Self {
        proof { assert(Self::constructible()); }   // [O3] the precondition is false: unreachable
        crate::ports::openraft::shims::verus_glue::unreachable!("CommittedVote should only be built from a Vote")
    }

    fn leader_id(&self) -> &LID {
        &self.leader_id
    }

    fn is_committed(&self) -> bool {
        true
    }
}

// [O2] order spec deferred (O4): `obeys_cmp_spec` is false, the exec result unconstrained in proofs
impl<LID> vstd::std_specs::cmp::OrdSpecImpl for CommittedVote<LID>
where LID: RaftLeaderId
{
    open spec fn obeys_cmp_spec() -> bool { false }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering { arbitrary() }
}

// [O3] The derived order (std's `derive(PartialOrd)`: lexicographic over the fields; trusted)
impl<LID> vstd::std_specs::cmp::PartialOrdSpecImpl<CommittedVote<LID>> for CommittedVote<LID>
where LID: RaftLeaderId
{
    open spec fn obeys_partial_cmp_spec() -> bool { <LID as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() }
    open spec fn partial_cmp_spec(&self, other: &CommittedVote<LID>) -> Option<core::cmp::Ordering> {
        <LID as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.leader_id, &other.leader_id)
    }
}

// [O3, T16] the derived `Clone` written out as the copy it is, with its specification (Verus specifies
// no derived `Clone` of a generic type)
impl<LID> Clone for CommittedVote<LID>
where LID: RaftLeaderId
{
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        *self
    }
}

// [O3] The derived equality (std's `derive(PartialEq)`: field-wise; trusted)
impl<LID> vstd::std_specs::cmp::PartialEqSpecImpl<CommittedVote<LID>> for CommittedVote<LID>
where LID: RaftLeaderId
{
    open spec fn obeys_eq_spec() -> bool { <LID as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec() }
    open spec fn eq_spec(&self, other: &CommittedVote<LID>) -> bool {
        <LID as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.leader_id, &other.leader_id)
    }
}

} // verus!

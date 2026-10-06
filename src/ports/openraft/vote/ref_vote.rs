//! Port of openraft `openraft/src/vote/ref_vote.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::cmp::Ordering;
use std::fmt;

use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::Vote;
use crate::ports::openraft::vote::raft_vote::RaftVote;
use vstd::prelude::*;

verus! {

/// Similar to [`Vote`] but with a reference to the `LeaderId`,
/// and provide ordering and display implementation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RefVote<'a, LID>
where LID: RaftLeaderId
{
    pub leader_id: &'a LID,
    pub committed: bool,
}

impl<'a, LID> RefVote<'a, LID>
where LID: RaftLeaderId
{
    pub(crate) fn new(leader_id: &'a LID, committed: bool) -> (r: Self)
        ensures r.leader_id == leader_id, r.committed == committed,
    {
        Self { leader_id, committed }
    }

    pub(crate) fn is_committed(&self) -> bool {
        self.committed
    }

    #[allow(dead_code)]
    pub(crate) fn to_owned(&self) -> Vote<LID> {
        Vote::from_leader_id(self.leader_id.clone(), self.committed)
    }
}

// Commit votes have a total order relation with all other votes
impl<'a, LID> PartialOrd for RefVote<'a, LID>
where LID: RaftLeaderId
{
    #[inline]
    // [O3] trusted residue: the 15-line body below is transcribed into `ref_vote_cmp_spec` (the order every
    // caller sees through `PartialOrdSpecImpl`); Verus does not connect this impl's inherited postcondition
    // to the specification for the lifetime-carrying type (probes 2026-10-06; the same body verifies in a
    // standalone file), while callers do see it (probe var13)
    #[verifier::external_body]
    fn partial_cmp(&self, other: &RefVote<'a, LID>) -> Option<Ordering> {
        match PartialOrd::partial_cmp(&self.leader_id, &other.leader_id) {
            Some(Ordering::Equal) => PartialOrd::partial_cmp(&self.committed, &other.committed),
            None => {
                // If two leader_id are not comparable, they won't both be granted(committed).
                // Therefore use `committed` to determine greatness to minimize election conflict.
                match (self.committed, other.committed) {
                    (false, false) => None,
                    (true, false) => Some(Ordering::Greater),
                    (false, true) => Some(Ordering::Less),
                    (true, true) => None,
                }
            }
            // Some(non-equal)
            cmp => cmp,
        }
    }
}

#[verifier::external]
impl<LID> fmt::Display for RefVote<'_, LID>
where LID: RaftLeaderId
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "<{}:{}>",
            self.leader_id,
            if self.is_committed() { "Q" } else { "-" }
        )
    }
}

// [O3] The vote order (`RefVote::partial_cmp`): leader ids first; two incomparable leader ids are
// ordered by the committed flag (a committed vote above an uncommitted one); two committed or two
// uncommitted votes with incomparable leader ids are incomparable.
pub open spec fn ref_vote_cmp_spec<LID: RaftLeaderId>(a: LID, ac: bool, b: LID, bc: bool) -> Option<core::cmp::Ordering> {
    match <LID as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) {
        Some(core::cmp::Ordering::Equal) => if ac == bc { Some(core::cmp::Ordering::Equal) } else if ac { Some(core::cmp::Ordering::Greater) } else { Some(core::cmp::Ordering::Less) },
        None => match (ac, bc) {
            (false, false) => None,
            (true, false) => Some(core::cmp::Ordering::Greater),
            (false, true) => Some(core::cmp::Ordering::Less),
            (true, true) => None,
        },
        o => o,
    }
}

impl<'a, LID> vstd::std_specs::cmp::PartialOrdSpecImpl<RefVote<'a, LID>> for RefVote<'a, LID>
where LID: RaftLeaderId
{
    open spec fn obeys_partial_cmp_spec() -> bool { <LID as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() }
    open spec fn partial_cmp_spec(&self, other: &RefVote<'a, LID>) -> Option<core::cmp::Ordering> {
        ref_vote_cmp_spec(*self.leader_id, self.committed, *other.leader_id, other.committed)
    }
}

// [O3] The derived equality (std's `derive(PartialEq)`: field-wise; trusted)
impl<'a, LID> vstd::std_specs::cmp::PartialEqSpecImpl<RefVote<'a, LID>> for RefVote<'a, LID>
where LID: RaftLeaderId
{
    open spec fn obeys_eq_spec() -> bool { <LID as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec() }
    open spec fn eq_spec(&self, other: &RefVote<'a, LID>) -> bool {
        <LID as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(self.leader_id, other.leader_id) && <bool as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.committed, &other.committed)
    }
}

} // verus!

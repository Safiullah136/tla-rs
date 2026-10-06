//! Port of openraft `openraft/src/errors/reject_vote.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::type_config::alias::VoteOf;
use vstd::prelude::*;

verus! {

/// The local vote is greater than the received vote.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct RejectVote {
    pub higher: VoteOf,
}


// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

#[verifier::external]
impl std::fmt::Display for RejectVote {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // reject_vote.rs:7
        write!(f, "reject vote: local vote {} is >= the received vote", self.higher)
    }
}

impl std::error::Error for RejectVote {}

} // verus!

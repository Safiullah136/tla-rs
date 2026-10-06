//! Port of openraft `openraft/src/errors/reject_append_entries.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::shims::peel_off::Peel;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::errors::ConflictingLogId;
use crate::ports::openraft::errors::RejectVote;
use crate::ports::openraft::raft::StreamAppendError;
use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RejectAppendEntries {
    RejectVote(RejectVote),

    ConflictingLogId(ConflictingLogId),
}

impl From<RejectVote> for RejectAppendEntries {
    fn from(r: RejectVote) -> Self {
        RejectAppendEntries::RejectVote(r)
    }
}

impl From<RejectAppendEntries> for StreamAppendError {
    fn from(e: RejectAppendEntries) -> Self {
        match e {
            RejectAppendEntries::RejectVote(r) => StreamAppendError::HigherVote(r.higher),
            RejectAppendEntries::ConflictingLogId(c) => StreamAppendError::Conflict(c.expect),
        }
    }
}

/// Peel off `RejectVote`, leaving `ConflictingLogId` as the residual.
impl Peel for RejectAppendEntries {
    type Peeled = RejectVote;
    type Residual = ConflictingLogId;

    fn peel(self) -> Result<ConflictingLogId, RejectVote> {
        match self {
            RejectAppendEntries::RejectVote(e) => Err(e),
            RejectAppendEntries::ConflictingLogId(e) => Ok(e),
        }
    }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::convert::FromSpecImpl<RejectVote> for RejectAppendEntries
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: RejectVote) -> Self { arbitrary() }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::convert::FromSpecImpl<RejectAppendEntries> for StreamAppendError
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: RejectAppendEntries) -> Self { arbitrary() }
}


// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

#[verifier::external]
impl std::fmt::Display for RejectAppendEntries {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            // reject_append_entries.rs:10
            Self::RejectVote(e) => write!(f, "reject AppendEntries by a greater vote: {}", e),
            // reject_append_entries.rs:13
            Self::ConflictingLogId(e) => write!(f, "reject AppendEntries due to conflicting log id: {}", e),
        }
    }
}

impl std::error::Error for RejectAppendEntries {}

} // verus!

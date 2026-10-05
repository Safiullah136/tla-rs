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

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RejectAppendEntries<C: RaftTypeConfig> {
    RejectVote(RejectVote<C>),

    ConflictingLogId(ConflictingLogId<C>),
}

impl<C: RaftTypeConfig> From<RejectVote<C>> for RejectAppendEntries<C> {
    fn from(r: RejectVote<C>) -> Self {
        RejectAppendEntries::RejectVote(r)
    }
}

impl<C: RaftTypeConfig> From<RejectAppendEntries<C>> for StreamAppendError<C> {
    fn from(e: RejectAppendEntries<C>) -> Self {
        match e {
            RejectAppendEntries::RejectVote(r) => StreamAppendError::HigherVote(r.higher),
            RejectAppendEntries::ConflictingLogId(c) => StreamAppendError::Conflict(c.expect),
        }
    }
}

/// Peel off `RejectVote`, leaving `ConflictingLogId` as the residual.
impl<C: RaftTypeConfig> Peel for RejectAppendEntries<C> {
    type Peeled = RejectVote<C>;
    type Residual = ConflictingLogId<C>;

    fn peel(self) -> Result<ConflictingLogId<C>, RejectVote<C>> {
        match self {
            RejectAppendEntries::RejectVote(e) => Err(e),
            RejectAppendEntries::ConflictingLogId(e) => Ok(e),
        }
    }
}

// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

impl<C: RaftTypeConfig> std::fmt::Display for RejectAppendEntries<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            // reject_append_entries.rs:10
            Self::RejectVote(e) => write!(f, "reject AppendEntries by a greater vote: {}", e),
            // reject_append_entries.rs:13
            Self::ConflictingLogId(e) => write!(f, "reject AppendEntries due to conflicting log id: {}", e),
        }
    }
}

impl<C: RaftTypeConfig> std::error::Error for RejectAppendEntries<C> {}

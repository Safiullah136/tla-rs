//! Port of openraft `openraft/src/raft/message/stream_append_error.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;

use crate::ports::openraft::shims::peel_off::Peel;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::errors::ConflictingLogId;
use crate::ports::openraft::errors::RejectVote;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use vstd::prelude::*;

verus! {

/// Error type for stream append entries.
///
/// When this error is returned, the stream is terminated.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum StreamAppendError {
    /// Log conflict at the given prev_log_id.
    ///
    /// The follower's log at this position does not match the leader's.
    Conflict(LogIdOf),

    /// The follower has a higher vote than the sender's.
    HigherVote(VoteOf),
}

#[verifier::external]
impl fmt::Display for StreamAppendError
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StreamAppendError::Conflict(log_id) => {
                write!(f, "Conflict({})", log_id)
            }
            StreamAppendError::HigherVote(vote) => {
                write!(f, "HigherVote({})", vote)
            }
        }
    }
}

/// Peel off `RejectVote`, leaving `ConflictingLogId` as the residual.
impl Peel for StreamAppendError {
    type Peeled = RejectVote;
    type Residual = ConflictingLogId;

    fn peel(self) -> Result<ConflictingLogId, RejectVote> {
        match self {
            StreamAppendError::HigherVote(vote) => Err(RejectVote { higher: vote }),
            StreamAppendError::Conflict(log_id) => Ok(ConflictingLogId {
                expect: log_id,
                local: None,
            }),
        }
    }
}

} // verus!

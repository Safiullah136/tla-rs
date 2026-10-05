//! Port of openraft `openraft/src/errors/precondition_failed.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::type_config::alias::CommittedLeaderIdOf;
use crate::ports::openraft::type_config::alias::LogIdOf;

/// A [`Precondition`] is not satisfied by the current Raft state.
///
/// [`Precondition`]: `crate::ports::openraft::raft::Precondition`
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum PreconditionFailed<C>
where C: RaftTypeConfig
{
    /// The established leader is not the one [`Precondition::CommittedLeaderId`] required.
    ///
    /// `actual` is `None` when this node's vote is not committed, i.e. it has no established
    /// leader.
    ///
    /// [`Precondition::CommittedLeaderId`]: `crate::ports::openraft::raft::Precondition::CommittedLeaderId`
    CommittedLeaderIdMismatch {
        expected: CommittedLeaderIdOf<C>,
        actual: Option<CommittedLeaderIdOf<C>>,
    },

    /// The last log id is not the one [`Precondition::LastLogId`] required.
    ///
    /// [`Precondition::LastLogId`]: `crate::ports::openraft::raft::Precondition::LastLogId`
    LastLogIdMismatch {
        expected: Option<LogIdOf<C>>,
        actual: Option<LogIdOf<C>>,
    },

    /// The effective membership is not the one [`Precondition::LastMembershipLogId`] required,
    /// meaning another membership change was proposed in between.
    ///
    /// [`Precondition::LastMembershipLogId`]: `crate::ports::openraft::raft::Precondition::LastMembershipLogId`
    LastMembershipLogIdMismatch {
        expected: Option<LogIdOf<C>>,
        actual: Option<LogIdOf<C>>,
    },
}

// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

impl<C> std::fmt::Display for PreconditionFailed<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            // precondition_failed.rs:23
            Self::CommittedLeaderIdMismatch { expected, actual } => {
                write!(f, "committed leader id mismatch: expected: {}, actual: {}", expected, actual.display())
            }
            // precondition_failed.rs:32
            Self::LastLogIdMismatch { expected, actual } => {
                write!(f, "last log id mismatch: expected: {}, actual: {}", expected.display(), actual.display())
            }
            // precondition_failed.rs:42
            Self::LastMembershipLogIdMismatch { expected, actual } => write!(
                f,
                "last membership log id mismatch: expected: {}, actual: {}",
                expected.display(),
                actual.display()
            ),
        }
    }
}

impl<C> std::error::Error for PreconditionFailed<C> where C: RaftTypeConfig {}

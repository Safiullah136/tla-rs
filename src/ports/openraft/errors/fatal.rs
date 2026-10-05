//! Port of openraft `openraft/src/errors/fatal.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::StorageError;

/// Unrecoverable error that causes Raft to shut down.
///
/// When a `Fatal` error occurs, the Raft node stops processing requests and enters a stopped state.
/// Applications should monitor for fatal errors and initiate graceful shutdown when detected.
///
/// # Variants
///
/// - `StorageError`: Underlying storage (log or state machine) encountered an error
/// - `Panicked`: Raft core task panicked due to a programming error
/// - `Stopped`: Raft was explicitly shut down via [`Raft::shutdown`]
///
/// [`Raft::shutdown`]: crate::ports::openraft::Raft::shutdown
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum Fatal<C>
where C: RaftTypeConfig
{
    /// Storage error that caused the Raft node to stop.
    StorageError(StorageError<C>),

    /// Raft node panicked and stopped.
    Panicked,

    /// Raft stopped normally.
    Stopped,
}

// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

impl<C> std::fmt::Display for Fatal<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::StorageError(e) => std::fmt::Display::fmt(e, f),
            // fatal.rs:12
            Self::Panicked => write!(f, "panicked"),
            // fatal.rs:14
            Self::Stopped => write!(f, "raft stopped"),
        }
    }
}

impl<C> std::error::Error for Fatal<C> where C: RaftTypeConfig {}

impl<C> From<StorageError<C>> for Fatal<C>
where C: RaftTypeConfig
{
    fn from(e: StorageError<C>) -> Self {
        Self::StorageError(e)
    }
}

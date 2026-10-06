//! Port of openraft `openraft/src/errors/fatal.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::StorageError;
use vstd::prelude::*;

verus! {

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
pub enum Fatal
{
    /// Storage error that caused the Raft node to stop.
    StorageError(StorageError),

    /// Raft node panicked and stopped.
    Panicked,

    /// Raft stopped normally.
    Stopped,
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::convert::FromSpecImpl<StorageError> for Fatal
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: StorageError) -> Self { arbitrary() }
}


// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

#[verifier::external]
impl std::fmt::Display for Fatal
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

impl std::error::Error for Fatal{}

impl From<StorageError> for Fatal
{
    fn from(e: StorageError) -> Self {
        Self::StorageError(e)
    }
}

} // verus!

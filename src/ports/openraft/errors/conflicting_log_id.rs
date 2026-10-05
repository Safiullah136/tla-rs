//! Port of openraft `openraft/src/errors/conflicting_log_id.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::type_config::alias::LogIdOf;

/// The follower's log does not match the leader's at the given index.
///
/// The follower rejects an `AppendEntries` request because `prev_log_id` from the
/// leader is not present in its local log.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct ConflictingLogId<C: RaftTypeConfig> {
    pub expect: LogIdOf<C>,
    pub local: Option<LogIdOf<C>>,
}

// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

impl<C: RaftTypeConfig> std::fmt::Display for ConflictingLogId<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // conflicting_log_id.rs:10
        write!(f, "conflicting log-id: local={:?} should be: {:?}", self.local, self.expect)
    }
}

impl<C: RaftTypeConfig> std::error::Error for ConflictingLogId<C> {}

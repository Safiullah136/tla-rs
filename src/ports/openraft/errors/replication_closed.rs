//! Port of openraft `openraft/src/errors/replication_closed.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use vstd::prelude::*;

verus! {
/// Replication is closed intentionally.
///
/// No further replication action should be taken.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ReplicationClosed {
    pub reason: String,
}

impl ReplicationClosed {
    /// Create a new ReplicationClosed error with the given reason.
    #[verifier::external_body]   // [O4-8] the reason's `to_string` (no std specification)
    pub fn new(reason: impl ToString) -> Self {
        Self {
            reason: reason.to_string(),
        }
    }
}

} // verus!

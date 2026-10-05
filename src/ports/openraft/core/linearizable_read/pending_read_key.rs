//! Port of openraft `openraft/src/core/linearizable_read/pending_read_key.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

/// Orders pending reads by quorum-acknowledgement threshold and insertion sequence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct PendingReadKey<I> {
    pub(super) min_quorum_acked_at: I,
    pub(super) sequence: u64,
}

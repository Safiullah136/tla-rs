//! Port of openraft `openraft/src/core/linearizable_read/pending_read_deadline_key.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

/// Orders pending reads by response deadline and insertion sequence.
///
/// A read's deadline is independent of its quorum-acknowledgement threshold, because
/// [`LinearizerOption::wait_timeout`] is chosen per request. This key therefore forms a secondary
/// index over the same reads, ordered by the instant at which each read must be answered.
///
/// [`LinearizerOption::wait_timeout`]: crate::ports::openraft::raft::linearizable_read::LinearizerOption
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct PendingReadDeadlineKey<I> {
    pub(super) deadline: I,
    pub(super) sequence: u64,
}

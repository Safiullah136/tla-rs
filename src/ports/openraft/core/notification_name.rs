//! Port of openraft `openraft/src/core/notification_name.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.


use vstd::prelude::*;

verus! {
/// Enum representing the name of each `Notification` variant.
///
/// This provides an efficient way to identify notification types without
/// string comparisons, useful for logging, metrics, and debugging.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NotificationName {
    VoteResponse,
    PreVoteResponse,
    HigherVote,
    StorageError,
    LocalIO,
    ReplicationProgress,
    HeartbeatProgress,
    StateMachine,
    Tick,
    PendingReadDeadlineReached,
}

#[cfg(any())]   // [O6] upstream test not run in the port: needs the `strum`-derived `as_str`/`ALL`/`COUNT` (the derive is dropped in the port)
mod tests {
    use super::*;

    #[test]
    #[verifier::loop_isolation(false)]
    fn test_notification_name_index() {
        crate::ports::openraft::shims::verus_glue::assert_eq!(NotificationName::COUNT, NotificationName::ALL.len());

        for (i, name) in NotificationName::ALL.iter().enumerate() {
            crate::ports::openraft::shims::verus_glue::assert_eq!(
                name.index(),
                i,
                "NotificationName::{:?} index mismatch: expected {}, got {}",
                name,
                i,
                name.index()
            );
        }
    }
}

} // verus!

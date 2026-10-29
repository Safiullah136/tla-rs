//! Port of openraft `openraft/src/core/linearizable_read/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

mod pending_read;
mod pending_read_deadline_key;
mod pending_read_deadline_notifier;
mod pending_read_key;
mod pending_read_queue;

pub(crate) use pending_read::PendingRead;
pub(crate) use pending_read_deadline_notifier::PendingReadDeadlineNotifier;
pub(crate) use pending_read_queue::PendingReadQueue;

#[cfg(test)]
mod pending_read_queue_test;

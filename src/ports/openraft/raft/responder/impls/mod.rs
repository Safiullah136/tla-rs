//! Port of openraft `openraft/src/raft/responder/impls/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

mod oneshot_responder;
mod progress_responder;

pub use oneshot_responder::OneshotResponder;
pub use progress_responder::ProgressResponder;

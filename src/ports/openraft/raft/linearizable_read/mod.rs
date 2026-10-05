//! Port of openraft `openraft/src/raft/linearizable_read/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! Defines the linearizable read protocol.

mod linearize_state;
mod linearizer;
mod linearizer_option;
mod read_log_id;

pub use linearize_state::LinearizeState;
pub use linearizer::Linearizer;
pub use linearizer_option::LinearizerOption;
pub use read_log_id::ReadLogId;

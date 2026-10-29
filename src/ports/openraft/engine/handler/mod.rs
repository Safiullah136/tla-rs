//! Port of openraft `openraft/src/engine/handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use vstd::prelude::*;

verus! {
pub(crate) mod establish_handler;
pub(crate) mod following_handler;
pub(crate) mod leader_handler;
pub(crate) mod log_handler;
pub(crate) mod replication_handler;
pub(crate) mod server_state_handler;
pub(crate) mod snapshot_handler;
pub(crate) mod vote_handler;

} // verus!

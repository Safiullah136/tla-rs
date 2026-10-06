//! Port of quorum-set 0.2.0 `src/progress/progress_stats.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use vstd::prelude::*;

verus! {
#[derive(Clone, Debug, Default)]
#[derive(PartialEq, Eq)]
pub struct ProgressStats {
    pub update_count: u64,
    pub move_count: u64,
    pub is_quorum_count: u64,
}

} // verus!

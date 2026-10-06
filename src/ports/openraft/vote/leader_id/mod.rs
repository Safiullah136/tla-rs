//! Port of openraft `openraft/src/vote/leader_id/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use vstd::prelude::*;

verus! {
pub mod leader_id_adv;
pub mod leader_id_std;

pub(crate) mod leader_id_cmp;
pub(crate) mod raft_committed_leader_id;
pub(crate) mod raft_leader_id;

} // verus!

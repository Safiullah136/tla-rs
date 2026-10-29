//! Port of quorum-set 0.2.0 `src/progress/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! Progress tracking over a [`QuorumSet`].
//!
//! [`VecProgress`] stores per-node progress values and keeps the greatest value
//! accepted by the configured quorum set. In Raft terms, it can be viewed as a
//! map from node ID to the latest replicated log ID.
//!
//! Normal progress updates are monotonic: an entry's progress may stay the same
//! or increase. `VecProgress` uses that rule to avoid unnecessary quorum
//! recalculation and sorting. The explicit reset API can move one entry backward
//! without lowering the recorded quorum-accepted value.
//!
//! This module is designed for small consensus memberships where a compact
//! vector is simpler than indexed storage.

#[cfg(doc)]
use crate::ports::openraft::quorum_set::QuorumSet;

mod display_vec_progress;
mod id_val;
mod progress_stats;
mod vec_progress;
mod vec_progress_entry;

pub use display_vec_progress::DisplayVecProgress;
pub use id_val::IdVal;
pub use vec_progress::VecProgress;
pub use vec_progress_entry::VecProgressEntry;
pub use vec_progress_entry::VecProgressEntryData;
use vstd::prelude::*;

verus! {

} // verus!

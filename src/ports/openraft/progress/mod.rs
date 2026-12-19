//! Port of openraft `openraft/src/progress/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! Progress tracks replication state, i.e., it can be considered a map of node id to already
//! replicated log id.
//!
//! The "progress" internally is a vector of scalar values.
//! The scalar value is monotonically incremental. Decreasing it is not allowed.
//! Optimization on calculating the quorum-accepted log id is done on this assumption.

pub(crate) mod entry;
pub(crate) mod inflight;
pub(crate) mod inflight_id;
pub(crate) mod stream_id;

pub(crate) use inflight::Inflight;
pub(crate) use crate::ports::openraft::quorum_set::IdVal;
pub(crate) use crate::ports::openraft::quorum_set::VecProgress;
pub(crate) use crate::ports::openraft::quorum_set::VecProgressEntry;
pub(crate) use crate::ports::openraft::quorum_set::VecProgressEntryData;
use vstd::prelude::*;

verus! {

} // verus!

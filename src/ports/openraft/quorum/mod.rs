//! Port of openraft `openraft/src/quorum/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! A quorum is a set of nodes a vote request or append-entries request has to contact to.
//! The most common quorum is **majority**.
//! A quorum set is a collection of quorums, e.g., the quorum set of the majority of `{a,b,c}` is
//! `{a,b}, {b,c}, {a,c}`.

pub(crate) use crate::ports::openraft::quorum_set::QuorumBridge;
pub(crate) use crate::ports::openraft::quorum_set::QuorumIntersection;
pub use crate::ports::openraft::quorum_set::QuorumSet;
use vstd::prelude::*;

verus! {

} // verus!

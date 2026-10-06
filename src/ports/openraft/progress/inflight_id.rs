//! Port of openraft `openraft/src/progress/inflight_id.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;
use std::fmt::Formatter;
use std::ops::Deref;
use vstd::prelude::*;

verus! {

/// Unique identifier for an inflight replication request.
///
/// Each time the leader sends logs or a snapshot to a follower, it assigns an `InflightId`.
/// When the follower responds, the response carries the same `InflightId`, allowing the leader
/// to correctly match responses to their corresponding requests.
///
/// This prevents stale responses from incorrectly updating the progress state. For example,
/// if a slow response from a previous request arrives after a new request has been sent,
/// the mismatched `InflightId` causes the stale response to be ignored.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct InflightId {
    pub(crate) id: u64,
}

impl InflightId {
    pub(crate) fn new(id: u64) -> Self {
        Self { id }
    }
}

#[verifier::external]
impl Deref for InflightId {
    type Target = u64;

    fn deref(&self) -> &Self::Target {
        &self.id
    }
}

#[verifier::external]
impl fmt::Display for InflightId {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.id)
    }
}

} // verus!

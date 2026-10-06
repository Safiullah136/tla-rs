//! Port of openraft `openraft/src/engine/replication_progress.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::fmt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::progress::entry::ProgressEntry;
use vstd::prelude::*;

verus! {

/// Replication progress state for a single target node.
#[derive(Debug)]
#[derive(PartialEq, Eq)]
pub(crate) struct TargetProgress {
    /// The node ID of the replication target.
    pub(crate) target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,

    /// The node info of the replication target.
    pub(crate) target_node: <C as crate::ports::openraft::RaftTypeConfig>::Node,

    /// The current replication progress to this target.
    pub(crate) progress: ProgressEntry,
}

#[verifier::external]
impl fmt::Display for TargetProgress
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TargetProgress({}={})", self.target, self.progress)
    }
}

} // verus!

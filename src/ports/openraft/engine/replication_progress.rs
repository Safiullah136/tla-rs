//! Port of openraft `openraft/src/engine/replication_progress.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::progress::entry::ProgressEntry;

/// Replication progress state for a single target node.
#[derive(Debug)]
#[derive(PartialEq, Eq)]
pub(crate) struct TargetProgress<C: RaftTypeConfig> {
    /// The node ID of the replication target.
    pub(crate) target: C::NodeId,

    /// The node info of the replication target.
    pub(crate) target_node: C::Node,

    /// The current replication progress to this target.
    pub(crate) progress: ProgressEntry<C>,
}

impl<C> fmt::Display for TargetProgress<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TargetProgress({}={})", self.target, self.progress)
    }
}

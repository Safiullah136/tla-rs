//! Port of raft-rs `src/raw_node.rs` (pinned: third_party/raft-rs.lock).
//! Ready assembly / advance; the host-facing API surface kept drop-in shaped.
//!
//! A1 status: SKELETON -- body not yet ported. When populated, this file is
//! the original with only the transformations logged in
//! docs/ghost-log/raftrs-port-audit.md §4 (diff-1); no ghost code (that is
//! diff-2, Phase 2). Measure against the original with scripts/port_diff.sh.


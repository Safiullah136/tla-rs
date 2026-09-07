//! Port of raft-rs `src/(raft-proto crate) eraftpb` (pinned: third_party/raft-rs.lock).
//! Own plain structs replacing the protobuf types: Entry, Message, HardState, ConfState, Snapshot(metadata only), MessageType, EntryType. Accessors become field access 1:1 (probe §2, 366 sites).
//!
//! A1 status: SKELETON -- body not yet ported. When populated, this file is
//! the original with only the transformations logged in
//! docs/ghost-log/raftrs-port-audit.md §4 (diff-1); no ghost code (that is
//! diff-2, Phase 2). Measure against the original with scripts/port_diff.sh.


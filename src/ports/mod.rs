//! Ports of existing implementations onto the ghost-log method (stage 2).

pub mod raftrs;
/// [D1] The Timely progress-tracking port (docs/ghost-log/timely/roadmap.md).
pub mod timely;
/// [O1] The openraft port (docs/ghost-log/openraft/roadmap.md).
pub mod openraft;
/// [A4] raft-rs port -> composition-theorem certificate (verification-only; see file).
#[path = "raftrs/compose_bridge.rs"]
pub mod raftrs_compose_bridge;
/// [O5] openraft port -> composition-theorem certificate (verification-only; see file).
#[path = "openraft/compose_bridge.rs"]
pub mod openraft_compose_bridge;

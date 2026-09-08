//! Ports of existing implementations onto the ghost-log method (stage 2).

pub mod raftrs;
/// [A4] raft-rs port -> composition-theorem certificate (verification-only; see file).
#[path = "raftrs/compose_bridge.rs"]
pub mod raftrs_compose_bridge;

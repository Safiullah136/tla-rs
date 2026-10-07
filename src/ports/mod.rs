//! Ports of existing implementations onto the ghost-log method (stage 2).

pub mod raftrs;
/// [D1] The Timely progress-tracking port (docs/ghost-log/timely/roadmap.md).
pub mod timely;
/// Classic optimistic TiKV transaction commands and independent-model coupling.
pub mod tikv;
/// RFC 9293 TCP: independent model and decoded smoltcp port coupling
/// (docs/ghost-log/smoltcp/roadmap.md).
pub mod smoltcp;
/// [A4] raft-rs port -> composition-theorem certificate (verification-only; see file).
#[path = "raftrs/compose_bridge.rs"]
pub mod raftrs_compose_bridge;

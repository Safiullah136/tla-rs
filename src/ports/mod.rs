//! Ports of existing implementations onto the ghost-log method (stage 2).

pub mod raftrs;
/// [D1] The Timely progress-tracking port (docs/ghost-log/timely/roadmap.md).
pub mod timely;
/// Closest-peer lookup scan coupled to an erased write log.
/// [T0] The TiKV transaction-layer port (docs/ghost-log/tikv/roadmap.md); the audit surface only until T1a.
pub mod tikv;
pub mod kad; // [K1] rust-libp2p protocols/kad, unmodified upstream (docs/ghost-log/libp2p/port-audit.md)
/// [A4] raft-rs port -> composition-theorem certificate (verification-only; see file).
#[path = "raftrs/compose_bridge.rs"]
pub mod raftrs_compose_bridge;

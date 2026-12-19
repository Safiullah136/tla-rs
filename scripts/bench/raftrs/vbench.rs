// Port-side benchmark root: the raft-rs port + the shared benchmark body.
#![feature(allocator_api)]
#![allow(unused_imports, dead_code, unused_variables, unused_mut, non_snake_case)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use vstd::prelude::*;
mod ports; // -> ports/mod.rs -> src/ports/raftrs
mod protocol; // -> protocol/Raft/mod.rs -> src/protocol/Raft/types.rs (alpha.rs)
mod prelude {
    pub use crate::ports::raftrs::eraftpb::{ConfState, Entry, EntryType, HardState, Message, MessageType};
    // cfg 5 (A9): the membership-change payloads and the codec that reads them back
    pub use crate::ports::raftrs::eraftpb::{ConfChange, ConfChangeSingle, ConfChangeType, ConfChangeV2, ConfChangeTransition};
    pub use crate::ports::raftrs::eraftpb::PbMessageExt as PbCodec;
    pub use crate::ports::raftrs::SoftState;
    pub use crate::ports::raftrs::storage::MemStorage;
    pub use crate::ports::raftrs::{Config, RawNode, StateRole};
    pub use crate::ports::raftrs::shims::slog::Logger;
    pub fn logger() -> Logger { Logger }
    use crate::ports::raftrs::{Raft, RaftLog};
    // the port dropped `DerefMut for Raft` (T4-a): writes go through the `r` field
    pub fn log_mut(r: &mut Raft<MemStorage>) -> &mut RaftLog<MemStorage> { &mut r.r.raft_log }
    // cfg 10 (A11): a node rebuilt from its store goes through the verified restart
    // constructor (the ghost arguments are the composition's: the previous incarnation's
    // certificate and the universe; a store the node cannot have persisted is refused)
    pub fn restart_node(cfg: &Config, storage: MemStorage, logger: &Logger) -> RawNode<MemStorage> {
        RawNode::new_from_store(cfg, storage, logger, vstd::prelude::Ghost::assume_new(), vstd::prelude::Ghost::assume_new()).expect("a store the node persisted")
    }
}
#[path = "bench_common.rs"]
mod bench_common;
#[path = "diff_common.rs"]
mod diff_common;
fn main() {
    if std::env::var("BENCH_MODE").map(|m| m == "diff").unwrap_or(false) { diff_common::main() } else { bench_common::main() }
}

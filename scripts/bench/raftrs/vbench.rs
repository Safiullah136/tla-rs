// Port-side benchmark root: the raft-rs port + the shared benchmark body.
#![feature(allocator_api)]
#![allow(unused_imports, dead_code, unused_variables, unused_mut, non_snake_case)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use vstd::prelude::*;
mod ports {
    #[path = "../../../../src/ports/raftrs/mod.rs"] // relative to scripts/bench/raftrs/ports/ (inline-module rule)
    pub mod raftrs;
}
mod prelude {
    pub use crate::ports::raftrs::eraftpb::{ConfState, Entry, HardState, Message, MessageType};
    pub use crate::ports::raftrs::storage::MemStorage;
    pub use crate::ports::raftrs::{Config, RawNode, StateRole};
    pub use crate::ports::raftrs::shims::slog::Logger;
    pub fn logger() -> Logger { Logger }
    use crate::ports::raftrs::{Raft, RaftLog};
    // the port dropped `DerefMut for Raft` (T4-a): writes go through the `r` field
    pub fn log_mut(r: &mut Raft<MemStorage>) -> &mut RaftLog<MemStorage> { &mut r.r.raft_log }
}
#[path = "bench_common.rs"]
mod bench_common;
fn main() { bench_common::main() }

// A6 host root: the verified raft-rs port + the node loop (host_common.rs).
// Build: cd scripts/bench/raftrs/out && verus ../host.rs --compile --no-verify -C opt-level=3
#![feature(allocator_api)]
#![allow(unused_imports, dead_code, unused_variables, unused_mut, non_snake_case)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use vstd::prelude::*;
mod ports; // -> ports/mod.rs -> src/ports/raftrs
mod protocol; // -> protocol/Raft/mod.rs -> src/protocol/Raft/types.rs (alpha.rs)
mod prelude {
    pub use crate::ports::raftrs::eraftpb::{ConfState, Entry, EntryType, HardState, Message, MessageType};
    pub use crate::ports::raftrs::SoftState;
    pub use crate::ports::raftrs::storage::MemStorage;
    pub use crate::ports::raftrs::{Config, RawNode, StateRole};
    pub use crate::ports::raftrs::shims::slog::Logger;
    pub fn logger() -> Logger { Logger }
    use crate::ports::raftrs::{Raft, RaftLog};
    pub fn log_mut(r: &mut Raft<MemStorage>) -> &mut RaftLog<MemStorage> { &mut r.r.raft_log }
}
#[path = "host_common.rs"]
mod host_common;
fn main() { host_common::main() }

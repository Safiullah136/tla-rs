// Original-side benchmark root: tikv/raft-rs (pinned checkout) + the shared benchmark body.
#![allow(dead_code)]
mod prelude {
    pub use raft::eraftpb::{ConfState, Entry, EntryType, HardState, Message, MessageType};
    // cfg 5 (A9): the membership-change payloads and the codec that reads them back
    pub use raft::eraftpb::{ConfChange, ConfChangeSingle, ConfChangeType, ConfChangeV2, ConfChangeTransition};
    pub use raft::protocompat::PbMessage as PbCodec;
    pub use raft::SoftState;
    pub use raft::storage::MemStorage;
    pub use raft::{Config, RawNode, StateRole};
    pub type Logger = slog::Logger;
    pub fn logger() -> Logger { slog::Logger::root(slog::Discard, slog::o!()) }
    use raft::{Raft, RaftLog};
    pub fn log_mut(r: &mut Raft<MemStorage>) -> &mut RaftLog<MemStorage> { &mut r.raft_log }
    // cfg 10 (A11): upstream restarts through its ordinary constructor
    pub fn restart_node(cfg: &Config, storage: MemStorage, logger: &Logger) -> RawNode<MemStorage> {
        RawNode::new(cfg, storage, logger).unwrap()
    }
}
#[path = "../../bench_common.rs"]
mod bench_common;
#[path = "../../diff_common.rs"]
mod diff_common;
fn main() {
    if std::env::var("BENCH_MODE").map(|m| m == "diff").unwrap_or(false) { diff_common::main() } else { bench_common::main() }
}

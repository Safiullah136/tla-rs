#[path = "../../../../../src/protocol/Raft/types.rs"]
pub mod types;
// [A3] the port's ghost-log coupling (coupling.rs) names the spec and the
// ghost log; all of it is erased at compile time.
#[path = "../../../../../src/protocol/Raft/raft.rs"]
pub mod raft;
// [A8] the read actions (a sibling of raft.rs: the transpiler parses raft.rs whole)
#[path = "../../../../../src/protocol/Raft/read_index.rs"]
pub mod read_index;
// [A9] the membership actions (a sibling of raft.rs, like read_index.rs)
#[path = "../../../../../src/protocol/Raft/membership.rs"]
pub mod membership;
#[path = "../../../../../src/protocol/Raft/raft_composite.rs"]
pub mod raft_composite;
#[path = "../../../../../src/protocol/Raft/raft_refinement.rs"]
pub mod raft_refinement;
#[path = "../../../../../src/protocol/Raft/ghost_log.rs"]
pub mod ghost_log;

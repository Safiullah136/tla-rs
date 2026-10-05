//! [O1] Shim mod.rs for openraft `core/` (port's own). The runtime (`RaftCore`,
//! tick, heartbeat, state-machine worker) is the host and is not ported; the
//! tier reaches `ServerState`, the `sm::Command` type and one message alias.
pub(crate) mod raft_msg;
pub(crate) mod server_state;
pub(crate) mod sm;

pub use server_state::ServerState;

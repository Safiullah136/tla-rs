//! [O1] Shim mod.rs for openraft `core/` (port's own). The runtime (`RaftCore`,
//! tick, heartbeat, the state-machine worker, replication) is the host and is
//! not ported; the tier reaches `ServerState`, `sm::Command` and the message
//! aliases, and the lifted decisions of `raft_core.rs` (`protocol.rs`, TO1)
//! reach the notification type, the read queue, the responder queue and the
//! runtime-stats stage. The declarations below are the subset of the original
//! `core/mod.rs` that exists in the port.
pub(crate) mod heartbeat;   // [O10-15]
pub(crate) mod node;   // [OCH-8] the node as a host holds it (port-own)
pub(crate) mod notification;
pub(crate) mod protocol;
pub(crate) mod raft_msg;
pub(crate) mod sm;
pub(crate) mod stage;
mod client_responder_queue;
mod linearizable_read;
mod notification_name;
mod server_state;

pub(crate) use client_responder_queue::ClientResponderQueue;
pub(crate) use linearizable_read::PendingRead;
pub(crate) use linearizable_read::PendingReadDeadlineNotifier;
pub(crate) use linearizable_read::PendingReadQueue;
pub use notification_name::NotificationName;
pub(crate) use protocol::ApplyResult;
pub(crate) use crate::ports::openraft::shims::metrics::SharedReplicateBatch;   // [O4-8] compiled out (T1)
pub use server_state::ServerState;

// The spec and the ghost-log library the TiKV port refers to (`crate::protocol::...`).
#[allow(non_snake_case)]
#[path = "../../../../src/protocol/TiKV/mod.rs"]
pub mod TiKV;
#[path = "../../../../src/protocol/ghost_log_core.rs"]
pub mod ghost_log_core;
#[path = "../../../../src/protocol/ghost_log_local.rs"]
pub mod ghost_log_local;
#[path = "../../../../src/protocol/ghost_log_compose.rs"]
pub mod ghost_log_compose;
#[path = "../../../../src/protocol/ghost_log_node.rs"]
pub mod ghost_log_node; // [A21] the permission, read by the handle
#[path = "../../../../src/protocol/ghost_log_handle.rs"]
pub mod ghost_log_handle; // [A21] the ghost resources' handles (the port's log and I/O record)
#[path = "../../../../src/protocol/ghost_log_io.rs"]
pub mod ghost_log_io; // [TIO] the I/O records

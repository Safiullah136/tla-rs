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

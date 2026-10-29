//! Small self-contained specimens of the ghost-log refinement method,
//! isolated from the Raft development. Each example makes one
//! methodological point with as little machinery as possible.

pub mod deposit;
pub mod deposit_batch;
pub mod deposit_settle;
pub mod ghost_log_toy; // [A15] the contract framework's toy service on the ghost-log core

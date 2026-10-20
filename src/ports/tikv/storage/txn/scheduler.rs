//! TiKV `src/storage/txn/scheduler.rs`, the two items the ported transaction layer names (T9-subset): the
//! default execution-duration limit a command's deadline is set from, and the `LAST_CHANGE_TS` cluster feature.
//! The scheduler itself (async, the worker pool, the latch owner) is the host of roadmap §3.6 (a); T2 states
//! its contract.
use crate::ports::tikv::shims::pd_client::Feature;

pub const DEFAULT_EXECUTION_DURATION_LIMIT: std::time::Duration = std::time::Duration::from_secs(24 * 60 * 60);

pub const LAST_CHANGE_TS: Feature = Feature::require(6, 5, 0);

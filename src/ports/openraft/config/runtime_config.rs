//! Port of openraft `openraft/src/config/runtime_config.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! Updatable config for a raft runtime.

use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use crate::ports::openraft::Config;

/// Updatable config for a raft runtime.
pub(crate) struct RuntimeConfig {
    pub(crate) enable_tick: Arc<AtomicBool>,
    pub(crate) enable_heartbeat: AtomicBool,
    pub(crate) enable_elect: AtomicBool,
    pub(crate) enable_pre_vote: AtomicBool,
}

impl RuntimeConfig {
    pub(crate) fn new(config: &Config) -> Self {
        Self {
            enable_tick: Arc::new(AtomicBool::from(config.enable_tick)),
            enable_heartbeat: AtomicBool::from(config.enable_heartbeat),
            enable_elect: AtomicBool::from(config.enable_elect),
            enable_pre_vote: AtomicBool::from(config.get_enable_pre_vote()),
        }
    }
}

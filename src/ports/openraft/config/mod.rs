//! [O1] Shim for openraft `config/` (port's own; TO1 slice). The original
//! `Config` (373 code lines, clap-parsed) carries every runtime knob; the
//! Engine reads the fields and the two accessors below (`engine/engine_config.rs`
//! `EngineConfig::new`), the command scheduler reads `max_append_entries` and the
//! lifted `handle_tick` reads `heartbeat_interval`,
//! copied verbatim with their types from `config/config.rs` (fields at lines
//! 193-593, accessors at 664-675 and 722-724). Everything else is host.
#![allow(dead_code)]

pub(crate) mod runtime_config;

pub(crate) use runtime_config::RuntimeConfig;

#[derive(Clone, Debug)]
pub struct Config {
    pub election_timeout_min: u64,
    pub election_timeout_max: u64,
    pub heartbeat_interval: u64,
    pub max_payload_entries: u64,
    pub enable_tick: bool,
    pub enable_heartbeat: bool,
    pub enable_elect: bool,
    pub enable_pre_vote: Option<bool>,
    pub max_append_entries: Option<u64>,
    pub max_in_snapshot_log_to_keep: u64,
    pub purge_batch_size: u64,
    pub quorum_loss_probe_interval: Option<u64>,
    pub allow_log_reversion: Option<bool>,
    pub enable_leader_restore: Option<bool>,
    pub heartbeat_min_interval: Option<u64>,   // [O10-15] read by the lifted `broadcast_heartbeat`
}

impl Config {
    pub(crate) fn get_allow_log_reversion(&self) -> bool {
        self.allow_log_reversion.unwrap_or(false)
    }

    pub(crate) fn enable_leader_restore(&self) -> bool {
        self.enable_leader_restore.unwrap_or(true)
    }

    pub(crate) fn max_append_entries(&self) -> u64 {
        self.max_append_entries.unwrap_or(4096)
    }

    pub(crate) fn get_enable_pre_vote(&self) -> bool {
        self.enable_pre_vote.unwrap_or(true)
    }

    /// [O10-15] Get the minimum interval in milliseconds between heartbeats to one target (`config/config.rs`).
    ///
    /// Defaults to 0 if not specified, meaning heartbeat suppression is disabled.
    pub(crate) fn heartbeat_min_interval(&self) -> u64 {
        self.heartbeat_min_interval.unwrap_or(0)
    }
}

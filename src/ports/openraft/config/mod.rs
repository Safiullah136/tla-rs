//! [O1] Shim for openraft `config/` (port's own; TO1 slice). The original
//! `Config` (373 code lines, clap-parsed) carries every runtime knob; the
//! Engine reads the fields and the two accessors below (`engine/engine_config.rs`
//! `EngineConfig::new`) and the command scheduler reads `max_append_entries`,
//! copied verbatim with their types from `config/config.rs` (fields at lines
//! 193-593, accessors at 664-675 and 722-724). Everything else is host.
#![allow(dead_code)]

#[derive(Clone, Debug)]
pub struct Config {
    pub election_timeout_min: u64,
    pub election_timeout_max: u64,
    pub max_payload_entries: u64,
    pub max_append_entries: Option<u64>,
    pub max_in_snapshot_log_to_keep: u64,
    pub purge_batch_size: u64,
    pub quorum_loss_probe_interval: Option<u64>,
    pub allow_log_reversion: Option<bool>,
    pub enable_leader_restore: Option<bool>,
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
}

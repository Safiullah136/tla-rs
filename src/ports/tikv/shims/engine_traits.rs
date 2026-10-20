//! Shim for `engine_traits` (T9-import): the column-family names, the iterator options the cursor builds,
//! the iterator-metrics traits the statistics collector reads, and the read options of a point get.
use std::ops::Bound;
use super::tikv_util::keybuilder::KeyBuilder;
use vstd::prelude::*;

verus! { // [T-slice] the names and traits the verified readers and the cursor's contract name
pub type CfName = &'static str;
pub const CF_DEFAULT: CfName = "default";
pub const CF_LOCK: CfName = "lock";
pub const CF_WRITE: CfName = "write";
pub const CF_RAFT: CfName = "raft";
pub const DATA_KEY_PREFIX_LEN: usize = 1;

pub trait IterMetricsCollector {
    fn internal_delete_skipped_count(&self) -> u64;
    fn internal_key_skipped_count(&self) -> u64;
}

pub trait MetricsExt {
    type Collector: IterMetricsCollector;
    fn metrics_collector(&self) -> Self::Collector;
}

/// A collector that counts nothing (the in-memory engines of the tests and the differential harness).
pub struct NoMetrics;
impl IterMetricsCollector for NoMetrics {
    fn internal_delete_skipped_count(&self) -> u64 { 0 }
    fn internal_key_skipped_count(&self) -> u64 { 0 }
}
} // verus!

#[derive(Clone, Debug, Default)]
pub struct ReadOptions {
    fill_cache: bool,
}

impl ReadOptions {
    pub fn new() -> ReadOptions { ReadOptions { fill_cache: true } }
    pub fn fill_cache(&self) -> bool { self.fill_cache }
    pub fn set_fill_cache(&mut self, v: bool) { self.fill_cache = v; }
}

/// The options of one iterator: the bounds (as key builders), the fill-cache flag, the timestamp hints,
/// prefix seek, key-only, and the skippable-internal-keys threshold. Carried as data; the engine behind
/// the `Snapshot` reads them.
#[derive(Clone)]
pub struct IterOptions {
    pub lower_bound: Option<KeyBuilder>,
    pub upper_bound: Option<KeyBuilder>,
    pub prefix_same_as_start: bool,
    pub fill_cache: bool,
    pub key_only: bool,
    pub seek_mode: SeekMode,
    pub hint_min_ts: Option<Bound<u64>>,
    pub hint_max_ts: Option<Bound<u64>>,
    pub max_skippable_internal_keys: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeekMode { TotalOrder, Prefix }

impl Default for IterOptions {
    fn default() -> IterOptions { IterOptions::new(None, None, true) }
}

impl IterOptions {
    pub fn new(lower_bound: Option<KeyBuilder>, upper_bound: Option<KeyBuilder>, fill_cache: bool) -> IterOptions {
        IterOptions {
            lower_bound, upper_bound, prefix_same_as_start: false, fill_cache, key_only: false,
            seek_mode: SeekMode::TotalOrder, hint_min_ts: None, hint_max_ts: None, max_skippable_internal_keys: 0,
        }
    }
    pub fn use_prefix_seek(&mut self) { self.seek_mode = SeekMode::Prefix; }
    pub fn fill_cache(&self) -> bool { self.fill_cache }
    pub fn set_fill_cache(&mut self, v: bool) { self.fill_cache = v; }
    pub fn set_hint_min_ts(&mut self, bound_ts: Bound<u64>) { self.hint_min_ts = Some(bound_ts); }
    pub fn set_hint_max_ts(&mut self, bound_ts: Bound<u64>) { self.hint_max_ts = Some(bound_ts); }
    pub fn set_key_only(&mut self, v: bool) { self.key_only = v; }
    pub fn set_prefix_same_as_start(&mut self, enable: bool) { self.prefix_same_as_start = enable; }
    pub fn set_max_skippable_internal_keys(&mut self, threshold: u64) { self.max_skippable_internal_keys = threshold; }
}

#[derive(Debug)]
pub struct Error(pub String);
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "engine: {}", self.0) }
}
impl std::error::Error for Error {}
impl super::error_code::ErrorCodeExt for Error {
    fn error_code(&self) -> super::error_code::ErrorCode { super::error_code::storage::ENGINE }
}

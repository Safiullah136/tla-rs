//! TiKV `src/storage/metrics.rs` as a no-op shim (T9-mod): the command-kind label (the enum verbatim, as
//! `label_enum` generates it) and the counters / gauges the ported transaction layer touches. Metrics are
//! not part of the port.
#![allow(non_camel_case_types)]
use vstd::prelude::*;

verus! { // [T-slice] the command-kind label is a field of the storage error (in verus!)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Structural)]
pub enum CommandKind {
    get, raw_batch_get_command, scan, batch_get, buffer_batch_get, batch_get_command, prewrite,
    acquire_pessimistic_lock, acquire_pessimistic_lock_resumed, commit, cleanup, rollback, pessimistic_rollback,
    pessimistic_rollback_read_phase, txn_heart_beat, check_txn_status, check_secondary_locks, scan_lock,
    resolve_lock, resolve_lock_lite, delete_range, pause, key_mvcc, start_ts_mvcc, flashback_to_version_read_lock,
    flashback_to_version_read_write, flashback_to_version_rollback_lock, flashback_to_version_write, flush,
    update_txn_status_cache, raw_get, raw_batch_get, raw_scan, raw_batch_scan, raw_put, raw_batch_put, raw_delete,
    raw_delete_range, raw_batch_delete, raw_get_key_ttl, raw_compare_and_swap, raw_atomic_store, raw_checksum,
}

} // verus!

impl CommandKind {
    pub fn get_str(&self) -> &'static str { "" }
}

pub struct Counter;
impl Counter { pub fn inc(&self) {} pub fn inc_by(&self, _n: u64) {} }
pub struct Gauge;
impl Gauge { pub fn set(&self, _v: i64) {} pub fn inc(&self) {} pub fn dec(&self) {} pub fn add(&self, _v: i64) {} pub fn sub(&self, _v: i64) {} }
pub struct Histogram;
impl Histogram { pub fn observe(&self, _v: f64) {} }
pub struct CounterVec;
impl CounterVec { pub fn with_label_values(&self, _l: &[&str]) -> Counter { Counter } }
pub struct GaugeVec;
impl GaugeVec { pub fn with_label_values(&self, _l: &[&str]) -> Gauge { Gauge } }
pub struct HistogramVec;
impl HistogramVec { pub fn with_label_values(&self, _l: &[&str]) -> Histogram { Histogram } }

/// `KV_COMMAND_COUNTER_VEC_STATIC.<kind>.inc()`: one no-op counter per command kind.
pub struct KvCommandCounterVec {
    pub prewrite: Counter, pub commit: Counter, pub cleanup: Counter, pub rollback: Counter,
    pub acquire_pessimistic_lock: Counter, pub acquire_pessimistic_lock_resumed: Counter, pub pessimistic_rollback: Counter,
    pub pessimistic_rollback_read_phase: Counter, pub txn_heart_beat: Counter, pub check_txn_status: Counter,
    pub check_secondary_locks: Counter, pub resolve_lock: Counter, pub resolve_lock_lite: Counter, pub pause: Counter,
    pub key_mvcc: Counter, pub start_ts_mvcc: Counter, pub flashback_to_version_read_lock: Counter,
    pub flashback_to_version_read_write: Counter, pub flashback_to_version_rollback_lock: Counter,
    pub flashback_to_version_write: Counter, pub flush: Counter, pub raw_compare_and_swap: Counter, pub raw_atomic_store: Counter,
}
pub static KV_COMMAND_COUNTER_VEC_STATIC: KvCommandCounterVec = KvCommandCounterVec {
    prewrite: Counter, commit: Counter, cleanup: Counter, rollback: Counter, acquire_pessimistic_lock: Counter,
    acquire_pessimistic_lock_resumed: Counter, pessimistic_rollback: Counter, pessimistic_rollback_read_phase: Counter,
    txn_heart_beat: Counter, check_txn_status: Counter, check_secondary_locks: Counter, resolve_lock: Counter,
    resolve_lock_lite: Counter, pause: Counter, key_mvcc: Counter, start_ts_mvcc: Counter,
    flashback_to_version_read_lock: Counter, flashback_to_version_read_write: Counter,
    flashback_to_version_rollback_lock: Counter, flashback_to_version_write: Counter, flush: Counter,
    raw_compare_and_swap: Counter, raw_atomic_store: Counter,
};
pub struct TxnStatusCacheSizeGauge { pub allocated: Gauge, pub used: Gauge }
pub static SCHED_TXN_STATUS_CACHE_SIZE: TxnStatusCacheSizeGauge = TxnStatusCacheSizeGauge { allocated: Gauge, used: Gauge };
pub static KV_COMMAND_COUNTER_VEC: CounterVec = CounterVec;
pub static SCHED_STAGE_COUNTER_VEC: CounterVec = CounterVec;

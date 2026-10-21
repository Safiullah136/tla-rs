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
// [T2-3] the scheduler's panic message formats the kind
impl std::fmt::Display for CommandKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "{:?}", self) }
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

// [T2-3] the scheduler's counters and histograms: no-ops with the shapes the scheduler reads them by
verus! { // [T2-3b] the stage label the scheduler's `early_response` takes
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Structural)]
pub enum CommandStageKind { new, snapshot, async_snapshot_err, snapshot_ok, snapshot_err, read_finish, next_cmd, lock_wait, process, prepare_write_err, write, write_finish, async_write_err, error, pipelined_write, pipelined_write_finish, async_apply_prewrite, async_apply_prewrite_finish, precheck_write_ok, precheck_write_err }
} // verus!
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommandPriority { low, normal, high }
pub struct Stages {
    pub new: Counter, pub snapshot: Counter, pub snapshot_ok: Counter, pub snapshot_err: Counter, pub read_finish: Counter,
    pub next_cmd: Counter, pub process: Counter, pub prepare_write_err: Counter, pub write: Counter, pub write_finish: Counter,
    pub error: Counter, pub pipelined_write_finish: Counter, pub async_apply_prewrite_finish: Counter, pub precheck_write_ok: Counter,
}
impl Stages { pub fn get(&self, _s: CommandStageKind) -> Counter { Counter } }
static STAGES: Stages = Stages {
    new: Counter, snapshot: Counter, snapshot_ok: Counter, snapshot_err: Counter, read_finish: Counter, next_cmd: Counter,
    process: Counter, prepare_write_err: Counter, write: Counter, write_finish: Counter, error: Counter, pipelined_write_finish: Counter,
    async_apply_prewrite_finish: Counter, precheck_write_ok: Counter,
};
impl CounterVec { pub fn get(&self, _k: CommandKind) -> &'static Stages { &STAGES } }
pub struct ByKind<T: 'static>(pub &'static T);
impl<T> ByKind<T> { pub fn get<K>(&self, _k: K) -> &'static T { self.0 } }
static HISTOGRAM: Histogram = Histogram;
static COUNTER: Counter = Counter;
pub static SCHED_LATCH_HISTOGRAM_VEC: ByKind<Histogram> = ByKind(&HISTOGRAM);
pub static SCHED_HISTOGRAM_VEC_STATIC: ByKind<Histogram> = ByKind(&HISTOGRAM);
pub static KV_COMMAND_KEYWRITE_HISTOGRAM_VEC: ByKind<Histogram> = ByKind(&HISTOGRAM);
pub static SCHED_COMMANDS_PRI_COUNTER_VEC_STATIC: ByKind<Counter> = ByKind(&COUNTER);
pub static SCHED_TOO_BUSY_COUNTER_VEC: ByKind<Counter> = ByKind(&COUNTER);
pub static SCHED_WRITING_BYTES_GAUGE: Gauge = Gauge;
pub static SCHED_CONTEX_GAUGE: Gauge = Gauge;
pub struct TxnMemoryQuotaGauge { pub in_use: Gauge, pub capacity: Gauge }
pub static SCHED_TXN_MEMORY_QUOTA: TxnMemoryQuotaGauge = TxnMemoryQuotaGauge { in_use: Gauge, capacity: Gauge };

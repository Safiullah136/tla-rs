//! TiKV `src/storage/mvcc/metrics.rs` as a no-op shim (T9-mod): the histograms and the counter vectors the
//! ported code observes, with the methods it calls. Metrics are not part of the port.
use vstd::prelude::*;
pub struct Histogram;
impl Histogram { pub fn observe(&self, _v: f64) {} }
pub struct HistogramVec;
impl HistogramVec {
    pub fn with_label_values(&self, _labels: &[&str]) -> Histogram { Histogram }
    pub fn get(&self, _source: ScanLockReadTimeSource) -> Histogram { Histogram }
}
pub static MVCC_VERSIONS_HISTOGRAM: HistogramVec = HistogramVec;
pub static GC_DELETE_VERSIONS_HISTOGRAM: HistogramVec = HistogramVec;
pub static SCAN_LOCK_READ_TIME_VEC: HistogramVec = HistogramVec;
// [T-slice] the counters are in `verus!` (the verified code increments them): `exec static`s of no-op counters
verus! {
pub struct CounterVec;
pub struct Counter;
impl CounterVec { pub fn with_label_values(&self, _labels: &[&str]) -> Counter { Counter } }
impl Counter { pub fn inc(&self) {} pub fn inc_by(&self, _n: u64) {} }
/// `MVCC_CONFLICT_COUNTER.<kind>.inc()`: the static counter vectors, one no-op counter per label (the labels are
/// TiKV's `label_enum`s, verbatim).
pub struct MvccConflictCounterVec { pub prewrite_write_conflict: Counter, pub rolled_back: Counter, pub commit_lock_not_found: Counter, pub rollback_committed: Counter, pub acquire_pessimistic_lock_conflict: Counter, pub pipelined_acquire_pessimistic_lock_amend_fail: Counter, pub pipelined_acquire_pessimistic_lock_amend_success: Counter }
pub exec static MVCC_CONFLICT_COUNTER: MvccConflictCounterVec = MvccConflictCounterVec { prewrite_write_conflict: Counter, rolled_back: Counter, commit_lock_not_found: Counter, rollback_committed: Counter, acquire_pessimistic_lock_conflict: Counter, pipelined_acquire_pessimistic_lock_amend_fail: Counter, pipelined_acquire_pessimistic_lock_amend_success: Counter };
pub struct MvccDuplicateCommandCounterVec { pub prewrite: Counter, pub commit: Counter, pub rollback: Counter, pub acquire_pessimistic_lock: Counter, pub acquire_pessimistic_lock_shared: Counter }
pub exec static MVCC_DUPLICATE_CMD_COUNTER_VEC: MvccDuplicateCommandCounterVec = MvccDuplicateCommandCounterVec { prewrite: Counter, commit: Counter, rollback: Counter, acquire_pessimistic_lock: Counter, acquire_pessimistic_lock_shared: Counter };
pub struct MvccCheckTxnStatusCounterVec { pub rollback: Counter, pub update_ts: Counter, pub get_commit_info: Counter, pub pessimistic_rollback: Counter }
pub exec static MVCC_CHECK_TXN_STATUS_COUNTER_VEC: MvccCheckTxnStatusCounterVec = MvccCheckTxnStatusCounterVec { rollback: Counter, update_ts: Counter, get_commit_info: Counter, pessimistic_rollback: Counter };
pub struct MvccPrewriteAssertionPerfCounterVec { pub none: Counter, pub write_loaded: Counter, pub non_data_version_reload: Counter, pub write_not_loaded_reload: Counter, pub write_not_loaded_skip: Counter }
pub exec static MVCC_PREWRITE_ASSERTION_PERF_COUNTER_VEC: MvccPrewriteAssertionPerfCounterVec = MvccPrewriteAssertionPerfCounterVec { none: Counter, write_loaded: Counter, non_data_version_reload: Counter, write_not_loaded_reload: Counter, write_not_loaded_skip: Counter };
pub struct PrewriteRequestAfterCommitCounterVec { pub retry_req: Counter, pub non_retry_req: Counter }
pub exec static MVCC_PREWRITE_REQUEST_AFTER_COMMIT_COUNTER_VEC: PrewriteRequestAfterCommitCounterVec =
    PrewriteRequestAfterCommitCounterVec { retry_req: Counter, non_retry_req: Counter };
} // verus!
pub static CONCURRENCY_MANAGER_LOCK_DURATION_HISTOGRAM: Histogram = Histogram;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(non_camel_case_types)] // [T4b] `label_enum!`'s variants are the labels (`pessimistic_rollback`)
pub enum ScanLockReadTimeSource { ResolveLock, ScanLock, PessimisticRollback, Other, pessimistic_rollback }

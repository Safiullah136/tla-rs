//! TiKV `src/storage/mvcc/metrics.rs` as a no-op shim (T9-mod): the histograms and the counter vectors the
//! ported code observes, with the methods it calls. Metrics are not part of the port.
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
pub struct CounterVec;
pub struct Counter;
impl CounterVec { pub fn with_label_values(&self, _labels: &[&str]) -> Counter { Counter } }
impl Counter { pub fn inc(&self) {} pub fn inc_by(&self, _n: u64) {} }
pub static MVCC_CONFLICT_COUNTER: CounterVec = CounterVec;
pub static MVCC_DUPLICATE_CMD_COUNTER_VEC: CounterVec = CounterVec;
pub static MVCC_CHECK_TXN_STATUS_COUNTER_VEC: CounterVec = CounterVec;
pub static MVCC_PREWRITE_ASSERTION_PERF_COUNTER_VEC: CounterVec = CounterVec;
pub static CONCURRENCY_MANAGER_LOCK_DURATION_HISTOGRAM: Histogram = Histogram;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScanLockReadTimeSource { ResolveLock, ScanLock, PessimisticRollback, Other }

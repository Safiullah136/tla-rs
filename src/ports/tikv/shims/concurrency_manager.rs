//! Shim for `concurrency_manager` (T9-import): the handle the write buffer carries (the async-commit /
//! 1PC key guards and the manager itself). Under the classic gate no guard is ever taken (roadmap §2);
//! the types are carried so that `MvccTxn` compiles as it is. T3 replaces this shim by the port.
use crate::ports::tikv::txn_types::TimeStamp;

#[derive(Clone, Debug)]
pub struct ConcurrencyManager { max_ts: std::sync::Arc<std::sync::atomic::AtomicU64> }

impl ConcurrencyManager {
    pub fn new(latest_ts: TimeStamp) -> Self {
        ConcurrencyManager { max_ts: std::sync::Arc::new(std::sync::atomic::AtomicU64::new(latest_ts.into_inner())) }
    }
    pub fn max_ts(&self) -> TimeStamp { TimeStamp::new(self.max_ts.load(std::sync::atomic::Ordering::SeqCst)) }
}

/// A held key guard (opaque here).
#[derive(Debug)]
pub struct KeyHandleGuard { _private: () }

#[derive(Clone, Debug)]
pub struct InvalidMaxTsUpdate { pub attempted_ts: TimeStamp, pub limit_ts: TimeStamp }
impl std::fmt::Display for InvalidMaxTsUpdate {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "invalid max_ts update: {:?} > {:?}", self.attempted_ts, self.limit_ts) }
}
impl std::error::Error for InvalidMaxTsUpdate {}

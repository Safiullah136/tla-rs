//! Shim for `concurrency_manager` (T9-import): the handle the write buffer carries (the async-commit /
//! 1PC key guards and the manager itself). Under the classic gate no guard is ever taken (roadmap §2), so the
//! lock-table operations are **signature level**: reaching one is a gate violation and panics. `max_ts` is
//! carried (an atomic the readers compare against). T3 replaces this shim by the port.
use crate::ports::tikv::txn_types::{Key, Lock, TimeStamp};

#[derive(Clone, Debug)]
pub struct ConcurrencyManager { max_ts: std::sync::Arc<std::sync::atomic::AtomicU64> }

impl ConcurrencyManager {
    pub fn new(latest_ts: TimeStamp) -> Self {
        ConcurrencyManager { max_ts: std::sync::Arc::new(std::sync::atomic::AtomicU64::new(latest_ts.into_inner())) }
    }
    pub fn max_ts(&self) -> TimeStamp { TimeStamp::new(self.max_ts.load(std::sync::atomic::Ordering::SeqCst)) }
    /// `max_ts := max(max_ts, new_ts)` (the limit check of the real manager is not here: `max_ts` is only read by
    /// the readers' snapshot checks, outside the gate's guards).
    pub fn update_max_ts(&self, new_ts: TimeStamp, _source: impl IntoErrorSource) -> Result<(), InvalidMaxTsUpdate> {
        if new_ts.is_max() {
            return Ok(());
        }
        self.max_ts.fetch_max(new_ts.into_inner(), std::sync::atomic::Ordering::SeqCst);
        Ok(())
    }
    /// Async commit / 1PC only: outside the T1 gate.
    pub async fn lock_key(&self, _key: &Key) -> KeyHandleGuard {
        unreachable!("concurrency_manager::lock_key: the async-commit path is outside the T1 gate (roadmap §2)")
    }
    pub async fn lock_keys(&self, _keys: impl Iterator<Item = &Key>) -> Vec<KeyHandleGuard> {
        unreachable!("concurrency_manager::lock_keys: the async-commit path is outside the T1 gate (roadmap §2)")
    }
}

/// A held key guard (never constructed under the gate).
#[derive(Debug)]
pub struct KeyHandleGuard { _private: () }

impl KeyHandleGuard {
    pub fn with_lock<T>(&self, _f: impl FnOnce(&mut Option<Lock>) -> T) -> T {
        unreachable!("KeyHandleGuard::with_lock: outside the T1 gate")
    }
}

#[derive(Clone, Debug)]
pub struct InvalidMaxTsUpdate { pub attempted_ts: TimeStamp, pub limit_ts: TimeStamp }
impl std::fmt::Display for InvalidMaxTsUpdate {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "invalid max_ts update: {:?} > {:?}", self.attempted_ts, self.limit_ts) }
}
impl std::error::Error for InvalidMaxTsUpdate {}

/// [T1b] Upstream's error-source argument of `update_max_ts`: a closure, or a `MaxTsUpdateSource` carrying one with a
/// request-origin check (signature level: the shim's update never fails).
pub trait IntoErrorSource {}
impl<F: FnOnce() -> String> IntoErrorSource for F {}
pub struct MaxTsUpdateSource<S> { pub source: S, pub origin_checked: bool }
impl<S> MaxTsUpdateSource<S> {
    pub fn new(source: S) -> Self { MaxTsUpdateSource { source, origin_checked: false } }
    pub fn require_request_origin_check(mut self, _origin: &str) -> Self { self.origin_checked = true; self }
}
impl<S> IntoErrorSource for MaxTsUpdateSource<S> {}

//! TiKV `src/storage/lock_manager/lock_wait_context.rs`, the three items the ported files name (T9-subset):
//! the callback types and the shared state a lock-waiting request carries (`WriteResultLockInfo::req_states`).
//! Lock waiting is the pessimistic path, outside the gate; the context's methods are not carried.
use std::sync::{
    atomic::AtomicBool,
    mpsc,
};

use crate::ports::tikv::shims::parking_lot::Mutex;
use crate::ports::tikv::txn_types::Key;

use crate::ports::tikv::storage::{
    Error as StorageError, StorageCallback,
    errors::SharedError,
    lock_manager::LockWaitToken,
    types::PessimisticLockKeyResult,
};

// [port, T2-3b, T9-syntax] the callback alias as a newtype (the verifier does not model trait objects with several
// bounds; `DynError` is the precedent): called as `(cb.0)(..)`
pub struct PessimisticLockKeyCallback(pub Box<dyn FnOnce(Result<PessimisticLockKeyResult, SharedError>, bool) + Send + 'static>);
pub type CancellationCallback = Box<dyn FnOnce(StorageError) + Send + 'static>;

pub struct LockWaitContextInner {
    cb: StorageCallback,
}

pub struct LockWaitContextSharedState {
    ctx_inner: Mutex<Option<LockWaitContextInner>>,

    lock_wait_token: LockWaitToken,

    key: Key,

    is_canceled: AtomicBool,

    external_error_tx: Mutex<Option<mpsc::Sender<StorageError>>>,

    external_error_rx: Mutex<Option<mpsc::Receiver<StorageError>>>,
}

impl LockWaitContextSharedState {
    /// [PL-6] Upstream's `new_dummy` (`#[cfg(test)]` there): a waiter's shared state with no callback, for the harness's
    /// resumed acquires.
    pub fn new_dummy(lock_wait_token: LockWaitToken, key: Key) -> Self {
        let (tx, rx) = mpsc::channel();
        Self {
            ctx_inner: Mutex::new(None),
            key,
            lock_wait_token,
            is_canceled: AtomicBool::new(false),
            external_error_tx: Mutex::new(Some(tx)),
            external_error_rx: Mutex::new(Some(rx)),
        }
    }
}

impl std::fmt::Debug for LockWaitContextSharedState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LockWaitContextSharedState")
            .field("lock_wait_token", &self.lock_wait_token)
            .field("key", &self.key)
            .finish()
    }
}

//! TiKV `src/storage/lock_manager/lock_waiting_queue.rs`, the types the scheduler's struct and sync parts name
//! (T9-subset, [T2-3]): the pessimistic lock-wait queues. Pessimistic transactions are outside the gate (roadmap §2):
//! the queues are always empty here, and what would enter them is unreachable.
use std::marker::PhantomData;
use crate::ports::tikv::shims::kvproto::kvrpcpb::LockInfo;
use crate::ports::tikv::txn_types::Key;

/// [PL-6] `sync_wrapper::SyncWrapper`, the crate's one type the entry names (a wrapper making a `Send` value `Sync`).
pub struct SyncWrapper<T>(T);
impl<T> SyncWrapper<T> {
    pub fn new(value: T) -> Self { SyncWrapper(value) }
    pub fn into_inner(self) -> T { self.0 }
}

/// A waiting pessimistic-lock request (the key the scheduler's `gen_latches_for_lock_wait_entries` reads). [PL-6] With
/// upstream's fields: the resumed acquire (`AcquirePessimisticLockResumed::from_lock_wait_entries`) is built from them.
pub struct LockWaitEntry {
    pub key: Key,
    pub lock_hash: u64,
    pub parameters: crate::ports::tikv::storage::types::PessimisticLockParameters,
    // `parameters` provides parameter for a request, but `should_not_exist` is specified key-wise.
    // Put it in a separated field.
    pub should_not_exist: bool,
    /// Whether the lock currently blocking this entry is a shared lock.
    pub is_shared_lock: bool,
    pub lock_wait_token: super::LockWaitToken,
    pub req_states: std::sync::Arc<super::lock_wait_context::LockWaitContextSharedState>,
    pub legacy_wake_up_index: Option<usize>,
    pub key_cb: Option<SyncWrapper<super::lock_wait_context::PessimisticLockKeyCallback>>,
}
impl std::fmt::Debug for LockWaitEntry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "LockWaitEntry({:?})", self.key) }
}
pub struct DelayedNotifyAllFuture;
pub struct LockWaitQueues<L>(PhantomData<L>);
impl<L> Clone for LockWaitQueues<L> { fn clone(&self) -> Self { LockWaitQueues(PhantomData) } }
impl<L> LockWaitQueues<L> {
    pub fn new_for_port() -> Self { LockWaitQueues(PhantomData) }
    pub fn is_empty(&self) -> bool { true }
    pub fn update_lock_wait(&self, _lock_info: Vec<LockInfo>) { unreachable!("outside the gate: the pessimistic lock-wait queues") }
    pub fn push_lock_wait(&self, _entry: Box<LockWaitEntry>, _lock_info: LockInfo) { unreachable!("outside the gate: the pessimistic lock-wait queues") }
}

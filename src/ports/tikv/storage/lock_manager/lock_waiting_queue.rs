//! TiKV `src/storage/lock_manager/lock_waiting_queue.rs`, the types the scheduler's struct and sync parts name
//! (T9-subset, [T2-3]): the pessimistic lock-wait queues. Pessimistic transactions are outside the gate (roadmap §2):
//! the queues are always empty here, and what would enter them is unreachable.
use std::marker::PhantomData;
use crate::ports::tikv::shims::kvproto::kvrpcpb::LockInfo;
use crate::ports::tikv::txn_types::Key;

/// A waiting pessimistic-lock request (the key the scheduler's `gen_latches_for_lock_wait_entries` reads).
pub struct LockWaitEntry { pub key: Key }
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

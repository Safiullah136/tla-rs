
// [TiKV perf fork] `KeyHandleGuard::with_lock` split into a lock and a release, for the port's prewrite
// (`cm_lock_slot` / `slot_set` / `cm_unlock_slot`, scripts/bench/tikv/perf/fork/fork_shims/concurrency_manager.rs).
// Trusted, as the port's helpers are (`external_body` there): the slot's mutex is held from `fork_lock_slot` until the
// `SlotLock` drops, exactly the span of the closure upstream passes to `with_lock`.
pub struct SlotLock {
    handle: Arc<KeyHandle>,
}

impl KeyHandleGuard {
    pub fn fork_lock_slot(&self) -> SlotLock {
        mem::forget(self.handle.lock_store.lock());
        SlotLock { handle: self.handle.clone() }
    }
}

impl SlotLock {
    pub fn set(&mut self, l: Option<Lock>) {
        // SAFETY: the mutex is held by this SlotLock (fork_lock_slot), released only in drop
        unsafe { *self.handle.lock_store.data_ptr() = l }
    }
}

impl Drop for SlotLock {
    fn drop(&mut self) {
        // SAFETY: locked in fork_lock_slot, whose guard was forgotten
        unsafe { self.handle.lock_store.force_unlock() }
    }
}

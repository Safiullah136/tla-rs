//! [TiKV perf fork] `concurrency_manager` and the port's split `with_lock` (shims/concurrency_manager.rs, the five
//! `external_body` helpers the prewrite action calls), over the real manager and the slot lock the fork adds to it
//! (concurrency_manager_slot.rs). Upstream: `let g = block_on(cm.lock_key(key)); g.with_lock(|l| { let max_ts =
//! cm.max_ts(); ...; *l = Some(lock) })`.
pub use ::concurrency_manager::*;
use ::concurrency_manager::SlotLock;   // (the manager and the key guard come through the glob re-export)

/// The port's ghost record of a key's lock peek (shims/concurrency_manager.rs `Fence`, a tracked struct): its fields
/// are ghost, so here it is the type only, for the `Tracked<Fence>` in the surface's engine trait.
pub struct Fence;
use txn_types::{Key, Lock, TimeStamp};

/// The slot of a locked key held, and `max_ts` as read once it was taken (as upstream reads it first in the closure).
pub struct SlotGuard {
    raw: SlotLock,
    max_ts: TimeStamp,
}

pub fn cm_lock_key(cm: &ConcurrencyManager, key: &Key) -> KeyHandleGuard {
    ::futures_executor::block_on(cm.lock_key(key))
}

pub fn cm_lock_slot(cm: &ConcurrencyManager, g: &KeyHandleGuard) -> SlotGuard {
    let raw = g.fork_lock_slot();
    SlotGuard { raw, max_ts: cm.max_ts() }
}

pub fn slot_max_ts(s: &mut SlotGuard) -> TimeStamp {
    s.max_ts
}

pub fn slot_set(s: &mut SlotGuard, l: Option<Lock>) {
    s.raw.set(l)
}

pub fn cm_unlock_slot(_g: &mut KeyHandleGuard, s: SlotGuard) {
    drop(s)
}

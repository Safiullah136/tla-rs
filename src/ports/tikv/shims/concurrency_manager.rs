//! Shim for `concurrency_manager` (T9-import). [T3b-1] The per-store `max_ts` and the memory lock table:
//! the async-commit prewrite publishes its lock here, under the key's slot, before the record reaches the
//! engine, and every read checks the table (after pushing `max_ts` to its timestamp) before it takes its
//! snapshot. Upstream: a skip-list of key handles, an async mutex per key, a `parking_lot` mutex per slot,
//! nine `unsafe` sites; here the same behaviour as a mutex-protected map with two condition-variable locks
//! per key (the key's, held by the command for its whole write; the slot's, held for a publish or a check).
//!
//! Trusted. What the proof takes from it is in the `verus!` block: the guards' ghost fields (`key`,
//! `published`; a slot's `max_ts_seen`, `stored`), the contracts of the operations, the fence token a
//! check yields (`Fence`: the key, the read's timestamp, the lock the check saw), and one lemma,
//! `lemma_fence`: a fence at a key whose guard holds a published lock is either below the lock's minimum
//! or saw that very lock. Its soundness is the manager's argument (roadmap T3b-1): the fence was issued
//! under the slot, either before the publish — then its timestamp is at most `max_ts` then, which the
//! publish read under the same slot and exceeded (`slot_set` requires `min > max_ts_seen`) — or after,
//! while the slot held the lock, which the check then saw. Nothing else in the file is a proof premise.
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use vstd::prelude::*;
use crate::ports::tikv::txn_types::{Key, Lock, TimeStamp};

// ---------------------------------------------------------------------------------------------------
// The implementation
// ---------------------------------------------------------------------------------------------------

/// One key's handle: the key lock (one command at a time), the slot lock (one publish or check at a time),
/// the slot (the memory lock, if published).
struct Handle {
    key_held: Mutex<bool>,
    key_cv: Condvar,
    slot_held: Mutex<bool>,
    slot_cv: Condvar,
    slot: Mutex<Option<Lock>>,
}

impl Handle {
    fn new() -> Self {
        Handle {
            key_held: Mutex::new(false), key_cv: Condvar::new(),
            slot_held: Mutex::new(false), slot_cv: Condvar::new(),
            slot: Mutex::new(None),
        }
    }
    fn acquire(held: &Mutex<bool>, cv: &Condvar) {
        let mut h = held.lock().unwrap_or_else(|e| e.into_inner());
        while *h {
            h = cv.wait(h).unwrap_or_else(|e| e.into_inner());
        }
        *h = true;
    }
    fn release(held: &Mutex<bool>, cv: &Condvar) {
        *held.lock().unwrap_or_else(|e| e.into_inner()) = false;
        cv.notify_one();
    }
    fn read_slot(&self) -> Option<Lock> { self.slot.lock().unwrap_or_else(|e| e.into_inner()).clone() }
    fn write_slot(&self, l: Option<Lock>) { *self.slot.lock().unwrap_or_else(|e| e.into_inner()) = l; }
}

#[derive(Default)]
struct Table { map: Mutex<BTreeMap<Vec<u8>, Arc<Handle>>> }

impl Table {
    fn handle(&self, key: &[u8]) -> Arc<Handle> {
        let mut m = self.map.lock().unwrap_or_else(|e| e.into_inner());
        m.entry(key.to_vec()).or_insert_with(|| Arc::new(Handle::new())).clone()
    }
    fn get(&self, key: &[u8]) -> Option<Arc<Handle>> {
        self.map.lock().unwrap_or_else(|e| e.into_inner()).get(key).cloned()
    }
    /// Upstream drops the key handle (and its entry) with the last guard; here the entry goes when no guard
    /// holds or awaits it any more.
    fn forget_if_idle(&self, key: &[u8], h: &Arc<Handle>) {
        let mut m = self.map.lock().unwrap_or_else(|e| e.into_inner());
        if Arc::strong_count(h) == 2 && m.get(key).map_or(false, |e| Arc::ptr_eq(e, h)) {
            m.remove(key);
        }
    }
}

#[derive(Clone)]
pub struct ConcurrencyManager { max_ts: Arc<AtomicU64>, table: Arc<Table> }

impl std::fmt::Debug for ConcurrencyManager {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "ConcurrencyManager {{ max_ts: {:?} }}", self.max_ts())
    }
}

impl ConcurrencyManager {
    pub fn new(latest_ts: TimeStamp) -> Self {
        ConcurrencyManager {
            max_ts: Arc::new(AtomicU64::new(latest_ts.into_inner())),
            table: Arc::new(Table::default()),
        }
    }
    pub fn max_ts(&self) -> TimeStamp { TimeStamp::new(self.max_ts.load(Ordering::SeqCst)) }
    /// `max_ts := max(max_ts, new_ts)`; `TimeStamp::max()` is skipped as upstream. The limit policy of the
    /// real manager (`boundary-study.md` §2: not fail-closed) is not carried: the update never fails here.
    pub fn update_max_ts(&self, new_ts: TimeStamp, _source: impl IntoErrorSource) -> Result<(), InvalidMaxTsUpdate> {
        if new_ts.is_max() {
            return Ok(());
        }
        self.max_ts.fetch_max(new_ts.into_inner(), Ordering::SeqCst);
        Ok(())
    }
    /// Upstream's `async fn`: the key's mutex, awaited. Here it blocks; the port's `block_on` polls it once.
    pub async fn lock_key(&self, key: &Key) -> KeyHandleGuard { cm_lock_key(self, key) }
    pub async fn lock_keys(&self, keys: impl Iterator<Item = &Key>) -> Vec<KeyHandleGuard> {
        let mut v: Vec<(&Key, usize)> = keys.enumerate().map(|(i, k)| (k, i)).collect();
        v.sort_by(|a, b| a.0.cmp(b.0));
        let mut out: Vec<Option<KeyHandleGuard>> = (0..v.len()).map(|_| None).collect();
        for (k, i) in v {
            out[i] = Some(cm_lock_key(self, k));
        }
        out.into_iter().map(|g| g.expect("guard")).collect()
    }
    /// Upstream's shape: the check function on the key's memory lock, if any, under the slot.
    pub fn read_key_check<E>(&self, key: &Key, check_fn: impl FnOnce(&Lock) -> Result<(), E>) -> Result<(), E> {
        match self.table.get(key.as_encoded()) {
            None => Ok(()),
            Some(h) => {
                Handle::acquire(&h.slot_held, &h.slot_cv);
                let r = match h.read_slot() { Some(l) => check_fn(&l), None => Ok(()) };
                Handle::release(&h.slot_held, &h.slot_cv);
                r
            }
        }
    }
    pub fn read_range_check<E>(&self, start_key: Option<&Key>, end_key: Option<&Key>,
        mut check_fn: impl FnMut(&Key, &Lock) -> Result<(), E>) -> Result<(), E>
    {
        let keys: Vec<Vec<u8>> = {
            let m = self.table.map.lock().unwrap_or_else(|e| e.into_inner());
            m.keys().filter(|k| start_key.map_or(true, |s| k.as_slice() >= s.as_encoded().as_slice())
                && end_key.map_or(true, |e| k.as_slice() < e.as_encoded().as_slice())).cloned().collect()
        };
        for kb in keys {
            let key = Key::from_encoded(kb);
            if let Some(h) = self.table.get(key.as_encoded()) {
                Handle::acquire(&h.slot_held, &h.slot_cv);
                let l = h.read_slot();
                Handle::release(&h.slot_held, &h.slot_cv);
                if let Some(l) = l { check_fn(&key, &l)?; }
            }
        }
        Ok(())
    }
}

/// The key lock, held for the command's write; dropping it clears the slot (the record is in the engine by
/// then, or the command failed) and releases the key.
pub struct RawKeyGuard { handle: Arc<Handle>, table: Arc<Table>, key: Vec<u8> }

impl Drop for RawKeyGuard {
    fn drop(&mut self) {
        Handle::acquire(&self.handle.slot_held, &self.handle.slot_cv);
        self.handle.write_slot(None);
        Handle::release(&self.handle.slot_held, &self.handle.slot_cv);
        Handle::release(&self.handle.key_held, &self.handle.key_cv);
        self.table.forget_if_idle(&self.key, &self.handle);
    }
}

impl std::fmt::Debug for RawKeyGuard {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "KeyGuard({:?})", self.key) }
}

/// The slot lock, held for one publish (the `max_ts` read and the store) or one check.
pub struct RawSlotGuard { handle: Arc<Handle>, max_ts: Arc<AtomicU64> }

impl RawSlotGuard {
    fn max_ts(&self) -> TimeStamp { TimeStamp::new(self.max_ts.load(Ordering::SeqCst)) }
    fn set(&self, l: Option<Lock>) { self.handle.write_slot(l) }
}

impl Drop for RawSlotGuard {
    fn drop(&mut self) { Handle::release(&self.handle.slot_held, &self.handle.slot_cv); }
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

impl KeyHandleGuard {
    /// Upstream's shape (the slot's mutex around the closure), for the verbatim caller until T3b-2 opens
    /// the closure into `cm_lock_slot` / `slot_set` / `cm_unlock_slot`. Not verified: the closure's effect
    /// on the slot is invisible to the verifier here.
    #[verifier::external]
    pub fn with_lock<T>(&self, f: impl FnOnce(&mut Option<Lock>) -> T) -> T {
        let h = &self.raw.handle;
        Handle::acquire(&h.slot_held, &h.slot_cv);
        let mut l = h.read_slot();
        let r = f(&mut l);
        h.write_slot(l);
        Handle::release(&h.slot_held, &h.slot_cv);
        r
    }
}

// ---------------------------------------------------------------------------------------------------
// The verifier's view: the guards with their ghost fields, the operations' contracts, the fence
// ---------------------------------------------------------------------------------------------------

verus! {

/// A lock's minimum as the spec reads it (`mins[(t,k)]`: the record's `min_commit_ts`).
pub open spec fn lock_min(l: Lock) -> int { l.min_commit_ts.0 as int }

/// A held key: `key` its bytes, `published` what its slot holds (the memory lock, once published; `None`
/// until then).
pub struct KeyHandleGuard {
    pub raw: RawKeyGuard,
    pub key: Ghost<Seq<u8>>,
    pub published: Ghost<Option<Lock>>,
}

/// A held slot: `max_ts_seen` the manager's `max_ts` as last read through it, `stored` what it holds.
pub struct SlotGuard {
    pub raw: RawSlotGuard,
    pub key: Ghost<Seq<u8>>,
    pub max_ts_seen: Ghost<int>,
    pub stored: Ghost<Option<Lock>>,
}

/// The fence a read takes at `key` for timestamp `ts`: issued under the slot, after `max_ts >= ts`; `saw`
/// is the memory lock the check found (what the read's conflict check decides on).
pub tracked struct Fence {
    pub ghost key: Seq<u8>,
    pub ghost ts: int,
    pub ghost saw: Option<Lock>,
}

/// Acquire the key (upstream `lock_key`, blocked on): nothing published.
#[verifier::external_body]
pub fn cm_lock_key(cm: &ConcurrencyManager, key: &Key) -> (g: KeyHandleGuard)
    ensures g.key@ == key.0@, g.published@ is None,
{
    let handle = cm.table.handle(key.as_encoded());
    Handle::acquire(&handle.key_held, &handle.key_cv);
    KeyHandleGuard {
        raw: RawKeyGuard { handle, table: cm.table.clone(), key: key.as_encoded().clone() },
        key: Ghost::assume_new(),
        published: Ghost::assume_new(),
    }
}

/// Acquire the key's slot (upstream: entering `with_lock`); `max_ts_seen` is read on entry.
#[verifier::external_body]
pub fn cm_lock_slot(cm: &ConcurrencyManager, g: &KeyHandleGuard) -> (s: SlotGuard)
    ensures s.key@ == g.key@, s.stored@ == g.published@,
{
    Handle::acquire(&g.raw.handle.slot_held, &g.raw.handle.slot_cv);
    SlotGuard {
        raw: RawSlotGuard { handle: g.raw.handle.clone(), max_ts: cm.max_ts.clone() },
        key: Ghost::assume_new(),
        max_ts_seen: Ghost::assume_new(),
        stored: Ghost::assume_new(),
    }
}

/// The manager's `max_ts`, read under the slot (upstream: `concurrency_manager.max_ts()` inside `with_lock`).
#[verifier::external_body]
pub fn slot_max_ts(s: &mut SlotGuard) -> (ts: TimeStamp)
    // `max_ts` is below the maximum: the manager starts from a TSO timestamp and `update_max_ts` skips `TimeStamp::max()`
    // (a host premise: every pushed timestamp is a TSO value)
    ensures s.key@ == old(s).key@, s.stored@ == old(s).stored@, s.max_ts_seen@ == ts.0 as int, ts.0 < u64::MAX,
{
    s.raw.max_ts()
}

/// Publish (upstream: `*l = Some(lock)` inside `with_lock`): a published lock's minimum exceeds the `max_ts`
/// read under this slot — the fence argument's premise.
#[verifier::external_body]
pub fn slot_set(s: &mut SlotGuard, l: Option<Lock>)
    requires l is Some ==> lock_min(l.unwrap()) > old(s).max_ts_seen@,
    ensures s.key@ == old(s).key@, s.max_ts_seen@ == old(s).max_ts_seen@, s.stored@ == l,
{
    s.raw.set(l)
}

/// Release the slot (upstream: leaving `with_lock`): the key now holds what the slot stored.
#[verifier::external_body]
pub fn cm_unlock_slot(g: &mut KeyHandleGuard, s: SlotGuard)
    requires s.key@ == old(g).key@,
    ensures g.key@ == old(g).key@, g.published@ == s.stored@,
{
    drop(s);
}

/// A read's check at `key` for `ts` (upstream: `update_max_ts(ts)` then `read_key_check`): the memory lock
/// found, if any, and the fence. `max_ts` is pushed to `ts` first, as every read entry point does.
#[verifier::external_body]
pub fn cm_peek_key(cm: &ConcurrencyManager, key: &Key, ts: TimeStamp) -> (r: (Option<Lock>, Tracked<Fence>))
    ensures r.1@.key == key.0@, r.1@.ts == ts.0 as int, r.1@.saw == r.0,
{
    if !ts.is_max() {
        cm.max_ts.fetch_max(ts.into_inner(), Ordering::SeqCst);
    }
    let l = match cm.table.get(key.as_encoded()) {
        None => None,
        Some(h) => {
            Handle::acquire(&h.slot_held, &h.slot_cv);
            let l = h.read_slot();
            Handle::release(&h.slot_held, &h.slot_cv);
            l
        }
    };
    (l, Tracked::assume_new())
}

/// The fence argument (trusted; the module's header): a fence at a key whose guard holds a published lock
/// is below the lock's minimum, or it saw that lock.
#[verifier::external_body]
pub proof fn lemma_fence(g: &KeyHandleGuard, f: &Fence)
    requires f.key == g.key@, g.published@ is Some,
    ensures f.ts < lock_min(g.published@.unwrap()) || f.saw == g.published@,
{
}

} // verus!

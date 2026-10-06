//! Decoded CF storage and the classic request-local modification buffer.
//!
//! The trusted codec/engine layer identifies keys, timestamps and payloads by
//! injectively decoded `u64`s. It contracts only typed lookup and literal CF
//! edits, not protocol safety. `MvccTxn` stages edits; only `Store::apply_atomically`
//! changes the applied maps. These in-memory adapters do not verify TiKV's byte
//! codecs, RocksDB, Raft persistence, or scheduler/latch exclusion.
use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum Kind {
    Put,
    Delete,
    Lock,
    Rollback,
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum LastChange {
    Unknown,
    NotExist,
    Exist { ts: u64, estimated: u64 },
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct Lock {
    pub start_ts: u64,
    pub primary: u64,
    pub kind: Kind,
    pub min_commit_ts: u64,
    pub ttl: u64,
    pub short_value: Option<u64>,
    pub last_change: LastChange,
    pub txn_size: u64,
    pub txn_source: u64,
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct Write {
    pub start_ts: u64,
    pub kind: Kind,
    pub short_value: Option<u64>,
    pub protected: bool,
    pub overlapped: bool,
    pub last_change: LastChange,
    pub gc_fence: Option<u64>,
    pub txn_source: u64,
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum Modify {
    PutLock { key: u64, lock: Lock },
    DeleteLock { key: u64 },
    PutWrite { key: u64, ts: u64, write: Write },
    DeleteWrite { key: u64, ts: u64 },
    PutValue { key: u64, ts: u64, value: u64 },
    DeleteValue { key: u64, ts: u64 },
}

/// Ghost description of the applied CF_LOCK, CF_WRITE and CF_DEFAULT maps.
pub struct Physical {
    pub locks: Map<u64, Lock>,
    pub writes: Map<(u64, u64), Write>,
    pub data: Map<(u64, u64), u64>,
}

pub open spec fn empty() -> Physical {
    Physical { locks: Map::empty(), writes: Map::empty(), data: Map::empty() }
}

/// Deterministic physical CF_WRITE seek, without filtering by write kind.
/// The bounded `u64` timestamp domain gives every nonempty candidate set a
/// greatest element, even when the ghost map has no finiteness premise.
pub open spec fn last_write(p: Physical, key: u64, ts: u64) -> Option<(u64, Write)> {
    if exists|t: u64| t <= ts && p.writes.contains_key((key, t)) {
        let t = choose|t: u64|
            t <= ts && p.writes.contains_key((key, t))
                && forall|other: u64| p.writes.contains_key((key, other))
                    && other <= ts ==> other <= t;
        Some((t, p.writes[(key, t)]))
    } else {
        None
    }
}

pub open spec fn edit(p: Physical, m: Modify) -> Physical {
    match m {
        Modify::PutLock { key, lock } => Physical { locks: p.locks.insert(key, lock), ..p },
        Modify::DeleteLock { key } => Physical { locks: p.locks.remove(key), ..p },
        Modify::PutWrite { key, ts, write } => Physical { writes: p.writes.insert((key, ts), write), ..p },
        Modify::DeleteWrite { key, ts } => Physical { writes: p.writes.remove((key, ts)), ..p },
        Modify::PutValue { key, ts, value } => Physical { data: p.data.insert((key, ts), value), ..p },
        Modify::DeleteValue { key, ts } => Physical { data: p.data.remove((key, ts)), ..p },
    }
}

/// Apply in append order, so later edits overwrite earlier ones at the same CF key.
pub open spec fn edits(p: Physical, mods: Seq<Modify>) -> Physical
    decreases mods.len(),
{
    if mods.len() == 0 { p } else { edit(edits(p, mods.drop_last()), mods.last()) }
}

/// `None` means no lock edit; `Some(None)` means an explicit deletion.
pub open spec fn pending_lock(mods: Seq<Modify>, key: u64) -> Option<Option<Lock>>
    decreases mods.len(),
{
    if mods.len() == 0 {
        None
    } else {
        match mods.last() {
            Modify::PutLock { key: k, lock } => {
                if k == key { Some(Some(lock)) } else { pending_lock(mods.drop_last(), key) }
            },
            Modify::DeleteLock { key: k } => {
                if k == key { Some(None) } else { pending_lock(mods.drop_last(), key) }
            },
            _ => pending_lock(mods.drop_last(), key),
        }
    }
}

/// Executable decoded engine. Its opaque view is specified only by the elementary
/// adapters below. Request-local staging never aliases these applied maps.
#[verifier::external_body]
pub struct Store {
    locks: BTreeMap<u64, Lock>,
    writes: BTreeMap<(u64, u64), Write>,
    data: BTreeMap<(u64, u64), u64>,
}

impl Store {
    pub uninterp spec fn view(&self) -> Physical;

    /// Trusted engine adapter: construct three empty CF maps.
    #[verifier::external_body]
    pub fn new() -> (out: Self)
        ensures out.view() == empty(),
    {
        Self { locks: BTreeMap::new(), writes: BTreeMap::new(), data: BTreeMap::new() }
    }

    /// Trusted codec/engine adapter for an exact CF_LOCK lookup.
    #[verifier::external_body]
    pub fn get_lock(&self, key: u64) -> (out: Option<Lock>)
        ensures out == if self.view().locks.contains_key(key) {
            Some(self.view().locks[key])
        } else { None },
    {
        self.locks.get(&key).copied()
    }

    /// Trusted codec/engine adapter for a physical CF_WRITE seek. Return the
    /// largest commit index at or below `ts`, without filtering any write kind.
    #[verifier::external_body]
    pub fn seek_write(&self, key: u64, ts: u64) -> (out: Option<(u64, Write)>)
        ensures
            out == last_write(self.view(), key, ts),
            match out {
                None => forall|t: u64| t <= ts ==> !self.view().writes.contains_key((key, t)),
                Some((t, w)) => {
                    &&& t <= ts
                    &&& self.view().writes.contains_key((key, t))
                    &&& w == self.view().writes[(key, t)]
                    &&& forall|other: u64| self.view().writes.contains_key((key, other))
                        && other <= ts ==> other <= t
                },
            },
    {
        self.writes.range((key, 0)..=(key, ts)).next_back()
            .map(|((_, t), w)| (*t, *w))
    }

    /// Trusted codec/engine adapter for an exact CF_WRITE lookup, including
    /// last-change shortcuts that name a physical commit index directly.
    #[verifier::external_body]
    pub fn get_write(&self, key: u64, ts: u64) -> (out: Option<Write>)
        ensures out == if self.view().writes.contains_key((key, ts)) {
            Some(self.view().writes[(key, ts)])
        } else { None },
    {
        self.writes.get(&(key, ts)).copied()
    }

    /// Trusted codec/engine adapter for an exact CF_DEFAULT lookup.
    #[verifier::external_body]
    pub fn get_value(&self, key: u64, start: u64) -> (out: Option<u64>)
        ensures out == if self.view().data.contains_key((key, start)) {
            Some(self.view().data[(key, start)])
        } else { None },
    {
        self.data.get(&(key, start)).copied()
    }

    /// Trusted engine application adapter: perform precisely the staged edits,
    /// in order. The driver owns exclusion during this in-memory loop. This is
    /// not a proof of RocksDB/Raft atomicity or persistence across crashes.
    #[verifier::external_body]
    pub fn apply_atomically(&mut self, mods: &Vec<Modify>)
        ensures final(self).view() == edits(old(self).view(), mods@),
    {
        for m in mods {
            match *m {
                Modify::PutLock { key, lock } => { self.locks.insert(key, lock); },
                Modify::DeleteLock { key } => { self.locks.remove(&key); },
                Modify::PutWrite { key, ts, write } => { self.writes.insert((key, ts), write); },
                Modify::DeleteWrite { key, ts } => { self.writes.remove(&(key, ts)); },
                Modify::PutValue { key, ts, value } => { self.data.insert((key, ts), value); },
                Modify::DeleteValue { key, ts } => { self.data.remove(&(key, ts)); },
            }
        }
    }
}

/// Shared timestamp-update adapter for the admitted, valid-timestamp policy.
/// Source: `components/concurrency_manager/src/lib.rs`, `max_ts` and
/// `update_max_ts` (208-259). This retains the actual shared atomic effect, not
/// PD limit-policy checks: the host boundary may reject updates under those
/// checks before admission. Dropping or clearing a transaction cannot undo an
/// update. No immutable spec view or protocol-safety guarantee is attached to
/// this interior-mutable atomic.
#[verifier::external_body]
pub struct ConcurrencyManager {
    max_ts: std::sync::Arc<std::sync::atomic::AtomicU64>,
}

impl ConcurrencyManager {
    #[verifier::external_body]
    pub fn new(initial: u64) -> Self {
        Self {
            max_ts: std::sync::Arc::new(std::sync::atomic::AtomicU64::new(initial)),
        }
    }

    /// Retain the shared host handle rather than resetting max-ts per batch.
    #[verifier::external_body]
    pub fn clone_handle(&self) -> Self {
        Self { max_ts: std::sync::Arc::clone(&self.max_ts) }
    }

    /// Apply an admitted finite timestamp; the MAX sentinel has no effect.
    /// This concrete policy admits updates, while preserving a Result boundary
    /// for host policies that can reject them.
    #[verifier::external_body]
    pub fn update_max_ts(&self, ts: u64) -> Result<(), super::types::Error> {
        if ts != u64::MAX {
            self.max_ts.fetch_max(ts, std::sync::atomic::Ordering::SeqCst);
        }
        Ok(())
    }

    /// Actual atomic load for runtime conformance, not a logical snapshot.
    #[verifier::external_body]
    pub fn read_max_ts(&self) -> u64 {
        self.max_ts.load(std::sync::atomic::Ordering::SeqCst)
    }
}

/// Decoded classic subset of pinned TiKV `src/storage/mvcc/txn.rs::MvccTxn`.
/// Appends and clears are verified Vec operations, not trusted protocol steps.
pub struct MvccTxn {
    pub start_ts: u64,
    pub modifies: Vec<Modify>,
    pub concurrency_manager: ConcurrencyManager,
    /// Staging provenance recorded at each actual append, never engine state.
    pub trace: Ghost<Seq<Modify>>,
}

impl MvccTxn {
    /// Source: `src/storage/mvcc/txn.rs::MvccTxn::new` (86-98).
    pub fn new(start_ts: u64, concurrency_manager: ConcurrencyManager) -> (out: Self)
        ensures
            out.start_ts == start_ts,
            out.modifies@ == Seq::<Modify>::empty(),
            out.trace@ == Seq::<Modify>::empty(),
            out.concurrency_manager == concurrency_manager,
    {
        Self { start_ts, modifies: Vec::new(), concurrency_manager, trace: Ghost(Seq::empty()) }
    }

    /// Source: `src/storage/mvcc/txn.rs::MvccTxn::put_lock` (122-130).
    pub fn put_lock(&mut self, key: u64, lock: Lock)
        ensures
            final(self).start_ts == old(self).start_ts,
            final(self).concurrency_manager == old(self).concurrency_manager,
            final(self).modifies@ == old(self).modifies@.push(Modify::PutLock { key, lock }),
            final(self).trace@ == old(self).trace@.push(Modify::PutLock { key, lock }),
    {
        self.modifies.push(Modify::PutLock { key, lock });
        proof { self.trace = Ghost(self.trace@.push(Modify::PutLock { key, lock })); }
    }

    /// Source: `src/storage/mvcc/txn.rs::MvccTxn::unlock_key` (161-172).
    /// Lock-waiter notification metadata is outside the classic buffer view.
    pub fn unlock_key(&mut self, key: u64)
        ensures
            final(self).start_ts == old(self).start_ts,
            final(self).concurrency_manager == old(self).concurrency_manager,
            final(self).modifies@ == old(self).modifies@.push(Modify::DeleteLock { key }),
            final(self).trace@ == old(self).trace@.push(Modify::DeleteLock { key }),
    {
        self.modifies.push(Modify::DeleteLock { key });
        proof { self.trace = Ghost(self.trace@.push(Modify::DeleteLock { key })); }
    }

    /// Source: `src/storage/mvcc/txn.rs::MvccTxn::put_write` (186-190).
    pub fn put_write(&mut self, key: u64, ts: u64, write: Write)
        ensures
            final(self).start_ts == old(self).start_ts,
            final(self).concurrency_manager == old(self).concurrency_manager,
            final(self).modifies@ == old(self).modifies@.push(Modify::PutWrite { key, ts, write }),
            final(self).trace@ == old(self).trace@.push(Modify::PutWrite { key, ts, write }),
    {
        self.modifies.push(Modify::PutWrite { key, ts, write });
        proof { self.trace = Ghost(self.trace@.push(Modify::PutWrite { key, ts, write })); }
    }

    /// Source: `src/storage/mvcc/txn.rs::MvccTxn::delete_write` (192-196).
    pub fn delete_write(&mut self, key: u64, ts: u64)
        ensures
            final(self).start_ts == old(self).start_ts,
            final(self).concurrency_manager == old(self).concurrency_manager,
            final(self).modifies@ == old(self).modifies@.push(Modify::DeleteWrite { key, ts }),
            final(self).trace@ == old(self).trace@.push(Modify::DeleteWrite { key, ts }),
    {
        self.modifies.push(Modify::DeleteWrite { key, ts });
        proof { self.trace = Ghost(self.trace@.push(Modify::DeleteWrite { key, ts })); }
    }

    /// Source: `src/storage/mvcc/txn.rs::MvccTxn::put_value` (174-178).
    pub fn put_value(&mut self, key: u64, ts: u64, value: u64)
        ensures
            final(self).start_ts == old(self).start_ts,
            final(self).concurrency_manager == old(self).concurrency_manager,
            final(self).modifies@ == old(self).modifies@.push(Modify::PutValue { key, ts, value }),
            final(self).trace@ == old(self).trace@.push(Modify::PutValue { key, ts, value }),
    {
        self.modifies.push(Modify::PutValue { key, ts, value });
        proof { self.trace = Ghost(self.trace@.push(Modify::PutValue { key, ts, value })); }
    }

    /// Source: `src/storage/mvcc/txn.rs::MvccTxn::delete_value` (180-184).
    pub fn delete_value(&mut self, key: u64, ts: u64)
        ensures
            final(self).start_ts == old(self).start_ts,
            final(self).concurrency_manager == old(self).concurrency_manager,
            final(self).modifies@ == old(self).modifies@.push(Modify::DeleteValue { key, ts }),
            final(self).trace@ == old(self).trace@.push(Modify::DeleteValue { key, ts }),
    {
        self.modifies.push(Modify::DeleteValue { key, ts });
        proof { self.trace = Ghost(self.trace@.push(Modify::DeleteValue { key, ts })); }
    }

    /// Source: `src/storage/mvcc/txn.rs::MvccTxn::clear` (237-243).
    /// Discard only pending changes; there is no engine application here.
    pub fn clear(&mut self)
        ensures
            final(self).start_ts == old(self).start_ts,
            final(self).concurrency_manager == old(self).concurrency_manager,
            final(self).modifies@ == Seq::<Modify>::empty(),
            final(self).trace@ == Seq::<Modify>::empty(),
    {
        self.modifies.clear();
        proof { self.trace = Ghost(Seq::empty()); }
    }

    /// Source: `src/storage/mvcc/txn.rs::MvccTxn::get_pending_lock_bytes` (254-267).
    /// Reverse traversal preserves last-lock-edit precedence even when writes
    /// to other keys or CFs occur between lock modifications.
    pub fn get_pending_lock(&self, key: u64) -> (out: Option<Option<Lock>>)
        ensures out == pending_lock(self.modifies@, key),
    {
        let mut i = self.modifies.len();
        proof {
            assert(self.modifies@.subrange(0, i as int) =~= self.modifies@);
        }
        while i > 0
            invariant
                i <= self.modifies.len(),
                pending_lock(self.modifies@.subrange(0, i as int), key)
                    == pending_lock(self.modifies@, key),
            decreases i,
        {
            let ghost prefix = self.modifies@.subrange(0, i as int);
            i = i - 1;
            proof {
                assert(prefix.last() == self.modifies@[i as int]);
                assert(prefix.drop_last() =~= self.modifies@.subrange(0, i as int));
                reveal(pending_lock);
            }
            match self.modifies[i] {
                Modify::PutLock { key: k, lock } => {
                    if k == key { return Some(Some(lock)); }
                },
                Modify::DeleteLock { key: k } => {
                    if k == key { return Some(None); }
                },
                _ => {},
            }
        }
        None
    }
}

} // verus!

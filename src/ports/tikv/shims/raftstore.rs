//! Shim for `raftstore` (T9-import): the peer's in-memory pessimistic-lock table the readers consult
//! (`TxnExt`, `PeerPessimisticLocks`, `LocksStatus`), with the lock-table API the ported code calls. Under
//! the classic gate the table is empty (the rely of roadmap §2); the type is carried so that the code
//! compiles and runs as it is.
pub mod store {
    use std::collections::BTreeMap;
    use crate::ports::tikv::txn_types::{Key, Lock, PessimisticLock};

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum LocksStatus { Normal, TransferringLeader, MergingRegion, NotLeader, IsInFlashback }

    /// A read-write lock whose `read` returns the guard directly (TiKV's is `parking_lot`'s).
    pub struct RwLock<T>(std::sync::RwLock<T>);
    impl<T> RwLock<T> {
        pub fn new(v: T) -> Self { RwLock(std::sync::RwLock::new(v)) }
        pub fn read(&self) -> std::sync::RwLockReadGuard<'_, T> { self.0.read().unwrap_or_else(|e| e.into_inner()) }
        pub fn write(&self) -> std::sync::RwLockWriteGuard<'_, T> { self.0.write().unwrap_or_else(|e| e.into_inner()) }
    }

    pub struct PeerPessimisticLocks {
        map: BTreeMap<Key, (PessimisticLock, bool)>,
        pub status: LocksStatus,
        pub term: u64,
        pub version: u64,
    }

    impl Default for PeerPessimisticLocks {
        fn default() -> Self { PeerPessimisticLocks { map: BTreeMap::new(), status: LocksStatus::Normal, term: 0, version: 0 } }
    }

    impl PeerPessimisticLocks {
        pub fn get(&self, key: &Key) -> Option<&(PessimisticLock, bool)> { self.map.get(key) }
        /// [PL-8] one entry put in (upstream's `insert` without its memory accounting): the harness's table
        pub fn insert_entry(&mut self, key: Key, lock: PessimisticLock) { self.map.insert(key, (lock, false)); }
        pub fn is_empty(&self) -> bool { self.map.is_empty() }
        pub fn len(&self) -> usize { self.map.len() }
        /// The locks in `[start, end)` passing `filter`, at most `limit` of them, and whether more remain.
        pub fn scan_locks<F>(&self, start: Option<&Key>, end: Option<&Key>, filter: F, limit: usize) -> (Vec<(Key, Lock)>, bool)
        where F: Fn(&Key, &PessimisticLock) -> bool,
        {
            let mut locks = Vec::new();
            let iter: Box<dyn Iterator<Item = (&Key, &(PessimisticLock, bool))>> = match (start, end) {
                (Some(s), Some(e)) => Box::new(self.map.range(s.clone()..e.clone())),
                (Some(s), None) => Box::new(self.map.range(s.clone()..)),
                (None, Some(e)) => Box::new(self.map.range(..e.clone())),
                (None, None) => Box::new(self.map.iter()),
            };
            for (key, (lock, _)) in iter {
                if filter(key, lock) {
                    if limit > 0 && locks.len() >= limit { return (locks, true); }
                    locks.push((key.clone(), lock.to_lock()));
                }
            }
            (locks, false)
        }
    }

    pub struct TxnExt {
        pub pessimistic_locks: RwLock<PeerPessimisticLocks>,
    }

    impl Default for TxnExt {
        fn default() -> Self { TxnExt { pessimistic_locks: RwLock::new(PeerPessimisticLocks::default()) } }
    }

    use vstd::prelude::*;
    verus! { // [T-slice] the flow counters the cursor bumps (wrapping: instrumentation, see storage/kv/stats.rs)
    #[derive(Clone, Copy, Debug, Default)]
    pub struct FlowStatistics { pub read_keys: crate::ports::tikv::storage::kv::stats::Counter, pub read_bytes: crate::ports::tikv::storage::kv::stats::Counter }
    impl FlowStatistics {
        pub fn add(&mut self, other: &Self) { self.read_bytes = self.read_bytes.saturating_add(other.read_bytes); self.read_keys = self.read_keys.saturating_add(other.read_keys); }
    }
    } // verus!
}

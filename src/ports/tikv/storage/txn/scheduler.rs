//! Port of TiKV `src/storage/txn/scheduler.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// [port, T2, T9-exclude] An item subset of the original (scripts/port_seed_tikv.py ITEM_SUBSETS): the synchronous parts around the latches; the worker pool, `execute`, `process`, the async write and the pessimistic-lock paths are the host's steps (roadmap §3.6 (a), §5 T2-3).
// Not carried (32 items, 2098 lines): const IN_MEMORY_PESSIMISTIC_LOCK, TxnSchedulerInner::too_busy, TxnSchedulerInner::dump_wait_for_entries, TxnSchedulerInner::scale_pool_size, TxnScheduler::new, TxnScheduler::dump_wait_for_entries, TxnScheduler::scale_pool_size, TxnScheduler::memory_quota_capacity, TxnScheduler::set_memory_quota_capacity, TxnScheduler::fail_with_busy, TxnScheduler::apply_admission_control, TxnScheduler::schedule_after_admission_delay, TxnScheduler::run_cmd, TxnScheduler::execute, TxnScheduler::on_wait_for_lock, TxnScheduler::on_release_locks, TxnScheduler::wake_up_legacy_pessimistic_locks, TxnScheduler::process, TxnScheduler::process_read, TxnScheduler::handle_task, TxnScheduler::handle_non_persistent_write_result, TxnScheduler::handle_flow_control, TxnScheduler::handle_async_write, TxnScheduler::process_write, TxnScheduler::try_write_in_memory_pessimistic_locks, TxnScheduler::pessimistic_lock_mode, TxnScheduler::make_lock_waiting, TxnScheduler::make_lock_waiting_after_resuming, TxnScheduler::on_wait_for_lock_after_resuming, fn get_raw_ext, enum PessimisticLockMode, mod tests.
// Stubbed (signature kept, `unreachable!` body): TxnScheduler::schedule_awakened_pessimistic_locks.

// Copyright 2016 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath
//! TxnScheduler which schedules the execution of `storage::Command`s.
//!
//! There is one scheduler for each store. It receives commands from clients,
//! executes them against the MVCC layer storage engine.
//!
//! Logically, the data organization hierarchy from bottom to top is row ->
//! region -> store -> database. But each region is replicated onto N stores for
//! reliability, the replicas form a Raft group, one of which acts as the
//! leader. When the client read or write a row, the command is sent to the
//! scheduler which is on the region leader's store.
//!
//! TxnScheduler runs in a single-thread event loop, but command executions are
//! delegated to a pool of worker thread.
//!
//! TxnScheduler keeps track of all the running commands and uses latches to
//! ensure serialized access to the overlapping rows involved in concurrent
//! commands. But note that scheduler only ensures serialized access to the
//! overlapping rows at command level, but a transaction may consist of multiple
//! commands, therefore conflicts may happen at transaction level. Transaction
//! semantics is ensured by the transaction protocol implemented in the client
//! library, which is transparent to the scheduler.

use vstd::prelude::*; // [port, T2-3b] the sync parts are in `verus!`
use super::latch::{Toks, hash_set}; // [port, T2-3b, T9-ghost] the task context's tokens
use crate::ports::tikv::surface::views::HashSlice; // [port, T2-3b] the tokens' value type
use crate::ports::tikv::shims::tracker::Tracker; // [port, T2-3b] the tracker closures' parameter type
use vstd::imap::IMap; // [port, T2-3b]
use crate::ports::tikv::shims::tikv_util::deadline::Deadline; // [port, T2-3b] the pre-check hook's argument
use std::{
    marker::PhantomData,
    mem,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
    },
    time::Duration,
    u64,
};

use crate::ports::tikv::shims::causal_ts::CausalTsProviderImpl;
use crate::ports::tikv::shims::collections::HashMap;
use crate::ports::tikv::shims::concurrency_manager::{ConcurrencyManager, KeyHandleGuard};
use crate::ports::tikv::shims::crossbeam::utils::CachePadded;
use crate::ports::tikv::shims::engine_traits::{CF_DEFAULT, CF_LOCK, CF_WRITE};
use crate::ports::tikv::shims::futures::{FutureExt as _, StreamExt, compat::Future01CompatExt};
use crate::ports::tikv::shims::kvproto::{
    kvrpcpb::{self, CommandPri, Context, DiskFullOpt},
    pdpb::QueryKind,
};
use crate::ports::tikv::shims::parking_lot::{Mutex, MutexGuard, RwLockWriteGuard};
use crate::ports::tikv::shims::pd_client::{Feature, FeatureGate};
use crate::ports::tikv::shims::raftstore::store::TxnExt;
use crate::ports::tikv::shims::resource_control::{ResourceController, ResourceGroupManager, TaskMetadata};
use crate::ports::tikv::shims::resource_metering::{
    FutureExt, ResourceTagFactory, record_logical_read_bytes, record_logical_write_bytes,
    record_network_in_bytes,
};
use crate::ports::tikv::shims::smallvec::{SmallVec};
use crate::ports::tikv::storage::kv::{Modify, Snapshot, SnapshotExt, WriteData};
use crate::ports::tikv::shims::tikv_util::{
    memory::MemoryQuota, quota_limiter::QuotaLimiter, time::Instant, timer::GLOBAL_TIMER_HANDLE,
};
use crate::ports::tikv::shims::tracker::{GLOBAL_TRACKERS, TrackerToken, TrackerTokenArray, set_tls_tracker_token};
use crate::ports::tikv::txn_types::{LockInfoExt, TimeStamp};

use super::task::Task;
use crate::ports::tikv::{
    server::lock_manager::waiter_manager,
    storage::{
        Error as StorageError, ErrorInner as StorageErrorInner,
        PessimisticLockKeyResult, PessimisticLockResults,
        errors::SharedError,
        get_priority_tag, 
        kv::{
            self, Engine, Result as EngineResult, Statistics,
            with_tls_engine,
        },
        lock_manager::{
            self, DiagnosticContext, LockManager, LockWaitToken,
            lock_wait_context::{PessimisticLockKeyCallback},
            lock_waiting_queue::{DelayedNotifyAllFuture, LockWaitEntry, LockWaitQueues},
        },
        metrics::*,
        mvcc::{Error as MvccError, ErrorInner as MvccErrorInner, ReleasedLock},
        txn::{
            Error, ErrorInner, ProcessResult, commands,
            commands::{
                Command, RawExt, ReleasedLocks, ResponsePolicy, WriteContext, WriteResult,
                WriteResultLockInfo,
            },
            flow_controller::FlowController,
            latch::{Latches, Lock},
            sched_pool::{SchedPool, tls_collect_query, tls_collect_scan_details},
            txn_status_cache::TxnStatusCache,
        },
        types::StorageCallback,
    },
};
verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


pub(crate) const TASKS_SLOTS_NUM: usize = 1 << 12; // [port, T2-3b, T9-vis] read by the specifications

} // verus!

 // 4096 slots.

// The default limit is set to be very large. Then, requests without
// `max_exectuion_duration` will not be aborted unexpectedly.
pub const DEFAULT_EXECUTION_DURATION_LIMIT: Duration = Duration::from_secs(24 * 60 * 60);
pub const LAST_CHANGE_TS: Feature = Feature::require(6, 5, 0);

type SVec<T> = SmallVec<T>;

verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view

 // [port, T2-3b, T9-syntax] the shim's `SmallVec` is generic over the element (the inline array is a layout matter)

struct CmdTimer {
    tag: CommandKind,
    begin: Instant,
}
} // verus!

#[verifier::external] // [port, T2-3b] a std trait's impl, outside the verifier's view

impl Drop for CmdTimer {
    fn drop(&mut self) {
        SCHED_HISTOGRAM_VEC_STATIC
            .get(self.tag)
            .observe(self.begin.saturating_elapsed_secs());
    }
}
verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view

broadcast use vstd::std_specs::hash::group_hash_axioms;

/// [port, T2-3b, T9-call] a `panic!`: a write command without a lock (unreachable: a write request carries keys, `gen_lock`'s contract)
#[verifier::external_body]
fn write_lock_expected(cmd: &Command)
    requires false,
{
    panic!("write lock is expected for command {}", cmd);
}

/// [port, T2-3b, T9-call] the `unwrap` of a taken task: unreachable (the callers require the task present)
#[verifier::external_body]
fn unreachable_no_task() -> (r: &'static Command)
    requires false,
{
    unreachable!("the context's task was taken")
}

// It stores context of a task.
// [port, T2-3b, T9-vis] `pub(crate)` on the struct and its fields: the specifications read them
pub(crate) struct TaskContext {
    pub(crate) task: Option<Task>,

    pub(crate) lock: Lock,
    pub(crate) cb: Option<SchedulerTaskCallback>,
    pub(crate) pr: Option<ProcessResult>,
    pub(crate) woken_up_resumable_lock_requests: SVec<Box<LockWaitEntry>>,
    // The one who sets `owned` from false to true is allowed to take
    // `cb` and `pr` safely.
    // [port, T2-3b, T9-syntax] `AtomicBool` as a flag behind `&mut` (the slot mutex made explicit, below)
    pub(crate) owned: bool,
    /// [T2] the tokens of the hashes this command's lock owns (`latch.rs`: `holds(toks, lock)`)
    pub(crate) toks: Tracked<Toks>,
    pub(crate) write_bytes: usize,
    pub(crate) tag: CommandKind,
    // How long it waits on latches.
    // latch_timer: Option<Instant>,
    pub(crate) latch_timer: Instant,
    // Total duration of a command.
    pub(crate) _cmd_timer: CmdTimer,
}

impl TaskContext {
    /// [port, T2-3b, T9-ghost] `toks`: the tokens the context starts with (none: the lock is fresh)
    fn new(task: Task, cb: SchedulerTaskCallback, prepared_latches: Option<Lock>, toks: Tracked<Toks>) -> (r: TaskContext)
        requires
            task.has_cmd(),
            prepared_latches is None, // the pessimistic resume path prepares latches: outside the gate
        ensures
            r.lock.wf(), r.lock.owned_count == 0, r.toks == toks, r.task == Some(task), r.cb is Some, r.pr is None,
            !r.owned, r.woken_up_resumable_lock_requests.0@.len() == 0,
    {
        let tag = task.cmd().tag();
        // [port, T2-3b, T3] `prepared_latches.unwrap_or_else(|| task.cmd().gen_lock())` as a match
        let lock = match prepared_latches { Some(l) => l, None => task.cmd().gen_lock() };
        // The initial locks should be either all acquired or all not acquired.
        // [port, T2-3b, T3] `assert!` as the verifier's assertion
        assert(lock.owned_count == 0 || lock.owned_count == lock.required_hashes.len());
        // Write command should acquire write lock.
        if !task.cmd().readonly() && !lock.is_write_lock() {
            write_lock_expected(task.cmd()); // [port, T2-3b, T3] the `panic!` as an unreachable helper
        }
        let write_bytes = if lock.is_write_lock() {
            task.cmd().write_bytes()
        } else {
            0
        };

        TaskContext {
            task: Some(task),
            lock,
            cb: Some(cb),
            pr: None,
            woken_up_resumable_lock_requests: smallvec![],
            owned: false,
            toks,
            write_bytes,
            tag,
            latch_timer: Instant::now(),
            _cmd_timer: CmdTimer {
                tag,
                begin: Instant::now(),
            },
        }
    }

    fn on_schedule(&mut self)
        ensures *self == *old(self),
    {
        // [port, T2-3b, T3] the elapsed `Duration` read as nanoseconds and as seconds in two calls (no `Duration` for the verifier)
        let elapsed_nanos = self.latch_timer.saturating_elapsed_nanos();
        let elapsed_secs = self.latch_timer.saturating_elapsed_secs();
        // [port, T2-3b, T3] `if let Some(task) = &self.task.as_ref()` as a match on the field
        match &self.task {
            Some(task) => {
                GLOBAL_TRACKERS.with_tracker(task.tracker_token(), |tracker: &mut Tracker| {
                    tracker.metrics.latch_wait_nanos = elapsed_nanos;
                });
            }
            None => {}
        }
        SCHED_LATCH_HISTOGRAM_VEC
            .get(self.tag)
            .observe(elapsed_secs);
    }

    // Try to own this TaskContext by setting `owned` from false to true.
    // Returns whether it succeeds to own the TaskContext.
    // [port, T2-3b, T3] the compare-and-exchange `false -> true` as a test-and-set behind `&mut`
    fn try_own(&mut self) -> (r: bool)
        ensures r == !old(self).owned, *self == (TaskContext { owned: true, ..*old(self) }),
    {
        if !self.owned {
            self.owned = true;
            true
        } else {
            false
        }
    }
}

pub enum SchedulerTaskCallback {
    NormalRequestCallback(StorageCallback),
    LockKeyCallbacks(Vec<PessimisticLockKeyCallback>),
}

impl SchedulerTaskCallback {
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn execute(self, pr: ProcessResult) {
        match self {
            Self::NormalRequestCallback(cb) => cb.execute(pr),
            Self::LockKeyCallbacks(cbs) => match pr {
                ProcessResult::Failed { err }
                | ProcessResult::PessimisticLockRes { res: Err(err) } => {
                    let err = SharedError::from(err);
                    for cb in cbs {
                        (cb.0)(Err(err.clone()), false); // [port, T2-3b, T9-syntax] the newtype's field
                    }
                }
                ProcessResult::PessimisticLockRes { res: Ok(v) } => {
                    assert_eq!(v.0.len(), cbs.len());
                    for (res, cb) in v.0.into_iter().zip(cbs) {
                        (cb.0)(Ok(res), false) // [port, T2-3b, T9-syntax] the newtype's field
                    }
                }
                _ => unreachable!(),
            },
        }
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn unwrap_normal_request_callback(self) -> StorageCallback {
        match self {
            Self::NormalRequestCallback(cb) => cb,
            _ => panic!(""),
        }
    }
}
} // verus!

#[verifier::external] // [port, T2-3b] a std trait's impl, outside the verifier's view

impl From<StorageCallback> for SchedulerTaskCallback {
    fn from(cb: StorageCallback) -> Self {
        Self::NormalRequestCallback(cb)
    }
}
verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


#[verifier::reject_recursive_types(L)] // [port, T2-3b] the verifier's positivity check on the lock manager's type
// [port, T2-3b, T9-vis] `pub(crate)` on the struct and its fields: the specifications read them
pub(crate) struct TxnSchedulerInner<L: LockManager> {
    // slot_id -> { cid -> `TaskContext` } in the slot.
    // [port, T2-3b, T9-syntax] the slot mutexes made explicit as `&mut self` (as the latches' were in T-slice): the
    // scheduler's sync parts run as one atomic step each in the model (roadmap §5 T2-3); T2-4 puts the locks back
    pub(crate) task_slots: Vec<HashMap<u64, TaskContext>>,

    // cmd id generator
    // [port, T2-3b, T9-syntax] `AtomicU64` behind `&mut self`
    pub(crate) id_alloc: u64,

    // write concurrency control
    // [port, T2-3, T9-syntax] `Latches`' slot mutexes were made explicit as `&mut self` in T-slice (latch.rs); the
    // scheduler reaches them through `&mut self` too (T2-4 puts the mutexes back inside the slots)
    pub(crate) latches: Latches,

    pub(crate) sched_pending_write_threshold: usize,

    // all tasks are executed in this pool
    pub(crate) sched_worker_pool: SchedPool,

    // resource group manager for Tier-1 high-priority throttle on writes.
    pub(crate) resource_manager: Option<Arc<ResourceGroupManager>>,

    // used to control write flow
    // [port, T2-3b, T9-syntax] `AtomicUsize` behind `&mut self`
    pub(crate) running_write_bytes: usize,

    pub(crate) flow_controller: Arc<FlowController>,

    // used for apiv2
    pub(crate) causal_ts_provider: Option<Arc<CausalTsProviderImpl>>,

    pub(crate) control_mutex: Arc<crate::ports::tikv::shims::tokio::sync::Mutex<bool>>,

    pub(crate) lock_mgr: L,

    pub(crate) concurrency_manager: ConcurrencyManager,

    pub(crate) pipelined_pessimistic_lock: Arc<AtomicBool>,

    pub(crate) in_memory_pessimistic_lock: Arc<AtomicBool>,

    pub(crate) enable_async_apply_prewrite: bool,

    pub(crate) pessimistic_lock_wake_up_delay_duration_ms: Arc<AtomicU64>,

    pub(crate) resource_tag_factory: ResourceTagFactory,

    pub(crate) lock_wait_queues: LockWaitQueues<L>,

    pub(crate) quota_limiter: Arc<QuotaLimiter>,
    pub(crate) feature_gate: FeatureGate,

    pub(crate) txn_status_cache: Arc<TxnStatusCache>,

    pub(crate) memory_quota: Arc<MemoryQuota>,

    pub(crate) in_memory_peer_size_limit: Arc<AtomicU64>,
    pub(crate) in_memory_instance_size_limit: Arc<AtomicU64>,
}

/// [T2-3b] the slot of a cid, as the specifications read it
pub(crate) open spec fn id_index_spec(cid: u64) -> int { (cid as int) % 4096 }   // `TASKS_SLOTS_NUM`, as a literal the solver knows

#[inline]
fn id_index(cid: u64) -> (r: usize)
    ensures r == id_index_spec(cid), r < TASKS_SLOTS_NUM,
{
    proof { lemma_slots_num(); }
    cid as usize % TASKS_SLOTS_NUM
}

/// The slot count's value, for the proofs (the constant is opaque to the solver).
pub(crate) proof fn lemma_slots_num()
    ensures TASKS_SLOTS_NUM == 4096,
{
    assert(TASKS_SLOTS_NUM == 4096) by (compute);
}

/// [port, T2-3b, T9-call] the slot map taken out of the vector and put back (as `latch.rs`'s `take_slot` / `put_slot`): the
/// verifier's form of `&mut self.task_slots[idx]`
#[verifier::external_body]
fn take_map(v: &mut Vec<HashMap<u64, TaskContext>>, idx: usize) -> (r: HashMap<u64, TaskContext>)
    requires idx < old(v)@.len(),
    ensures
        r == old(v)@[idx as int], v@.len() == old(v)@.len(),
        forall|s: int| 0 <= s < v@.len() && s != idx ==> v@[s] == old(v)@[s],
{
    core::mem::take(&mut v[idx])
}

#[verifier::external_body]
fn put_map(v: &mut Vec<HashMap<u64, TaskContext>>, idx: usize, m: HashMap<u64, TaskContext>)
    requires idx < old(v)@.len(),
    ensures v@ == old(v)@.update(idx as int, m),
{
    v[idx] = m;
}

impl<L: LockManager> TxnSchedulerInner<L> {
    /// [T2-3b] A slotted command and its context.
    pub(crate) open spec fn slotted(&self, cid: u64) -> bool {
        self.task_slots@[id_index_spec(cid)]@.contains_key(cid)
    }
    pub(crate) open spec fn ctx_of(&self, cid: u64) -> TaskContext {
        self.task_slots@[id_index_spec(cid)]@[cid]
    }

    /// [T2-3b] A context's state between the scheduler's steps (roadmap §3.5): its lock is well formed; it holds the
    /// tokens of the hashes it owns; it is ready to (re-)acquire or parked; the pessimistic wake-up list is empty
    /// (the gate); its callback is in place until the host's deadline event or the executor takes it (`owned`).
    pub(crate) open spec fn ctx_ok(&self, cid: u64, c: TaskContext) -> bool {
        &&& c.lock.wf()
        &&& self.latches.holds(c.toks@, c.lock)
        &&& (self.latches.lock_ready(c.lock, cid) || self.latches.lock_waiting(c.lock, cid))
        &&& c.woken_up_resumable_lock_requests.0@.len() == 0
        &&& (!c.owned ==> c.cb is Some)
    }

    /// [T2-3b] The scheduler's invariant: the latches are well formed; every slotted context sits in its cid's slot,
    /// is `ctx_ok`, and its cid was generated; every queued cid is slotted (a wake-up finds its context); every task
    /// the pool holds is slotted, taken out of its context, and holds all its latches.
    pub(crate) open spec fn sched_inv(&self) -> bool {
        &&& self.latches.wf()
        &&& self.task_slots@.len() == TASKS_SLOTS_NUM
        &&& forall|s: int, cid: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] self.task_slots@[s]@.contains_key(cid) ==>
            s == id_index_spec(cid) && self.ctx_ok(cid, self.task_slots@[s]@[cid]) && cid <= self.id_alloc
        &&& forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) ==> self.slotted(c)
        &&& forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() ==> {
            let cid = (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid();
            &&& self.slotted(cid)
            &&& self.ctx_of(cid).task is None
            &&& self.ctx_of(cid).lock.owned_count == self.ctx_of(cid).lock.hashes().len()
        }
    }

    /// [T2-3b] One context's step on the latches (an acquire, or the pending hash collected): the invariant holds again.
    /// `self` is the state before; `s1` after. Only `cid`'s context changed; a hash's front is as before unless `cid`
    /// came to own a free hash; `cid` alone was queued anew; the collected hashes grew by `cid`'s owned ones.
    pub(crate) proof fn lemma_inv_after_ctx(self, s1: Self, cid: u64)
        requires
            self.sched_inv(), self.slotted(cid),
            s1.task_slots@.len() == TASKS_SLOTS_NUM, s1.id_alloc == self.id_alloc, s1.sched_worker_pool == self.sched_worker_pool,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == self.task_slots@[s],
            s1.task_slots@[id_index_spec(cid)]@.dom() == self.task_slots@[id_index_spec(cid)]@.dom(),
            forall|c2: u64| c2 != cid && #[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                s1.task_slots@[id_index_spec(cid)]@[c2] == self.task_slots@[id_index_spec(cid)]@[c2],
            s1.latches.wf(), s1.latches.tok_id == self.latches.tok_id,
            forall|h: u64| #[trigger] s1.latches.owner(h) == self.latches.owner(h)
                || (self.latches.owner(h) is None && s1.latches.owner(h) == Some(cid)),
            forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) == self.latches.queued(h, c) || c == cid,
            forall|h: u64| #[trigger] s1.latches.collected(h) == (self.latches.collected(h) || hash_set(s1.ctx_of(cid).lock.owned()).contains(h)),
            s1.ctx_ok(cid, s1.ctx_of(cid)),
            self.ctx_of(cid).task is Some,
            s1.ctx_of(cid).task is None ==> s1.ctx_of(cid).lock.owned_count == s1.ctx_of(cid).lock.hashes().len(),
        ensures s1.sched_inv(),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let c1 = s1.ctx_of(cid);
        // `cid`'s owned hashes are fronted by `cid` in `s1` (its lock is ready or waiting: the owned prefix is owned)
        assert forall|h: u64| #[trigger] hash_set(c1.lock.owned()).contains(h) implies s1.latches.owner(h) == Some(cid) by {
            let j = choose|j: int| 0 <= j < c1.lock.owned().len() && c1.lock.owned()[j] == h;
            assert(c1.lock.hashes()[j] == h);
        }
        assert forall|s: int, cid2: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] s1.task_slots@[s]@.contains_key(cid2) implies
            s == id_index_spec(cid2) && s1.ctx_ok(cid2, s1.task_slots@[s]@[cid2]) && cid2 <= s1.id_alloc by {
            if s == idx {
                assert(self.task_slots@[s]@.contains_key(cid2));
            } else {
                assert(s1.task_slots@[s] == self.task_slots@[s]);
                assert(self.task_slots@[s]@.contains_key(cid2));
            }
            assert(s == id_index_spec(cid2) && cid2 <= self.id_alloc);
            if cid2 != cid {
                let c = self.task_slots@[s]@[cid2];
                assert(s1.task_slots@[s]@[cid2] == c);
                assert(self.ctx_ok(cid2, c));
                // the owned prefix stays fronted by `cid2` and collected
                assert forall|j: int| 0 <= j < c.lock.owned_count implies
                    s1.latches.owner(#[trigger] c.lock.hashes()[j]) == Some(cid2) && s1.latches.collected(c.lock.hashes()[j]) by {
                    assert(self.latches.owner(c.lock.hashes()[j]) == Some(cid2));
                    assert(self.latches.collected(c.lock.hashes()[j]));
                }
                assert forall|j: int| c.lock.owned_count < j < c.lock.hashes().len() implies !s1.latches.queued(#[trigger] c.lock.hashes()[j], cid2) by {
                    assert(!self.latches.queued(c.lock.hashes()[j], cid2));
                }
                if c.lock.owned_count < c.lock.hashes().len() {
                    let hp = c.lock.hashes()[c.lock.owned_count as int];
                    if self.latches.lock_ready(c.lock, cid2) {
                        if !self.latches.queued(hp, cid2) {
                            assert(!s1.latches.queued(hp, cid2));
                        } else {
                            assert(self.latches.owner(hp) == Some(cid2) && !self.latches.collected(hp));
                            assert(s1.latches.owner(hp) == Some(cid2));
                            // `hp` is not one of `cid`'s owned hashes: those are fronted by `cid`
                            assert(!hash_set(c1.lock.owned()).contains(hp));
                            assert(!s1.latches.collected(hp));
                        }
                        assert(s1.latches.lock_ready(c.lock, cid2));
                    } else {
                        assert(self.latches.lock_waiting(c.lock, cid2));
                        assert(s1.latches.queued(hp, cid2));
                        assert(s1.latches.owner(hp) != Some(cid2));
                        assert(s1.latches.lock_waiting(c.lock, cid2));
                    }
                } else {
                    assert(s1.latches.lock_ready(c.lock, cid2));
                }
                assert(s1.ctx_ok(cid2, c));
            }
        }
        assert forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) implies s1.slotted(c) by {
            if c == cid {
                assert(s1.slotted(cid));
            } else {
                assert(self.latches.queued(h, c));
                assert(self.slotted(c));
                if id_index_spec(c) != idx { assert(s1.task_slots@[id_index_spec(c)] == self.task_slots@[id_index_spec(c)]); }
            }
        }
        assert forall|i: int| 0 <= i < s1.sched_worker_pool.ready@.len() implies {
            let cid2 = (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid();
            &&& s1.slotted(cid2)
            &&& s1.ctx_of(cid2).task is None
            &&& s1.ctx_of(cid2).lock.owned_count == s1.ctx_of(cid2).lock.hashes().len()
        } by {
            let cid2 = s1.sched_worker_pool.ready@[i].spec_cid();
            assert(self.slotted(cid2) && self.ctx_of(cid2).task is None);
            assert(cid2 != cid);
            if id_index_spec(cid2) != idx { assert(s1.task_slots@[id_index_spec(cid2)] == self.task_slots@[id_index_spec(cid2)]); }
            assert(s1.ctx_of(cid2) == self.ctx_of(cid2));
        }
    }
}

impl<L: LockManager> TxnSchedulerInner<L> {
    /// Generates the next command ID.
    #[inline]
    // [port, T2-3b, T3] `fetch_add(1)` as read-then-increment behind `&mut self`
    fn gen_id(&mut self) -> (r: u64)
        requires old(self).id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64,
        ensures r == old(self).id_alloc + 1, *self == (TxnSchedulerInner { id_alloc: (old(self).id_alloc + 1) as u64, ..*old(self) }),
    {
        let id = self.id_alloc;
        self.id_alloc += 1;
        id + 1
    }

    fn new_task_context(
        &mut self,
        task: Task,
        callback: SchedulerTaskCallback,
        prepared_latches: Option<Lock>,
    ) -> (r: TaskContext)
        requires old(self).latches.wf(), task.has_cmd(), prepared_latches is None,
        ensures
            r.lock.wf(), r.lock.owned_count == 0, r.task == Some(task), r.cb is Some, r.pr is None, !r.owned,
            r.woken_up_resumable_lock_requests.0@.len() == 0,
            r.toks@.id() == self.latches.tok_id@, r.toks@@ == IMap::<u64, HashSlice>::empty(),
            *self == (TxnSchedulerInner { running_write_bytes: self.running_write_bytes, ..*old(self) }),
    {
        // [port, T2-3b, T9-ghost] a fresh context holds no tokens
        let toks = self.latches.empty_toks();
        let tctx = TaskContext::new(task, callback, prepared_latches, toks);
        // [port, T2-3b, T3] `fetch_add` as read-then-add behind `&mut self` (wrapping, as the atomic)
        let running_write_bytes = self.running_write_bytes as i64;
        self.running_write_bytes = self.running_write_bytes.wrapping_add(tctx.write_bytes);
        SCHED_WRITING_BYTES_GAUGE.set(running_write_bytes.wrapping_add(tctx.write_bytes as i64)); // [port, T2-3b, T3] wrapping, as the gauge's
        SCHED_CONTEX_GAUGE.inc();
        tctx
    }

    fn dequeue_task_context(&mut self, cid: u64) -> (r: TaskContext)
        requires old(self).task_slots@.len() == TASKS_SLOTS_NUM, old(self).slotted(cid),
        ensures
            r == old(self).ctx_of(cid),
            self.task_slots@.len() == TASKS_SLOTS_NUM,
            self.task_slots@[id_index_spec(cid)]@ == old(self).task_slots@[id_index_spec(cid)]@.remove(cid),
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> self.task_slots@[s] == old(self).task_slots@[s],
            *self == (TxnSchedulerInner { task_slots: self.task_slots, running_write_bytes: self.running_write_bytes, ..*old(self) }),
    {
        // [port, T2-3b, T3] the slot as `take_map` / `put_map`
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.task_slots, idx);
        let tctx = slot.remove(&cid).unwrap();
        put_map(&mut self.task_slots, idx, slot);
        // [port, T2-3b, T3] `fetch_sub` as read-then-subtract behind `&mut self` (wrapping, as the atomic)
        let running_write_bytes = self.running_write_bytes as i64;
        self.running_write_bytes = self.running_write_bytes.wrapping_sub(tctx.write_bytes);
        SCHED_WRITING_BYTES_GAUGE.set(running_write_bytes.wrapping_sub(tctx.write_bytes as i64)); // [port, T2-3b, T3] wrapping, as the gauge's
        SCHED_CONTEX_GAUGE.dec();

        tctx
    }

    /// Try to own the corresponding task context and take the callback.
    ///
    /// If the task is been processing, it should be owned.
    /// If it has been finished, then it is not in the slot.
    /// In both cases, cb should be None. Otherwise, cb should be some.
    fn try_own_and_take_cb(&mut self, cid: u64) -> (r: Option<SchedulerTaskCallback>)
        requires old(self).task_slots@.len() == TASKS_SLOTS_NUM,
        ensures
            self.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> self.task_slots@[s] == old(self).task_slots@[s],
            self.task_slots@[id_index_spec(cid)]@.dom() == old(self).task_slots@[id_index_spec(cid)]@.dom(),
            !old(self).slotted(cid) ==> r is None && self.task_slots@[id_index_spec(cid)]@ == old(self).task_slots@[id_index_spec(cid)]@,
            old(self).slotted(cid) ==> {
                let c0 = old(self).ctx_of(cid);
                &&& (if !c0.owned { r == c0.cb } else { r is None })
                &&& self.ctx_of(cid) == (TaskContext { owned: true, cb: if !c0.owned { None } else { c0.cb }, ..c0 })
                &&& forall|c2: u64| c2 != cid && #[trigger] self.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                    self.task_slots@[id_index_spec(cid)]@[c2] == old(self).task_slots@[id_index_spec(cid)]@[c2]
            },
            *self == (TxnSchedulerInner { task_slots: self.task_slots, ..*old(self) }),
    {
        // [port, T2-3b, T3] `get_mut(&cid).and_then(|tctx| ..)` as remove / insert on the slot (`take_map` / `put_map`)
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.task_slots, idx);
        let r = match slot.remove(&cid) {
            Some(mut tctx) => {
                let r = if tctx.try_own() { tctx.cb.take() } else { None };
                slot.insert(cid, tctx);
                r
            }
            None => None,
        };
        put_map(&mut self.task_slots, idx, slot);
        r
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn take_task_cb(&mut self, cid: u64) -> Option<SchedulerTaskCallback> {
        self.get_task_slot(cid)
            .get_mut(&cid)
            .map(|tctx| tctx.cb.take())
            .unwrap_or(None)
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn store_lock_changes(
        &mut self,
        cid: u64,
        woken_up_resumable_lock_requests: SVec<Box<LockWaitEntry>>,
    ) {
        self.get_task_slot(cid)
            .get_mut(&cid)
            .map(move |tctx| {
                assert!(tctx.woken_up_resumable_lock_requests.is_empty());
                tctx.woken_up_resumable_lock_requests = woken_up_resumable_lock_requests;
            })
            .unwrap();
    }

    /// Tries to acquire all the required latches for a command when waken up by
    /// another finished command.
    ///
    /// Returns a deadline error if the deadline is exceeded. Returns the `Task`
    /// if all latches are acquired, returns `None` otherwise.
    /// [T2-3b] The contract of a wake-up (roadmap §3.5): the woken context (`cid`, slotted, its task not yet taken, its
    /// pending hash fronted by it) either re-acquires everything (its task returned, the context stays with all its
    /// latches and tokens), is parked again (another hash's owner is ahead), or, its deadline passed, takes the pending
    /// hash as owned with its token (an error reply follows, then the release).
    fn acquire_lock_on_wakeup(
        &mut self,
        cid: u64,
    ) -> (r: Result<Option<Task>, (String, TaskMetadata<'_>, CommandPri, StorageError)>)
        requires
            old(self).sched_inv(), old(self).slotted(cid),
            old(self).ctx_of(cid).task is Some, old(self).ctx_of(cid).task.unwrap().has_cmd(),
            old(self).ctx_of(cid).lock.owned_count < old(self).ctx_of(cid).lock.hashes().len(),
            old(self).latches.owner(old(self).ctx_of(cid).lock.hashes()[old(self).ctx_of(cid).lock.owned_count as int]) == Some(cid),
        ensures
            self.sched_inv(), self.slotted(cid),
            self.latches.size == old(self).latches.size, self.latches.tok_id == old(self).latches.tok_id,
            self.id_alloc == old(self).id_alloc, self.sched_worker_pool == old(self).sched_worker_pool,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> self.task_slots@[s] == old(self).task_slots@[s],
            self.task_slots@[id_index_spec(cid)]@.dom() == old(self).task_slots@[id_index_spec(cid)]@.dom(),
            forall|c2: u64| c2 != cid && #[trigger] self.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                self.task_slots@[id_index_spec(cid)]@[c2] == old(self).task_slots@[id_index_spec(cid)]@[c2],
            self.ctx_of(cid).lock.required_hashes == old(self).ctx_of(cid).lock.required_hashes,
            self.ctx_of(cid).cb == old(self).ctx_of(cid).cb, self.ctx_of(cid).owned == old(self).ctx_of(cid).owned,
            forall|h: u64| #[trigger] self.latches.owner(h) == old(self).latches.owner(h)
                || (old(self).latches.owner(h) is None && self.latches.owner(h) == Some(cid)),
            forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) == old(self).latches.queued(h, c) || c == cid,
            match r {
                Ok(Some(task)) => {
                    &&& task == old(self).ctx_of(cid).task.unwrap()
                    &&& self.ctx_of(cid).task is None
                    &&& self.ctx_of(cid).lock.owned_count == self.ctx_of(cid).lock.hashes().len()
                },
                Ok(None) => {
                    &&& self.ctx_of(cid).task == old(self).ctx_of(cid).task
                    &&& self.latches.lock_waiting(self.ctx_of(cid).lock, cid)
                },
                Err(_) => {
                    &&& self.ctx_of(cid).task == old(self).ctx_of(cid).task
                    &&& self.ctx_of(cid).lock.owned_count == old(self).ctx_of(cid).lock.owned_count + 1
                    &&& self.latches.lock_ok(self.ctx_of(cid).lock, cid)
                },
            },
    {
        // [port, T2-3b, T3] the slot as `take_map` / `put_map`, the context taken out of it and put back on every path
        let idx = id_index(cid);
        let ghost s0 = *self;
        proof { lemma_slots_num(); }
        let mut slot = take_map(&mut self.task_slots, idx);
        let mut tctx = slot.remove(&cid).unwrap();
        let ghost c0 = tctx;
        proof { assert(s0.ctx_ok(cid, c0)); }
        // Check deadline early during acquiring latches to avoid expired requests
        // blocking other requests.
        // [port, T2-3b, T3] `tctx.task.as_ref().unwrap().cmd()` as a match on the field
        let cmd = match &tctx.task { Some(t) => t.cmd(), None => unreachable_no_task() };
        if let Err(e) = cmd.deadline().check() {
            // `acquire_lock_on_wakeup` is called when another command releases its locks
            // and wakes up command `cid`. This command inserted its lock before
            // and now the lock is at the front of the queue. The actual
            // acquired count is one more than the `owned_count` recorded in the
            // lock, so we increase one to make `release` work.
            let r = Err((
                cmd.ctx().request_source.clone(),
                TaskMetadata::from_ctx(cmd.resource_control_ctx()),
                cmd.priority(),
                StorageError::from(e), // [port, T2-3b, T3] `e.into()` as `from`
            ));
            // [port, T2-3b, T9-ghost] the pending hash's token comes with the count
            proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
            self.latches.collect_pending(&tctx.lock, cid, Tracked(tctx.toks.borrow_mut()));
            let n = tctx.lock.required_hashes.len(); // the count stays within the hashes (a `usize`)
            tctx.lock.owned_count += 1;
            let ghost c1 = tctx;
            let ghost hp = c0.lock.hashes()[c0.lock.owned_count as int];
            slot.insert(cid, tctx);
            put_map(&mut self.task_slots, idx, slot);
            proof {
                assert(self.ctx_of(cid) == c1);
                assert(c1.lock.owned() =~= c1.lock.hashes().take(c0.lock.owned_count + 1));
                assert forall|h: u64| #[trigger] self.latches.collected(h) == (s0.latches.collected(h) || hash_set(c1.lock.owned()).contains(h)) by {
                    if h == hp {
                        assert(hash_set(c1.lock.owned()).contains(hp)) by { assert(c1.lock.owned()[c0.lock.owned_count as int] == hp); }
                    } else if hash_set(c1.lock.owned()).contains(h) {
                        let j = choose|j: int| 0 <= j < c1.lock.owned().len() && c1.lock.owned()[j] == h;
                        assert(c0.lock.hashes()[j] == h);
                        assert(j < c0.lock.owned_count);
                        assert(s0.latches.collected(h));
                    }
                }
                assert forall|j: int| 0 <= j < c1.lock.owned_count implies self.latches.owner(#[trigger] c1.lock.hashes()[j]) == Some(cid) by {
                    if j < c0.lock.owned_count { assert(s0.latches.owner(c0.lock.hashes()[j]) == Some(cid)); }
                }
                assert(self.latches.lock_ok(c1.lock, cid));
                assert(self.latches.lock_ready(c1.lock, cid));
                assert(self.ctx_ok(cid, c1));
                s0.lemma_inv_after_ctx(*self, cid);
            }
            return r;
        }
        // [port, T2-3b, T9-ghost] the context's tokens go with the lock
        if self.latches.acquire(&mut tctx.lock, cid, Tracked(tctx.toks.borrow_mut())) {
            tctx.on_schedule();
            let r = Ok(tctx.task.take());
            let ghost c1 = tctx;
            slot.insert(cid, tctx);
            put_map(&mut self.task_slots, idx, slot);
            proof {
                lemma_slots_num();
                assert(s0.ctx_ok(cid, c0));
                assert(self.ctx_of(cid) == c1);
                assert(self.latches.lock_ready(c1.lock, cid));
                assert(self.ctx_ok(cid, c1));
                s0.lemma_inv_after_ctx(*self, cid);
            }
            return r;
        }
        let ghost c1 = tctx;
        slot.insert(cid, tctx);
        put_map(&mut self.task_slots, idx, slot);
        proof {
            lemma_slots_num();
            assert(s0.ctx_ok(cid, c0));
            assert(self.ctx_of(cid) == c1);
            assert(self.ctx_ok(cid, c1));
            s0.lemma_inv_after_ctx(*self, cid);
        }
        Ok(None)
    }
}
} // verus!

// [port, T2-3b] members outside `verus!` (an `async` block, iterator-generic parameters, a `&mut` return): the
// pessimistic-lock paths and the slot accessor; reached from `external_body` bodies only
#[verifier::external]

impl<L: LockManager> TxnSchedulerInner<L> {
    #[inline]
    // [port, T2-3b, T9-syntax] the slot's `lock()` as the slot itself (`&mut`)
    fn get_task_slot(&mut self, cid: u64) -> &mut HashMap<u64, TaskContext> {
        &mut self.task_slots[id_index(cid)]
    }
}

verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


/// TxnScheduler which schedules the execution of `storage::Command`s.
// [port, T2-3, T9-syntax] `#[derive(Clone)]` written out below without the derive's `E: Clone` bound (upstream's
// `kv::Engine: Clone` supplied it; the store contract here is not `Clone`)
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(L)]
pub struct TxnScheduler<E: Engine, L: LockManager> {
    // [port, T2-3b, T9-syntax] the shared handle (`Arc`) as the owner: the sync parts run through `&mut self`
    pub(crate) inner: TxnSchedulerInner<L>,
    // The engine can be fetched from the thread local storage of scheduler threads.
    // So, we don't store the engine here.
    _engine: PhantomData<E>,
}
} // verus!

#[verifier::external] // [port, T2-3b] a std trait's impl, outside the verifier's view

unsafe impl<E: Engine, L: LockManager> Send for TxnScheduler<E, L> {}
verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


impl<E: Engine, L: LockManager> TxnScheduler<E, L> {
    /// Releases all the latches held by a command.
    /// [port, T2-3b, T9-ghost] `toks`: the released command's tokens, back to the slots
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn release_latches(
        &mut self,
        lock: Lock,
        cid: u64,
        keep_latches_for_next_cmd: Option<(u64, &Lock)>,
        toks: Tracked<Toks>,
    ) {
        let wakeup_list = self
            .inner
            .latches
            .release(&lock, cid, keep_latches_for_next_cmd, toks);
        for wcid in wakeup_list {
            self.try_to_wake_up(wcid);
        }
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn schedule_command(
        &mut self,
        task: Task,
        callback: SchedulerTaskCallback,
        prepared_latches: Option<Lock>,
    ) {
        let now = Instant::now();
        let cid = task.cid();
        let tracker_token = task.tracker_token();
        let cmd = task.cmd();
        debug!("received new command"; "cid" => cid, "cmd" => ?cmd, "tracker" => ?tracker_token);

        let tag = cmd.tag();
        let priority_tag = get_priority_tag(cmd.priority());
        let cmd_type = cmd.request_type();
        cmd.incr_cmd_metric();
        SCHED_STAGE_COUNTER_VEC.get(tag).new.inc();
        SCHED_COMMANDS_PRI_COUNTER_VEC_STATIC
            .get(priority_tag)
            .inc();

        // [port, T2-3b, T3] `task_slot.entry(cid).or_insert_with(|| new_task_context(..))` as: the context built first,
        // inserted if the slot has none for the cid (the cids are fresh: `gen_id`); the slot as a field borrow
        let new_tctx = self.inner.new_task_context(task, callback, prepared_latches);
        let task_slot = &mut self.inner.task_slots[id_index(cid)];
        if !task_slot.contains_key(&cid) {
            task_slot.insert(cid, new_tctx);
        }
        let tctx = task_slot.get_mut(&cid).unwrap();
        GLOBAL_TRACKERS.with_tracker(tracker_token, |tracker| {
            tracker.metrics.grpc_process_nanos = now.saturating_elapsed().as_nanos() as u64;
            tracker.req_info.request_type = cmd_type;
            tracker.req_info.cid = cid;
        });
        // [port, T2-3b, T9-ghost] the context's tokens go with the lock
        if self.inner.latches.acquire(&mut tctx.lock, cid, Tracked::assume_new()) {
            fail_point!("txn_scheduler_acquire_success");
            tctx.on_schedule();
            let task = tctx.task.take().unwrap();
            drop(task_slot);
            self.execute(task);
            return;
        }
        let task = tctx.task.as_ref().unwrap();
        // [port, T2-3b, T3] `task.cmd()` borrows the slot; what the pre-check hook reads of the command (its deadline)
        // is copied out first
        let deadline = task.cmd().deadline();
        self.fail_fast_or_check_deadline(cid, deadline);
        fail_point!("txn_scheduler_acquire_fail");
    }

    /// [port, T2-3b, T9-hook] Upstream spawns, on the pool, a pre-check of the write with the engine (an early error
    /// reply if the region is gone) followed by a wait until the command's deadline (a `DeadlineExceeded` reply if
    /// the command is still parked then). Both are the host's asynchronous events: the hook records the parked
    /// command for the host, which may deliver either event through `host_deadline_exceeded` (roadmap §3.6 (a); the
    /// original body is in the pinned source, `scheduler.rs:682-737`).
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn fail_fast_or_check_deadline(&mut self, cid: u64, deadline: Deadline) {
        self.get_sched_pool().note_parked(cid, deadline);
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn try_to_wake_up(&mut self, cid: u64) {
        match self.inner.acquire_lock_on_wakeup(cid) {
            Ok(Some(task)) => {
                fail_point!("txn_scheduler_try_to_wake_up");
                self.execute(task);
            }
            Ok(None) => {}
            Err((request_source, metadata, pri, err)) => {
                // Spawn the finish task to the pool to avoid stack overflow
                // when many queuing tasks fail successively.
                // [port, T2-3b, T3] the spawn of the error reply (a stack-depth matter) run inline
                let _ = (request_source, metadata, pri);
                self.finish_with_err(cid, err, None);
            }
        }
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn schedule_awakened_pessimistic_locks(
        &mut self,
        specified_cid: Option<u64>,
        prepared_latches: Option<Lock>,
        mut awakened_entries: SVec<Box<LockWaitEntry>>,
    ) {
        // [port, T2, T9-stub] the pessimistic path (`woken_up_resumable_lock_requests` is empty under the gate)
        unreachable!("outside the gate: the pessimistic path")
    }

    // pub for test
    // [port, T2-3b, T9-syntax] `&mut`: the pool's queues are plain here (the mutexes made explicit)
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    pub fn get_sched_pool(&mut self) -> &mut SchedPool {
        &mut self.inner.sched_worker_pool
    }

    /// Calls the callback with an error.
    // [port, T2-3b, T3] the generic error (`ER: Into<StorageError>`) as `StorageError`: the callers convert
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn finish_with_err(&mut self, cid: u64, err: StorageError, sched_details: Option<&SchedulerDetails>) {
        debug!("write command finished with error"; "cid" => cid);
        let tctx = self.inner.dequeue_task_context(cid);

        SCHED_STAGE_COUNTER_VEC.get(tctx.tag).error.inc();

        let pr = ProcessResult::Failed {
            err: StorageError::from(err),
        };
        if let Some(details) = sched_details {
            let req_info = GLOBAL_TRACKERS.with_tracker(details.tracker, |tracker| {
                let now = Instant::now();
                tracker.metrics.scheduler_process_nanos = (now
                    .saturating_duration_since(details.start_instant)
                    .as_nanos() as u64)
                    .saturating_sub(details.async_snapshot_nanos);
                tracker.metrics.scheduler_throttle_nanos =
                    details.flow_control_nanos + details.quota_limit_delay_nanos;
                tracker.req_info.cid // [port, T2-3b, T3] the request info's cid in place of its clone (the value feeds a debug line only)
            });
            debug!("write command finished with error"; "cid" => cid, "pr" => ?&pr, "req_info" => ?req_info);
        }
        if let Some(cb) = tctx.cb {
            cb.execute(pr);
        }

        if !tctx.woken_up_resumable_lock_requests.is_empty() {
            self.put_back_lock_wait_entries(tctx.woken_up_resumable_lock_requests);
        }
        self.release_latches(tctx.lock, cid, None, tctx.toks);
    }

    /// Event handler for the success of read.
    ///
    /// If a next command is present, continues to execute; otherwise, delivers
    /// the result to the callback.
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn on_read_finished(&mut self, cid: u64, pr: ProcessResult, tag: CommandKind) {
        SCHED_STAGE_COUNTER_VEC.get(tag).read_finish.inc();

        debug!("read command finished"; "cid" => cid);
        let tctx = self.inner.dequeue_task_context(cid);
        if let ProcessResult::NextCommand { cmd } = pr {
            SCHED_STAGE_COUNTER_VEC.get(tag).next_cmd.inc();
            let task = Task::force_create(self.inner.gen_id(), cmd);
            self.schedule_command(task, tctx.cb.unwrap(), None);
        } else {
            tctx.cb.unwrap().execute(pr);
        }

        self.release_latches(tctx.lock, cid, None, tctx.toks);
    }

    /// Event handler for the success of write.
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn on_write_finished(
        &mut self,
        cid: u64,
        pr: Option<ProcessResult>,
        result: EngineResult<()>,
        lock_guards: Vec<KeyHandleGuard>,
        pipelined: bool,
        async_apply_prewrite: bool,
        new_acquired_locks: Vec<kvrpcpb::LockInfo>,
        known_txn_status: Vec<(TimeStamp, TimeStamp)>,
        tag: CommandKind,
        request_source: &str,
        metadata: TaskMetadata<'_>,
        sched_details: &SchedulerDetails,
    ) {
        // TODO: Does async apply prewrite worth a special metric here?
        if pipelined {
            SCHED_STAGE_COUNTER_VEC
                .get(tag)
                .pipelined_write_finish
                .inc();
        } else if async_apply_prewrite {
            SCHED_STAGE_COUNTER_VEC
                .get(tag)
                .async_apply_prewrite_finish
                .inc();
        } else {
            SCHED_STAGE_COUNTER_VEC.get(tag).write_finish.inc();
        }

        debug!("write_command_finished";
            "req_info" => TrackerTokenArray::new(&[sched_details.tracker]),
            "cid" => ?cid,
            "pipelined" => ?pipelined,
            "async_apply_prewrite" => ?async_apply_prewrite
        );
        drop(lock_guards);

        if result.is_ok() && !known_txn_status.is_empty() {
            // Update cache before calling the callback.
            // Reversing the order can lead to test failures as the cache may still
            // remain not updated after receiving signal from the callback.
            let now = std::time::SystemTime::now();
            for (start_ts, commit_ts) in known_txn_status {
                self.inner
                    .txn_status_cache
                    .insert_committed(start_ts, commit_ts, now);
            }
        }

        let tctx = self.inner.dequeue_task_context(cid);

        let mut do_wake_up = !tctx.woken_up_resumable_lock_requests.is_empty();
        // If pipelined pessimistic lock or async apply prewrite takes effect, it's not
        // guaranteed that the proposed or committed callback is surely invoked, which
        // takes and invokes `tctx.cb(tctx.pr)`.
        if let Some(cb) = tctx.cb {
            let pr = match result {
                Ok(()) => pr.or(tctx.pr).unwrap(),
                Err(e) => {
                    if !Self::is_undetermined_error(&e) {
                        do_wake_up = false;
                    } else {
                        panic!(
                            "undetermined error: {:?} cid={}, tag={}, process result={:?}",
                            e, cid, tag, &pr
                        );
                    }
                    ProcessResult::Failed {
                        err: StorageError::from(e),
                    }
                }
            };
            if let ProcessResult::NextCommand { cmd } = pr {
                SCHED_STAGE_COUNTER_VEC.get(tag).next_cmd.inc();
                let task = Task::force_create(self.inner.gen_id(), cmd);
                self.schedule_command(task, cb, None);
            } else {
                GLOBAL_TRACKERS.with_tracker(sched_details.tracker, |tracker| {
                    let now = Instant::now();
                    tracker.metrics.scheduler_process_nanos =
                        (now.saturating_duration_since(sched_details.start_instant)
                            .as_nanos() as u64)
                            .saturating_sub(sched_details.async_snapshot_nanos);
                    tracker.metrics.scheduler_throttle_nanos =
                        sched_details.flow_control_nanos + sched_details.quota_limit_delay_nanos;
                });
                cb.execute(pr);
            }
        } else {
            assert!(pipelined || async_apply_prewrite);
        }

        self.on_acquired_locks_finished(request_source, metadata, new_acquired_locks);

        if do_wake_up {
            let woken_up_resumable_lock_requests = tctx.woken_up_resumable_lock_requests;
            let next_cid = self.inner.gen_id();
            let mut next_latches =
                Self::gen_latches_for_lock_wait_entries(woken_up_resumable_lock_requests.iter());

            self.release_latches(tctx.lock, cid, Some((next_cid, &next_latches)), tctx.toks);

            next_latches.force_assume_acquired();
            self.schedule_awakened_pessimistic_locks(
                Some(next_cid),
                Some(next_latches),
                woken_up_resumable_lock_requests,
            );
        } else {
            if !tctx.woken_up_resumable_lock_requests.is_empty() {
                self.put_back_lock_wait_entries(tctx.woken_up_resumable_lock_requests);
            }
            self.release_latches(tctx.lock, cid, None, tctx.toks);
        }
    }

    // Return true if raftstore returns error and the underlying write status could
    // not be decided.
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn is_undetermined_error(e: &crate::ports::tikv::storage::kv::Error) -> bool {
        if let crate::ports::tikv::storage::kv::ErrorInner::Undetermined(err_msg) = &*(e.0) {
            error!(
                "undetermined error is encountered, exit the tikv-server msg={:?}",
                err_msg
            );
            true
        } else {
            false
        }
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn early_response(
        cid: u64,
        cb: SchedulerTaskCallback,
        pr: ProcessResult,
        tag: CommandKind,
        stage: CommandStageKind,
    ) {
        debug!("early return response"; "cid" => cid);
        SCHED_STAGE_COUNTER_VEC.get(tag).get(stage).inc();
        cb.execute(pr);
        // It won't release locks here until write finished.
    }

    /// If the task has expired, return `true` and call the callback of
    /// the task with a `DeadlineExceeded` error.
    #[inline]
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn check_task_deadline_exceeded(
        &mut self,
        task: &Task,
        sched_details: Option<&SchedulerDetails>,
    ) -> bool {
        if let Err(e) = task.cmd().deadline().check() {
            self.finish_with_err(task.cid(), StorageError::from(e), sched_details); // [port, T2-3b, T3] the conversion at the caller
            true
        } else {
            false
        }
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    pub fn get_txn_status_cache(&self) -> Arc<TxnStatusCache> {
        self.inner.txn_status_cache.clone()
    }
}
} // verus!

// [port, T2-3b] members outside `verus!` (an `async` block, iterator-generic parameters, a `&mut` return): the
// pessimistic-lock paths and the slot accessor; reached from `external_body` bodies only
#[verifier::external]

impl<E: Engine, L: LockManager> TxnScheduler<E, L> {
    fn gen_latches_for_lock_wait_entries<'a>(
        entries: impl IntoIterator<Item = &'a Box<LockWaitEntry>>,
    ) -> Lock {
        Lock::new(entries.into_iter().map(|entry| &entry.key))
    }

    fn on_acquired_locks_finished(
        &mut self,
        request_source: &str,
        metadata: TaskMetadata<'_>,
        new_acquired_locks: Vec<kvrpcpb::LockInfo>,
    ) {
        if new_acquired_locks.is_empty() || self.inner.lock_wait_queues.is_empty() {
            return;
        }

        // If there are not too many new locks, do not spawn the task to the high
        // priority pool since it may consume more CPU.
        if new_acquired_locks.len() < 30 {
            self.inner
                .lock_wait_queues
                .update_lock_wait(new_acquired_locks);
        } else {
            let lock_wait_queues = self.inner.lock_wait_queues.clone();
            self.get_sched_pool()
                .spawn(
                    request_source,
                    metadata,
                    CommandPri::High,
                    async move {
                        lock_wait_queues.update_lock_wait(new_acquired_locks);
                    },
                    0,
                )
                .unwrap();
        }
    }

    fn put_back_lock_wait_entries(&mut self, entries: impl IntoIterator<Item = Box<LockWaitEntry>>) {
        for entry in entries.into_iter() {
            // TODO: Do not pass `default` as the lock info. Here we need another method
            // `put_back_lock_wait`, which doesn't require updating lock info and
            // additionally checks if the lock wait entry is already canceled.
            self.inner
                .lock_wait_queues
                .push_lock_wait(entry, Default::default());
        }
    }
}

verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


#[derive(Debug)]
struct SchedulerDetails {
    tracker: TrackerToken,
    stat: Statistics,
    start_instant: Instant,
    // A write command processing can be divided into five stages:
    // 0. Take a consistent snapshot from the storage asynchronously.
    // 1. The command is processed using a snapshot to generate the write content.
    //   a. If the process involves block read, there will be IO time spent on reading blocks.
    // 2. If the quota is exceeded, there will be a delay.
    // 3. If the write flow exceeds the limit, it will be throttled.
    // 4. Finally, the write request is sent to raftkv and responses are awaited.
    cmd_process_nanos: u64,
    block_read_nanos: u64,
    quota_limit_delay_nanos: u64,
    flow_control_nanos: u64,
    async_snapshot_nanos: u64,
    async_write_nanos: u64,
}

impl SchedulerDetails {
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn new(tracker: TrackerToken) -> Self {
        SchedulerDetails {
            tracker,
            stat: Default::default(),
            start_instant: Instant::now(),
            cmd_process_nanos: 0,
            block_read_nanos: 0,
            quota_limit_delay_nanos: 0,
            flow_control_nanos: 0,
            async_snapshot_nanos: 0,
            async_write_nanos: 0,
        }
    }
}
// [port, T2-3] The hooks of the carried sync parts to the host's steps (roadmap §3.6 (a)): `execute` is called by
// `schedule_command` and `try_to_wake_up` once a command holds all its latches; upstream it spawns the command's
// processing (the snapshot, `process_write`, the async write, `on_write_finished`) on the worker pool. Here the task
// goes to the pool's ready queue, and the driver runs those steps against the store contract (`surface/drivers.rs`).
// `new_for_port` builds the scheduler from the parts the carried code reads (the original `new` takes TiKV's
// configuration and the engine; it is not carried).
impl<E: Engine, L: LockManager> TxnScheduler<E, L> {
    /// [port, T2-3, T9-hook] the task to the pool's ready queue (upstream: spawned on the pool)
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn execute(&mut self, task: Task) {
        self.get_sched_pool().enqueue(task);
    }

    /// [port, T2-3, T9-ctor] the scheduler over given latches, lock manager, concurrency manager and status cache;
    /// the other fields hold the shims' values (the paths that read them are the host's)
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    pub fn new_for_port(latches: Latches, lock_mgr: L, concurrency_manager: ConcurrencyManager, txn_status_cache: Arc<TxnStatusCache>) -> Self {
        let mut task_slots = Vec::with_capacity(TASKS_SLOTS_NUM);
        for _ in 0..TASKS_SLOTS_NUM {
            task_slots.push(HashMap::default());
        }
        let inner = TxnSchedulerInner {
            task_slots,
            id_alloc: 0,
            latches,
            sched_pending_write_threshold: usize::MAX,
            sched_worker_pool: SchedPool::new_for_port(),
            resource_manager: None,
            running_write_bytes: 0,
            flow_controller: Arc::new(FlowController),
            causal_ts_provider: None,
            control_mutex: Arc::new(crate::ports::tikv::shims::tokio::sync::Mutex::new(false)),
            lock_mgr,
            concurrency_manager,
            pipelined_pessimistic_lock: Arc::new(AtomicBool::new(false)),
            in_memory_pessimistic_lock: Arc::new(AtomicBool::new(false)),
            enable_async_apply_prewrite: false,
            pessimistic_lock_wake_up_delay_duration_ms: Arc::new(AtomicU64::new(0)),
            resource_tag_factory: ResourceTagFactory::default(),
            lock_wait_queues: LockWaitQueues::new_for_port(),
            quota_limiter: Arc::new(QuotaLimiter::default()),
            feature_gate: FeatureGate::default(),
            txn_status_cache,
            memory_quota: Arc::new(MemoryQuota::new(usize::MAX)),
            in_memory_peer_size_limit: Arc::new(AtomicU64::new(0)),
            in_memory_instance_size_limit: Arc::new(AtomicU64::new(0)),
        };
        TxnScheduler { inner, _engine: PhantomData }
    }

    /// [port, T2-3, T9-hook] the next task the pool holds for the host's steps
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    pub fn next_ready(&mut self) -> Option<Task> {
        self.get_sched_pool().next_ready()
    }

    /// [port, T2-3b, T9-hook] the host's deadline event for a parked command (upstream: the spawned wait of
    /// `fail_fast_or_check_deadline` firing): the command's callback is taken and answered `DeadlineExceeded`; the
    /// command stays queued and finishes with the same error when woken (`acquire_lock_on_wakeup`)
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    pub fn host_deadline_exceeded(&mut self, cid: u64) {
        let cb = self.inner.try_own_and_take_cb(cid);
        if let Some(cb) = cb {
            cb.execute(ProcessResult::Failed {
                err: StorageErrorInner::DeadlineExceeded.into(),
            })
        }
    }
}
} // verus!


// [port, T2-3b, T9-syntax] the derived `Clone` of `TxnScheduler` (the shared handle's) is not carried: the sync parts run
// through `&mut self`, and the two `self.clone()` sites (the spawned replies) are the host's hooks / run inline

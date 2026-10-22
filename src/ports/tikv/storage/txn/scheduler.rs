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
use super::latch::{Toks, hash_set, lemma_first_some_contains}; // [port, T2-3b, T9-ghost] the task context's tokens; a queue lemma
use crate::ports::tikv::surface::views::{HashSlice, slice_of}; // [port, T2-3b] the tokens' value type; [T2-3c] the store's slices
use crate::ports::tikv::surface::codec::keys_covered; // [T2-3c] a commit's lock covers its keys
// [T2-3c] the host's steps (`Host`, below) live in this module: a scheduler datatype in another module's signature
// makes Verus panic (vir/context.rs:233; `surface/host.rs` was the first home)
use crate::protocol::TiKV::ghost_log::{TCfg, replay};
use crate::ports::tikv::surface::codec::{kid, key_hash};
use crate::ports::tikv::surface::views::{MvccView, view_ok, key_same, lemma_slice_frame};
use crate::ports::tikv::surface::couple::{fresh_at, commit_chain};
use crate::ports::tikv::surface::segments::{commit_log, lemma_commit_segments, lemma_commit_chain_stable_same, lemma_commit_chain_held, lemma_commit_log_extends, lemma_extends_refl};
use crate::ports::tikv::surface::compose_bridge::{commit_sched, lemma_commit_log_composed};
use crate::ports::tikv::surface::drivers::{run_ok, commit_ready, commit_evidence, lemma_commit_gate};
use crate::ports::tikv::storage::mvcc::MvccTxn;
use crate::ports::tikv::storage::txn::commands::{Commit, WriteCommand};
use crate::ports::tikv::surface::couple::{batch_held, view_after}; // [T2-3c] the effect hook's contract
use crate::ports::tikv::surface::segments::extends;
use crate::ports::tikv::surface::store::{Receipt, store_inv};
use crate::ports::tikv::surface::compose_bridge::store_composed;
use crate::protocol::TiKV::ghost_log::Entry;
use crate::ports::tikv::surface::host_types::undetermined; // [port, T2-3b] the engine error kind the host contract names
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

/// [port, T2-3c, T9-call] the `unwrap` of a missing context: unreachable (`agree_hook` requires the cid slotted)
#[verifier::external_body]
fn unreachable_no_ctx()
    requires false,
{
    unreachable!("the cid is not slotted")
}

/// [port, T2-3b, T9-call] the `unwrap` of a taken task: unreachable (the callers require the task present)
#[verifier::external_body]
fn unreachable_no_task() -> (r: &'static Command)
    requires false,
{
    unreachable!("the context's task was taken")
}

/// [port, T2-3b, T9-call] upstream's `panic!` on an undetermined engine error (the server exits): unreachable under the
/// host contract (the host's engine reports determined outcomes: `on_write_finished` requires it)
#[verifier::external_body]
fn panic_undetermined()
    requires false,
{
    panic!("undetermined error: the host's engine reported an undetermined write outcome")
}

/// [port, T2-3b, T9-call] upstream's `assert!(pipelined || async_apply_prewrite)` on a callback already taken:
/// unreachable under the host contract (the finishing path owns the callback: `on_write_finished` requires it)
#[verifier::external_body]
fn unreachable_cb_taken()
    requires false,
{
    unreachable!("the callback was taken by another path")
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
            // [T2-3c] a commit's lock covers its keys (`gen_lock`'s contract)
            cmd_covers(task.spec_cmd(), r.lock),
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
/// [T2-3c] A command's lock covers its keys (a commit's: `gen_lock`'s contract; the other kinds claim nothing yet).
pub(crate) open spec fn cmd_covers(cmd: Command, lock: Lock) -> bool {
    match commit_of(cmd) { Some(k) => keys_covered(k.keys@, lock.hashes()), None => true }
}

/// [T2-3c] The commit a command is, if it is one.
pub(crate) open spec fn commit_of(cmd: Command) -> Option<Commit> {
    match cmd { Command::Commit(k) => Some(k), _ => None }
}

/// [T2-3c] The cover is a fact of the lock's hashes alone.
pub(crate) proof fn lemma_cmd_covers_same(cmd: Command, l1: Lock, l2: Lock)
    requires cmd_covers(cmd, l1), l1.hashes() == l2.hashes(),
    ensures cmd_covers(cmd, l2),
{
}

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
        // a context whose task was taken (it is in the pool or executing) holds all its latches
        &&& (c.task is None ==> c.lock.owned_count == c.lock.hashes().len())
        // a present task is the context's own command, and the lock covers its keys
        &&& (c.task is Some ==> c.task.unwrap().spec_cid() == cid && c.task.unwrap().has_cmd() && cmd_covers(c.task.unwrap().spec_cmd(), c.lock))
        // [T2-3c] no reply is parked in the context (the pipelined paths that set one are outside the gate)
        &&& c.pr is None
    }

    /// [T2-3b] The slots and the pool as the invariant reads them, less the queue clause (which `sched_inv_except`
    /// weakens for a command being finished).
    pub(crate) open spec fn slots_ok(&self) -> bool {
        &&& self.latches.wf()
        &&& self.task_slots@.len() == TASKS_SLOTS_NUM
        &&& forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] self.task_slots@[s]@).dom().finite()
        &&& forall|s: int, cid: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] self.task_slots@[s]@.contains_key(cid) ==>
            s == id_index_spec(cid) && self.ctx_ok(cid, self.task_slots@[s]@[cid]) && cid <= self.id_alloc
        &&& forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() ==> {
            let cid = (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid();
            &&& self.slotted(cid)
            &&& self.ctx_of(cid).task is None
            &&& self.ctx_of(cid).lock.owned_count == self.ctx_of(cid).lock.hashes().len()
            &&& self.sched_worker_pool.ready@[i].has_cmd()
            &&& cmd_covers(self.sched_worker_pool.ready@[i].spec_cmd(), self.ctx_of(cid).lock)
        }
        &&& forall|i: int, i2: int| 0 <= i < self.sched_worker_pool.ready@.len() && 0 <= i2 < self.sched_worker_pool.ready@.len() && i != i2 ==>
            (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != (#[trigger] self.sched_worker_pool.ready@[i2]).spec_cid()
    }

    /// [T2-3b] The invariant with one command's queue entries admitted besides the slotted commands': `gcid`'s, on
    /// `glock`'s hashes (a command between its dequeue and the release of its latches, while the scheduler goes on:
    /// the next command it chains is scheduled under this form).
    pub(crate) open spec fn inv_mod(&self, gcid: u64, glock: Lock) -> bool {
        &&& self.slots_ok()
        &&& forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) ==>
            (self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h)) || (c == gcid && glock.hashes().contains(h))
    }

    /// [T2-3b] The invariant between a command's dequeue and the release of its latches: `cid` is queued (on its owned
    /// hashes) but no longer slotted.
    pub(crate) open spec fn sched_inv_except(&self, cid: u64, lock: Lock) -> bool {
        &&& self.inv_mod(cid, lock)
        &&& !self.slotted(cid)
    }

    pub(crate) proof fn lemma_inv_mod_of_inv(self, gcid: u64, glock: Lock)
        requires self.sched_inv(),
        ensures self.inv_mod(gcid, glock),
    {
    }

    /// [T2-3b] The admitted entries are a slotted command's, on its own lock's hashes: the invariant proper.
    pub(crate) proof fn lemma_inv_of_mod_slotted(self, gcid: u64)
        requires self.inv_mod(gcid, self.ctx_of(gcid).lock), self.slotted(gcid),
        ensures self.sched_inv(),
    {
    }

    /// [T2-3b] A context ready to re-acquire: slotted, with hashes left, and at the front of its pending hash (woken).
    pub(crate) open spec fn ready_ctx(&self, c: u64) -> bool {
        &&& self.slotted(c)
        &&& self.ctx_of(c).lock.owned_count < self.ctx_of(c).lock.hashes().len()
        &&& self.latches.owner(self.ctx_of(c).lock.hashes()[self.ctx_of(c).lock.owned_count as int]) == Some(c)
    }

    /// [T2-3b] A step of command `cid` leaves every other ready context as it was, still ready (what the wake-up loop of
    /// a release relies on).
    pub(crate) open spec fn others_ready_kept(s0: Self, s1: Self, cid: u64) -> bool {
        forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) ==> s1.ready_ctx(c) && s1.ctx_of(c) == s0.ctx_of(c)
    }

    /// [T2-3b] No context was added (what the wake-up loop of a release relies on to keep `cid` gone).
    pub(crate) open spec fn no_new_ctx(s0: Self, s1: Self) -> bool {
        forall|c: u64| #[trigger] s1.slotted(c) ==> s0.slotted(c)
    }

    /// [T2-3b] The pool only grew (the tasks it held are a prefix).
    pub(crate) open spec fn pool_grew(s0: Self, s1: Self) -> bool {
        &&& s1.sched_worker_pool.ready@.len() >= s0.sched_worker_pool.ready@.len()
        &&& s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) == s0.sched_worker_pool.ready@
    }

    pub(crate) proof fn lemma_pool_grew_trans(a: Self, b: Self, c: Self)
        requires Self::pool_grew(a, b), Self::pool_grew(b, c),
        ensures Self::pool_grew(a, c),
    {
        let la = a.sched_worker_pool.ready@.len() as int;
        let lb = b.sched_worker_pool.ready@.len() as int;
        assert forall|i: int| 0 <= i < la implies c.sched_worker_pool.ready@[i] == a.sched_worker_pool.ready@[i] by {
            assert(c.sched_worker_pool.ready@.take(lb)[i] == b.sched_worker_pool.ready@[i]);
            assert(b.sched_worker_pool.ready@.take(la)[i] == a.sched_worker_pool.ready@[i]);
        }
        assert(c.sched_worker_pool.ready@.take(la) =~= a.sched_worker_pool.ready@);
    }

    /// [T2-3b] A task enqueued on the pool: its command is slotted, its task taken, its latches all held, and it was
    /// not in the pool.
    pub(crate) proof fn lemma_enqueue_inv_mod(self, s1: Self, task: Task, gcid: u64, glock: Lock)
        requires
            self.inv_mod(gcid, glock),
            s1 == (TxnSchedulerInner { sched_worker_pool: s1.sched_worker_pool, ..self }),
            s1.sched_worker_pool.ready@ == self.sched_worker_pool.ready@.push(task),
            self.slotted(task.spec_cid()), self.ctx_of(task.spec_cid()).task is None,
            self.ctx_of(task.spec_cid()).lock.owned_count == self.ctx_of(task.spec_cid()).lock.hashes().len(),
            forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() ==> (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != task.spec_cid(),
            task.has_cmd(), cmd_covers(task.spec_cmd(), self.ctx_of(task.spec_cid()).lock),
        ensures s1.inv_mod(gcid, glock), Self::pool_grew(self, s1),
    {
        let p = s1.sched_worker_pool.ready@;
        let n = self.sched_worker_pool.ready@.len() as int;
        assert forall|i: int| 0 <= i < p.len() implies {
            let c = (#[trigger] p[i]).spec_cid();
            &&& s1.slotted(c)
            &&& s1.ctx_of(c).task is None
            &&& s1.ctx_of(c).lock.owned_count == s1.ctx_of(c).lock.hashes().len()
            &&& p[i].has_cmd()
            &&& cmd_covers(p[i].spec_cmd(), s1.ctx_of(c).lock)
        } by {
            if i < n { assert(p[i] == self.sched_worker_pool.ready@[i]); } else { assert(p[i] == task); }
        }
        assert forall|i: int, i2: int| 0 <= i < p.len() && 0 <= i2 < p.len() && i != i2 implies
            (#[trigger] p[i]).spec_cid() != (#[trigger] p[i2]).spec_cid() by {
            if i < n && i2 < n {
                assert(p[i] == self.sched_worker_pool.ready@[i] && p[i2] == self.sched_worker_pool.ready@[i2]);
            } else if i < n { assert(p[i] == self.sched_worker_pool.ready@[i] && p[i2] == task); }
            else { assert(p[i2] == self.sched_worker_pool.ready@[i2] && p[i] == task); }
        }
        assert(p.take(n) =~= self.sched_worker_pool.ready@);
    }

    /// [T2-3c] A task of `c` is in the pool (the pool's cids are distinct: one at most).
    pub(crate) open spec fn pooled(&self, c: u64) -> bool {
        exists|i: int| 0 <= i < self.sched_worker_pool.ready@.len() && (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() == c
    }
    pub(crate) open spec fn pool_task(&self, c: u64) -> Task {
        let i = choose|i: int| 0 <= i < self.sched_worker_pool.ready@.len() && (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() == c;
        self.sched_worker_pool.ready@[i]
    }
    /// [T2-3c] The command of a live cid as the scheduler holds it: in its context's task (queued or parked), or in
    /// the pool's task (ready to run); none for a cid whose task the host took (executing) or that is gone.
    pub(crate) open spec fn cmd_of(&self, c: u64) -> Option<Command> {
        if self.slotted(c) && self.ctx_of(c).task is Some { Some(self.ctx_of(c).task.unwrap().spec_cmd()) }
        else if self.pooled(c) { Some(self.pool_task(c).spec_cmd()) }
        else { None }
    }
    /// [T2-3c] A step changes no live command and introduces none: a cid's command afterwards is the one before.
    pub(crate) open spec fn cmds_kept(s0: Self, s1: Self) -> bool {
        forall|c: u64| (#[trigger] s1.cmd_of(c)) is Some ==> s0.cmd_of(c) == s1.cmd_of(c)
    }
    /// [T2-3c] The same but for `cid` (a command scheduled anew).
    pub(crate) open spec fn cmds_kept_but(s0: Self, s1: Self, cid: u64) -> bool {
        forall|c: u64| c != cid && (#[trigger] s1.cmd_of(c)) is Some ==> s0.cmd_of(c) == s1.cmd_of(c)
    }
    /// [T2-3c] A step of `cid` leaves every other executing context (its task taken) slotted and as it was (the
    /// host's in-flight facts rest on its lock, its tokens, its ownership).
    pub(crate) open spec fn exec_kept(s0: Self, s1: Self, cid: u64) -> bool {
        forall|c: u64| c != cid && #[trigger] s0.slotted(c) && s0.ctx_of(c).task is None ==>
            s1.slotted(c) && s1.ctx_of(c) == s0.ctx_of(c)
    }

    pub(crate) proof fn lemma_pool_task(self, c: u64, i: int)
        requires self.slots_ok(), 0 <= i < self.sched_worker_pool.ready@.len(), self.sched_worker_pool.ready@[i].spec_cid() == c,
        ensures self.pooled(c), self.pool_task(c) == self.sched_worker_pool.ready@[i],
    {
        let j = choose|j: int| 0 <= j < self.sched_worker_pool.ready@.len() && (#[trigger] self.sched_worker_pool.ready@[j]).spec_cid() == c;
        if j != i { assert(self.sched_worker_pool.ready@[j].spec_cid() != self.sched_worker_pool.ready@[i].spec_cid()); }
    }

    /// [T2-3c] The frame of a step of `cid`: the other contexts as they were (none added or removed), the pool as it
    /// was plus tasks of `cid`: the other live commands are kept and the other executing contexts untouched.
    pub(crate) proof fn lemma_kept_frame(s0: Self, s1: Self, cid: u64)
        requires
            s0.slots_ok(), s1.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == s0.task_slots@[s],
            forall|c2: u64| c2 != cid ==> (#[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2)) == s0.task_slots@[id_index_spec(cid)]@.contains_key(c2),
            forall|c2: u64| c2 != cid && #[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                s1.task_slots@[id_index_spec(cid)]@[c2] == s0.task_slots@[id_index_spec(cid)]@[c2],
            Self::pool_grew(s0, s1),
            forall|i: int| s0.sched_worker_pool.ready@.len() <= i < s1.sched_worker_pool.ready@.len() ==> (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid() == cid,
            forall|i: int, i2: int| 0 <= i < s1.sched_worker_pool.ready@.len() && 0 <= i2 < s1.sched_worker_pool.ready@.len() && i != i2 ==>
                (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid() != (#[trigger] s1.sched_worker_pool.ready@[i2]).spec_cid(),
        ensures Self::cmds_kept_but(s0, s1, cid), Self::exec_kept(s0, s1, cid),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let n0 = s0.sched_worker_pool.ready@.len() as int;
        assert forall|c: u64| c != cid implies s1.slotted(c) == s0.slotted(c) && (s1.slotted(c) ==> s1.ctx_of(c) == s0.ctx_of(c)) by {
            if id_index_spec(c) != idx { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
        }
        assert forall|c: u64| c != cid && (#[trigger] s1.cmd_of(c)) is Some implies s0.cmd_of(c) == s1.cmd_of(c) by {
            if !(s1.slotted(c) && s1.ctx_of(c).task is Some) {
                let i = choose|i: int| 0 <= i < s1.sched_worker_pool.ready@.len() && (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid() == c;
                assert(i < n0);
                assert(s1.sched_worker_pool.ready@.take(n0)[i] == s0.sched_worker_pool.ready@[i]);
                s0.lemma_pool_task(c, i);
                // the chosen index of `s1` is `i` too (distinct cids)
                let j = choose|j: int| 0 <= j < s1.sched_worker_pool.ready@.len() && (#[trigger] s1.sched_worker_pool.ready@[j]).spec_cid() == c;
                if j != i { assert(s1.sched_worker_pool.ready@[j].spec_cid() != s1.sched_worker_pool.ready@[i].spec_cid()); }
                assert(s1.pool_task(c) == s1.sched_worker_pool.ready@[i]);
            }
        }
    }

    pub(crate) proof fn lemma_cmds_kept_trans(a: Self, b: Self, c: Self)
        requires Self::cmds_kept(a, b), Self::cmds_kept(b, c),
        ensures Self::cmds_kept(a, c),
    {
    }

    pub(crate) proof fn lemma_exec_kept_trans(a: Self, b: Self, c: Self, cid: u64)
        requires Self::exec_kept(a, b, cid), Self::exec_kept(b, c, cid),
        ensures Self::exec_kept(a, c, cid),
    {
    }

    /// [T2-3c] A step of a command that is not executing (`w`, its task present) leaves every executing context alone.
    pub(crate) proof fn lemma_exec_kept_nonexec(s0: Self, s1: Self, w: u64, cid: u64)
        requires Self::exec_kept(s0, s1, w), s0.slotted(w) ==> s0.ctx_of(w).task is Some,
        ensures Self::exec_kept(s0, s1, cid),
    {
    }

    /// [T2-3b] The admitted entries are a command's that is queued nowhere: the invariant proper.
    pub(crate) proof fn lemma_inv_of_mod_unqueued(self, gcid: u64, glock: Lock)
        requires self.inv_mod(gcid, glock), forall|h: u64| !self.latches.queued(h, gcid),
        ensures self.sched_inv(),
    {
    }

    /// [T2-3b] The number of slotted contexts: the measure of the release / wake-up / finish recursion.
    pub(crate) open spec fn ctx_count_upto(slots: Seq<HashMap<u64, TaskContext>>, n: int) -> nat
        decreases n,
    {
        if n <= 0 { 0 } else { Self::ctx_count_upto(slots, n - 1) + slots[n - 1]@.dom().len() }
    }
    pub(crate) open spec fn ctx_count(&self) -> nat { Self::ctx_count_upto(self.task_slots@, TASKS_SLOTS_NUM as int) }

    pub(crate) proof fn lemma_count_empty(a: Seq<HashMap<u64, TaskContext>>, n: int)
        requires forall|s: int| 0 <= s < n ==> (#[trigger] a[s]@) == Map::<u64, TaskContext>::empty(),
        ensures Self::ctx_count_upto(a, n) == 0,
        decreases n,
    {
        if n > 0 { Self::lemma_count_empty(a, n - 1); }
    }

    pub(crate) proof fn lemma_count_same(a: Seq<HashMap<u64, TaskContext>>, b: Seq<HashMap<u64, TaskContext>>, n: int)
        requires forall|s: int| 0 <= s < n ==> (#[trigger] a[s]@).dom() == b[s]@.dom(),
        ensures Self::ctx_count_upto(a, n) == Self::ctx_count_upto(b, n),
        decreases n,
    {
        if n > 0 { Self::lemma_count_same(a, b, n - 1); }
    }

    pub(crate) proof fn lemma_count_remove(a: Seq<HashMap<u64, TaskContext>>, b: Seq<HashMap<u64, TaskContext>>, n: int, idx: int, cid: u64)
        requires
            0 <= idx < n, a[idx]@.dom().finite(), a[idx]@.contains_key(cid), b[idx]@ == a[idx]@.remove(cid),
            forall|s: int| 0 <= s < n && s != idx ==> (#[trigger] a[s]@).dom() == b[s]@.dom(),
        ensures Self::ctx_count_upto(b, n) + 1 == Self::ctx_count_upto(a, n),
        decreases n,
    {
        if n - 1 == idx {
            Self::lemma_count_same(a, b, n - 1);
            assert(b[idx]@.dom() =~= a[idx]@.dom().remove(cid));
            vstd::set::lemma_set_remove_len(a[idx]@.dom(), cid);
        } else {
            Self::lemma_count_remove(a, b, n - 1, idx, cid);
        }
    }

    /// [T2-3b] The scheduler's invariant: the latches are well formed; every slotted context sits in its cid's slot,
    /// is `ctx_ok`, and its cid was generated; every queued cid is slotted (a wake-up finds its context); every task
    /// the pool holds is slotted, taken out of its context, and holds all its latches.
    pub(crate) open spec fn sched_inv(&self) -> bool {
        &&& self.slots_ok()
        &&& forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) ==> self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h)
    }

    /// [T2-3b] A command queued on a hash it is not at the front of: the hash is its pending one (its owned prefix is
    /// fronted by it; beyond the pending hash it is queued nowhere).
    pub(crate) proof fn lemma_queued_is_pending(self, c: u64, h: u64)
        requires
            self.slots_ok(), self.slotted(c), self.ctx_of(c).lock.hashes().contains(h),
            self.latches.queued(h, c), self.latches.owner(h) != Some(c),
        ensures
            self.ctx_of(c).lock.owned_count < self.ctx_of(c).lock.hashes().len(),
            h == self.ctx_of(c).lock.hashes()[self.ctx_of(c).lock.owned_count as int],
    {
        lemma_slots_num();
        let ctx = self.ctx_of(c);
        assert(self.ctx_ok(c, ctx));
        let j = choose|j: int| 0 <= j < ctx.lock.hashes().len() && ctx.lock.hashes()[j] == h;
        if j < ctx.lock.owned_count {
            assert(self.latches.owner(ctx.lock.hashes()[j]) == Some(c));
        } else if j > ctx.lock.owned_count {
            assert(!self.latches.queued(ctx.lock.hashes()[j], c));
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
            forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) == self.latches.queued(h, c)
                || (c == cid && s1.ctx_of(cid).lock.hashes().contains(h)),
            forall|h: u64| #[trigger] s1.latches.collected(h) == (self.latches.collected(h) || hash_set(s1.ctx_of(cid).lock.owned()).contains(h)),
            s1.ctx_ok(cid, s1.ctx_of(cid)),
            self.ctx_of(cid).task is Some,
            s1.ctx_of(cid).lock.required_hashes == self.ctx_of(cid).lock.required_hashes,
        ensures s1.sched_inv(),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let glock = s1.ctx_of(cid).lock;
        self.lemma_inv_mod_of_inv(cid, glock);
        // `cid` is not in the pool: its task is present, a pooled task's context has none
        assert forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() implies (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != cid by {
            assert(self.ctx_of(self.sched_worker_pool.ready@[i].spec_cid()).task is None);
        }
        assert(s1.task_slots@[idx]@.dom() =~= self.task_slots@[idx]@.dom().insert(cid));
        self.lemma_inv_mod_after_ctx(s1, cid, cid, glock);
        s1.lemma_inv_of_mod_slotted(cid);
    }

    /// [T2-3b] The invariant across a change of one command's context (`cid`, slotted before or inserted now), under
    /// the admitted entries of `gcid`. `self` is the state before; `s1` after. Only `cid`'s context changed; a hash's
    /// front is as before unless `cid` came to own a free hash; `cid` alone was queued anew, on its lock's hashes; the
    /// collected hashes grew by `cid`'s owned ones; `cid` is not in the pool.
    pub(crate) proof fn lemma_inv_mod_after_ctx(self, s1: Self, cid: u64, gcid: u64, glock: Lock)
        requires
            self.inv_mod(gcid, glock), cid <= self.id_alloc,
            s1.task_slots@.len() == TASKS_SLOTS_NUM, s1.id_alloc == self.id_alloc, s1.sched_worker_pool == self.sched_worker_pool,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == self.task_slots@[s],
            s1.task_slots@[id_index_spec(cid)]@.dom() == self.task_slots@[id_index_spec(cid)]@.dom().insert(cid),
            forall|c2: u64| c2 != cid && #[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                s1.task_slots@[id_index_spec(cid)]@[c2] == self.task_slots@[id_index_spec(cid)]@[c2],
            s1.latches.wf(), s1.latches.tok_id == self.latches.tok_id,
            forall|h: u64| #[trigger] s1.latches.owner(h) == self.latches.owner(h)
                || (self.latches.owner(h) is None && s1.latches.owner(h) == Some(cid)),
            forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) == self.latches.queued(h, c)
                || (c == cid && s1.ctx_of(cid).lock.hashes().contains(h)),
            forall|h: u64| #[trigger] s1.latches.collected(h) == (self.latches.collected(h) || hash_set(s1.ctx_of(cid).lock.owned()).contains(h)),
            s1.ctx_ok(cid, s1.ctx_of(cid)),
            forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() ==> (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != cid,
            self.slotted(cid) ==> s1.ctx_of(cid).lock.required_hashes == self.ctx_of(cid).lock.required_hashes,
        ensures s1.inv_mod(gcid, glock), s1.slotted(cid),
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
                if cid2 != cid { assert(self.task_slots@[s]@.contains_key(cid2)); }
            } else {
                assert(s1.task_slots@[s] == self.task_slots@[s]);
                assert(self.task_slots@[s]@.contains_key(cid2));
            }
            if cid2 != cid {
                assert(s == id_index_spec(cid2) && cid2 <= self.id_alloc);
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
        assert forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) implies
            (s1.slotted(c) && s1.ctx_of(c).lock.hashes().contains(h)) || (c == gcid && glock.hashes().contains(h)) by {
            if c == cid {
                assert(s1.slotted(cid));
                if self.latches.queued(h, c) && self.slotted(cid) && self.ctx_of(cid).lock.hashes().contains(h) {
                    assert(s1.ctx_of(cid).lock.hashes().contains(h));
                }
            } else {
                assert(self.latches.queued(h, c));
                if self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h) {
                    if id_index_spec(c) != idx { assert(s1.task_slots@[id_index_spec(c)] == self.task_slots@[id_index_spec(c)]); }
                    else { assert(s1.task_slots@[idx]@.contains_key(c)); }
                    assert(s1.ctx_of(c) == self.ctx_of(c));
                }
            }
        }
        assert forall|i: int| 0 <= i < s1.sched_worker_pool.ready@.len() implies {
            let cid2 = (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid();
            &&& s1.slotted(cid2)
            &&& s1.ctx_of(cid2).task is None
            &&& s1.ctx_of(cid2).lock.owned_count == s1.ctx_of(cid2).lock.hashes().len()
            &&& s1.sched_worker_pool.ready@[i].has_cmd()
            &&& cmd_covers(s1.sched_worker_pool.ready@[i].spec_cmd(), s1.ctx_of(cid2).lock)
        } by {
            let cid2 = s1.sched_worker_pool.ready@[i].spec_cid();
            assert(self.slotted(cid2) && self.ctx_of(cid2).task is None);
            if id_index_spec(cid2) != idx { assert(s1.task_slots@[id_index_spec(cid2)] == self.task_slots@[id_index_spec(cid2)]); }
            else { assert(s1.task_slots@[idx]@.contains_key(cid2)); }
            assert(s1.ctx_of(cid2) == self.ctx_of(cid2));
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] s1.task_slots@[s]@).dom().finite() by {
            if s != idx { assert(s1.task_slots@[s] == self.task_slots@[s]); }
        }
    }

    /// [T2-3b] A command dequeued: the slots and pool stay as the invariant reads them, with `cid` gone; its queue entries
    /// remain until its latches are released (`sched_inv_except`); the context count fell by one.
    pub(crate) proof fn lemma_dequeue_inv(self, s1: Self, cid: u64)
        requires
            self.sched_inv(), self.slotted(cid),
            forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() ==> (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != cid,
            s1.task_slots@.len() == TASKS_SLOTS_NUM,
            s1.task_slots@[id_index_spec(cid)]@ == self.task_slots@[id_index_spec(cid)]@.remove(cid),
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == self.task_slots@[s],
            s1.latches == self.latches, s1.id_alloc == self.id_alloc, s1.sched_worker_pool == self.sched_worker_pool,
        ensures s1.sched_inv_except(cid, self.ctx_of(cid).lock), s1.ctx_count() + 1 == self.ctx_count(),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] s1.task_slots@[s]@.contains_key(c) implies
            s == id_index_spec(c) && s1.ctx_ok(c, s1.task_slots@[s]@[c]) && c <= s1.id_alloc by {
            if s != idx { assert(s1.task_slots@[s] == self.task_slots@[s]); }
            assert(self.task_slots@[s]@.contains_key(c));
            assert(s1.task_slots@[s]@[c] == self.task_slots@[s]@[c]);
            assert(self.ctx_ok(c, self.task_slots@[s]@[c]));
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] s1.task_slots@[s]@).dom().finite() by {
            if s != idx { assert(s1.task_slots@[s] == self.task_slots@[s]); }
            else { assert(s1.task_slots@[s]@.dom() =~= self.task_slots@[s]@.dom().remove(cid)); }
        }
        assert forall|i: int| 0 <= i < s1.sched_worker_pool.ready@.len() implies {
            let c = (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid();
            &&& s1.slotted(c)
            &&& s1.ctx_of(c).task is None
            &&& s1.ctx_of(c).lock.owned_count == s1.ctx_of(c).lock.hashes().len()
        } by {
            let c = s1.sched_worker_pool.ready@[i].spec_cid();
            assert(self.slotted(c) && c != cid);
            if id_index_spec(c) != idx { assert(s1.task_slots@[id_index_spec(c)] == self.task_slots@[id_index_spec(c)]); }
            assert(s1.ctx_of(c) == self.ctx_of(c));
        }
        assert forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) implies
            (s1.slotted(c) && s1.ctx_of(c).lock.hashes().contains(h)) || (c == cid && self.ctx_of(cid).lock.hashes().contains(h)) by {
            assert(self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h));
            if c != cid {
                if id_index_spec(c) != idx { assert(s1.task_slots@[id_index_spec(c)] == self.task_slots@[id_index_spec(c)]); }
                assert(s1.ctx_of(c) == self.ctx_of(c));
            }
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != idx implies (#[trigger] self.task_slots@[s]@).dom() == s1.task_slots@[s]@.dom() by {
            assert(s1.task_slots@[s] == self.task_slots@[s]);
        }
        Self::lemma_count_remove(self.task_slots@, s1.task_slots@, TASKS_SLOTS_NUM as int, idx, cid);
    }

    /// [T2-3b] After a dequeued command's latches are released (`Latches::release`, no latch kept): the invariant holds
    /// again, the woken commands are ready and pairwise distinct, and the command is queued nowhere.
    pub(crate) proof fn lemma_released(self, lat1: Latches, lock: Lock, cid: u64, wl: Seq<u64>)
        requires
            self.sched_inv_except(cid, lock), lock.wf(),
            forall|j: int| 0 <= j < lock.owned_count ==> self.latches.owner(#[trigger] lock.hashes()[j]) == Some(cid),
            forall|j: int| lock.owned_count <= j < lock.hashes().len() ==> !self.latches.queued(#[trigger] lock.hashes()[j], cid),
            lat1.wf(), lat1.size == self.latches.size, lat1.tok_id == self.latches.tok_id,
            Latches::processed_ok(self.latches, lat1, lock, None, cid, lock.owned_count as int),
            Latches::untouched_ok(self.latches, lat1, lock, lock.owned_count as int),
            wl == Latches::wake_seq(lat1, lock, None, lock.owned_count as int),
            forall|h: u64| #[trigger] lat1.collected(h) == (self.latches.collected(h) && !lock.owned().contains(h)),
        ensures
            (TxnSchedulerInner { latches: lat1, ..self }).sched_inv(),
            forall|h: u64| !(#[trigger] lat1.queued(h, cid)),
            forall|k: int| 0 <= k < wl.len() ==> (TxnSchedulerInner { latches: lat1, ..self }).ready_ctx(#[trigger] wl[k]) && wl[k] != cid
                && self.latches.owner(self.ctx_of(wl[k]).lock.hashes()[self.ctx_of(wl[k]).lock.owned_count as int]) == Some(cid),
            forall|k1: int, k2: int| 0 <= k1 < wl.len() && 0 <= k2 < wl.len() && k1 != k2 ==> wl[k1] != wl[k2],
    {
        lemma_slots_num();
        let s1 = TxnSchedulerInner { latches: lat1, ..self };
        let lat0 = self.latches;
        let keep: Option<(u64, Lock)> = None;
        assert(lock.hashes().take(lock.owned_count as int) == lock.owned());
        // an owned hash of `lock` is released; any other hash is untouched
        assert forall|h: u64| #[trigger] lock.owned().contains(h) implies Latches::released(lat0, lat1, keep, cid, h) by {
            let j = choose|j: int| 0 <= j < lock.owned().len() && lock.owned()[j] == h;
            assert(lock.hashes()[j] == h);
        }
        // `cid` is queued nowhere: its owned hashes released it, and it was never queued elsewhere (every entry of a
        // command is on one of its lock's hashes; from `owned_count` on it is queued nowhere)
        assert forall|h: u64| !(#[trigger] lat1.queued(h, cid)) by {
            if lock.owned().contains(h) {
                assert(Latches::released(lat0, lat1, keep, cid, h));
            } else {
                assert(lat1.queued(h, cid) == lat0.queued(h, cid));
                if lat0.queued(h, cid) {
                    assert(lock.hashes().contains(h));
                    let j = choose|j: int| 0 <= j < lock.hashes().len() && lock.hashes()[j] == h;
                    if j < lock.owned_count { assert(lock.owned()[j] == h); }
                }
            }
        }
        // the hashes a slotted command owns, waits on or is fronted by are not `lock`'s owned ones (those were `cid`'s)
        assert forall|h: u64| #[trigger] lat0.owner(h) is Some && lat0.owner(h) != Some(cid) implies !lock.owned().contains(h) by {
            if lock.owned().contains(h) {
                let j = choose|j: int| 0 <= j < lock.owned().len() && lock.owned()[j] == h;
                assert(lat0.owner(lock.hashes()[j]) == Some(cid));
            }
        }
        // every slotted context stays `ctx_ok`
        assert forall|sl: int, c: u64| 0 <= sl < TASKS_SLOTS_NUM && #[trigger] s1.task_slots@[sl]@.contains_key(c) implies
            sl == id_index_spec(c) && s1.ctx_ok(c, s1.task_slots@[sl]@[c]) && c <= s1.id_alloc by {
            let ctx = self.task_slots@[sl]@[c];
            assert(self.ctx_ok(c, ctx));
            assert(c != cid);
            assert forall|j: int| 0 <= j < ctx.lock.owned_count implies
                lat1.owner(#[trigger] ctx.lock.hashes()[j]) == Some(c) && lat1.collected(ctx.lock.hashes()[j]) by {
                let h = ctx.lock.hashes()[j];
                assert(lat0.owner(h) == Some(c));
                assert(!lock.owned().contains(h));
                assert(lat1.owner(h) == lat0.owner(h));
            }
            assert forall|j: int| ctx.lock.owned_count < j < ctx.lock.hashes().len() implies !lat1.queued(#[trigger] ctx.lock.hashes()[j], c) by {
                let h = ctx.lock.hashes()[j];
                if lock.owned().contains(h) { assert(Latches::released(lat0, lat1, keep, cid, h)); }
                else { assert(lat1.queued(h, c) == lat0.queued(h, c)); }
            }
            if ctx.lock.owned_count < ctx.lock.hashes().len() {
                let hp = ctx.lock.hashes()[ctx.lock.owned_count as int];
                if lat0.lock_ready(ctx.lock, c) {
                    if !lat0.queued(hp, c) {
                        if lock.owned().contains(hp) { assert(Latches::released(lat0, lat1, keep, cid, hp)); }
                        else { assert(lat1.queued(hp, c) == lat0.queued(hp, c)); }
                        assert(!lat1.queued(hp, c));
                    } else {
                        assert(lat0.owner(hp) == Some(c));
                        assert(!lock.owned().contains(hp));
                        assert(lat1.owner(hp) == Some(c));
                    }
                    assert(lat1.lock_ready(ctx.lock, c));
                } else {
                    assert(lat0.lock_waiting(ctx.lock, c));
                    if lock.owned().contains(hp) {
                        assert(Latches::released(lat0, lat1, keep, cid, hp));
                        assert(lat1.queued(hp, c));
                        if lat1.owner(hp) == Some(c) {
                            assert(lat1.lock_ready(ctx.lock, c));
                        } else {
                            assert(lat1.lock_waiting(ctx.lock, c));
                        }
                    } else {
                        assert(lat1.queued(hp, c) == lat0.queued(hp, c));
                        assert(lat1.owner(hp) == lat0.owner(hp));
                        assert(lat1.lock_waiting(ctx.lock, c));
                    }
                }
            } else {
                assert(lat1.lock_ready(ctx.lock, c));
            }
            assert(s1.ctx_ok(c, ctx));
        }
        // every queued command is slotted, on one of its lock's hashes
        assert forall|h: u64, c: u64| #[trigger] lat1.queued(h, c) implies s1.slotted(c) && s1.ctx_of(c).lock.hashes().contains(h) by {
            if lock.owned().contains(h) {
                assert(Latches::released(lat0, lat1, keep, cid, h));
                assert(lat0.queued(h, c) && c != cid);
            } else {
                assert(lat1.queued(h, c) == lat0.queued(h, c));
                assert(c != cid);
            }
        }
        // the woken commands: each is at the front of a released hash, which is its pending one
        assert forall|k: int| 0 <= k < wl.len() implies s1.ready_ctx(#[trigger] wl[k]) && wl[k] != cid
            && self.latches.owner(self.ctx_of(wl[k]).lock.hashes()[self.ctx_of(wl[k]).lock.owned_count as int]) == Some(cid) by {
            Latches::lemma_wake_seq_entries(lat1, lock, keep, lock.owned_count as int);
            let c = wl[k];
            assert(Latches::wake_entry_ok(lat1, lock, keep, lock.owned_count as int, c));
            let m = choose|m: int| 0 <= m < lock.owned_count && !Latches::kept(keep, lock.hashes()[m]) && lat1.owner(#[trigger] lock.hashes()[m]) == Some(c);
            let h = lock.hashes()[m];
            lemma_first_some_contains(lat1.queue(h), h);
            assert(lat1.queued(h, c));
            assert(c != cid);
            assert(lock.owned()[m] == h);
            assert(Latches::released(lat0, lat1, keep, cid, h));
            assert(lat0.queued(h, c));
            assert(lat0.owner(h) == Some(cid));
            self.lemma_queued_is_pending(c, h);
            assert(s1.ready_ctx(c));
        }
        // distinct released hashes have distinct new fronts: a front is the command's pending hash
        assert forall|m1: int, m2: int| 0 <= m1 < lock.owned_count && 0 <= m2 < lock.owned_count && m1 != m2
            && lat1.owner(#[trigger] lock.hashes()[m1]) is Some && lat1.owner(#[trigger] lock.hashes()[m2]) is Some
            implies lat1.owner(lock.hashes()[m1]) != lat1.owner(lock.hashes()[m2]) by {
            if lat1.owner(lock.hashes()[m1]) == lat1.owner(lock.hashes()[m2]) {
                let c = lat1.owner(lock.hashes()[m1]).unwrap();
                let h1 = lock.hashes()[m1];
                let h2 = lock.hashes()[m2];
                lemma_first_some_contains(lat1.queue(h1), h1);
                lemma_first_some_contains(lat1.queue(h2), h2);
                assert(lock.owned()[m1] == h1 && lock.owned()[m2] == h2);
                assert(Latches::released(lat0, lat1, keep, cid, h1));
                assert(Latches::released(lat0, lat1, keep, cid, h2));
                assert(lat0.queued(h1, c) && lat0.queued(h2, c) && c != cid);
                self.lemma_queued_is_pending(c, h1);
                self.lemma_queued_is_pending(c, h2);
                assert(h1 == h2);
            }
        }
        Latches::lemma_wake_seq_distinct(lat1, lock, keep, lock.owned_count as int);
    }

}

impl<L: LockManager> TxnSchedulerInner<L> {
    /// Generates the next command ID.
    #[inline]
    // [port, T2-3b, T3] `fetch_add(1)` as read-then-increment behind `&mut self`
    pub(crate) fn gen_id(&mut self) -> (r: u64)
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
            cmd_covers(task.spec_cmd(), r.lock),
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
            Self::cmds_kept_but(*old(self), *self, cid), Self::exec_kept(*old(self), *self, cid),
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
                    &&& forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) == old(self).latches.queued(h, c)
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
                assert(self.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                Self::lemma_kept_frame(s0, *self, cid);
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
                // the entries pushed are `cid`'s, on its lock's hashes
                assert forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) == s0.latches.queued(h, c) || (c == cid && c1.lock.hashes().contains(h)) by {
                    if self.latches.queued(h, c) && !s0.latches.queued(h, c) {
                        let j = choose|j: int| c0.lock.owned_count <= j < c1.lock.owned_count + 0int && j < c0.lock.hashes().len() && #[trigger] c0.lock.hashes()[j] == h && s0.latches.owner(h) != Some(cid);
                        assert(c1.lock.hashes()[j] == h);
                    }
                }
                s0.lemma_inv_after_ctx(*self, cid);
                assert(self.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                Self::lemma_kept_frame(s0, *self, cid);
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
            assert forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) == s0.latches.queued(h, c) || (c == cid && c1.lock.hashes().contains(h)) by {
                if self.latches.queued(h, c) && !s0.latches.queued(h, c) {
                    let j = choose|j: int| c0.lock.owned_count <= j < c1.lock.owned_count + 1int && j < c0.lock.hashes().len() && #[trigger] c0.lock.hashes()[j] == h && s0.latches.owner(h) != Some(cid);
                    assert(c1.lock.hashes()[j] == h);
                }
            }
            s0.lemma_inv_after_ctx(*self, cid);
            assert(self.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            Self::lemma_kept_frame(s0, *self, cid);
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
    pub(crate) _engine: PhantomData<E>,
}
} // verus!

#[verifier::external] // [port, T2-3b] a std trait's impl, outside the verifier's view

unsafe impl<E: Engine, L: LockManager> Send for TxnScheduler<E, L> {}
verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


impl<E: Engine, L: LockManager> TxnScheduler<E, L> {
    /// Releases all the latches held by a command.
    /// [port, T2-3b, T9-ghost] `toks`: the released command's tokens, back to the slots
    /// [T2-3b] The contract (roadmap §3.5): `cid` is dequeued and its lock has a finished command's shape (the owned prefix
    /// fronted by it and collected; queued nowhere from `owned_count` on). Afterwards the invariant holds again, `cid` is
    /// queued nowhere, the contexts that were ready are untouched, the pool only grew, and no context was added.
    fn release_latches(
        &mut self,
        lock: Lock,
        cid: u64,
        keep_latches_for_next_cmd: Option<(u64, &Lock)>,
        toks: Tracked<Toks>,
    )
        requires
            old(self).inner.sched_inv_except(cid, lock), keep_latches_for_next_cmd is None,
            lock.wf(), old(self).inner.latches.holds(toks@, lock),
            forall|j: int| 0 <= j < lock.owned_count ==>
                old(self).inner.latches.owner(#[trigger] lock.hashes()[j]) == Some(cid) && old(self).inner.latches.collected(lock.hashes()[j]),
            forall|j: int| lock.owned_count <= j < lock.hashes().len() ==> !old(self).inner.latches.queued(#[trigger] lock.hashes()[j], cid),
        ensures
            self.inner.sched_inv(), !self.inner.slotted(cid),
            self.inner.ctx_count() <= old(self).inner.ctx_count(),
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::others_ready_kept(old(self).inner, self.inner, cid),
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            TxnSchedulerInner::no_new_ctx(old(self).inner, self.inner),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
        // the release / wake-up / finish recursion: a finish drops a context, the phases order the three
        decreases old(self).inner.ctx_count(), 2int,
    {
        let ghost s0 = self.inner;
        let wakeup_list = self
            .inner
            .latches
            .release(&lock, cid, keep_latches_for_next_cmd, toks);
        let ghost s1 = self.inner;
        proof {
            lemma_slots_num();
            assert(Latches::keep_view(keep_latches_for_next_cmd) is None);
            s0.lemma_released(s1.latches, lock, cid, wakeup_list@);
            assert(s1 == (TxnSchedulerInner { latches: s1.latches, ..s0 }));
            TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, s1.task_slots@, TASKS_SLOTS_NUM as int);
            assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            // the slots and the pool as they were: the live commands and the executing contexts untouched
            assert forall|c: u64| (#[trigger] s1.cmd_of(c)) is Some implies s0.cmd_of(c) == s1.cmd_of(c) by {}
        }
        // [port, T2-3b, T3] `for wcid in wakeup_list` as an index loop
        let mut i: usize = 0;
        while i < wakeup_list.len()
            invariant
                s0 == old(self).inner, // the measure of the recursion is read off the entry state
                i <= wakeup_list@.len(),
                self.inner.sched_inv(), !self.inner.slotted(cid),
                self.inner.ctx_count() <= s0.ctx_count(),
                self.inner.id_alloc == s0.id_alloc,
                self.inner.latches.size == s0.latches.size, self.inner.latches.tok_id == s0.latches.tok_id,
                // the entries not yet woken are ready, as the release left them; the entries are pairwise distinct
                forall|k: int| i <= k < wakeup_list@.len() ==>
                    self.inner.ready_ctx(#[trigger] wakeup_list@[k]) && self.inner.ctx_of(wakeup_list@[k]) == s1.ctx_of(wakeup_list@[k]),
                forall|k1: int, k2: int| 0 <= k1 < wakeup_list@.len() && 0 <= k2 < wakeup_list@.len() && k1 != k2 ==> wakeup_list@[k1] != wakeup_list@[k2],
                // the woken commands' pending hashes were `cid`'s: none of them was ready before the release
                forall|k: int| 0 <= k < wakeup_list@.len() ==> #[trigger] wakeup_list@[k] != cid
                    && s0.latches.owner(s0.ctx_of(wakeup_list@[k]).lock.hashes()[s0.ctx_of(wakeup_list@[k]).lock.owned_count as int]) == Some(cid)
                    && s1.ctx_of(wakeup_list@[k]) == s0.ctx_of(wakeup_list@[k]),
                TxnSchedulerInner::others_ready_kept(s0, self.inner, cid),
                TxnSchedulerInner::pool_grew(s0, self.inner),
                TxnSchedulerInner::no_new_ctx(s0, self.inner),
                TxnSchedulerInner::cmds_kept(s0, self.inner),
                TxnSchedulerInner::exec_kept(s0, self.inner, cid),
            decreases wakeup_list@.len() - i,
        {
            let wcid = wakeup_list[i];
            let ghost before = self.inner;
            self.try_to_wake_up(wcid);
            proof {
                lemma_slots_num();
                // the later entries are distinct from `wcid`: ready before the wake-up, untouched by it
                assert forall|k: int| i + 1 <= k < wakeup_list@.len() implies
                    self.inner.ready_ctx(#[trigger] wakeup_list@[k]) && self.inner.ctx_of(wakeup_list@[k]) == s1.ctx_of(wakeup_list@[k]) by {
                    assert(wakeup_list@[k] != wcid);
                    assert(before.ready_ctx(wakeup_list@[k]));
                }
                // a context ready before the release is not a woken one (a woken one's pending hash was `cid`'s)
                assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies self.inner.ready_ctx(c) && self.inner.ctx_of(c) == s0.ctx_of(c) by {
                    assert(before.ready_ctx(c) && before.ctx_of(c) == s0.ctx_of(c));
                    if c == wcid {
                        assert(s0.latches.owner(s0.ctx_of(wcid).lock.hashes()[s0.ctx_of(wcid).lock.owned_count as int]) == Some(cid));
                        assert(false);
                    }
                }
                TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, before, self.inner);
                TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, before, self.inner);
                // the woken command is not executing (its task is present): the executing contexts are untouched
                assert(before.ctx_ok(wcid, before.ctx_of(wcid)));
                TxnSchedulerInner::<L>::lemma_exec_kept_nonexec(before, self.inner, wcid, cid);
                TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, before, self.inner, cid);
            }
            i += 1;
        }
    }

    /// [T2-3b] The contract of scheduling a fresh command (its cid generated, unslotted, queued nowhere) under the
    /// admitted entries of `gcid` (the caller may be finishing `gcid`: `on_read_finished` / `on_write_finished` chain
    /// the next command before releasing): the invariant holds afterwards with the command slotted; the other ready
    /// contexts are untouched; a hash's front changed only from free to `cid`; only `cid` was queued anew; the
    /// collected hashes only grew; the pool only grew.
    // [port, T2-3b, T9-ghost] the admitted entries (`gcid`, `glock`) as ghost parameters
    pub(crate) fn schedule_command(
        &mut self,
        task: Task,
        callback: SchedulerTaskCallback,
        prepared_latches: Option<Lock>,
        Ghost(gcid): Ghost<u64>,
        Ghost(glock): Ghost<Lock>,
    )
        requires
            old(self).inner.inv_mod(gcid, glock), task.has_cmd(), prepared_latches is None,
            !old(self).inner.slotted(task.spec_cid()), task.spec_cid() <= old(self).inner.id_alloc,
            forall|h: u64| !old(self).inner.latches.queued(h, task.spec_cid()),
        ensures
            self.inner.inv_mod(gcid, glock), self.inner.slotted(task.spec_cid()),
            self.inner.ctx_count() == old(self).inner.ctx_count() + 1,
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            forall|c: u64| #[trigger] self.inner.slotted(c) == (old(self).inner.slotted(c) || c == task.spec_cid()),
            forall|h: u64| #[trigger] self.inner.latches.owner(h) == old(self).inner.latches.owner(h)
                || (old(self).inner.latches.owner(h) is None && self.inner.latches.owner(h) == Some(task.spec_cid())),
            forall|h: u64, c: u64| #[trigger] self.inner.latches.queued(h, c) == old(self).inner.latches.queued(h, c) || c == task.spec_cid(),
            forall|h: u64| old(self).inner.latches.collected(h) ==> #[trigger] self.inner.latches.collected(h),
            TxnSchedulerInner::others_ready_kept(old(self).inner, self.inner, task.spec_cid()),
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            // [T2-3c] the live commands: the others untouched, this one in its context or the pool; the executing
            // contexts untouched; a commit's lock covers its keys
            TxnSchedulerInner::cmds_kept_but(old(self).inner, self.inner, task.spec_cid()),
            self.inner.cmd_of(task.spec_cid()) == Some(task.spec_cmd()),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, task.spec_cid()),
            cmd_covers(task.spec_cmd(), self.inner.ctx_of(task.spec_cid()).lock),
    {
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

        let ghost s0 = self.inner;
        proof { lemma_slots_num(); }
        // [port, T2-3b, T3] `task_slot.entry(cid).or_insert_with(|| new_task_context(..))` as: the context built first,
        // inserted if the slot has none for the cid (the cids are fresh: `gen_id`); the slot as `take_map` / `put_map`
        let new_tctx = self.inner.new_task_context(task, callback, prepared_latches);
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.inner.task_slots, idx);
        if !slot.contains_key(&cid) {
            slot.insert(cid, new_tctx);
        }
        // [port, T2-3b, T3] `task_slot.get_mut(&cid).unwrap()` as the context taken out of the slot and put back on
        // every path
        let mut tctx = slot.remove(&cid).unwrap();
        let ghost c0 = tctx;
        GLOBAL_TRACKERS.with_tracker(tracker_token, |tracker: &mut Tracker| {
            // [port, T2-3b, T3] the elapsed `Duration` read as nanoseconds (no `Duration` for the verifier)
            tracker.metrics.grpc_process_nanos = now.saturating_elapsed_nanos();
            tracker.req_info.request_type = cmd_type;
            tracker.req_info.cid = cid;
        });
        proof {
            // the fresh context holds the tokens of its (no) owned hashes and is ready to acquire
            crate::ports::tikv::surface::drivers::lemma_empty_holds(s0.latches, c0.toks@, c0.lock);
            assert(s0.latches.lock_ready(c0.lock, cid));
        }
        // [port, T2-3b, T9-ghost] the context's tokens go with the lock
        if self.inner.latches.acquire(&mut tctx.lock, cid, Tracked(tctx.toks.borrow_mut())) {
            fail_point!("txn_scheduler_acquire_success");
            tctx.on_schedule();
            let task = tctx.task.take().unwrap();
            let ghost c1 = tctx;
            slot.insert(cid, tctx);
            put_map(&mut self.inner.task_slots, idx, slot);
            let ghost s2 = self.inner;
            proof {
                assert(s2.task_slots@[idx as int]@ =~= s0.task_slots@[idx as int]@.insert(cid, c1));
                Self::lemma_scheduled(s0, s2, cid, c0, c1, gcid, glock);
            }
            self.execute(task);
            proof {
                assert(cmd_covers(task.spec_cmd(), s2.ctx_of(cid).lock));
                s2.lemma_enqueue_inv_mod(self.inner, task, gcid, glock);
                TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s2, self.inner);
                TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
                self.inner.lemma_pool_task(cid, s2.sched_worker_pool.ready@.len() as int);
            }
            return;
        }
        // [port, T2-3b, T3] `tctx.task.as_ref().unwrap().cmd()` as a match on the field; what the pre-check hook reads
        // of the command (its deadline) is copied out first
        let cmd = match &tctx.task { Some(t) => t.cmd(), None => unreachable_no_task() };
        let deadline = cmd.deadline();
        let ghost c1 = tctx;
        slot.insert(cid, tctx);
        put_map(&mut self.inner.task_slots, idx, slot);
        let ghost s2 = self.inner;
        proof {
            assert(s2.task_slots@[idx as int]@ =~= s0.task_slots@[idx as int]@.insert(cid, c1));
            Self::lemma_scheduled(s0, s2, cid, c0, c1, gcid, glock);
        }
        self.fail_fast_or_check_deadline(cid, deadline);
        proof {
            assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
        }
        fail_point!("txn_scheduler_acquire_fail");
    }

    /// [T2-3b] The state after a fresh command's context was inserted and its `acquire` ran: `c0` the context as built
    /// (no latch owned), `c1` as `acquire` left it (and, on success, its task taken), the latches as `acquire` left them.
    proof fn lemma_scheduled(s0: TxnSchedulerInner<L>, s2: TxnSchedulerInner<L>, cid: u64, c0: TaskContext, c1: TaskContext, gcid: u64, glock: Lock)
        requires
            s0.inv_mod(gcid, glock), !s0.slotted(cid), cid <= s0.id_alloc,
            forall|h: u64| !s0.latches.queued(h, cid),
            s2.task_slots@.len() == TASKS_SLOTS_NUM, s2.id_alloc == s0.id_alloc, s2.sched_worker_pool == s0.sched_worker_pool,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s2.task_slots@[s] == s0.task_slots@[s],
            s2.task_slots@[id_index_spec(cid)]@ == s0.task_slots@[id_index_spec(cid)]@.insert(cid, c1),
            // the context as built
            c0.lock.wf(), c0.lock.owned_count == 0, c0.task is Some, c0.task.unwrap().spec_cid() == cid, c0.task.unwrap().has_cmd(),
            c0.cb is Some, !c0.owned, c0.woken_up_resumable_lock_requests.0@.len() == 0, c0.pr is None,
            cmd_covers(c0.task.unwrap().spec_cmd(), c0.lock),
            c0.toks@.id() == s0.latches.tok_id@, c0.toks@@ == IMap::<u64, HashSlice>::empty(),
            // as `acquire` left it
            c1.lock.wf(), c1.lock.required_hashes == c0.lock.required_hashes,
            c1.cb == c0.cb, c1.owned == c0.owned, c1.woken_up_resumable_lock_requests == c0.woken_up_resumable_lock_requests, c1.pr == c0.pr,
            c1.task == c0.task || (c1.task is None && c1.lock.owned_count == c1.lock.hashes().len()),
            s2.latches.wf(), s2.latches.size == s0.latches.size, s2.latches.tok_id == s0.latches.tok_id,
            s2.latches.holds(c1.toks@, c1.lock),
            forall|h: u64| #[trigger] s2.latches.collected(h) == (s0.latches.collected(h) || hash_set(c1.lock.owned()).contains(h)),
            (c1.lock.owned_count == c1.lock.hashes().len()) ==> s2.latches.lock_ok(c1.lock, cid),
            (c1.lock.owned_count != c1.lock.hashes().len()) ==> s2.latches.lock_waiting(c1.lock, cid),
            forall|h: u64, c: u64| #[trigger] s2.latches.queued(h, c) ==
                (s0.latches.queued(h, c) || (c == cid && Latches::pushed_upto(c0.lock, c1.lock.owned_count + (if c1.lock.owned_count == c1.lock.hashes().len() { 0int } else { 1int }), s0.latches, cid, h))),
            forall|h: u64| #[trigger] s2.latches.owner(h) ==
                (if s0.latches.owner(h) is Some { s0.latches.owner(h) }
                 else if Latches::pushed_upto(c0.lock, c1.lock.owned_count + (if c1.lock.owned_count == c1.lock.hashes().len() { 0int } else { 1int }), s0.latches, cid, h) { Some(cid) } else { None }),
        ensures
            s2.inv_mod(gcid, glock), s2.slotted(cid), s2.ctx_of(cid) == c1,
            s2.ctx_count() == s0.ctx_count() + 1,
            forall|c: u64| #[trigger] s2.slotted(c) == (s0.slotted(c) || c == cid),
            forall|h: u64| #[trigger] s2.latches.owner(h) == s0.latches.owner(h)
                || (s0.latches.owner(h) is None && s2.latches.owner(h) == Some(cid)),
            forall|h: u64, c: u64| #[trigger] s2.latches.queued(h, c) == s0.latches.queued(h, c) || c == cid,
            forall|h: u64| s0.latches.collected(h) ==> #[trigger] s2.latches.collected(h),
            TxnSchedulerInner::others_ready_kept(s0, s2, cid),
            TxnSchedulerInner::pool_grew(s0, s2),
            forall|i: int| 0 <= i < s2.sched_worker_pool.ready@.len() ==> (#[trigger] s2.sched_worker_pool.ready@[i]).spec_cid() != cid,
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        assert(s2.ctx_of(cid) == c1);
        assert(s2.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
        // the context is `ctx_ok`: ready (all latches held) or waiting
        if c1.lock.owned_count == c1.lock.hashes().len() {
            assert(s2.latches.lock_ready(c1.lock, cid));
        }
        assert(s2.ctx_ok(cid, c1));
        // `cid` is not in the pool: a pooled task's command is slotted in `s0`
        assert forall|i: int| 0 <= i < s0.sched_worker_pool.ready@.len() implies (#[trigger] s0.sched_worker_pool.ready@[i]).spec_cid() != cid by {
            assert(s0.slotted(s0.sched_worker_pool.ready@[i].spec_cid()));
        }
        // the entries pushed are `cid`'s, on its lock's hashes
        assert forall|h: u64, c: u64| #[trigger] s2.latches.queued(h, c) == s0.latches.queued(h, c) || (c == cid && c1.lock.hashes().contains(h)) by {
            if s2.latches.queued(h, c) && !s0.latches.queued(h, c) {
                let upto = c1.lock.owned_count + (if c1.lock.owned_count == c1.lock.hashes().len() { 0int } else { 1int });
                let j = choose|j: int| c0.lock.owned_count <= j < upto && j < c0.lock.hashes().len() && #[trigger] c0.lock.hashes()[j] == h && s0.latches.owner(h) != Some(cid);
                assert(c1.lock.hashes()[j] == h);
            }
        }
        assert(s2.task_slots@[idx]@.dom() =~= s0.task_slots@[idx]@.dom().insert(cid));
        s0.lemma_inv_mod_after_ctx(s2, cid, gcid, glock);
        // the count
        assert(s0.task_slots@[idx]@ =~= s2.task_slots@[idx]@.remove(cid));
        TxnSchedulerInner::<L>::lemma_count_remove(s2.task_slots@, s0.task_slots@, TASKS_SLOTS_NUM as int, idx, cid);
        // slotted as before, plus `cid`
        assert forall|c: u64| #[trigger] s2.slotted(c) == (s0.slotted(c) || c == cid) by {
            if id_index_spec(c) != idx { assert(s2.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
        }
        // the other ready contexts: untouched, their pending hash's front (theirs) as before
        assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies s2.ready_ctx(c) && s2.ctx_of(c) == s0.ctx_of(c) by {
            if id_index_spec(c) != idx { assert(s2.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            let hp = s0.ctx_of(c).lock.hashes()[s0.ctx_of(c).lock.owned_count as int];
            assert(s2.latches.owner(hp) == s0.latches.owner(hp));
        }
    }

    /// [port, T2-3b, T9-hook] Upstream spawns, on the pool, a pre-check of the write with the engine (an early error
    /// reply if the region is gone) followed by a wait until the command's deadline (a `DeadlineExceeded` reply if
    /// the command is still parked then). Both are the host's asynchronous events: the hook records the parked
    /// command for the host, which may deliver either event through `host_deadline_exceeded` (roadmap §3.6 (a); the
    /// original body is in the pinned source, `scheduler.rs:682-737`).
    // [port, T2-3b, T3] the pool as the field path (`get_sched_pool` returns `&mut`, which the verifier does not take)
    fn fail_fast_or_check_deadline(&mut self, cid: u64, deadline: Deadline)
        ensures
            self.inner == (TxnSchedulerInner { sched_worker_pool: self.inner.sched_worker_pool, ..old(self).inner }),
            self.inner.sched_worker_pool.ready == old(self).inner.sched_worker_pool.ready,
            self.inner.sched_worker_pool.parked@ == old(self).inner.sched_worker_pool.parked@.push((cid, deadline)),
    {
        self.inner.sched_worker_pool.note_parked(cid, deadline);
    }

    /// [T2-3b] The contract of a wake-up: the woken context (`ready_ctx`) re-acquires and runs, is parked again, or is
    /// finished with a deadline error; the invariant holds afterwards, the other ready contexts are untouched, the pool
    /// only grew, no context was added.
    fn try_to_wake_up(&mut self, cid: u64)
        requires old(self).inner.sched_inv(), old(self).inner.ready_ctx(cid),
        ensures
            self.inner.sched_inv(),
            self.inner.ctx_count() <= old(self).inner.ctx_count(),
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::others_ready_kept(old(self).inner, self.inner, cid),
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            TxnSchedulerInner::no_new_ctx(old(self).inner, self.inner),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
        decreases old(self).inner.ctx_count(), 1int,
    {
        let ghost s0 = self.inner;
        proof {
            lemma_slots_num();
            assert(s0.ctx_ok(cid, s0.ctx_of(cid)));
            assert(s0.cmd_of(cid) == Some(s0.ctx_of(cid).task.unwrap().spec_cmd()));
            // `cid` is not in the pool: a pooled task's context has no task, `cid`'s has one
            assert forall|i: int| 0 <= i < s0.sched_worker_pool.ready@.len() implies (#[trigger] s0.sched_worker_pool.ready@[i]).spec_cid() != cid by {
                assert(s0.ctx_of(s0.sched_worker_pool.ready@[i].spec_cid()).task is None);
            }
        }
        match self.inner.acquire_lock_on_wakeup(cid) {
            Ok(Some(task)) => {
                fail_point!("txn_scheduler_try_to_wake_up");
                let ghost s1 = self.inner;
                self.execute(task);
                proof {
                    s1.lemma_inv_mod_of_inv(cid, s1.ctx_of(cid).lock);
                    assert(cmd_covers(task.spec_cmd(), s1.ctx_of(cid).lock));
                    s1.lemma_enqueue_inv_mod(self.inner, task, cid, s1.ctx_of(cid).lock);
                    self.inner.lemma_inv_of_mod_slotted(cid);
                    assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                    Self::lemma_step_keeps_others(s0, self.inner, cid);
                    TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, self.inner.task_slots@, TASKS_SLOTS_NUM as int);
                    // the live commands: `cid`'s moved from its context into the pool, the others untouched
                    TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
                    self.inner.lemma_pool_task(cid, s1.sched_worker_pool.ready@.len() as int);
                    assert(self.inner.cmd_of(cid) == s0.cmd_of(cid));
                }
            }
            Ok(None) => {
                proof {
                    assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                    Self::lemma_step_keeps_others(s0, self.inner, cid);
                    TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, self.inner.task_slots@, TASKS_SLOTS_NUM as int);
                    assert(self.inner.cmd_of(cid) == s0.cmd_of(cid));
                }
            }
            // [port, T2-3b, T3] the spawn of the error reply (a stack-depth matter) run inline; the request source,
            // metadata and priority it carried (the spawn's resource tag) unused
            Err((_request_source, _metadata, _pri, err)) => {
                // Spawn the finish task to the pool to avoid stack overflow
                // when many queuing tasks fail successively.
                let ghost s1 = self.inner;
                proof {
                    let c1 = s1.ctx_of(cid);
                    // beyond its (now owned) pending hash `cid` is queued nowhere: `lock_ok` from the next index on, and
                    // the next index itself was beyond the old pending one (the queues did not change)
                    assert forall|j: int| c1.lock.owned_count <= j < c1.lock.hashes().len() implies
                        !s1.latches.queued(#[trigger] c1.lock.hashes()[j], cid) by {
                        if j == c1.lock.owned_count {
                            assert(!s0.latches.queued(s0.ctx_of(cid).lock.hashes()[j], cid));
                        }
                    }
                    assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                    Self::lemma_step_keeps_others(s0, s1, cid);
                    TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, s1.task_slots@, TASKS_SLOTS_NUM as int);
                    assert(s1.cmd_of(cid) == s0.cmd_of(cid));
                    assert(TxnSchedulerInner::<L>::cmds_kept(s0, s1));
                }
                self.finish_with_err(cid, err, None);
                proof {
                    assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies self.inner.ready_ctx(c) && self.inner.ctx_of(c) == s0.ctx_of(c) by {
                        assert(s1.ready_ctx(c) && s1.ctx_of(c) == s0.ctx_of(c));
                    }
                    TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s1, self.inner);
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, self.inner);
                    TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.inner, cid);
                }
            }
        }
    }

    /// [T2-3b] A step of `acquire_lock_on_wakeup` (and the enqueue after it) leaves the other ready contexts as they
    /// were: only `cid`'s context changed, and a hash's owner changed only from free to `cid`.
    proof fn lemma_step_keeps_others(s0: TxnSchedulerInner<L>, s1: TxnSchedulerInner<L>, cid: u64)
        requires
            s0.slots_ok(), s1.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == s0.task_slots@[s],
            s1.task_slots@[id_index_spec(cid)]@.dom() == s0.task_slots@[id_index_spec(cid)]@.dom(),
            forall|c2: u64| c2 != cid && #[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                s1.task_slots@[id_index_spec(cid)]@[c2] == s0.task_slots@[id_index_spec(cid)]@[c2],
            forall|h: u64| #[trigger] s1.latches.owner(h) == s0.latches.owner(h)
                || (s0.latches.owner(h) is None && s1.latches.owner(h) == Some(cid)),
        ensures TxnSchedulerInner::others_ready_kept(s0, s1, cid), TxnSchedulerInner::no_new_ctx(s0, s1),
    {
        lemma_slots_num();
        assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies s1.ready_ctx(c) && s1.ctx_of(c) == s0.ctx_of(c) by {
            if id_index_spec(c) != id_index_spec(cid) { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            let hp = s0.ctx_of(c).lock.hashes()[s0.ctx_of(c).lock.owned_count as int];
            assert(s1.latches.owner(hp) == s0.latches.owner(hp));
        }
        assert forall|c: u64| #[trigger] s1.slotted(c) implies s0.slotted(c) by {
            if id_index_spec(c) != id_index_spec(cid) { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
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
    /// [T2-3b] The contract: `cid` is slotted, not in the pool, and queued nowhere from its `owned_count` on (an executing
    /// command holding all its latches, or a woken one whose deadline passed with the pending hash taken); afterwards it
    /// is gone, the invariant holds, the other ready contexts are untouched, the pool only grew.
    pub(crate) fn finish_with_err(&mut self, cid: u64, err: StorageError, sched_details: Option<&SchedulerDetails>)
        requires
            old(self).inner.sched_inv(), old(self).inner.slotted(cid),
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
            forall|j: int| old(self).inner.ctx_of(cid).lock.owned_count <= j < old(self).inner.ctx_of(cid).lock.hashes().len() ==>
                !old(self).inner.latches.queued(#[trigger] old(self).inner.ctx_of(cid).lock.hashes()[j], cid),
        ensures
            self.inner.sched_inv(), !self.inner.slotted(cid),
            self.inner.ctx_count() < old(self).inner.ctx_count(),
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::others_ready_kept(old(self).inner, self.inner, cid),
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            TxnSchedulerInner::no_new_ctx(old(self).inner, self.inner),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
        decreases old(self).inner.ctx_count(), 0int,
    {
        debug!("write command finished with error"; "cid" => cid);
        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let tctx = self.inner.dequeue_task_context(cid);
        let ghost s1 = self.inner;
        proof {
            s0.lemma_dequeue_inv(s1, cid);
            assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            assert forall|c: u64| #[trigger] s1.slotted(c) implies s0.slotted(c) by {
                if id_index_spec(c) != id_index_spec(cid) { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            // the live commands: `cid`'s gone (dequeued, not pooled), the others untouched
            TxnSchedulerInner::<L>::lemma_kept_frame(s0, s1, cid);
            assert(!s1.pooled(cid));
            assert(s1.cmd_of(cid) is None);
            assert(TxnSchedulerInner::<L>::cmds_kept(s0, s1));
        }
        // [port, T2-3b, T3] the context's fields taken apart (the verifier moves no field out of a struct piecemeal)
        let TaskContext { lock, cb, woken_up_resumable_lock_requests, toks, tag, .. } = tctx;

        SCHED_STAGE_COUNTER_VEC.get(tag).error.inc();

        let pr = ProcessResult::Failed {
            err, // [port, T2-3b, T3] `StorageError::from(err)` is the identity here
        };
        if let Some(details) = sched_details {
            let req_info = GLOBAL_TRACKERS.with_tracker(details.tracker, |tracker: &mut Tracker| {
                let now = Instant::now();
                // [port, T2-3b, T3] the `Duration` chain as one nanosecond call; the sum saturating (metrics)
                tracker.metrics.scheduler_process_nanos = now
                    .saturating_nanos_since(details.start_instant)
                    .saturating_sub(details.async_snapshot_nanos);
                tracker.metrics.scheduler_throttle_nanos =
                    details.flow_control_nanos.saturating_add(details.quota_limit_delay_nanos);
                tracker.req_info.cid // [port, T2-3b, T3] the request info's cid in place of its clone (the value feeds a debug line only)
            });
            debug!("write command finished with error"; "cid" => cid, "pr" => ?&pr, "req_info" => ?req_info);
        }
        if let Some(cb) = cb {
            cb.execute(pr);
        }

        if !woken_up_resumable_lock_requests.is_empty() {
            self.put_back_lock_wait_entries(woken_up_resumable_lock_requests);
        }
        self.release_latches(lock, cid, None, toks);
        proof {
            // a context ready before is untouched by the dequeue (its context and the latches are as they were) and by the release
            assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies self.inner.ready_ctx(c) && self.inner.ctx_of(c) == s0.ctx_of(c) by {
                if id_index_spec(c) != id_index_spec(cid) { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
                assert(s1.ready_ctx(c) && s1.ctx_of(c) == s0.ctx_of(c));
            }
            TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s1, self.inner);
            TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, self.inner);
            TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.inner, cid);
        }
    }

    /// [port, T2-3b, T3] the iterator-generic parameter made concrete (its one call site's type); [T9-stub] the pessimistic
    /// lock-wait queues: unreachable under the gate (the lists are empty), which every call site proves
    #[verifier::external_body]
    fn put_back_lock_wait_entries(&mut self, entries: SVec<Box<LockWaitEntry>>)
        requires false,
    {
        for entry in entries.into_iter() {
            // TODO: Do not pass `default` as the lock info. Here we need another method
            // `put_back_lock_wait`, which doesn't require updating lock info and
            // additionally checks if the lock wait entry is already canceled.
            self.inner
                .lock_wait_queues
                .push_lock_wait(entry, Default::default());
        }
    }

    /// Event handler for the success of read.
    ///
    /// If a next command is present, continues to execute; otherwise, delivers
    /// the result to the callback.
    /// [T2-3b] The contract of a read's finish: `cid` executing (slotted, its task taken, so all its latches held;
    /// not in the pool; its callback owned by this path), a cid left to generate; afterwards `cid` is gone and the
    /// invariant holds (a chained command may have been scheduled).
    pub(crate) fn on_read_finished(&mut self, cid: u64, pr: ProcessResult, tag: CommandKind)
        requires
            old(self).inner.sched_inv(), old(self).inner.slotted(cid),
            old(self).inner.ctx_of(cid).task is None, old(self).inner.ctx_of(cid).cb is Some,
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
            old(self).inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64,
        ensures
            self.inner.sched_inv(), !self.inner.slotted(cid),
            self.inner.ctx_count() <= old(self).inner.ctx_count(),
            self.inner.id_alloc >= old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            !(pr is NextCommand) ==> TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
    {
        SCHED_STAGE_COUNTER_VEC.get(tag).read_finish.inc();

        debug!("read command finished"; "cid" => cid);
        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let tctx = self.inner.dequeue_task_context(cid);
        let ghost s1 = self.inner;
        proof {
            s0.lemma_dequeue_inv(s1, cid);
            assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
        }
        // [port, T2-3b, T3] the context's fields taken apart (the verifier moves no field out of a struct piecemeal)
        let TaskContext { lock, cb, toks, .. } = tctx;
        proof { Self::lemma_dequeued_kept(s0, s1, cid); }
        if let ProcessResult::NextCommand { cmd } = pr {
            SCHED_STAGE_COUNTER_VEC.get(tag).next_cmd.inc();
            let task = Task::force_create(self.inner.gen_id(), cmd);
            proof { Self::lemma_fresh_cid(s1, cid, lock, task.spec_cid()); }
            self.schedule_command(task, cb.unwrap(), None, Ghost(cid), Ghost(lock));
            proof {
                TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s1, self.inner);
                TxnSchedulerInner::<L>::lemma_exec_kept_nonexec(s1, self.inner, task.spec_cid(), cid);
                TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.inner, cid);
            }
        } else {
            cb.unwrap().execute(pr);
        }
        let ghost s2 = self.inner;
        proof { Self::lemma_release_ready(s0, s1, s2, cid, lock); }
        self.release_latches(lock, cid, None, toks);
        proof {
            TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s2, self.inner);
            TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s2, self.inner, cid);
            if !(pr is NextCommand) {
                TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s2, self.inner);
            }
        }
    }

    /// [T2-3c] A finishing command dequeued (`s0` → `s1`): its command is gone (it is not pooled), the other live
    /// commands and the executing contexts untouched.
    proof fn lemma_dequeued_kept(s0: TxnSchedulerInner<L>, s1: TxnSchedulerInner<L>, cid: u64)
        requires
            s0.sched_inv(), s0.slotted(cid),
            forall|i: int| 0 <= i < s0.sched_worker_pool.ready@.len() ==> (#[trigger] s0.sched_worker_pool.ready@[i]).spec_cid() != cid,
            s1.task_slots@.len() == TASKS_SLOTS_NUM,
            s1.task_slots@[id_index_spec(cid)]@ == s0.task_slots@[id_index_spec(cid)]@.remove(cid),
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == s0.task_slots@[s],
            s1.sched_worker_pool == s0.sched_worker_pool,
        ensures TxnSchedulerInner::cmds_kept(s0, s1), TxnSchedulerInner::exec_kept(s0, s1, cid),
    {
        lemma_slots_num();
        assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
        TxnSchedulerInner::<L>::lemma_kept_frame(s0, s1, cid);
        assert(!s1.pooled(cid));
        assert(s1.cmd_of(cid) is None);
    }

    /// [T2-3b] A cid above the allocator (one about to be generated) is fresh in the state `s` before the generation:
    /// unslotted, queued nowhere, not the one being finished (`cid`, generated earlier).
    proof fn lemma_fresh_cid(s: TxnSchedulerInner<L>, cid: u64, lock: Lock, fresh: u64)
        requires s.sched_inv_except(cid, lock), cid <= s.id_alloc, fresh > s.id_alloc,
        ensures !s.slotted(fresh), forall|h: u64| !s.latches.queued(h, fresh), fresh != cid,
    {
        lemma_slots_num();
        if s.slotted(fresh) { assert(fresh <= s.id_alloc); }
        assert forall|h: u64| !s.latches.queued(h, fresh) by {
            if s.latches.queued(h, fresh) { assert(s.slotted(fresh) || fresh == cid); }
        }
    }

    /// [T2-3b] The release's precondition after a finishing command's dequeue (`s0` → `s1`) and the scheduler's
    /// steps since (`s1` → `s2`: a chained command scheduled, or nothing): `cid`, which held all its latches, is still
    /// at their front with its tokens collected, and is queued nowhere else.
    proof fn lemma_release_ready(s0: TxnSchedulerInner<L>, s1: TxnSchedulerInner<L>, s2: TxnSchedulerInner<L>, cid: u64, lock: Lock)
        requires
            s0.sched_inv(), s0.slotted(cid), lock == s0.ctx_of(cid).lock, lock.owned_count == lock.hashes().len(),
            s1.sched_inv_except(cid, lock), s1.latches == s0.latches,
            s2.inv_mod(cid, lock), !s2.slotted(cid),
            s2.latches.tok_id == s1.latches.tok_id,
            forall|h: u64| #[trigger] s2.latches.owner(h) == s1.latches.owner(h) || s1.latches.owner(h) is None,
            forall|h: u64| s1.latches.collected(h) ==> #[trigger] s2.latches.collected(h),
            forall|h: u64, c: u64| #[trigger] s2.latches.queued(h, c) == s1.latches.queued(h, c) || c != cid,
        ensures
            s2.sched_inv_except(cid, lock), lock.wf(),
            forall|j: int| 0 <= j < lock.owned_count ==>
                s2.latches.owner(#[trigger] lock.hashes()[j]) == Some(cid) && s2.latches.collected(lock.hashes()[j]),
            forall|j: int| lock.owned_count <= j < lock.hashes().len() ==> !s2.latches.queued(#[trigger] lock.hashes()[j], cid),
    {
        lemma_slots_num();
        assert(s0.ctx_ok(cid, s0.ctx_of(cid)));
        assert(s0.latches.lock_ok(lock, cid));
        assert forall|j: int| 0 <= j < lock.owned_count implies
            s2.latches.owner(#[trigger] lock.hashes()[j]) == Some(cid) && s2.latches.collected(lock.hashes()[j]) by {
            assert(s1.latches.owner(lock.hashes()[j]) == Some(cid));
        }
    }

    /// Event handler for the success of write.
    /// [T2-3b] The contract: as `on_read_finished` (`cid` executing, its callback owned by this path), the outcome
    /// determined (the host contract: `is_undetermined_error`), a result to reply with, no pessimistic locks acquired
    /// (the gate); afterwards `cid` is gone and the invariant holds (a chained command may have been scheduled).
    pub(crate) fn on_write_finished(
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
    )
        requires
            old(self).inner.sched_inv(), old(self).inner.slotted(cid),
            old(self).inner.ctx_of(cid).task is None, old(self).inner.ctx_of(cid).cb is Some,
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
            old(self).inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64,
            result is Err ==> !undetermined(result->Err_0),
            result is Ok ==> (pr is Some || old(self).inner.ctx_of(cid).pr is Some),
            new_acquired_locks@.len() == 0,
        ensures
            self.inner.sched_inv(), !self.inner.slotted(cid),
            self.inner.ctx_count() <= old(self).inner.ctx_count(),
            self.inner.id_alloc >= old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            // [T2-3c] no chained command (the reply is not `NextCommand`): the live commands are kept
            ((pr is Some ==> !(pr.unwrap() is NextCommand)) && (old(self).inner.ctx_of(cid).pr is Some ==> !(old(self).inner.ctx_of(cid).pr.unwrap() is NextCommand)))
                ==> TxnSchedulerInner::cmds_kept(old(self).inner, self.inner) && self.inner.id_alloc == old(self).inner.id_alloc,
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
    {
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
            // [port, T2-3b, T3] `for (start_ts, commit_ts) in known_txn_status` as an index loop
            let mut k: usize = 0;
            while k < known_txn_status.len()
                invariant *self == *old(self),
                decreases known_txn_status@.len() - k,
            {
                let (start_ts, commit_ts) = known_txn_status[k];
                self.inner
                    .txn_status_cache
                    .insert_committed(start_ts, commit_ts, now);
                k += 1;
            }
        }

        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let tctx = self.inner.dequeue_task_context(cid);
        let ghost s1 = self.inner;
        proof {
            s0.lemma_dequeue_inv(s1, cid);
            assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
        }
        // [port, T2-3b, T3] the context's fields taken apart (the verifier moves no field out of a struct piecemeal)
        let TaskContext { lock, cb, pr: tctx_pr, woken_up_resumable_lock_requests, toks, .. } = tctx;
        proof { Self::lemma_dequeued_kept(s0, s1, cid); }
        let ghost pr_in = pr;

        let mut do_wake_up = !woken_up_resumable_lock_requests.is_empty();
        // If pipelined pessimistic lock or async apply prewrite takes effect, it's not
        // guaranteed that the proposed or committed callback is surely invoked, which
        // takes and invokes `tctx.cb(tctx.pr)`.
        if let Some(cb) = cb {
            let pr = match result {
                // [port, T2-3b, T3] `pr.or(tctx.pr).unwrap()` as a match
                Ok(()) => match pr { Some(p) => p, None => tctx_pr.unwrap() },
                Err(e) => {
                    if !Self::is_undetermined_error(&e) {
                        do_wake_up = false;
                    } else {
                        // [port, T2-3b, T3] `panic!("undetermined error: ..")` as the unreachable helper
                        panic_undetermined();
                    }
                    ProcessResult::Failed {
                        err: StorageError::from(e),
                    }
                }
            };
            let ghost chained = pr is NextCommand;
            if let ProcessResult::NextCommand { cmd } = pr {
                SCHED_STAGE_COUNTER_VEC.get(tag).next_cmd.inc();
                let task = Task::force_create(self.inner.gen_id(), cmd);
                proof { Self::lemma_fresh_cid(s1, cid, lock, task.spec_cid()); }
                self.schedule_command(task, cb, None, Ghost(cid), Ghost(lock));
                proof {
                    TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s1, self.inner);
                    TxnSchedulerInner::<L>::lemma_exec_kept_nonexec(s1, self.inner, task.spec_cid(), cid);
                    TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.inner, cid);
                    // a chained command came from the reply given or the context's
                    assert((pr_in is Some && pr_in.unwrap() is NextCommand) || (c0.pr is Some && c0.pr.unwrap() is NextCommand));
                }
            } else {
                GLOBAL_TRACKERS.with_tracker(sched_details.tracker, |tracker: &mut Tracker| {
                    let now = Instant::now();
                    // [port, T2-3b, T3] the `Duration` chain as one nanosecond call; the sum saturating (metrics)
                    tracker.metrics.scheduler_process_nanos = now
                        .saturating_nanos_since(sched_details.start_instant)
                        .saturating_sub(sched_details.async_snapshot_nanos);
                    tracker.metrics.scheduler_throttle_nanos =
                        sched_details.flow_control_nanos.saturating_add(sched_details.quota_limit_delay_nanos);
                });
                cb.execute(pr);
            }
        } else {
            // [port, T2-3b, T3] `assert!(pipelined || async_apply_prewrite)` as the unreachable helper
            unreachable_cb_taken();
        }

        self.on_acquired_locks_finished(request_source, metadata, new_acquired_locks);

        if do_wake_up {
            // [port, T2-3b, T3] the pessimistic wake-up (a chained lock-wait command scheduled under `cid`'s latches),
            // as one call: unreachable under the gate (the list is empty)
            self.wake_pessimistic_port(lock, cid, toks, woken_up_resumable_lock_requests);
        } else {
            if !woken_up_resumable_lock_requests.is_empty() {
                self.put_back_lock_wait_entries(woken_up_resumable_lock_requests);
            }
            let ghost s2 = self.inner;
            proof { Self::lemma_release_ready(s0, s1, s2, cid, lock); }
            self.release_latches(lock, cid, None, toks);
            proof {
                TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s2, self.inner);
                TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s2, self.inner, cid);
                if (pr_in is Some ==> !(pr_in.unwrap() is NextCommand)) && (c0.pr is Some ==> !(c0.pr.unwrap() is NextCommand)) {
                    assert(TxnSchedulerInner::<L>::cmds_kept(s1, s2));
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, s2);
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s2, self.inner);
                }
            }
        }
    }

    /// [port, T2-3b, T9-stub] the pessimistic wake-up branch of `on_write_finished`, verbatim: unreachable under the gate
    /// (`woken_up_resumable_lock_requests` is empty, the invariant's `ctx_ok`)
    #[verifier::external_body]
    fn wake_pessimistic_port(&mut self, lock: Lock, cid: u64, toks: Tracked<Toks>, woken_up_resumable_lock_requests: SVec<Box<LockWaitEntry>>)
        requires false,
    {
        let next_cid = self.inner.gen_id();
        let mut next_latches =
            Self::gen_latches_for_lock_wait_entries(woken_up_resumable_lock_requests.iter());

        self.release_latches(lock, cid, Some((next_cid, &next_latches)), toks);

        next_latches.force_assume_acquired();
        self.schedule_awakened_pessimistic_locks(
            Some(next_cid),
            Some(next_latches),
            woken_up_resumable_lock_requests,
        );
    }

    // Return true if raftstore returns error and the underlying write status could
    // not be decided.
    /// [T2-3b] The engine's error kind, read off the opaque error (`undetermined`: the host contract's name for it).
    #[verifier::external_body] // [port, T2-3b, T9-call] a match on the engine's error kind (an opaque type)
    fn is_undetermined_error(e: &crate::ports::tikv::storage::kv::Error) -> (r: bool)
        ensures r == undetermined(*e),
    {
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
    /// [T2-3b] The contract: the task's command is executing (slotted, its task taken, not in the pool); if its deadline
    /// passed it is finished with the error and gone, otherwise nothing changed.
    #[inline]
    pub(crate) fn check_task_deadline_exceeded(
        &mut self,
        task: &Task,
        sched_details: Option<&SchedulerDetails>,
    ) -> (r: bool)
        requires
            old(self).inner.sched_inv(), task.has_cmd(), old(self).inner.slotted(task.spec_cid()),
            old(self).inner.ctx_of(task.spec_cid()).task is None,
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != task.spec_cid(),
        ensures
            self.inner.sched_inv(),
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            r ==> !self.inner.slotted(task.spec_cid()) && self.inner.ctx_count() < old(self).inner.ctx_count(),
            !r ==> *self == *old(self),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, task.spec_cid()),
    {
        if let Err(e) = task.cmd().deadline().check() {
            proof {
                lemma_slots_num();
                let c0 = self.inner.ctx_of(task.spec_cid());
                assert(self.inner.ctx_ok(task.spec_cid(), c0));
            }
            self.finish_with_err(task.cid(), StorageError::from(e), sched_details); // [port, T2-3b, T3] the conversion at the caller
            true
        } else {
            proof {
                assert(self.inner.sched_worker_pool.ready@.take(self.inner.sched_worker_pool.ready@.len() as int) =~= self.inner.sched_worker_pool.ready@);
            }
            false
        }
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    pub fn get_txn_status_cache(&self) -> Arc<TxnStatusCache> {
        self.inner.txn_status_cache.clone()
    }
}
/// [port, T2-3b, T9-stub] the pessimistic-lock bookkeeping after a write (an `async` block inside: outside `verus!`):
/// with no lock acquired it returns at once, the scheduler untouched (its first line; the gate admits no other call)
pub assume_specification<E: Engine, L: LockManager>[ TxnScheduler::<E, L>::on_acquired_locks_finished ](
    s: &mut TxnScheduler<E, L>, request_source: &str, metadata: TaskMetadata<'_>, new_acquired_locks: Vec<kvrpcpb::LockInfo>)
    requires new_acquired_locks@.len() == 0,
    ensures *s == *old(s);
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

}

verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


#[derive(Debug)]
pub(crate) struct SchedulerDetails {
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
    #[verifier::external_body] // [port, T2-3b, T9-ctor] `Default::default()` of the statistics, the clock
    pub(crate) fn new(tracker: TrackerToken) -> Self {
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
    // [port, T2-3b, T3] the pool as the field path (`get_sched_pool` returns `&mut`, which the verifier does not take)
    fn execute(&mut self, task: Task)
        ensures
            self.inner == (TxnSchedulerInner { sched_worker_pool: self.inner.sched_worker_pool, ..old(self).inner }),
            self.inner.sched_worker_pool.ready@ == old(self).inner.sched_worker_pool.ready@.push(task),
            self.inner.sched_worker_pool.parked == old(self).inner.sched_worker_pool.parked,
    {
        self.inner.sched_worker_pool.enqueue(task);
    }

    /// [port, T2-3, T9-ctor] the scheduler over given latches, lock manager, concurrency manager and status cache;
    /// the other fields hold the shims' values (the paths that read them are the host's). [T2-3b] The interface says
    /// what the proofs read: the given latches, the allocator at zero, the slots empty, the pool empty
    /// (`lemma_new_inv`: the invariant holds when the latches are well formed with empty queues).
    #[verifier::external_body] // [port, T2-3b, T9-ctor] the shims' constructors (atomics, mutexes) are outside the verifier's view
    pub(crate) fn new_for_port(latches: Latches, lock_mgr: L, concurrency_manager: ConcurrencyManager, txn_status_cache: Arc<TxnStatusCache>) -> (r: Self) // [port, T2-3b, T9-vis] crate-visible: the drivers are in-crate
        ensures
            r.inner.latches == latches, r.inner.id_alloc == 0,
            r.inner.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] r.inner.task_slots@[s]@) == Map::<u64, TaskContext>::empty(),
            r.inner.sched_worker_pool.ready@.len() == 0, r.inner.sched_worker_pool.parked@.len() == 0,
    {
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
    // [port, T2-3b, T3] the pool as the field path (`get_sched_pool` returns `&mut`, which the verifier does not take)
    pub(crate) fn next_ready(&mut self) -> (r: Option<Task>) // [port, T2-3b, T9-hook] crate-visible: the drivers are in-crate
        requires old(self).inner.sched_inv(),
        ensures
            self.inner == (TxnSchedulerInner { sched_worker_pool: self.inner.sched_worker_pool, ..old(self).inner }),
            self.inner.sched_worker_pool.parked == old(self).inner.sched_worker_pool.parked,
            old(self).inner.sched_worker_pool.ready@.len() == 0 ==> r is None && self.inner.sched_worker_pool.ready@ == old(self).inner.sched_worker_pool.ready@,
            old(self).inner.sched_worker_pool.ready@.len() > 0 ==> r == Some(old(self).inner.sched_worker_pool.ready@[0])
                && self.inner.sched_worker_pool.ready@ == old(self).inner.sched_worker_pool.ready@.drop_first(),
            // [T2-3c] the invariant holds; the task taken is a live command's (slotted, its task taken, all latches
            // held, the command present) and no longer pooled; the other live commands are kept
            self.inner.sched_inv(),
            r is Some ==> old(self).inner.cmd_of(r.unwrap().spec_cid()) == Some(r.unwrap().spec_cmd()) && !self.inner.pooled(r.unwrap().spec_cid()),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
    {
        let ghost s0 = self.inner;
        let r = self.inner.sched_worker_pool.next_ready();
        proof {
            lemma_slots_num();
            let p0 = s0.sched_worker_pool.ready@;
            let p1 = self.inner.sched_worker_pool.ready@;
            if p0.len() > 0 {
                assert forall|i: int| 0 <= i < p1.len() implies p1[i] == p0[i + 1] by {}
                let c = p0[0].spec_cid();
                s0.lemma_pool_task(c, 0);
                if self.inner.pooled(c) {
                    let i = choose|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).spec_cid() == c;
                    assert(p0[i + 1].spec_cid() == p0[0].spec_cid());
                }
            }
            assert forall|c: u64| (#[trigger] self.inner.cmd_of(c)) is Some implies s0.cmd_of(c) == self.inner.cmd_of(c) by {
                if !(self.inner.slotted(c) && self.inner.ctx_of(c).task is Some) {
                    let i = choose|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).spec_cid() == c;
                    assert(p1[i] == p0[i + 1]);
                    s0.lemma_pool_task(c, i + 1);
                    self.inner.lemma_pool_task(c, i);
                }
            }
        }
        r
    }

    /// [T2-3c] The host reads, from an executing command's tokens, the store's current slices of its hashes
    /// (`Engine::agree`): what carries an in-flight command's snapshot to the view at its effect.
    pub(crate) fn agree_hook(&self, e: &E, cid: u64)
        requires self.inner.sched_inv(), self.inner.slotted(cid), self.inner.latches.tok_id@ == e.toks_id(),
        ensures forall|h: u64| self.inner.ctx_of(cid).toks@@.dom().contains(h) ==> #[trigger] self.inner.ctx_of(cid).toks@@[h] == slice_of(e.view(), h),
    {
        proof { lemma_slots_num(); assert(self.inner.ctx_ok(cid, self.inner.ctx_of(cid))); }
        let idx = id_index(cid);
        let slot = &self.inner.task_slots[idx];
        // [port, T2-3c, T3] `get(&cid).unwrap()` as a match
        match slot.get(&cid) {
            Some(tctx) => { e.agree(Tracked(tctx.toks.borrow())); }
            None => { unreachable_no_ctx(); }
        }
    }

    /// [T2-3c] The executing path owns the context after its snapshot (upstream `process_write`, the `try_own` after
    /// the snapshot arrives: false when the deadline event owned it first, and the command is finished with
    /// `DeadlineExceeded`). Only `owned` changes; an owned context keeps its callback.
    pub(crate) fn try_own_hook(&mut self, cid: u64) -> (r: bool)
        requires
            old(self).inner.sched_inv(), old(self).inner.slotted(cid),
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
        ensures
            self.inner.sched_inv(),
            r == !old(self).inner.ctx_of(cid).owned,
            self.inner == (TxnSchedulerInner { task_slots: self.inner.task_slots, ..old(self).inner }),
            forall|c: u64| #[trigger] self.inner.slotted(c) == old(self).inner.slotted(c),
            forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) ==> self.inner.ctx_of(c) == old(self).inner.ctx_of(c),
            self.inner.ctx_of(cid) == (TaskContext { owned: true, ..old(self).inner.ctx_of(cid) }),
            r ==> self.inner.ctx_of(cid).cb is Some,
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner), TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
    {
        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.inner.task_slots, idx);
        let mut tctx = slot.remove(&cid).unwrap();
        let r = tctx.try_own();
        let ghost c1 = tctx;
        slot.insert(cid, tctx);
        put_map(&mut self.inner.task_slots, idx, slot);
        proof {
            assert(self.inner.ctx_of(cid) == c1);
            assert(self.inner.task_slots@[idx as int]@.dom() =~= s0.task_slots@[idx as int]@.dom().insert(cid));
            assert(self.inner.ctx_ok(cid, c1));
            s0.lemma_inv_mod_of_inv(cid, c1.lock);
            s0.lemma_inv_mod_after_ctx(self.inner, cid, cid, c1.lock);
            self.inner.lemma_inv_of_mod_slotted(cid);
            assert forall|c: u64| #[trigger] self.inner.slotted(c) == s0.slotted(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) implies self.inner.ctx_of(c) == s0.ctx_of(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
            assert(self.inner.cmd_of(cid) == s0.cmd_of(cid));
        }
        r
    }

    /// [T2-3c] The write-effect event of an executing command, under its latches: `Engine::write_held` with the
    /// context's tokens, which come back valued at the new view. Only the tokens' values change in the scheduler.
    pub(crate) fn effect_hook(&mut self, e: &mut E, cid: u64, batch: WriteData, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>) -> (r: Ghost<Receipt>)
        requires
            old(self).inner.sched_inv(), old(self).inner.slotted(cid), old(self).inner.ctx_of(cid).task is None,
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
            old(self).inner.latches.tok_id@ == old(e).toks_id(),
            batch_held(batch.modifies@, old(self).inner.ctx_of(cid).toks@@.dom()),
            extends(old(e).log(), log2@),
            store_inv(old(e).cfg(), old(e).id(), log2@, view_after(old(e).view(), batch.modifies@)),
            store_composed(old(e).cfg(), log2@, old(e).env(), sched2@),
        ensures
            self.inner.sched_inv(),
            e.log() == log2@, e.view() == view_after(old(e).view(), batch.modifies@),
            e.cfg() == old(e).cfg(), e.id() == old(e).id(), e.env() == old(e).env(), e.sched() == sched2@, e.toks_id() == old(e).toks_id(),
            r@.log == log2@, r@.view == e.view(),
            self.inner == (TxnSchedulerInner { task_slots: self.inner.task_slots, ..old(self).inner }),
            forall|c: u64| #[trigger] self.inner.slotted(c) == old(self).inner.slotted(c),
            forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) ==> self.inner.ctx_of(c) == old(self).inner.ctx_of(c),
            self.inner.ctx_of(cid) == (TaskContext { toks: self.inner.ctx_of(cid).toks, ..old(self).inner.ctx_of(cid) }),
            self.inner.ctx_of(cid).toks@@.dom() == old(self).inner.ctx_of(cid).toks@@.dom(),
            forall|h: u64| self.inner.ctx_of(cid).toks@@.dom().contains(h) ==> #[trigger] self.inner.ctx_of(cid).toks@@[h] == slice_of(e.view(), h),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner), TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
    {
        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.inner.task_slots, idx);
        let mut tctx = slot.remove(&cid).unwrap();
        let r = e.write_held(batch, log2, sched2, Tracked(tctx.toks.borrow_mut()));
        let ghost c1 = tctx;
        slot.insert(cid, tctx);
        put_map(&mut self.inner.task_slots, idx, slot);
        proof {
            assert(self.inner.ctx_of(cid) == c1);
            assert(self.inner.task_slots@[idx as int]@.dom() =~= s0.task_slots@[idx as int]@.dom().insert(cid));
            assert(self.inner.latches.holds(c1.toks@, c1.lock));
            assert(self.inner.ctx_ok(cid, c1));
            s0.lemma_inv_mod_of_inv(cid, c1.lock);
            s0.lemma_inv_mod_after_ctx(self.inner, cid, cid, c1.lock);
            self.inner.lemma_inv_of_mod_slotted(cid);
            assert forall|c: u64| #[trigger] self.inner.slotted(c) == s0.slotted(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) implies self.inner.ctx_of(c) == s0.ctx_of(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
            assert(!self.inner.pooled(cid));
            assert(self.inner.cmd_of(cid) is None);
        }
        r
    }

    /// [port, T2-3b, T9-hook] the host's deadline event for a parked command (upstream: the spawned wait of
    /// `fail_fast_or_check_deadline` firing): the command's callback is taken and answered `DeadlineExceeded`; the
    /// command stays queued and finishes with the same error when woken (`acquire_lock_on_wakeup`)
    /// [T2-3b] The contract: the invariant holds afterwards; the slots' keys, the latches, the allocator and the pool
    /// are as they were (only `cid`'s context, if any, is marked owned with its callback taken).
    pub(crate) fn host_deadline_exceeded(&mut self, cid: u64)
        requires old(self).inner.sched_inv(),
        ensures
            self.inner.sched_inv(),
            self.inner.ctx_count() == old(self).inner.ctx_count(),
            forall|c: u64| #[trigger] self.inner.slotted(c) == old(self).inner.slotted(c),
            self.inner == (TxnSchedulerInner { task_slots: self.inner.task_slots, ..old(self).inner }),
            // [T2-3c] every context's task, lock and tokens as they were (only `cid`'s `owned` / `cb`)
            forall|c: u64| #[trigger] self.inner.slotted(c) ==> self.inner.ctx_of(c).task == old(self).inner.ctx_of(c).task
                && self.inner.ctx_of(c).lock == old(self).inner.ctx_of(c).lock && self.inner.ctx_of(c).toks == old(self).inner.ctx_of(c).toks,
            // an owned context (the executing path's) keeps its callback; the others are untouched
            forall|c: u64| #[trigger] self.inner.slotted(c) && old(self).inner.ctx_of(c).owned ==> self.inner.ctx_of(c) == old(self).inner.ctx_of(c),
            forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) ==> self.inner.ctx_of(c) == old(self).inner.ctx_of(c),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
    {
        let ghost s0 = self.inner;
        proof { lemma_slots_num(); }
        let cb = self.inner.try_own_and_take_cb(cid);
        proof {
            let idx = id_index_spec(cid);
            assert forall|c: u64| #[trigger] self.inner.slotted(c) implies self.inner.ctx_of(c).task == s0.ctx_of(c).task
                && self.inner.ctx_of(c).lock == s0.ctx_of(c).lock && self.inner.ctx_of(c).toks == s0.ctx_of(c).toks by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
                else if c != cid { assert(self.inner.task_slots@[idx]@[c] == s0.task_slots@[idx]@[c]); }
            }
            assert forall|c: u64| (#[trigger] self.inner.cmd_of(c)) is Some implies s0.cmd_of(c) == self.inner.cmd_of(c) by {}
            assert forall|c: u64| #[trigger] self.inner.slotted(c) == s0.slotted(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] self.inner.task_slots@[s]@.contains_key(c) implies
                s == id_index_spec(c) && self.inner.ctx_ok(c, self.inner.task_slots@[s]@[c]) && c <= self.inner.id_alloc by {
                if s != idx { assert(self.inner.task_slots@[s] == s0.task_slots@[s]); }
                assert(s0.task_slots@[s]@.contains_key(c));
                assert(s0.ctx_ok(c, s0.task_slots@[s]@[c]));
                if s == idx && c == cid {
                    // owned now, the callback possibly taken: `ctx_ok` reads the lock, the tokens, the task and the list
                    assert(self.inner.ctx_of(cid).lock == s0.ctx_of(cid).lock);
                } else {
                    assert(self.inner.task_slots@[s]@[c] == s0.task_slots@[s]@[c]);
                }
            }
            assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] self.inner.task_slots@[s]@).dom().finite() by {
                if s != idx { assert(self.inner.task_slots@[s] == s0.task_slots@[s]); }
            }
            assert forall|i: int| 0 <= i < self.inner.sched_worker_pool.ready@.len() implies {
                let c = (#[trigger] self.inner.sched_worker_pool.ready@[i]).spec_cid();
                &&& self.inner.slotted(c)
                &&& self.inner.ctx_of(c).task is None
                &&& self.inner.ctx_of(c).lock.owned_count == self.inner.ctx_of(c).lock.hashes().len()
                &&& self.inner.sched_worker_pool.ready@[i].has_cmd()
                &&& cmd_covers(self.inner.sched_worker_pool.ready@[i].spec_cmd(), self.inner.ctx_of(c).lock)
            } by {
                let c = self.inner.sched_worker_pool.ready@[i].spec_cid();
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
                if c == cid { assert(self.inner.ctx_of(cid).lock == s0.ctx_of(cid).lock && self.inner.ctx_of(cid).task == s0.ctx_of(cid).task); }
                else { assert(self.inner.ctx_of(c) == s0.ctx_of(c)); }
            }
            assert forall|h: u64, c: u64| #[trigger] self.inner.latches.queued(h, c) implies self.inner.slotted(c) && self.inner.ctx_of(c).lock.hashes().contains(h) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
                if c == cid { assert(self.inner.ctx_of(cid).lock == s0.ctx_of(cid).lock); }
                else { assert(self.inner.ctx_of(c) == s0.ctx_of(c)); }
            }
            TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, self.inner.task_slots@, TASKS_SLOTS_NUM as int);
        }
        if let Some(cb) = cb {
            cb.execute(ProcessResult::Failed {
                err: StorageError::from(StorageErrorInner::DeadlineExceeded), // [port, T2-3b, T3] `.into()` as `from`
            })
        }
    }

    /// [T2-3b] A fresh scheduler satisfies the invariant: no context, no queue entry, nothing collected.
    pub(crate) proof fn lemma_new_inv(self)
        requires
            self.inner.latches.wf(),
            forall|h: u64| #[trigger] self.inner.latches.queue(h) == Seq::<(u64, u64)>::empty(),
            self.inner.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] self.inner.task_slots@[s]@) == Map::<u64, TaskContext>::empty(),
            self.inner.sched_worker_pool.ready@.len() == 0,
        ensures self.inner.sched_inv(), self.inner.ctx_count() == 0,
    {
        lemma_slots_num();
        assert forall|h: u64, c: u64| !(#[trigger] self.inner.latches.queued(h, c)) by {
            assert(self.inner.latches.queue(h) == Seq::<(u64, u64)>::empty());
        }
        TxnSchedulerInner::<L>::lemma_count_empty(self.inner.task_slots@, TASKS_SLOTS_NUM as int);
    }
}
} // verus!


// [port, T2-3b, T9-syntax] the derived `Clone` of `TxnScheduler` (the shared handle's) is not carried: the sync parts run
// through `&mut self`, and the two `self.clone()` sites (the spawned replies) are the host's hooks / run inline

// [T2-3c] The host's atomic steps over the verified scheduler (`storage/txn/scheduler.rs`) and the store contract
// (`store.rs`), under any schedule. A `Host` holds the engine, the scheduler and the commands the host has taken
// out of the pool with their snapshots (`InFlight`). Its steps are the host's events (roadmap §5 T2-3,
// `host-contract.md` §3): a command arrives (`arrive`: scheduled, its latches acquired or the command parked), the
// host runs the next ready task (`run_next`: the deadline check, the snapshot, the ownership — in flight from then
// on), a command in flight takes effect (`effect`: its certificate computed at its snapshot, carried to the current
// view by its tokens, the write under its latches, the finish with its wake-ups), the deadline event of a parked
// command fires (`deadline`). `host_inv` is kept by every step: the store's `run_ok` (its run a behaviour of the
// spec, `theorem_host`), the scheduler's `sched_inv`, and the facts the in-flight commands rest on. Any sequence of
// steps — any schedule — keeps it: the theorem over interleaved executions is the conjunction of the four steps'
// contracts, each requiring and ensuring `host_inv` (the harness's scenario H drives one such schedule).
//
// This cut takes commit commands (the other kinds' readiness frames are not in `segments.rs` yet) with distinct
// commit timestamps among the live commands (a duplicate commit in flight is `drive_duplicate_in_flight`'s case,
// not this driver's).

verus! {

/// A command the host took out of the pool and snapshotted: executing until its effect. Its snapshot is held beside
/// it in `Host::snaps` (the same index): a `Vec` of a generic struct inside `Host` makes Verus panic
/// (vir/context.rs:233), a `Vec<S>` does not.
pub struct InFlight {
    pub cid: u64,
    pub tracker: TrackerToken,
    pub tag: CommandKind,
    pub metadata: TaskMetadata<'static>,
    pub commit: Commit,
    /// The snapshot's view (what the certificate is computed at).
    pub v: Ghost<MvccView>,
}

/// The commands in flight (a non-generic wrapper: a `Vec` of a local struct directly inside the generic `Host` makes
/// Verus panic, vir/context.rs:233; `Latches { slots: Vec<Latch> }` is the working shape).
pub struct InFlights {
    pub entries: Vec<InFlight>,
}

/// The host: the engine, the scheduler, the commands in flight with their snapshots. (An `impl` whose generics
/// carry an associated-type equality bound, `E: Engine<Snap = S>`, makes Verus panic, vir/context.rs:233: the
/// snapshot type is `E::Snap` throughout.)
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(L)]
pub struct Host<E: Engine, L: LockManager> {
    pub e: E,
    pub sched: TxnScheduler<E, L>,
    pub inflight: InFlights,
    pub snaps: Vec<E::Snap>,
}

impl<E: Engine, L: LockManager> Host<E, L> {
    /// `c` is in flight.
    pub(crate) open spec fn executing(&self, c: u64) -> bool {
        exists|i: int| 0 <= i < self.inflight.entries@.len() && (#[trigger] self.inflight.entries@[i]).cid == c
    }
    pub(crate) open spec fn inflight_idx(&self, c: u64) -> int {
        choose|i: int| 0 <= i < self.inflight.entries@.len() && (#[trigger] self.inflight.entries@[i]).cid == c
    }
    /// The live command of a cid: in flight (the host holds it) or the scheduler's (queued, parked or pooled).
    pub(crate) open spec fn live(&self, c: u64) -> Option<Commit> {
        if self.executing(c) { Some(self.inflight.entries@[self.inflight_idx(c)].commit) }
        else if self.sched.inner.cmd_of(c) is Some { commit_of(self.sched.inner.cmd_of(c).unwrap()) }
        else { None }
    }
    /// What an in-flight command rests on: its context is slotted with its task taken, not pooled, owned by the
    /// executing path with its callback; its snapshot's view is well formed; its lock covers its keys; its tokens
    /// read its snapshot's slices.
    pub(crate) open spec fn inflight_ok(&self, i: int) -> bool {
        let s = self.sched.inner;
        let f = self.inflight.entries@[i];
        &&& s.slotted(f.cid) && s.ctx_of(f.cid).task is None && !s.pooled(f.cid)
        &&& s.ctx_of(f.cid).owned && s.ctx_of(f.cid).cb is Some
        &&& self.snaps@[i].mvcc_view() == f.v@ && view_ok(f.v@)
        &&& keys_covered(f.commit.keys@, s.ctx_of(f.cid).lock.hashes())
        &&& forall|h: u64| s.ctx_of(f.cid).toks@@.dom().contains(h) ==> #[trigger] s.ctx_of(f.cid).toks@@[h] == slice_of(f.v@, h)
    }
    /// The host's invariant.
    pub(crate) open spec fn host_inv(&self) -> bool {
        let s = self.sched.inner;
        &&& run_ok(&self.e)
        &&& s.sched_inv()
        &&& s.latches.tok_id@ == self.e.toks_id()
        &&& s.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64
        &&& forall|c: u64| (#[trigger] s.cmd_of(c)) is Some ==> commit_of(s.cmd_of(c).unwrap()) is Some
        &&& self.snaps@.len() == self.inflight.entries@.len()
        &&& forall|i: int| 0 <= i < self.inflight.entries@.len() ==> #[trigger] self.inflight_ok(i)
        &&& forall|i: int, i2: int| 0 <= i < self.inflight.entries@.len() && 0 <= i2 < self.inflight.entries@.len() && i != i2 ==>
            (#[trigger] self.inflight.entries@[i]).cid != (#[trigger] self.inflight.entries@[i2]).cid
        // every live command is ready at the current store with its evidence
        &&& forall|c: u64| (#[trigger] self.live(c)) is Some ==>
            commit_ready(self.e.cfg(), 0, self.e.log(), self.live(c).unwrap()) && commit_evidence(self.e.cfg(), self.e.log(), self.e.env(), self.live(c).unwrap())
        // the live commands' commit timestamps are distinct
        &&& forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] self.live(c1)) is Some && (#[trigger] self.live(c2)) is Some ==>
            self.live(c1).unwrap().commit_ts != self.live(c2).unwrap().commit_ts
    }

    /// The host over a store with the invariant: the latches hold the store's fresh token map; nothing is live.
    pub(crate) fn new(e: E, latch_size: usize, lock_mgr: L, concurrency_manager: ConcurrencyManager, txn_status_cache: Arc<TxnStatusCache>) -> (r: Host<E, L>)
        requires run_ok(&e), latch_size > 0,
        ensures r.host_inv(), r.e.cfg() == e.cfg(), r.e.log() == e.log(), r.e.env() == e.env(), r.e.view() == e.view(),
    {
        let mut e1 = e;
        let toks = e1.fresh_tokens();
        let latches = Latches::new(latch_size, toks);
        let sched = TxnScheduler::<E, L>::new_for_port(latches, lock_mgr, concurrency_manager, txn_status_cache);
        let h = Host { e: e1, sched, inflight: InFlights { entries: Vec::new() }, snaps: Vec::new() };
        proof {
            h.sched.lemma_new_inv();
            assert forall|c: u64| !(#[trigger] h.sched.inner.pooled(c)) by {}
            assert forall|c: u64| !(#[trigger] h.sched.inner.slotted(c)) by {
                lemma_slots_num();
            }
            assert forall|c: u64| !((#[trigger] h.live(c)) is Some) by {}
        }
        h
    }

    /// A commit request arrives: ready at the store with its evidence, its commit timestamp fresh among the live
    /// commands. It is scheduled: its latches acquired and the task pooled, or the command parked.
    pub(crate) fn arrive(&mut self, c: Commit, cb: StorageCallback)
        requires
            old(self).host_inv(),
            commit_ready(old(self).e.cfg(), 0, old(self).e.log(), c), commit_evidence(old(self).e.cfg(), old(self).e.log(), old(self).e.env(), c),
            forall|c2: u64| (#[trigger] old(self).live(c2)) is Some ==> old(self).live(c2).unwrap().commit_ts != c.commit_ts,
            old(self).sched.inner.id_alloc + 2 < 0xFFFF_FFFF_FFFF_FFFFu64,
        ensures self.host_inv(), self.e == old(self).e, self.inflight.entries@ == old(self).inflight.entries@, self.snaps@ == old(self).snaps@,
    {
        let ghost h0 = *self;
        let ghost s0 = self.sched.inner;
        let ghost cg = c;
        proof { lemma_slots_num(); }
        let cid = self.sched.inner.gen_id();
        let ghost s1 = self.sched.inner;
        let task = Task::force_create(cid, Command::Commit(c));
        let ghost g: u64 = (cid + 1) as u64;
        let ghost glock: crate::ports::tikv::storage::txn::Lock = arbitrary();
        proof {
            // the allocator moved: the slots and the pool as they were
            assert(s1.slots_ok());
            assert(s1.sched_inv());
            // `cid` is fresh: unslotted (every slotted cid is at most the old allocator), queued nowhere
            if s1.slotted(cid) { assert(s0.slotted(cid)); assert(cid <= s0.id_alloc); }
            assert forall|h: u64| !s1.latches.queued(h, cid) by { if s1.latches.queued(h, cid) { assert(s1.slotted(cid)); } }
            s1.lemma_inv_mod_of_inv(g, glock);
        }
        self.sched.schedule_command(task, SchedulerTaskCallback::NormalRequestCallback(cb), None, Ghost(g), Ghost(glock));
        let ghost s2 = self.sched.inner;
        proof {
            // `g` (one above `cid`) is queued nowhere: the invariant proper
            assert forall|h: u64| !s2.latches.queued(h, g) by {
                if s2.latches.queued(h, g) { assert(s1.latches.queued(h, g)); assert(s1.slotted(g)); assert(g <= s1.id_alloc); }
            }
            s2.lemma_inv_of_mod_unqueued(g, glock);
            // the live commands: the others as they were (or gone), `cid`'s the commit
            assert(s2.cmd_of(cid) == Some(Command::Commit(cg)));
            assert forall|c2: u64| c2 != cid implies s1.cmd_of(c2) == s0.cmd_of(c2) by {}
            assert forall|c2: u64| c2 != cid && (#[trigger] self.live(c2)) is Some implies self.live(c2) == h0.live(c2) by {
                assert(self.executing(c2) == h0.executing(c2));
                if self.executing(c2) { assert(self.inflight_idx(c2) == h0.inflight_idx(c2)); }
                else { assert(s1.cmd_of(c2) == s2.cmd_of(c2)); }
            }
            assert(!self.executing(cid)) by {
                if self.executing(cid) {
                    let i = self.inflight_idx(cid);
                    assert(h0.inflight_ok(i));
                    assert(s0.slotted(cid));
                }
            }
            assert(self.live(cid) == Some(cg));
            // the in-flight entries: untouched (a fresh cid's step keeps every executing context)
            assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight_ok(i) by {
                let f = self.inflight.entries@[i];
                assert(h0.inflight_ok(i));
                assert(f.cid != cid);
                assert(s2.ctx_of(f.cid) == s0.ctx_of(f.cid));
                if s2.pooled(f.cid) { assert(s2.cmd_of(f.cid) is Some); assert(s1.cmd_of(f.cid) is Some); }
            }
        }
    }

    /// The host runs the next ready task: the deadline check, the snapshot, the ownership of the context; the
    /// command is in flight from then on (or finished with `DeadlineExceeded`).
    #[verifier::rlimit(80)] // [T2-3c] the host's invariant is wide (the four facts per in-flight entry)
    pub(crate) fn run_next(&mut self)
        requires old(self).host_inv(),
        ensures self.host_inv(), self.e == old(self).e,
    {
        let ghost h0 = *self;
        let ghost s0 = self.sched.inner;
        proof { lemma_slots_num(); }
        let r = self.sched.next_ready();
        let ghost s1 = self.sched.inner;
        match r {
            None => {
                proof {
                    // the pool is as it was (its queues' views): the slots, the live commands and the in-flight entries too
                    assert forall|c: u64| #[trigger] s1.cmd_of(c) == s0.cmd_of(c) by {
                        assert(s1.pooled(c) == s0.pooled(c));
                        if s1.pooled(c) { assert(s1.pool_task(c) == s0.pool_task(c)); }
                    }
                    assert forall|c: u64| #[trigger] self.live(c) == h0.live(c) by {
                        assert(self.executing(c) == h0.executing(c));
                        if self.executing(c) { assert(self.inflight_idx(c) == h0.inflight_idx(c)); }
                    }
                    assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight_ok(i) by {
                        let f = self.inflight.entries@[i];
                        assert(h0.inflight_ok(i));
                        assert(s1.pooled(f.cid) == s0.pooled(f.cid));
                    }
                    // the invariant, conjunct by conjunct
                    assert(run_ok(&self.e));
                    assert(self.sched.inner.sched_inv());
                    assert(self.sched.inner.latches.tok_id@ == self.e.toks_id());
                    assert(self.sched.inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64);
                    assert(forall|c: u64| (#[trigger] self.sched.inner.cmd_of(c)) is Some ==> commit_of(self.sched.inner.cmd_of(c).unwrap()) is Some);
                    assert(self.snaps@.len() == self.inflight.entries@.len());
                    assert(forall|i: int| 0 <= i < self.inflight.entries@.len() ==> #[trigger] self.inflight_ok(i));
                    assert(forall|c: u64| (#[trigger] self.live(c)) is Some ==>
                        commit_ready(self.e.cfg(), 0, self.e.log(), self.live(c).unwrap()) && commit_evidence(self.e.cfg(), self.e.log(), self.e.env(), self.live(c).unwrap()));
                    assert(forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] self.live(c1)) is Some && (#[trigger] self.live(c2)) is Some ==>
                        self.live(c1).unwrap().commit_ts != self.live(c2).unwrap().commit_ts);
                    assert(self.host_inv());
                }
            }
            Some(task) => {
                let cid = task.cid();
                let ghost tg = task;
                proof {
                    assert(s0.sched_worker_pool.ready@[0] == task);
                    assert(s0.slotted(cid) && s0.ctx_of(cid).task is None && s0.ctx_of(cid).lock.owned_count == s0.ctx_of(cid).lock.hashes().len());
                    assert(task.has_cmd() && cmd_covers(task.spec_cmd(), s0.ctx_of(cid).lock));
                    assert(s0.cmd_of(cid) == Some(task.spec_cmd()));
                    assert(commit_of(task.spec_cmd()) is Some);
                    assert(keys_covered(commit_of(task.spec_cmd()).unwrap().keys@, s0.ctx_of(cid).lock.hashes()));
                    assert(!self.executing(cid)) by {
                        if self.executing(cid) { let i = self.inflight_idx(cid); assert(h0.inflight_ok(i)); }
                    }
                    assert(h0.live(cid) == commit_of(task.spec_cmd()));
                    Self::lemma_kept_live(h0, *self, cid);
                    // the pool pop leaves the slots: the executing contexts untouched
                    assert(TxnSchedulerInner::<L>::exec_kept(s0, s1, cid));
                }
                if self.sched.check_task_deadline_exceeded(&task, None) {
                    proof {
                        TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, self.sched.inner);
                        TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.sched.inner, cid);
                        Self::lemma_gone_live(h0, *self, cid);
                    }
                    return;
                }
                let tag = task.cmd().tag();
                let tracker = task.tracker_token();
                let metadata = TaskMetadata::from_ctx(task.cmd().resource_control_ctx());
                let cmd = task.into_cmd();
                proof { assert(commit_of(tg.spec_cmd()) is Some); }
                // [port, T2-3c] a live command is a commit (`host_inv`): the other arms are unreachable (an
                // `external_body` helper returning a `Commit` makes Verus panic, vir/context.rs:233)
                let commit = match cmd { Command::Commit(c) => c, _ => { proof { assert(false); } return; } };
                proof { assert(commit_of(tg.spec_cmd()) == Some(commit)); }
                let snap = self.e.snapshot();
                let ghost v = self.e.view();
                let owned = self.sched.try_own_hook(cid);
                let ghost s2 = self.sched.inner;
                proof {
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, s2);
                    TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, s2, cid);
                }
                if !owned {
                    // [port, T2-3c] upstream `process_write`: the deadline event owned the context first
                    proof { assert(s2.ctx_ok(cid, s2.ctx_of(cid))); }
                    self.sched.finish_with_err(cid, StorageError::from(StorageErrorInner::DeadlineExceeded), None);
                    proof {
                        TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s2, self.sched.inner);
                        TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s2, self.sched.inner, cid);
                        Self::lemma_gone_live(h0, *self, cid);
                    }
                    return;
                }
                self.sched.agree_hook(&self.e, cid);
                self.inflight.entries.push(InFlight { cid, tracker, tag, metadata, commit, v: Ghost(v) });
                self.snaps.push(snap);
                proof {
                    let n = h0.inflight.entries@.len() as int;
                    assert(self.inflight.entries@[n].cid == cid);
                    assert(self.inflight.entries@.take(n) =~= h0.inflight.entries@);
                    assert(self.snaps@.take(n) =~= h0.snaps@);
                    // the in-flight entries: the old ones untouched, the new one as the pool clause left its context
                    assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight_ok(i) by {
                        let f = self.inflight.entries@[i];
                        if i < n {
                            assert(f == h0.inflight.entries@[i]);
                            assert(self.snaps@[i] == h0.snaps@[i]);
                            assert(h0.inflight_ok(i));
                            assert(f.cid != cid);
                            assert(s2.ctx_of(f.cid) == s0.ctx_of(f.cid));
                            if s2.pooled(f.cid) { assert(s2.cmd_of(f.cid) is Some); assert(s1.cmd_of(f.cid) is Some); assert(s0.cmd_of(f.cid) is Some); }
                        } else {
                            assert(f.cid == cid);
                            assert(!s2.pooled(cid));
                        }
                    }
                    assert forall|i: int, i2: int| 0 <= i < self.inflight.entries@.len() && 0 <= i2 < self.inflight.entries@.len() && i != i2 implies
                        (#[trigger] self.inflight.entries@[i]).cid != (#[trigger] self.inflight.entries@[i2]).cid by {
                        if i == n { assert(h0.inflight_ok(i2)); assert(h0.inflight.entries@[i2].cid != cid); }
                        else if i2 == n { assert(h0.inflight_ok(i)); assert(h0.inflight.entries@[i].cid != cid); }
                    }
                    // the live commands as before: `cid`'s moved from the pool into the host's hands
                    assert forall|c: u64| (#[trigger] self.live(c)) is Some implies self.live(c) == h0.live(c) by {
                        if c == cid {
                            assert(self.executing(cid));
                            let i = self.inflight_idx(cid);
                            assert(i == n);
                            assert(self.live(cid) == Some(commit));
                        } else {
                            assert(self.executing(c) == h0.executing(c));
                            if self.executing(c) {
                                let i = self.inflight_idx(c);
                                assert(i < n);
                                assert(h0.inflight.entries@[i].cid == c);
                                assert(h0.inflight_idx(c) == i);
                            } else {
                                assert(s1.cmd_of(c) == s2.cmd_of(c));
                                assert(s0.cmd_of(c) == s1.cmd_of(c));
                            }
                        }
                    }
                    // the invariant, conjunct by conjunct
                    assert(run_ok(&self.e));
                    assert(self.sched.inner.sched_inv());
                    assert(self.sched.inner.latches.tok_id@ == self.e.toks_id());
                    assert(self.sched.inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64);
                    assert(forall|c: u64| (#[trigger] self.sched.inner.cmd_of(c)) is Some ==> commit_of(self.sched.inner.cmd_of(c).unwrap()) is Some);
                    assert(self.snaps@.len() == self.inflight.entries@.len());
                    assert(forall|i: int| 0 <= i < self.inflight.entries@.len() ==> #[trigger] self.inflight_ok(i));
                    assert(forall|c: u64| (#[trigger] self.live(c)) is Some ==>
                        commit_ready(self.e.cfg(), 0, self.e.log(), self.live(c).unwrap()) && commit_evidence(self.e.cfg(), self.e.log(), self.e.env(), self.live(c).unwrap()));
                    assert(forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] self.live(c1)) is Some && (#[trigger] self.live(c2)) is Some ==>
                        self.live(c1).unwrap().commit_ts != self.live(c2).unwrap().commit_ts);
                    assert(self.host_inv());
                }
            }
        }
    }

    /// A scheduler step of `cid` that keeps the commands (`cmds_kept`) and the executing contexts, with the engine and
    /// the in-flight entries as they were: every other live command is as it was.
    proof fn lemma_kept_live(h0: Self, h1: Self, cid: u64)
        requires
            h1.e == h0.e, h1.inflight == h0.inflight, h1.snaps == h0.snaps,
            TxnSchedulerInner::cmds_kept(h0.sched.inner, h1.sched.inner),
        ensures forall|c: u64| c != cid && (#[trigger] h1.live(c)) is Some ==> h0.live(c) == h1.live(c),
    {
        assert forall|c: u64| c != cid && (#[trigger] h1.live(c)) is Some implies h0.live(c) == h1.live(c) by {
            assert(h1.executing(c) == h0.executing(c));
            if h1.executing(c) { assert(h1.inflight_idx(c) == h0.inflight_idx(c)); }
        }
    }

    /// A command finished by a scheduler step (`cid` gone: unslotted, not pooled, not in flight), the commands kept,
    /// the executing contexts kept, the engine untouched: the invariant holds again.
    proof fn lemma_gone_live(h0: Self, h1: Self, cid: u64)
        requires
            h0.host_inv(), h1.e == h0.e, h1.inflight == h0.inflight, h1.snaps == h0.snaps,
            h1.sched.inner.sched_inv(), h1.sched.inner.latches.tok_id == h0.sched.inner.latches.tok_id,
            h1.sched.inner.id_alloc == h0.sched.inner.id_alloc,
            !h1.sched.inner.slotted(cid), !h0.executing(cid),
            TxnSchedulerInner::cmds_kept(h0.sched.inner, h1.sched.inner),
            TxnSchedulerInner::exec_kept(h0.sched.inner, h1.sched.inner, cid),
        ensures h1.host_inv(),
    {
        lemma_slots_num();
        let s0 = h0.sched.inner;
        let s1 = h1.sched.inner;
        Self::lemma_kept_live(h0, h1, cid);
        assert(h1.live(cid) is None) by {
            if s1.pooled(cid) { assert(s1.slotted(cid)); }
        }
        assert forall|i: int| 0 <= i < h1.inflight.entries@.len() implies #[trigger] h1.inflight_ok(i) by {
            let f = h1.inflight.entries@[i];
            assert(h0.inflight_ok(i));
            assert(f.cid != cid);
            assert(s1.ctx_of(f.cid) == s0.ctx_of(f.cid));
            if s1.pooled(f.cid) { assert(s1.cmd_of(f.cid) is Some); assert(s0.cmd_of(f.cid) is Some); }
        }
    }

    /// The command in flight at `idx` takes effect: its certificate at its snapshot, carried to the current view by
    /// its tokens (`agree_hook`, `lemma_slice_frame`, `lemma_commit_chain_stable_same`), its segments folded into the
    /// history and composed, the write under its latches (`effect_hook`), the finish with its wake-ups
    /// (`on_write_finished`); or, the certificate failing, the error reply and the release (`finish_with_err`).
    #[verifier::rlimit(80)] // [T2-3c] the host's invariant is wide (the four facts per in-flight entry)
    pub(crate) fn effect(&mut self, idx: usize, ctx: WriteContext<'_, L>)
        requires old(self).host_inv(), idx < old(self).inflight.entries@.len(),
        ensures
            self.host_inv(),
            self.e.cfg() == old(self).e.cfg(), self.e.env() == old(self).e.env(), extends(old(self).e.log(), self.e.log()),
            self.e.toks_id() == old(self).e.toks_id(),
    {
        let ghost h0 = *self;
        let ghost s0 = self.sched.inner;
        proof { lemma_slots_num(); }
        let f = self.inflight.entries.remove(idx);
        let snap = self.snaps.remove(idx);
        let InFlight { cid, tracker, tag, metadata, commit, v: Ghost(v0) } = f;
        let ghost fg = h0.inflight.entries@[idx as int];
        let ghost c = commit;
        let ghost keys = commit.keys@;
        let ghost cfg = self.e.cfg();
        let ghost h = self.e.log();
        let ghost vn = self.e.view();
        let ghost env0 = self.e.env();
        let ghost sch0 = self.e.sched();
        proof {
            assert(h0.inflight_ok(idx as int));
            assert(h0.executing(cid));
            assert(h0.inflight_idx(cid) == idx);
            assert(h0.live(cid) == Some(c));
            // the entry is out: the others' indices shifted, their cids distinct from `cid`
            assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight.entries@[i] == (if i < idx { h0.inflight.entries@[i] } else { h0.inflight.entries@[i + 1] }) by {}
            assert(!self.executing(cid)) by {
                if self.executing(cid) { let i = self.inflight_idx(cid); if i < idx { assert(h0.inflight.entries@[i].cid != h0.inflight.entries@[idx as int].cid); } else { assert(h0.inflight.entries@[i + 1].cid != h0.inflight.entries@[idx as int].cid); } }
            }
            lemma_commit_gate(cfg, 0, h, c, v0);
            lemma_extends_refl(h);
        }
        let rc = <Commit as WriteCommand<E::Snap, L>>::process_write(commit, snap, ctx);
        match rc {
            Err(err) => {
                proof {
                    assert(s0.ctx_ok(cid, s0.ctx_of(cid)));
                }
                self.sched.finish_with_err(cid, StorageError::from(err), None); // [port, T2-3c, T3] the conversion at the caller
                proof { Self::lemma_effect_done(h0, *self, cid, idx as int); }
            }
            Ok(wr) => {
                let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                    #[trigger] commit_chain(v0, keys, c.lock_ts, c.commit_ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
                let ghost n = keys.len() as int;
                // the tokens read the current view's slices of the command's hashes
                self.sched.agree_hook(&self.e, cid);
                let ghost toks_dom = s0.ctx_of(cid).toks@@.dom();
                let ghost log1 = commit_log(cfg, h, keys, c.lock_ts.0 as int, c.commit_ts.0 as int, oB, n);
                let ghost sch1 = commit_sched(sch0, oB, n);
                proof {
                    assert(s0.ctx_ok(cid, s0.ctx_of(cid)));
                    // the lock is full: its tokens are those of all its hashes, which cover the keys
                    assert(s0.ctx_of(cid).lock.owned() =~= s0.ctx_of(cid).lock.hashes());
                    assert forall|j: int| 0 <= j < keys.len() implies toks_dom.contains(key_hash((#[trigger] keys[j]).0@)) by {
                        assert(s0.ctx_of(cid).lock.hashes().contains(key_hash(keys[j].0@)));
                    }
                    // the keys look the same at the current view as at the snapshot's
                    assert forall|j: int| 0 <= j < keys.len() implies key_same(v0, vn, (#[trigger] keys[j]).0@) by {
                        let hh = key_hash(keys[j].0@);
                        assert(slice_of(v0, hh) == s0.ctx_of(cid).toks@@[hh]);
                        assert(slice_of(vn, hh) == s0.ctx_of(cid).toks@@[hh]);
                        lemma_slice_frame(v0, vn, keys[j].0@);
                    }
                    lemma_commit_chain_stable_same(v0, vn, keys, c.lock_ts, c.commit_ts, sB, oB);
                    lemma_commit_segments(cfg, 0, h, vn, keys, c.lock_ts, c.commit_ts, sB, oB, n);
                    lemma_commit_log_extends(cfg, h, keys, c.lock_ts.0 as int, c.commit_ts.0 as int, oB, n);
                    lemma_commit_log_composed(cfg, h, env0, sch0, vn, keys, c.lock_ts, c.commit_ts, sB, oB, n);
                    assert(sB.last() == sB[n]);
                    lemma_commit_chain_held(vn, keys, c.lock_ts, c.commit_ts, sB, oB, toks_dom, n);
                }
                let WriteResult { to_be_write: batch, pr, lock_guards, new_acquired_locks, known_txn_status, ctx: wctx, .. } = wr;
                let _receipt = self.sched.effect_hook(&mut self.e, cid, batch, Ghost(log1), Ghost(sch1));
                let ghost s1 = self.sched.inner;
                let details = SchedulerDetails::new(tracker);
                proof {
                    assert(s1.ctx_of(cid).cb is Some);
                }
                self.sched.on_write_finished(cid, Some(pr), Ok(()), lock_guards, false, false, new_acquired_locks, known_txn_status,
                    tag, wctx.request_source.as_str(), metadata, &details);
                proof {
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, self.sched.inner);
                    TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.sched.inner, cid);
                    // the other live commands stay ready: their commit timestamps differ from `c`'s, so their keys'
                    // freshness survives `c`'s segments; the evidence fields are untouched
                    assert forall|c2: u64| c2 != cid && (#[trigger] h0.live(c2)) is Some implies
                        commit_ready(cfg, 0, log1, h0.live(c2).unwrap()) && commit_evidence(cfg, log1, env0, h0.live(c2).unwrap()) by {
                        let k2 = h0.live(c2).unwrap();
                        assert(k2.commit_ts != c.commit_ts);
                        assert forall|j: int| 0 <= j < k2.keys@.len() implies fresh_at(replay(log1), kid((#[trigger] k2.keys@[j]).0@), k2.commit_ts.0 as int) by {
                            assert(fresh_at(replay(h), kid(k2.keys@[j].0@), k2.commit_ts.0 as int));
                        }
                        assert(replay(log1).commit_auth == replay(h).commit_auth);
                    }
                    Self::lemma_effect_done(h0, *self, cid, idx as int);
                }
            }
        }
    }

    /// After a command's effect or error (`cid` gone from the scheduler and the host's hands), with the other live
    /// commands ready at the new history: the invariant holds again.
    proof fn lemma_effect_done(h0: Self, h1: Self, cid: u64, idx: int)
        requires
            h0.host_inv(), 0 <= idx < h0.inflight.entries@.len(), h0.inflight.entries@[idx].cid == cid,
            h1.inflight.entries@ == h0.inflight.entries@.remove(idx), h1.snaps@ == h0.snaps@.remove(idx),
            h1.e.cfg() == h0.e.cfg(), h1.e.env() == h0.e.env(), h1.e.toks_id() == h0.e.toks_id(), run_ok(&h1.e),
            h1.sched.inner.sched_inv(), h1.sched.inner.latches.tok_id == h0.sched.inner.latches.tok_id,
            h1.sched.inner.id_alloc >= h0.sched.inner.id_alloc, h1.sched.inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64,
            !h1.sched.inner.slotted(cid),
            TxnSchedulerInner::cmds_kept(h0.sched.inner, h1.sched.inner),
            TxnSchedulerInner::exec_kept(h0.sched.inner, h1.sched.inner, cid),
            forall|c2: u64| c2 != cid && (#[trigger] h0.live(c2)) is Some ==>
                commit_ready(h1.e.cfg(), 0, h1.e.log(), h0.live(c2).unwrap()) && commit_evidence(h1.e.cfg(), h1.e.log(), h1.e.env(), h0.live(c2).unwrap()),
        ensures h1.host_inv(),
    {
        lemma_slots_num();
        let s0 = h0.sched.inner;
        let s1 = h1.sched.inner;
        assert forall|i: int| 0 <= i < h1.inflight.entries@.len() implies #[trigger] h1.inflight.entries@[i] == (if i < idx { h0.inflight.entries@[i] } else { h0.inflight.entries@[i + 1] }) by {}
        assert forall|i: int| 0 <= i < h1.snaps@.len() implies #[trigger] h1.snaps@[i] == (if i < idx { h0.snaps@[i] } else { h0.snaps@[i + 1] }) by {}
        // the in-flight entries: the others, untouched
        assert forall|i: int| 0 <= i < h1.inflight.entries@.len() implies #[trigger] h1.inflight_ok(i) by {
            let f = h1.inflight.entries@[i];
            let i0 = if i < idx { i } else { i + 1 };
            assert(f == h0.inflight.entries@[i0]);
            assert(h1.snaps@[i] == h0.snaps@[i0]);
            assert(h0.inflight_ok(i0));
            assert(f.cid != cid);
            assert(s1.ctx_of(f.cid) == s0.ctx_of(f.cid));
            if s1.pooled(f.cid) { assert(s1.cmd_of(f.cid) is Some); assert(s0.cmd_of(f.cid) is Some); }
        }
        assert forall|i: int, i2: int| 0 <= i < h1.inflight.entries@.len() && 0 <= i2 < h1.inflight.entries@.len() && i != i2 implies
            (#[trigger] h1.inflight.entries@[i]).cid != (#[trigger] h1.inflight.entries@[i2]).cid by {
            let i0 = if i < idx { i } else { i + 1 };
            let i20 = if i2 < idx { i2 } else { i2 + 1 };
            assert(h0.inflight.entries@[i0].cid != h0.inflight.entries@[i20].cid);
        }
        // the live commands: the others as before or gone (a woken command whose deadline passed is finished by
        // the release), `cid`'s gone
        assert forall|c2: u64| c2 != cid && (#[trigger] h1.live(c2)) is Some implies h1.live(c2) == h0.live(c2) by {
            if h1.executing(c2) {
                let i = h1.inflight_idx(c2);
                let i0 = if i < idx { i } else { i + 1 };
                assert(h0.inflight.entries@[i0].cid == c2);
                assert(h0.executing(c2));
                assert(h0.inflight_idx(c2) == i0);
            } else {
                assert(!h0.executing(c2)) by {
                    if h0.executing(c2) {
                        let i0 = h0.inflight_idx(c2);
                        assert(i0 != idx);
                        let i = if i0 < idx { i0 } else { i0 - 1 };
                        assert(h1.inflight.entries@[i].cid == c2);
                    }
                }
                assert(s0.cmd_of(c2) == s1.cmd_of(c2));
            }
        }
        assert(h1.live(cid) is None) by {
            if h1.executing(cid) { let i = h1.inflight_idx(cid); let i0 = if i < idx { i } else { i + 1 }; assert(h0.inflight.entries@[i0].cid != h0.inflight.entries@[idx].cid); }
            if s1.pooled(cid) { assert(s1.slotted(cid)); }
        }
    }

    /// The deadline event of a command fires: its callback is taken and answered (if not owned already).
    pub(crate) fn deadline(&mut self, cid: u64)
        requires old(self).host_inv(),
        ensures self.host_inv(), self.e == old(self).e,
    {
        let ghost h0 = *self;
        let ghost s0 = self.sched.inner;
        self.sched.host_deadline_exceeded(cid);
        proof {
            let s1 = self.sched.inner;
            assert(s1.sched_worker_pool == s0.sched_worker_pool);
            assert forall|c: u64| #[trigger] s1.cmd_of(c) == s0.cmd_of(c) by {
                assert(s1.slotted(c) == s0.slotted(c));
                if s1.slotted(c) { assert(s1.ctx_of(c).task == s0.ctx_of(c).task); }
                assert(s1.pooled(c) == s0.pooled(c));
                if s1.pooled(c) { assert(s1.pool_task(c) == s0.pool_task(c)); }
            }
            assert forall|c: u64| #[trigger] self.live(c) == h0.live(c) by {
                assert(self.executing(c) == h0.executing(c));
                if self.executing(c) { assert(self.inflight_idx(c) == h0.inflight_idx(c)); }
            }
            assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight_ok(i) by {
                let f = self.inflight.entries@[i];
                assert(h0.inflight_ok(i));
                assert(s1.slotted(f.cid));
                // the executing context is owned: the deadline event leaves it (`cid` or not)
                assert(s0.ctx_of(f.cid).owned);
                assert(s1.ctx_of(f.cid) == s0.ctx_of(f.cid));
            }
        }
    }
}

/// Any schedule of the host's steps keeps `host_inv` (each step's contract); at every point the store's run is a
/// behaviour of the spec with its invariant at every state (`drivers::theorem_run`).
pub(crate) proof fn theorem_host<E: Engine, L: LockManager>(h: &Host<E, L>)
    requires h.host_inv(),
    ensures run_ok(&h.e),
{
}

} // verus!

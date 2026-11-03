#!/usr/bin/env python3
"""[TiKV perf fork, sched] Writes the glue (perf.md §3.3): TiKV's src/storage/txn/scheduler.rs with every edit below
applied (exact replacements, cuts, insertions; each must match once), around the port's concurrent scheduler.
fork/scheduler-glue.patch is `diff -u` of TiKV's file and this script's output; make_fork.py applies the patch.

  mk_glue.py TIKV/src/storage/txn/scheduler.rs OUT.rs
"""
import re, sys

src, dst = sys.argv[1], sys.argv[2]
t = open(src).read()
E = []  # (old, new)


def rep(old, new):
    E.append((old, new))


def cut(start, end_incl):
    """Remove from the line starting with `start` through the first line equal to `end_incl` after it."""
    E.append(("CUT", (start, end_incl)))


# ---- header note
rep("//! library, which is transparent to the scheduler.\n",
    "//! library, which is transparent to the scheduler.\n"
    "//!\n"
    "//! [TiKV perf fork, sched] (docs/ghost-log/tikv/perf.md §3.3) TiKV's asynchronous steps around the port's\n"
    "//! verified concurrent scheduler: `TxnSchedulerInner` is the port's `CTxnSchedulerInner` (`cscheduler.rs`: the\n"
    "//! task slots, the id allocator, the latches, the ready queue, each behind its verified lock) and the methods\n"
    "//! that work on it -- scheduling, the latches' acquire and release with the wake-ups, the deadline checks, the\n"
    "//! ownership, the finish handlers -- are the port's. TiKV's here: the request entry (`run_cmd`), the snapshot,\n"
    "//! `process`, the write through raftstore, flow control, the worker pool, and lock waiting (outside the gate).\n"
    "//! The ghost tokens the port's methods take are erased in this build; the glue passes `Tracked::assume_new()`.\n")

# ---- imports
rep("use super::task::Task;\n",
    "use super::task::Task;\n"
    "// [fork, sched] the port's concurrent scheduler and the types it shares with the glue\n"
    "use super::cscheduler::{\n"
    "    CParts, CTxnSchedulerInner, PessimisticLockMode, SchedulerDetails, SchedulerTaskCallback, TaskContext,\n"
    "    cnew_parts, id_index,\n"
    "};\n"
    "use tikv_util::deadline::Deadline;\n"
    "use vstd::prelude::{Ghost, Tracked};\n")
rep("            latch::{Latches, Lock},\n", "            latch::Lock,\n")

# ---- TiKV's own scheduler state, replaced by the port's
cut("const TASKS_SLOTS_NUM: usize = 1 << 12; // 4096 slots.", None)
cut("struct CmdTimer {", "}")
cut("impl Drop for CmdTimer {", "}")
cut("// It stores context of a task.", "}")
cut("impl TaskContext {", "}")
cut("pub enum SchedulerTaskCallback {", "}")
cut("impl SchedulerTaskCallback {", "}")
cut("impl From<StorageCallback> for SchedulerTaskCallback {", "}")
cut("struct TxnSchedulerInner<L: LockManager> {", "}")
cut("#[inline]\nfn id_index(cid: u64) -> usize {", "}")
cut("impl<L: LockManager> TxnSchedulerInner<L> {", "}")

rep("""pub struct TxnScheduler<E: Engine, L: LockManager> {
    inner: Arc<TxnSchedulerInner<L>>,
""", """pub struct TxnScheduler<E: Engine, L: LockManager> {
    // [fork, sched] the port's concurrent scheduler in place of TiKV's inner struct
    inner: Arc<CTxnSchedulerInner<L>>,
    // [fork, sched] TiKV's worker pool (the port's pool cell holds a model queue of the ready tasks: `drain`)
    sched_worker_pool: Arc<SchedPool>,
""")

# ---- the constructor
rep("""        let t = Instant::now_coarse();
        let mut task_slots = Vec::with_capacity(TASKS_SLOTS_NUM);
        for _ in 0..TASKS_SLOTS_NUM {
            task_slots.push(Mutex::new(Default::default()).into());
        }

        let lock_wait_queues = LockWaitQueues::new(lock_mgr.clone());

        let inner = Arc::new(TxnSchedulerInner {
            task_slots,
            id_alloc: AtomicU64::new(0).into(),
            latches: Latches::new(config.scheduler_concurrency),
            running_write_bytes: AtomicUsize::new(0).into(),
            sched_pending_write_threshold: config.scheduler_pending_write_threshold.0 as usize,
            sched_worker_pool: SchedPool::new(
                engine,
                config.scheduler_worker_pool_size,
                reporter,
                feature_gate.clone(),
                resource_ctl,
                resource_manager.clone(),
            ),
            resource_manager: resource_manager.clone(),
            control_mutex: Arc::new(tokio::sync::Mutex::new(false)),
""", """        let t = Instant::now_coarse();
        // [fork, sched] the concurrent parts built by the port's verified constructor (every slot empty, the
        // allocator at zero, the latches and the ready queue empty; the ghost arguments erased)
        let (parts, _store_half, _replies_half) =
            cnew_parts(config.scheduler_concurrency, Tracked::assume_new(), Ghost::assume_new());
        let CParts {
            task_slots,
            id_alloc,
            latches,
            sched_worker_pool,
            inv,
        } = parts;

        let lock_wait_queues = LockWaitQueues::new(lock_mgr.clone());

        let pool = Arc::new(SchedPool::new(
            engine,
            config.scheduler_worker_pool_size,
            reporter,
            feature_gate.clone(),
            resource_ctl,
            resource_manager.clone(),
        ));
        let inner = Arc::new(CTxnSchedulerInner {
            task_slots,
            id_alloc,
            latches,
            running_write_bytes: Arc::new(AtomicUsize::new(0)),
            sched_pending_write_threshold: config.scheduler_pending_write_threshold.0 as usize,
            sched_worker_pool,
            inv,
            resource_manager: resource_manager.clone(),
            control_mutex: Arc::new(tokio::sync::Mutex::new(false)),
""")
rep("""        TxnScheduler {
            inner,
            _engine: PhantomData,
        }
    }

    pub fn dump_wait_for_entries(&self, cb: waiter_manager::Callback) {
        self.inner.dump_wait_for_entries(cb);
    }

    pub fn scale_pool_size(&self, pool_size: usize) {
        self.inner.scale_pool_size(pool_size)
    }
""", """        TxnScheduler {
            inner,
            sched_worker_pool: pool,
            _engine: PhantomData,
        }
    }

    pub fn dump_wait_for_entries(&self, cb: waiter_manager::Callback) {
        self.inner.lock_mgr.dump_wait_for_entries(cb);
    }

    pub fn scale_pool_size(&self, pool_size: usize) {
        self.sched_worker_pool.scale_pool_size(pool_size)
    }

    /// [fork, sched] TiKV's `TxnSchedulerInner::gen_id`: the port's allocator (its token erased).
    fn gen_id(&self) -> u64 {
        self.inner.gen_id().0
    }

    /// [fork, sched] TiKV's `TxnSchedulerInner::too_busy`, over the port's inner struct's fields.
    fn too_busy(&self, region_id: u64) -> bool {
        fail_point!("txn_scheduler_busy", |_| true);
        self.inner.running_write_bytes.load(Ordering::Acquire) >= self.inner.sched_pending_write_threshold
            || self.inner.flow_controller.should_drop(region_id)
    }

    /// [fork, sched] TiKV's `get_task_slot` over the port's slot lock (vstd `RwLock`; the cell's ghost half is erased
    /// in this build), for the glue's own accesses to a context: lock waiting and the precheck's early reply
    /// (outside the gate, TiKV's code).
    fn with_task_slot<R>(&self, cid: u64, f: impl FnOnce(&mut HashMap<u64, TaskContext>) -> R) -> R {
        let (mut cell, handle) = self.inner.task_slots[id_index(cid)].acquire_write();
        let r = f(&mut cell.map);
        handle.release_write(cell);
        r
    }

    /// [fork, sched] TiKV's `try_own_and_take_cb`, for the precheck's early reply (outside the gate; the deadline's
    /// is the port's `host_deadline_exceeded`).
    fn try_own_and_take_cb(&self, cid: u64) -> Option<SchedulerTaskCallback> {
        self.with_task_slot(cid, |slot| {
            slot.get_mut(&cid)
                .and_then(|tctx| if tctx.try_own() { tctx.cb.take() } else { None })
        })
    }

    /// [fork, sched] TiKV's `store_lock_changes` (lock waiting, outside the gate).
    fn store_lock_changes(&self, cid: u64, woken_up_resumable_lock_requests: SVec<Box<LockWaitEntry>>) {
        self.with_task_slot(cid, move |slot| {
            let tctx = slot.get_mut(&cid).unwrap();
            assert!(tctx.woken_up_resumable_lock_requests.is_empty());
            tctx.woken_up_resumable_lock_requests = woken_up_resumable_lock_requests;
        })
    }

    /// [fork, sched] The joint to TiKV's pool. The port models the pool as queues in its pool cell: its `execute`
    /// queues a task whose latches are acquired, its `try_to_wake_up` the error finish of a woken command whose
    /// deadline passed, its `fail_fast_or_check_deadline` notes a parked command. After each call into the port's
    /// scheduler that can schedule or wake a command, the calling thread moves the ready tasks onto TiKV's pool
    /// (TiKV's `execute`, one spawned future per task, as TiKV spawns one per `execute`), spawns each deferred finish
    /// (as TiKV's `try_to_wake_up` does), and, when the call can park one (`parked`), spawns TiKV's precheck and
    /// deadline wait for each parked command.
    fn drain(&self, parked: bool) {
        while let Some((task, _tok)) = self.inner.next_ready() {
            self.execute(task);
        }
        while let Some((cid, request_source, pri, err, _tok)) = self.inner.next_finish() {
            let this = self.clone();
            self.get_sched_pool()
                .spawn(
                    &request_source,
                    TaskMetadata::default(),
                    pri,
                    async move {
                        this.finish_with_err(cid, err, None);
                    },
                    0,
                )
                .unwrap();
        }
        if parked {
            let (mut cell, handle) = self.inner.sched_worker_pool.acquire_write();
            let noted = mem::take(&mut cell.pool.parked);
            handle.release_write(cell);
            for (cid, deadline) in noted {
                self.fail_fast_or_check_deadline(cid, deadline);
            }
        }
    }
""")

# ---- run_cmd and the admission delay: the port's allocator, TiKV's pool
rep("            let cid = sched.inner.gen_id();\n            if let Ok(task) = Task::allocate(cid, cmd, mem_quota) {",
    "            let cid = sched.gen_id();\n            if let Ok(task) = Task::allocate(cid, cmd, mem_quota) {")
rep("""        self.inner
            .sched_worker_pool
            .spawn_opt(""", """        self.sched_worker_pool
            .spawn_opt(""")
rep("        if cmd.need_flow_control() && self.inner.too_busy(cmd.ctx().region_id) {",
    "        if cmd.need_flow_control() && self.too_busy(cmd.ctx().region_id) {")
rep("""        let cid = self.inner.gen_id();
        if let Ok(task) = Task::allocate(cid, cmd, self.inner.memory_quota.clone()) {""",
    """        let cid = self.gen_id();
        if let Ok(task) = Task::allocate(cid, cmd, self.inner.memory_quota.clone()) {""")

# ---- release_latches .. schedule_command .. fail_fast .. try_to_wake_up: the port's
cut("    /// Releases all the latches held by a command.", "    }")
cut("    fn schedule_command(", "    }")
E.append(("INSERT_BEFORE", ("    fn fail_fast_or_check_deadline(&self, cid: u64, cmd: &Command) {", """    /// [fork, sched] The port's `schedule_command` (the context in its slot, the latches acquired or the command
    /// parked; a ready task queued), then the joint to TiKV's pool.
    fn schedule_command(
        &self,
        task: Task,
        callback: SchedulerTaskCallback,
        prepared_latches: Option<Lock>,
    ) {
        self.inner.schedule_command(
            task,
            callback,
            prepared_latches,
            Tracked::assume_new(),
            Tracked::assume_new(),
        );
        self.drain(true);
    }

""")))
rep("""    fn fail_fast_or_check_deadline(&self, cid: u64, cmd: &Command) {
        let tag = cmd.tag();
        let ctx = cmd.ctx().clone();
        let deadline = cmd.deadline();
        let sched = self.clone();
""", """    /// [fork, sched] TiKV's precheck and deadline wait for a command the port's `schedule_command` parked (its pool
    /// cell notes the cid and the deadline). The command's context is read under its slot's lock; if a release woke
    /// it meanwhile (its task taken), only the deadline wait runs, as TiKV's would find nothing to precheck against
    /// once the command proceeds. The deadline event is the port's `host_deadline_exceeded`.
    fn fail_fast_or_check_deadline(&self, cid: u64, deadline: Deadline) {
        let info = self.with_task_slot(cid, |slot| {
            slot.get(&cid).and_then(|tctx| tctx.task.as_ref()).map(|task| {
                let cmd = task.cmd();
                (
                    cmd.tag(),
                    cmd.ctx().clone(),
                    TaskMetadata::from_ctx(cmd.resource_control_ctx()).deep_clone(),
                    cmd.priority(),
                    cmd.write_bytes(),
                )
            })
        });
        let sched = self.clone();
        let Some((tag, ctx, metadata, priority, write_bytes)) = info else {
            let execution = async move {
                GLOBAL_TIMER_HANDLE
                    .delay(deadline.to_std_instant())
                    .compat()
                    .await
                    .unwrap();
                sched.inner.host_deadline_exceeded(cid);
            };
            self.get_sched_pool()
                .spawn("", TaskMetadata::default(), CommandPri::Normal, execution, 0)
                .unwrap();
            return;
        };
        let request_source = ctx.request_source.clone();
""")
rep("""                Err(e) => {
                    let cb = sched.inner.try_own_and_take_cb(cid);""",
    """                Err(e) => {
                    let cb = sched.try_own_and_take_cb(cid);""")
rep("""                        .await
                        .unwrap();
                    let cb = sched.inner.try_own_and_take_cb(cid);
                    if let Some(cb) = cb {
                        cb.execute(ProcessResult::Failed {
                            err: StorageErrorInner::DeadlineExceeded.into(),
                        })
                    }
                }
            }
        };
        self.get_sched_pool()
            .spawn(
                &cmd.ctx().request_source,
                TaskMetadata::from_ctx(cmd.resource_control_ctx()),
                cmd.priority(),
                execution,
                cmd.write_bytes() as u64,
            )
            .unwrap();
    }
""", """                        .await
                        .unwrap();
                    sched.inner.host_deadline_exceeded(cid);
                }
            }
        };
        self.get_sched_pool()
            .spawn(
                &request_source,
                metadata,
                priority,
                execution,
                write_bytes as u64,
            )
            .unwrap();
    }
""")
cut("    /// Tries to acquire all the necessary latches. If all the necessary latches", "    }")
rep("        let cid = specified_cid.unwrap_or_else(|| self.inner.gen_id());",
    "        let cid = specified_cid.unwrap_or_else(|| self.gen_id());")
rep("""    pub fn get_sched_pool(&self) -> &SchedPool {
        &self.inner.sched_worker_pool
    }""", """    pub fn get_sched_pool(&self) -> &SchedPool {
        &self.sched_worker_pool
    }""")

# ---- execute: TiKV's future around the port's deadline check and ownership
rep("""    /// Executes the task in the sched pool.
    fn execute(&self, mut task: Task) {""", """    /// Executes the task in the sched pool.
    /// [fork, sched] a task the port's scheduler made ready (`drain`); the deadline check and the ownership are the
    /// port's (`check_task_deadline_exceeded`, `try_own_c`).
    fn execute(&self, mut task: Task) {""")
rep("""                    if !sched
                        .inner
                        .get_task_slot(task.cid())
                        .get(&task.cid())
                        .unwrap()
                        .try_own()
                    {""", """                    if !sched.inner.try_own_c(task.cid(), Tracked::assume_new()) {""")

# ---- the finish handlers: the port's, then the joint
cut("    /// Calls the callback with an error.", "    }")
E.append(("INSERT_BEFORE", ("    /// Event handler for the request of waiting for lock", """    /// [fork, sched] The port's `finish_with_err` (the context dequeued, the error replied, the latches released and
    /// the woken commands scheduled), then the joint to TiKV's pool.
    fn finish_with_err<ER>(&self, cid: u64, err: ER, sched_details: Option<&SchedulerDetails>)
    where
        StorageError: From<ER>,
    {
        self.inner
            .finish_with_err(cid, StorageError::from(err), sched_details, Tracked::assume_new());
        self.drain(false);
    }

    /// [fork, sched] The port's `on_read_finished`, then the joint (a next command may park).
    fn on_read_finished(&self, cid: u64, pr: ProcessResult, tag: CommandKind) {
        self.inner
            .on_read_finished(cid, pr, tag, Tracked::assume_new());
        self.drain(true);
    }

    /// [fork, sched] The port's `on_write_finished` (with the pessimistic wake-up and the lock-wait queues' update,
    /// outside the gate, as TiKV's code inside it: make_fork.py CSCHED_EDITS), then the joint.
    fn on_write_finished(
        &self,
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
        self.inner.on_write_finished(
            cid,
            pr,
            result,
            lock_guards,
            pipelined,
            async_apply_prewrite,
            new_acquired_locks,
            known_txn_status,
            tag,
            request_source,
            metadata,
            sched_details,
            Tracked::assume_new(),
        );
        self.drain(true);
    }

""")))
cut("    /// Event handler for the success of read.", "    }")
cut("    /// Event handler for the success of write.", "    }")
cut("    fn gen_latches_for_lock_wait_entries<'a>(", "    }")
cut("    fn on_acquired_locks_finished(", "    }")

# ---- lock waiting (TiKV's): the slot accesses through the port's slot lock
rep("""        let mut slot = self.inner.get_task_slot(cid);
        let task_ctx = slot.get_mut(&cid).unwrap();
        let cb = task_ctx.cb.take().unwrap();
        let is_shared_lock = lock_info.is_shared_lock_request;

        let ctx = LockWaitContext::new(
            lock_info.key.clone(),
            self.inner.lock_wait_queues.clone(),
            lock_wait_token,
            cb.unwrap_normal_request_callback(),
            lock_info.parameters.allow_lock_with_conflict,
        );
        let first_batch_cb = ctx.get_callback_for_first_write_batch();
        task_ctx.cb = Some(SchedulerTaskCallback::NormalRequestCallback(first_batch_cb));
        drop(slot);
""", """        let is_shared_lock = lock_info.is_shared_lock_request;
        let ctx = self.with_task_slot(cid, |slot| {
            let task_ctx = slot.get_mut(&cid).unwrap();
            let cb = task_ctx.cb.take().unwrap();

            let ctx = LockWaitContext::new(
                lock_info.key.clone(),
                self.inner.lock_wait_queues.clone(),
                lock_wait_token,
                cb.unwrap_normal_request_callback(),
                lock_info.parameters.allow_lock_with_conflict,
            );
            let first_batch_cb = ctx.get_callback_for_first_write_batch();
            task_ctx.cb = Some(SchedulerTaskCallback::NormalRequestCallback(first_batch_cb));
            ctx
        });
""")
rep("""        let mut slot = self.inner.get_task_slot(cid);
        let task_ctx = slot.get_mut(&cid).unwrap();
        let cbs = match task_ctx.cb {""", """        let lock_wait_entries = self.with_task_slot(cid, move |slot| {
        let task_ctx = slot.get_mut(&cid).unwrap();
        let cbs = match task_ctx.cb {""")
rep("""        assert!(lock_info_it.next().is_none());
        assert_eq!(results.len(), cbs.len());

        // Release the mutex in the latch slot.
        drop(slot);
""", """        assert!(lock_info_it.next().is_none());
        assert_eq!(results.len(), cbs.len());

        // Release the mutex in the latch slot.
        lock_wait_entries
        });
""")
rep("""            txn_scheduler
                .inner
                .store_lock_changes(cid, woken_up_resumable_entries);""",
    """            txn_scheduler.store_lock_changes(cid, woken_up_resumable_entries);""")
rep("""                        let cb = txn_scheduler.inner.take_task_cb(cid);
                        Self::early_response(
                            cid,
                            cb.unwrap(),
                            final_pr.take().unwrap(),
                            tag,
                            CommandStageKind::async_apply_prewrite,""",
    """                        let cb = txn_scheduler.inner.take_task_cb(cid, Tracked::assume_new());
                        Self::early_response(
                            cid,
                            cb.unwrap(),
                            final_pr.take().unwrap(),
                            tag,
                            CommandStageKind::async_apply_prewrite,""")
rep("""                        let cb = txn_scheduler.inner.take_task_cb(cid);
                        Self::early_response(
                            cid,
                            cb.unwrap(),
                            final_pr.take().unwrap(),
                            tag,
                            CommandStageKind::pipelined_write,""",
    """                        let cb = txn_scheduler.inner.take_task_cb(cid, Tracked::assume_new());
                        Self::early_response(
                            cid,
                            cb.unwrap(),
                            final_pr.take().unwrap(),
                            tag,
                            CommandStageKind::pipelined_write,""")

# ---- the deadline check and the lock mode: the port's
rep("""    fn check_task_deadline_exceeded(
        &self,
        task: &Task,
        sched_details: Option<&SchedulerDetails>,
    ) -> bool {
        if let Err(e) = task.cmd().deadline().check() {
            self.finish_with_err(task.cid(), e, sched_details);
            true
        } else {
            false
        }
    }""", """    fn check_task_deadline_exceeded(
        &self,
        task: &Task,
        sched_details: Option<&SchedulerDetails>,
    ) -> bool {
        // [fork, sched] the port's check (the command finished with the error when the deadline passed)
        if self
            .inner
            .check_task_deadline_exceeded(task, sched_details, Tracked::assume_new())
            .is_none()
        {
            self.drain(false);
            true
        } else {
            false
        }
    }""")
cut("    fn pessimistic_lock_mode(&self) -> PessimisticLockMode {", "    }")
E.append(("INSERT_BEFORE", ("    fn make_lock_waiting(\n", """    /// [fork, sched] the port's (its inner struct carries the fields)
    fn pessimistic_lock_mode(&self) -> PessimisticLockMode {
        self.inner.pessimistic_lock_mode()
    }

""")))
cut("    fn put_back_lock_wait_entries(&self, entries: impl IntoIterator<Item = Box<LockWaitEntry>>) {", "    }")
cut("#[derive(Debug, PartialEq)]\nenum PessimisticLockMode {", "}")
cut("#[derive(Debug)]\nstruct SchedulerDetails {", "}")
cut("impl SchedulerDetails {", "}")

# ---- tests: TiKV's, over the port's latches and slots
E.append(("INSERT_BEFORE", ("    pub fn memory_quota_capacity(&self) -> usize {", """    /// [fork, sched] tests only: TiKV's `release_latches` (the port's, then the joint)
    #[cfg(test)]
    fn release_latches_for_test(&self, lock: Lock, cid: u64) {
        self.inner
            .release_latches(lock, cid, None, Tracked::assume_new(), Tracked::assume_new());
        self.drain(false);
    }

""")))
rep("""            latch::*,
        },
    };
""", """            latch::*,
            clatch::CLatches,
            sched_ghost::{AcqClient, RelClient},
        },
    };

    // [fork, sched] the port's concurrent latches, their ghost arguments erased in this build
    fn acq(latches: &CLatches, lock: &mut Lock, who: u64) -> bool {
        latches.acquire::<AcqClient<'_>>(lock, who, Tracked::assume_new(), Tracked::assume_new())
    }

    fn rel(latches: &CLatches, lock: &Lock, who: u64) -> Vec<u64> {
        latches.release::<RelClient<'_>>(lock, who, None, Tracked::assume_new(), Tracked::assume_new())
    }
""")
rep("        let latches = Latches::new(1024);\n",
    "        let (latches, _auths) = CLatches::new(1024, Tracked::assume_new());\n")
rep("                assert_eq!(latches.acquire(&mut lock, id as u64), id == 0);",
    "                assert_eq!(acq(&latches, &mut lock, id as u64), id == 0);")
rep("            assert!(latches.acquire(&mut lock, id as u64));", "            assert!(acq(&latches, &mut lock, id as u64));")
rep("                assert!(latches.acquire(&mut lock, id));", "                assert!(acq(&latches, &mut lock, id));")
rep("            let unlocked = latches.release(&lock, id, None);", "            let unlocked = rel(&latches, &lock, id);")
rep("""        let mut task_slot = scheduler.inner.get_task_slot(cid2);
        let tctx = task_slot.get_mut(&cid2).unwrap();
        assert!(!tctx.try_own());
        assert!(tctx.cb.is_none());
""", """        scheduler.with_task_slot(cid2, |task_slot| {
            let tctx = task_slot.get_mut(&cid2).unwrap();
            assert!(!tctx.try_own());
            assert!(tctx.cb.is_none());
        });
""")
E.append(("SUB", (r"scheduler\.inner\.gen_id\(\)", "scheduler.gen_id()")))
E.append(("SUB", (r"scheduler\.inner\.latches\.acquire\(&mut (\w+), (\w+)\)", r"acq(&scheduler.inner.latches, &mut \1, \2)")))
E.append(("SUB", (r"scheduler\.release_latches\((\w+), (\w+), None\)", r"scheduler.release_latches_for_test(\1, \2)")))

# ---- apply
lines = t
for kind, arg in E:
    if kind == "CUT":
        start, end = arg
        i = lines.find(start + ("\n" if not start.endswith("\n") else ""))
        if i < 0 or (i > 0 and lines[i - 1] != "\n"):
            # the start must begin a line
            j = lines.find("\n" + start)
            if j < 0:
                sys.exit("CUT start not found: %r" % start)
            i = j + 1
        if end is None:
            k = lines.index("\n", i) + 1
        else:
            k = lines.index("\n" + end + "\n", i) + len(end) + 2
        # one blank line after the item goes with it
        if lines[k:k + 1] == "\n":
            k += 1
        lines = lines[:i] + lines[k:]
    elif kind == "SUB":
        rx, r2 = arg
        lines, n = re.subn(rx, r2, lines)
        if not n:
            sys.exit("SUB matched nothing: %r" % rx)
    elif kind == "INSERT_BEFORE":
        anchor, text = arg
        if lines.count(anchor) != 1:
            sys.exit("INSERT anchor count %d: %r" % (lines.count(anchor), anchor))
        lines = lines.replace(anchor, text + anchor)
    else:
        if lines.count(kind) != 1:
            sys.exit("replacement count %d: %r" % (lines.count(kind), kind[:80]))
        lines = lines.replace(kind, arg)
open(dst, "w").write(lines)
print("glue written:", len(t.splitlines()), "->", len(lines.splitlines()), "lines")

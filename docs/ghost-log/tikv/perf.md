# TiKV: the verified components inside a real TiKV cluster

> Started 2026-11-03 (branch `tikv-perf`, from `main` `3f06a92b`, the merge of `tikv-txn`). **Status: B0, B1-core, B1 and B3 build,
> pass TiKV's tests as stock does where the ports' fixes do not change behaviour (five transaction tests, §3.2; six
> unsafe-recovery tests for B3, by the raft-rs fixes F5-F7, §4.1),
> and run in a three-node cluster. B3, the verified transaction layer with the verified raft-rs, runs at stock
> TiKV's throughput and latency (§8: sysbench 1.007 [0.984, 1.025], go-ycsb 0.998 [0.993, 1.009]); the raft layer
> alone, B3 against B1, costs nothing measurable (1.003, 0.995). B1's sysbench cost in §7 did not reproduce in §8.
> B2 is not built (§4.1). The
> question: do the verified components run inside TiKV, and at what cost? Two components are verified in this
> repository: TiKV's transaction layer (`src/ports/tikv`: Percolator 2PC, the pessimistic locks, the latches and
> the scheduler's core; `roadmap.md`) and raft-rs under raftstore (`src/ports/raftrs`; `../raftrs/roadmap.md` §4).
> This experiment builds TiKV v8.5.8 (the pin, `third_party/tikv.lock`) four ways and measures them on one
> cluster with the community's standard workloads. It is the end-to-end experiment the raft-rs study left out
> (`../raftrs/perf.md`, decided with the user on 2026-11-03).

## 1. The builds

| Build | Transaction layer | raft-rs |
|---|---|---|
| **B0** stock | TiKV's | raft-rs (TiKV's `[patch]`: git master) |
| **B1** verified transactions | the port, mounted in TiKV's tree (§3) | raft-rs |
| **B2** verified raft-rs | TiKV's | the port behind an adapter crate (§4); not built (§4.1: B3 against B1 gives the raft layer's share) |
| **B3** both | the port | the port (§4.1) |

All four from the same source tree, toolchain and release profile (TiKV's: thin LTO, one codegen unit), built by
us; B0 is not the released binary.

## 2. Cluster and workloads

- **Cluster** (AWS, one placement group; in run 3 the TiKV nodes outside it, §7): three TiKV nodes (c6id.4xlarge, the data on the local NVMe), one node
  for PD and TiDB, one client machine. Deployed with `tiup cluster` at v8.5.8 with the build's `tikv-server`
  (the witnesses of `fixes.md` ran a patched binary the same way, under `tiup playground --kv.binpath`).
- **go-ycsb** against TiKV's transactional API (client-go, optimistic transactions; one-phase commit, see the
  measurement below):
  workloads A (50% reads, 50% updates), B (95/5), C (reads only), F (read-modify-write); Zipfian keys.
- **sysbench through TiDB** (TiDB's default pessimistic transactions: `AcquirePessimisticLock`, `Prewrite` with
  the pessimistic checks, `Commit`; the PL line's commands; async commit and one-phase commit, see below): `oltp_point_select`, `oltp_read_write`,
  `oltp_update_index`.
- **Which commit path the workloads take** was not recorded during the cluster runs. It was measured afterwards
  (2026-12-05) on one machine: a `tiup playground` at v8.5.8 with three stock TiKV nodes and default settings,
  the same go-ycsb commit and the same commands, 64 threads, 20 s per workload, smaller data (200,000 records; 16
  tables of 100,000 rows); counters read before and after each workload (TiKV's `tikv_grpc_msg_duration_seconds_count`
  and `tikv_scheduler_stage_total`, TiDB's `tidb_tikvclient_async_commit_txn_counter` and
  `tidb_tikvclient_one_pc_txn_counter`). Script: `scripts/bench/tikv/perf/paths_local.sh`. The settings found:
  `tidb_txn_mode = pessimistic`, `tidb_enable_async_commit = 1`, `tidb_enable_1pc = 1`; TiKV
  `pessimistic-txn.in-memory = true`, `pipelined = true`; go-ycsb's driver sets async commit and one-phase commit
  on by default (`tikv.async_commit`, `tikv.one_pc`, `db/tikv/txn.go`).

  | Workload | Path | Evidence (requests at TiKV in 20 s) |
  |---|---|---|
  | go-ycsb A, B, F (and the load) | optimistic, one-phase commit | A: 304,187 `kv_prewrite`, 0 `kv_commit`, 0 `kv_pessimistic_lock`; the same shape for B, F and the load |
  | go-ycsb C | reads only | `kv_get` only |
  | sysbench `oltp_point_select` | reads only | `kv_get` only |
  | sysbench `oltp_read_write` | pessimistic, async commit | 39,418 transactions: 39,272 async commit, 146 one-phase; 117,070 `kv_pessimistic_lock`, 109,932 `kv_prewrite`, 109,762 `kv_commit` (a transaction spans several regions) |
  | sysbench `oltp_update_index` | optimistic, one-phase commit (about 1% pessimistic, also one-phase) | 440,736 transactions: 440,663 one-phase; 437,677 `kv_prewrite`, 1,160 `kv_commit`, 1,643 `kv_pessimistic_lock`. TiDB's `pessimistic-txn.pessimistic-auto-commit` is `false`: an autocommit statement runs as an optimistic transaction and is retried as a pessimistic one after a conflict. A second run (one TiKV node, 15 s) by TiDB's `tidb_session_transaction_duration_seconds_count`: 210,267 optimistic commits, 2,224 pessimistic, all 212,491 one-phase |

  So no workload of this study runs the classic two-phase commit in any volume, and the pessimistic one-phase
  path sees little: the retries of `oltp_update_index` (about 1% of its transactions) and under 2% of
  `oltp_read_write`'s. The split between async commit
  and one-phase commit for `oltp_read_write` depends on how many regions a transaction touches; the cluster's
  tables were ten times larger, so its transactions spanned at least as many regions. Whether an acquired lock
  stayed in memory or went to the engine is not visible in these counters.
- **Load levels**: closed-loop client threads from light to saturation (e.g. 16, 64, 256, 1,024), as the raft-rs
  study's group 4; throughput and latency (p50, p99) per level; CPU of the TiKV processes.
- **Method**: one data set loaded once per cluster; the builds swapped in turn on the same data (the port does not
  change the storage format), their order rotated per repetition; repetitions, paired ratios and bootstrap
  intervals as in the other studies (`summarize.py`). The first run (§6): three repetitions, 2.5 hours for two
  builds; the second (§7): three builds in a Latin square, 3.8 hours.

## 3. B1: the transaction layer in TiKV

The port as a fork, the way smoltcp's and openraft's are measured: the port's files mounted over TiKV's
(`src/storage/txn`, `src/storage/mvcc`, `components/txn_types`, the lock manager's ported parts), the ghost code
erased by `verus!` in a plain cargo build, TiKV's own scheduler threads, raftstore and RocksDB around them.
What has to be mapped back (port-audit's T ledger):
- the shims (`tikv_util`, `codec`, `farmhash`, `metrics` as a no-op) to TiKV's own crates;
- T9's removal of the latch slots' `Mutex` (the port's latches are reached through `&mut self`, slots taken out
  and put back): TiKV's scheduler shares the latches across threads, so the fork restores the slot mutex around
  the same sequential core;
- the scheduler and task modules, ported as item subsets, and the 20 commands outside the gate: TiKV's own code;
- the commands the port verified run the port's code; the rest run TiKV's.
Correctness before measurement: TiKV's own tests of the storage and transaction modules on the fork, and the
witness scenarios of `scripts/exp/`.

**The toolchain (settled 2026-11-03).** TiKV v8.5.8 pins `nightly-2026-01-30`; the port is compiled with Verus
0.2026.10.18 (rustc 1.99.1), and vstd builds with cargo on that stable rustc (as smoltcp's fork does). TiKV v8.5.8
builds on rustc 1.99.1 (`scripts/bench/tikv/perf/build_tikv.sh`, a c7i.8xlarge, 2026-11-03): `tikv-server
--version` reports 8.5.8, `a1fdd6a`, rustc 1.99.1, the release features. What it took, applied to every build of
the study alike:
- TiKV's plain release path (`TIKV_FRAME_POINTER=0`): the default one rebuilds std with frame pointers
  (`-Z build-std`) and passes cargo's `--out-dir`, which 1.99's cargo renamed; frame pointers serve profiling;
- `RUSTC_BOOTSTRAP` set to the 34 crates that use nightly features (TiKV's own, `raft_engine`, `librocksdb_sys`,
  `tokio_futures`, `rocksdb`), not globally: rustix 0.36's build script otherwise switches on internal attributes
  1.99 no longer has (and caches the probe: its build output must be cleared when the setting changes);
- GCC 11 for C and C++: grpcio-sys's bundled abseil (2021) misses `<cstdint>` under GCC 13; `libgflags-dev` for
  titan's CMake;
- `tikv-compat-1.99.patch`, one line: `core::io::BorrowedBuf` gained an element type (`BorrowedBuf<'_, u8>`).
So B0 is v8.5.8 as built here, not the released binary (which is built with TiKV's nightly and frame pointers).

### 3.1 The design of B1 (decided with the user, 2026-11-03)

B1 runs the port's verified concurrency, not only its decision core. The port's concurrent host (CHost,
`scheduler.rs` §T2-4c) has two layers: a model of the storage engine (`RwLock<ECell<E>>`: the engine behind one lock,
each command's effect applied synchronously under it) and the concurrent scheduler `CTxnSchedulerInner` (the task
slots behind vstd `RwLock`s, the atomic id allocator, the concurrent latches `CLatches`, all `&self`). The second
layer replaces TiKV's `TxnSchedulerInner`, field for field; the first is TiKV's real engine (RocksDB under
raftstore). So B1 is:
- **the port's**: `CTxnSchedulerInner` (`gen_id`, `schedule_command`, `execute` / `next_ready`, `fail_fast_or_check_
  deadline`, `release_latches`, `try_to_wake_up`, `acquire_lock_on_wakeup`, `on_read_finished`, `on_write_finished`,
  `finish_with_err`, `check_task_deadline_exceeded`), `clatch.rs`, the commands and actions, MVCC, `txn_types`;
- **TiKV's (the host's glue)**: `TxnScheduler`'s asynchronous steps (`run_cmd`, getting the snapshot, `process`,
  `process_write`'s write through `Engine::async_write` and raftstore, the callbacks), the thread pool, the engine.
- **The joints.** The port models the worker pool as a queue (`execute` enqueues, `next_ready` dequeues; CHost's
  workers poll it): the glue pairs each `execute` with one future spawned on TiKV's pool that takes `next_ready` and
  runs it. The ghost tokens (`Tracked<CmdTok>`, erased to nothing) are passed along as dummies. CHost's engine lock
  becomes a host contract: a command's write batch is atomic and the effects take hold in the engine's order (RocksDB
  write batches, raftstore's apply order), each snapshot a prefix of it.
- **To watch**: the slot locks are vstd's `RwLock` (TiKV: `parking_lot::Mutex`); if they cost anything under
  contention, that is a cost of the verified code and is measured as such.

The shims (survey of 2026-11-03, all of `src/ports/tikv/shims/`): the verbatim ones (codec, farmhash, fxhash,
`tikv_util`'s codec, keybuilder, deadline, lru) and the hand-written ones with the real API (bitflags, byteorder,
error_code, log_wrappers, slog, crossbeam, parking_lot, the logging macros, which the fork maps back to TiKV's, so
B1 logs what B0 logs) map to the real crates. kvproto's stand-in structs map to the real ones (the ported code calls
the generated accessors). The port-only helpers stay as a fork-local module: `concurrency_manager`'s `cm_*` (the real
`with_lock` closure split into lock / unlock calls, `external_body` in the port; they need the crate's private
`lock_store`, so they are added to the real crate as a small trusted extension), `tikv_util`'s
`saturating_elapsed_nanos` / `saturating_nanos_since`, `engine_traits::NoMetrics`, raftstore's `insert_entry`. Type
seams to bridge: `surface::host_types::DynError` in the `Other` variants of three error enums (TiKV's code builds
`Other(box_err!(..))`), `stats::Counter` in place of `usize`, `HashMap::new()` on the real fx-hashed map, the stand-in
`SmallVec<T>`. The commands the seed excluded (atomic store, compare-and-swap, flashback, flush, the two MVCC
queries, pause) go back into the command hub from TiKV's sources: TiKV's other code builds them.

### 3.2 The fork, step core (2026-11-03)

`scripts/bench/tikv/perf/make_fork.py --step core` writes TiKV v8.5.8 with the port's files merged in (the 39 files of
`port_seed_tikv.py`'s list for the `tikv` and `txn_types` crates), TiKV's scheduler, task and latch still in place.
How each file is formed: a three-way merge, base = the seeder's output on TiKV's file (TiKV's side first put in the
same expanded-thiserror form), ours = the port's file, theirs = TiKV's, all mapped back to TiKV's paths; where the
port edited, its text; elsewhere TiKV's (the eight commands the seeder excluded, and their dispatch, come back).
Conflict hunks keep the port's side with the seeder's dropped declarations restored; TiKV's side left out (18 lines,
`FORK-CONFLICTS.txt`): the three re-exports this step keeps as TiKV's and the original `with_lock` closure the port's
helpers replace. Then the fork-only edits, all in the script: imports of ghost items guarded by path
(`ghost_imports.py`), the surface mounted with only `host_types` (`DynError`) compiled, the spec verifier-only, the
statistics counters back to `usize`, the real concurrency manager given a slot lock for the port's split `with_lock`
(`fork/concurrency_manager_slot.rs`, trusted as the port's `cm_*` helpers are), `proc-macro2` 1.0.107 and
`synstructure` 0.13.2 in the lockfile (compile-time crates Verus's macros need).

**Checks.** `cargo check -p tikv-server` passes. TiKV's own unit tests of `storage::txn` and `storage::mvcc` on the
fork (debug, rustc 1.99.1): **308 passed, 5 failed, 1 ignored**. The five are exactly the five existing tests the
verified fixes change (`fixes.md`, "Existing tests the fixes change": `test_commit_pessimistic_lock`,
`test_pessimistic_lock`, `test_lock_with_conflict`, `test_check_txn_status_resolving_primary_pessimistic_lock`,
`test_check_async_commit_secondary_locks`), each failing on the fixed behaviour (`TxnLockNotFound` for a commit over a
bare pessimistic lock, `Committed` for an acquire after the transaction's own commit). The fork's decision core
behaves as TiKV with the fixes.

### 3.3 The fork, step sched: B1 (2026-11-03)

`make_fork.py --step sched` is step core plus the port's concurrent scheduler in place of TiKV's (§3.1).

**What is mounted.**
- The port's `task.rs` and `latch.rs` are merged like the other 39 files. TiKV's `Task::allocate` (the memory quota,
  which the port leaves to the host) is appended (`fork/task_allocate.rs`).
- The port's `scheduler.rs` is mounted whole beside TiKV's, as `storage::txn::cscheduler`, with the modules it needs
  (`clatch`, `sched_view`, `sched_ghost`, `sched_store`). Taken out (`CSCHED_DROP`): the port's models of the host,
  which TiKV's real host replaces. These are the sequential scheduler and its driver `Host`; the concurrent driver
  `CHost` over the model engine (`ECell`), with the inner struct's calls under the model engine's lock (`agree_c`,
  `effect_c`, ...); and the constructor with the shims' values (`cnew_for_port`). What stays is
  `CTxnSchedulerInner` with every exec method, `TaskContext`, `SchedulerTaskCallback`, `SchedulerDetails`, and the
  verified constructor of the concurrent parts, `cnew_parts`.
- The port's model of the worker pool, the ready queue its pool cell holds, becomes `sched_pool_model`. TiKV's
  `sched_pool.rs` stays.
- The spec (`protocol`) and the surface's `views` and `store` are compiled in this build. The ghost state's types
  (`Entry`, `TCfg`, `MvccView`) appear inside the `Tracked` / `Ghost` wrappers of exec signatures, and Verus keeps
  datatypes in a plain build (only spec and proof bodies are erased).

**TiKV's `scheduler.rs` as the glue** (`fork/scheduler-glue.patch`, 727 lines out, 221 in, plus the tests' adaptation):
- `TxnScheduler.inner` is `Arc<CTxnSchedulerInner<L>>`, built from `cnew_parts` and TiKV's configuration. TiKV's
  worker pool sits beside it.
- TiKV's `TaskContext`, `TxnSchedulerInner`, `release_latches`, `try_to_wake_up`, `acquire_lock_on_wakeup`,
  `finish_with_err`, `on_read_finished`, `on_write_finished` and the deadline check are gone. Their callers call the
  port's methods, with `Tracked::assume_new()` for the erased ghost tokens.
- Kept as TiKV's: `run_cmd` with admission and flow control, `execute`'s future (the snapshot, then the port's
  `check_task_deadline_exceeded` and `try_own_c`), `process`, `process_write`, `handle_task`, the async write with
  its early replies (the port's `take_task_cb`), and the lock-wait handlers. The handlers reach a context through the
  port's slot lock.
- **The pool joint.** The port's `execute` queues a ready task in its pool cell, and its `fail_fast_or_check_deadline`
  notes a parked command there. After each call into the port that can schedule or wake a command, the calling thread
  drains the queue onto TiKV's pool: one spawned future per task, as TiKV spawns one per `execute`. After a call
  that can park one, it also spawns TiKV's precheck and deadline wait for each parked command. The deadline event is
  the port's `host_deadline_exceeded`.
- **Outside the gate, TiKV's code inside the port's stubs** (`CSCHED_EDITS`). Two of the port's `external_body`
  pessimistic-lock bodies are an `unreachable!` once a write acquires locks while requests wait, and a no-op wake-up.
  The fork gives them TiKV's code: the lock-wait queues' update, and the resumed acquire that takes the released
  latches over (the verified latches' `keep_latches_for_next_cmd`). One difference: TiKV spawns the queues' update on
  the high-priority pool from 30 locks up; the port's inner struct has no pool handle, so the fork updates inline.

**What the verified code costs, structurally.** The port's locks are vstd's `RwLock`, a spin lock with no backoff, in
place of `parking_lot::Mutex`, and its task slots are not cache-padded. The pool cell is one global lock, taken by
every enqueue and dequeue. These are costs of the verified code and are measured as such (§7).

**Checks.** `cargo check -p tikv-server` passes; step core still does after the step's script changes. TiKV's unit
tests of `storage::txn` and `storage::mvcc` (debug, rustc 1.99.1) give **308 passed, 5 failed, 1 ignored**, as at
step core, once the defect below is fixed (before it: 307 passed and one test aborting the run):
- The five failures are step core's five (the fixes' changed behaviour).
- TiKV's nine scheduler tests run on the glue and pass: the latches per command kind, the deadline while parked, the
  precheck's early reply (`test_schedule_command_with_fail_fast_mode`), the pool's deadline, flow control, the
  expired queue (`test_accumulate_many_expired_commands`, after the fix), the lock modes, the in-memory shared-lock
  case, the memory quota.
- TiKV's four latch tests run against the port's concurrent latches (`fork/clatch_tests.rs`, TiKV's tests over a thin
  wrapper) and pass, the partial releases with `keep_latches_for_next_cmd` included. The merged `latch.rs`'s own tests
  are the sequential latches', which the fork does not run, and are compiled out.
- Before the fix, **`test_accumulate_many_expired_commands` overflowed the stack and aborted the test process**. It
  passes at step core, on TiKV's scheduler.

**A defect of the port, found by this step.** The test queues 65,536 commands behind one held latch, lets their
deadlines pass, and releases the latch. TiKV's `try_to_wake_up` spawns the error finish of a woken command whose
deadline passed onto the pool, "to avoid stack overflow when many queuing tasks fail successively". The port runs it
inline (`port-audit.md`, the T3 row: "the spawned error reply of `try_to_wake_up` run inline (a stack-depth
matter)", listed as an equivalent form). It is not equivalent. Each expired waiter's finish releases its latches,
which wakes the next, so the chain is one recursion `release_latches` → `try_to_wake_up` → `finish_with_err` →
`release_latches` as deep as the queue. A hot key with a long queue of expired commands aborts TiKV.

The proof does not cover it. The recursive group carries `exec_allows_no_decreases_clause` and is verified for partial
correctness only (port-audit.md, the "(proof)" row), and stack depth is not in Verus's model.

**Fixed (2026-11-03, the user's call: fix before measuring; port-audit.md §4.139).** TiKV's shape: the woken command's
error finish goes to the pool. The port's pool cell gains a third queue beside the ready tasks and the parked
commands, the deferred finishes, with their `Finishing` tokens in the cell. `try_to_wake_up` queues the finish
(`defer_finish`) instead of running it; a pool thread takes it (`next_finish`) and runs `finish_with_err` from its own
stack. In the verified concurrent host that is `CHost`'s worker; in the fork it is the glue's `drain`, one spawned
future per entry, as TiKV spawns one. Both new methods are verified: the scheduler module is 115 verified, 0 errors
(113 before). The cell holds each command's only token, so entries stay distinct (`GhostIPointsTo::disjoint`).

**Release build and smoke (2026-11-03).** B1 builds in release (`build_tikv.sh`, the same profile and features as B0
and B1-core). On one machine (`smoke.sh`: a playground with B1's `tikv-server`, go-ycsb A/B/C/F, sysbench
`oltp_read_write` and `oltp_update_index` through TiDB) every run completes with no errors, and TiKV logs no FATAL line
and no panic. The smoke's sysbench throughput is lower than B0's (422 against 530 transactions/s for `oltp_read_write`,
1,164 against 1,338 for `oltp_update_index`; B1-core 488 and 1,322). Those are single 20 s runs on one machine at
different times, not a measurement; the cluster run (§7) decides.

## 4. B2 and B3: raft-rs in TiKV

The port of raft-rs mounted as TiKV's `raft` crate (TiKV's `[patch.crates-io] raft`). The interface survey
(2026-11-04, [`b2-survey.md`](b2-survey.md)), in short:
- TiKV v8.5.8 pins the commit the port is measured against (`ad13f3d`). The 26 `RawNode` methods TiKV calls exist
  in the port with raft-rs's signatures; the `Storage` trait's methods are raft-rs's.
- TiKV's wire and disk formats are raft-proto's protobuf types; the port's `eraftpb` is its own. The survey
  recommended compiling the port over raft-proto; the build converts at the boundary instead (§4.1).
- TiKV reaches into raft's state at about 290 sites past the API, with writes on recovery, merge and the
  transfer-leader handshake.
- Four port behaviours stop TiKV as it is: the refused empty `ConfState` (every new replica), the removed
  `DerefMut`, the port's `ConfChange` layout, the hash aliases.
- **No TiKV raft group stays inside the gate**: every region starts outside the gated constructors and leaves the
  static universe at its first membership change; the leader sends before persisting (B45); entry reads are
  asynchronous on a cache miss. B2 measures the port's code and TiKV's tests on it, not a certified raft group.
- Estimate: 6-9 working days to a measured B2, B3 nearly free after it.

### 4.1 B3: the port as TiKV's `raft` crate (2026-11-04)

The user's call (2026-11-04): integrate for the measurement only (TiKV need not meet raft-rs's caller contracts), and
go straight to B3, B1 with the port of raft-rs. B2 is not built: B3 against B1 gives the raft layer's share.
`make_fork.py --step sched --raft` writes B1's tree plus the crate `components/raft_port` (`make_raft.py`) and points
the workspace's `raft` at it.

**The crate.**
- The port's files, unchanged, at their own path `crate::ports::raftrs`, and the spec they name (`src/protocol/Raft`,
  the fourteen `ghost_log_*.rs`, `common/collections/sets.rs`): Verus keeps datatypes in a plain build and the ghost
  fields' types come from the spec. The `verus!` macro erases spec and proof code. 615 imported names of erased items
  are guarded (`ghost_imports.py`, which now follows glob re-exports and runs to a fixpoint), and the port's
  `cfg(feature = ..)`s are renamed, so that the raft-rs features TiKV asks for do not switch on code that is off
  under Verus.
- Three edits of the port (`PORT_EDITS`): `DerefMut` for `Raft` back (T4-a removed it; TiKV writes through it);
  `Raft::new` accepts an empty `ConfState`, as raft-rs does (A11-2 refused it; every new replica has one); the type
  `Changer` returns exported for the facade.
- The facade (`fork/raft_facade.rs`, trusted glue like B1's scheduler glue): raft-rs's API over raft-proto's types at
  the crate root. `RawNode` derefs to the port's, so TiKV's reads and writes through `raft_group.raft` reach the
  port's fields unchanged. Every method TiKV calls is defined with raft-rs's signature and converts. `Storage` is
  raft-rs's trait, adapted to the port's by `PortStore`. `Ready`, `LightReady`, `Status` and the errors are raft-rs's.
  A conf-change payload is re-encoded where it crosses: the port's layout inside, protobuf outside. `snap()` hands
  out a stand-in reference, since TiKV reads only whether it is `Some`.
- Copies: raft-proto to port takes the `Bytes` buffer when it is the only owner, else copies it (inbound appends,
  `Storage::entries`). Port to raft-proto shares it (`Bytes::from_owner`). The port does not log (its unit logger);
  raft-rs logs its events into TiKV's logger in B0 and B1.
- Why not the survey's (b), the port over raft-proto: the orphan rule forbids the port's trait impls (vstd's `View`)
  and inherent impls on raft-proto's types, and the port's `Snapshot` carries a ghost field. Reversing the shim would
  rewrite the port's exec code; converting leaves the verified code as it is.

**25 edits of TiKV** (`RAFT_TIKV_SUBS`, raftstore and raftstore-v2): 9 `has_quorum` calls with TiKV's id set
(converted to the port's hasher), 4 `Union::iter` (a `Vec` in the port), 6 hand-built messages pushed into
`raft.msgs`, commit merge's `maybe_append` and log read (2 + 2), and 2 calls to `become_follower` whose argument is
now read first (through the deref, `raft_group.raft` borrows the node mutably).

**Checks** (this machine, under `/dev/shm`, rustc 1.99.1, debug builds; B0 is the pinned tree built the same way):
- `cargo check -p tikv-server` passes. `make_fork.py --step sched --raft` reproduces the checked sources exactly.
- raftstore's unit tests: 250 passed, 1 failed (`split_controller::test_hub`), the same as B0. With `TMPDIR` on
  the nearly full root disk, the SST-ingest tests fail on both. A second B3 run failed `test_full_compact_deletes`,
  which passes 3/3 alone on both builds. raftstore-v2: 19 passed.
- Integration tests (`tests/integrations`, the 658 of `raftstore::`, `storage::` and `server::`, six at a time;
  24 at a time ran out of memory maps): B3 633 passed, 24 failed, 1 ignored. B0: 15 failed (its run stopped after
  609 tests). Twelve fail on both: nine of `test_scale_pool`, `test_node_base_merge`, `test_flush_before_stop`,
  `test_query_stats`. Of B3's other twelve, six pass 3/3 alone (two merges, a split during read index, a random
  restart, a pool resize, a tombstone; B0 fails the last once alone). Six fail on every run of B3 and pass on B0:
  `test_unsafe_recovery`'s `force_leader_for_learner`, `auto_promote_learner` and `already_in_joint_state`, each on
  raftstore and raftstore-v2.

**Those six are the port's fixes** (`../raftrs/fixes.md`). With F7 switched off in the fork (`hup`'s check of
`promotable`), the four force-leader tests pass; with F5/F6 off as well (`post_conf_change` steps down a leader that
removed or demoted itself), the two joint-state tests pass too. TiKV's unsafe recovery relies on what these fixes
remove: force leader makes a learner campaign (F7), and finishes a joint change through a leader that has just
demoted itself (F5/F6), with TiKV forcing the commit index itself (`maybe_force_forward_commit_index`). Unsafe
recovery is an operator's path after a majority is lost; the measured workloads do not reach it, and B3 keeps the
fixes. **For the upstream drafts** 03 (F7) and 05 (F5/F6, the comment on #584): they should say that TiKV's force
leader depends on the behaviour they change (not posted; the user's decision).

## 5. Order

1. The environment with B0: the build machine, our build of v8.5.8, the cluster, go-ycsb and sysbench, the run
   scripts; a smoke run.
2. B1: the feasibility day, the fork, its tests, then B0 against B1.
3. In parallel with 2: the raft-rs interface survey; then a decision on B2 and B3.

The local machine cannot build TiKV (a release build needs 20-40 GB; 13 GB are free): builds run on AWS.

Done (2026-11-03): 1 and 2: the fork's step core and step sched (B1), their tests, B0 against B1-core (§6), and B0,
B1-core and B1 on one cluster (§7). 3, the raft-rs interface survey, done 2026-11-04 (§4,
`b2-survey.md`); the decision on B2 and B3 is open. Also open, if wanted: a profile that isolates B1's sysbench cost
(§7). B3 built and measured with B0 and B1 (§4.1, §8, 2026-11-04). The AWS resources are terminated (§8).

## 6. Results: B0 against B1-core (AWS, 2026-11-03)

**Setup.** AWS us-east-1a, one cluster placement group: three TiKV nodes (c6id.4xlarge, 16 vCPUs, 32 GiB, the data
on the local NVMe), PD and TiDB on one c7i.8xlarge, the client on a c7i.4xlarge; `tiup cluster` at v8.5.8 with the
build's `tikv-server` patched in (`scripts/bench/tikv/perf/cluster.py`). Data loaded once: go-ycsb's 5,000,000
records of 1 KB (TiKV's transactional API), sysbench's 16 tables of 1,000,000 rows (through TiDB); the builds swapped
offline on the same data. After each swap a 60 s warm-up (go-ycsb C, 64 threads: the block cache starts cold after
the restart); each configuration 60 s (sysbench after a 10 s warm-up run of its own). The grid: go-ycsb A, B, C, F and
sysbench `oltp_point_select`, `oltp_read_write`, `oltp_update_index`, each at 16, 64 and 256 client threads. Three
repetitions, the builds in rotated order: 126 runs, 15:14-17:41 UTC, none failed. Raw rows
`perf-data/cluster-b0-b1core.csv`; every table (median per build, paired ratio with its bootstrap 95% interval, per
configuration, for throughput, p99 and errors) `perf-data/cluster-b0-b1core.md` (`summarize.py`); the figure
`perf-data/perf-ratios.{pdf,png}` (`plot.py`).

**What b1core runs** (§3.2): the port's commands and actions, its MVCC (the transaction, the reader, the point getter,
the scanner) and `txn_types`, inside TiKV's scheduler, latches and task. The reads of both workloads go through the
port's point getter; the writes through its prewrite / commit / pessimistic-lock actions.

Pooled ratios, b1core / b0, paired by repetition, over each workload's three thread counts (n = 9) and over every
configuration of a tool (sysbench n = 27, go-ycsb n = 36); above 1 is more:

| | throughput [95% CI] | p99 latency [95% CI] |
|---|---|---|
| sysbench, all | 1.008 [0.996, 1.029] | 1.000 [0.965, 1.018] |
| `oltp_point_select` | 1.002 [0.941, 1.038] | 1.000 [0.918, 1.060] |
| `oltp_read_write` | 0.999 [0.900, 1.081] | 1.000 [0.965, 1.056] |
| `oltp_update_index` | 1.028 [0.996, 1.039] | 0.984 [0.947, 1.018] |
| go-ycsb, all | **0.990 [0.968, 0.999]** | **1.018 [1.003, 1.040]** |
| A (50% reads, 50% updates) | 0.997 [0.925, 1.034] | **1.029 [1.007, 1.051]** |
| B (95% reads) | 0.976 [0.956, 1.001] | 1.019 [0.995, 1.047] |
| C (reads only) | 0.979 [0.928, 1.020] | 0.997 [0.983, 1.130] |
| F (read-modify-write) | 0.992 [0.959, 1.015] | 1.004 [0.990, 1.073] |

Bold: the interval excludes 1.

- **sysbench through TiDB (pessimistic transactions, the PL line's commands): no cost.** Throughput and p99 latency
  equal pooled and per workload. Of the nine configurations one interval excludes 1, `oltp_update_index` at 64
  threads, 2.9% in b1core's favour. No ignored errors in either build.
- **go-ycsb on TiKV's transactional API (optimistic): within 1-2%.** Pooled, b1core's throughput is 1.0% lower (the
  interval just excludes 1) and its p99 1.8% higher. Per configuration three of the twelve intervals exclude 1, all
  in b0's favour: B at 16 threads (-4.4%), B at 64 (-0.8%), F at 256 (-0.8%). The failed operations are the same in
  both builds (about one per client thread, the operation in flight when the run is stopped).
- **Noise and run order.** A configuration's three ratios spread by up to ±10% at 16 threads, so a single
  configuration's interval is wide. With two builds and three repetitions the rotation is unbalanced: the sequence
  was b0, b1core | b1core, b0 | b0, b1core, and repetition 1, the one b1core opened, is the low one (median ratio
  0.959 over the 21 configurations, 17 below 1), against 0.999 and 1.013 in repetitions 0 and 2. A position effect
  of that size would be confounded with a 1-2% difference, so the go-ycsb difference is at the resolution of this
  design, not a measured cost. The next run uses a balanced order (every build in every position equally often).
- **Logs.** No FATAL line and no panic on the three TiKV nodes over the whole run. The ERROR lines are TiKV's
  ordinary ones: "monotonic time jumped back" at every restart (both builds') and 0-5 "failed to schedule split
  check" per node.
- **Not measured in this run**: TiKV's CPU per operation (§2). The next run collects it.

So the port's decision core runs at TiKV's speed inside a three-node cluster with its network and disks. What the
cluster does not yet run of the verified code is the concurrent scheduler (`CTxnSchedulerInner`, `CLatches`): the
scheduler step, B1 proper, measured in §7.

## 7. Results: B0, B1-core and B1 (AWS, run 3, 2026-11-03)

**Setup.** As §6, with three changes.
- **The TiKV nodes.** Three new c6id.4xlarge in us-east-1a, outside the placement group. For the restart the group
  had no c6id.4xlarge capacity (InsufficientInstanceCapacity, 16 attempts), and the account's IAM policy allows no
  other type for these nodes. PD/TiDB and the client stayed in the group. The cluster was deployed again and the data
  loaded again (19:37-19:41 UTC), so the absolute numbers are not comparable with §6's; the ratios are.
- **Three builds in a Latin square.** Repetition r runs the builds rotated by r: b0, b1core, b1 | b1core, b1, b0 |
  b1, b0, b1core. Every build holds every position once (§6's two-build order did not).
- **TiKV's CPU per run.** The three nodes' user + system CPU (`/proc/<pid>/stat` of `tikv-server`, read over ssh
  before and after the measured 60 s), divided by the run's completed operations (go-ycsb's `total_count`) or
  transactions (sysbench's transactions/s x 60): `cpu_us_per_op` in `summarize.py`.

189 runs, 19:43-23:29 UTC, none failed: sysbench reported no ignored errors and exited 0 in every run, and go-ycsb's
failed operations are the usual one per client thread at the stop. TiKV's logs were not read before the cluster was
terminated; no run shows the burst of failed operations a TiKV restart causes. Raw rows `perf-data/cluster-run3.csv`;
every table (per configuration, throughput, p99, errors and CPU per operation) `perf-data/cluster-run3.md`; the
figures `perf-data/perf-run3-throughput.{pdf,png}` and `perf-data/perf-run3-cpu.{pdf,png}` (`plot.py --builds
b1core,b1 --metric throughput|cpu`). The binaries, sha256 of `tikv-server`: b0 `fcf4985f`, b1core `f8cb8816`, b1
`bf669be9`.

**What b1 runs beyond b1core** (§3.3): the port's concurrent scheduler, `CTxnSchedulerInner` (the task slots,
`CLatches`, the pool cell with the ready queue, the parked commands and the deferred finishes), under TiKV's
`scheduler.rs` as the glue. TiKV's worker pool, its lock-wait queues, admission and flow control stay TiKV's.

Pooled ratios, build / b0, paired by repetition, over each workload's three thread counts (n = 9) and over every
configuration of a tool (sysbench n = 27, go-ycsb n = 36); above 1 is more:

| | b1core throughput | b1 throughput | b1core p99 | b1 p99 | b1core CPU / op | b1 CPU / op |
|---|---|---|---|---|---|---|
| sysbench, all | 0.997 [0.987, 1.016] | **0.974 [0.942, 0.995]** | 1.000 [0.982, 1.018] | 1.020 [1.000, 1.055] | **1.027 [1.011, 1.081]** | **1.086 [1.033, 1.164]** |
| `oltp_point_select` | 1.017 [0.985, 1.076] | 0.999 [0.972, 1.071] | 0.983 [0.821, 1.019] | 1.000 [0.821, 1.049] | 1.055 [0.989, 1.110] | **1.045 [1.009, 1.327]** |
| `oltp_read_write` | 0.993 [0.924, 1.015] | **0.942 [0.907, 0.988]** | 1.000 [0.982, 1.075] | 1.037 [0.982, 1.075] | 1.044 [0.981, 1.154] | **1.112 [1.017, 1.177]** |
| `oltp_update_index` | 0.988 [0.974, 1.023] | 0.958 [0.923, 1.001] | 1.018 [0.980, 1.094] | 1.039 [1.000, 1.156] | **1.025 [1.010, 1.066]** | **1.078 [1.019, 1.090]** |
| go-ycsb, all | 0.989 [0.977, 1.005] | 0.996 [0.982, 1.013] | **1.016 [1.002, 1.031]** | 1.003 [0.992, 1.029] | 0.999 [0.955, 1.032] | 0.999 [0.961, 1.024] |
| A (50% reads, 50% updates) | 0.974 [0.951, 1.019] | 0.999 [0.926, 1.053] | **1.034 [1.009, 1.069]** | 1.008 [0.921, 1.091] | 1.029 [0.924, 1.081] | 0.986 [0.905, 1.044] |
| B (95% reads) | 0.989 [0.973, 1.054] | 1.017 [0.976, 1.076] | 1.022 [0.942, 1.048] | 0.988 [0.935, 1.040] | 0.968 [0.930, 1.060] | 0.955 [0.798, 1.020] |
| C (reads only) | 0.994 [0.967, 1.033] | 0.986 [0.958, 1.013] | 1.010 [0.916, 1.035] | 1.004 [0.996, 1.041] | 0.975 [0.851, 1.493] | 0.995 [0.868, 1.282] |
| F (read-modify-write) | 0.988 [0.963, 1.051] | 0.993 [0.966, 1.038] | 1.002 [0.948, 1.053] | 0.999 [0.978, 1.038] | 1.009 [0.946, 1.038] | 1.028 [0.999, 1.064] |

Bold: the interval excludes 1.

- **B1-core: on par, as in §6.** Throughput is equal pooled and per workload on both tools. Of the 21
  configurations three intervals exclude 1, each by under 3%: `oltp_point_select` at 16 threads (+1.6%),
  `oltp_read_write` at 256 (-0.9%), go-ycsb A at 256 (-2.7%). go-ycsb's p99 is 1.6% higher pooled,
  close to §6's 1.8%. Two of its small differences do not survive dropping repetition 0 (below): the go-ycsb p99
  (1.000 [0.948, 1.016]) and the sysbench CPU per transaction (1.023 [0.997, 1.055]).
- **B1: on par on go-ycsb, a cost on sysbench.** On go-ycsb, throughput, p99 and CPU per operation are equal pooled
  and per workload. On sysbench, throughput is 2.6% lower pooled and TiKV spends 8.6% more CPU per transaction. The
  cost sits in `oltp_read_write`: -8.5% at 16 threads, -5.8% at 64, -1.2% at 256 (all three intervals exclude 1),
  with 16-18% more CPU per transaction at 16 and 64 threads and a 7.5% higher p99 at 16. `oltp_update_index` loses
  6.2% at 256 threads, with 9% more CPU per transaction; `oltp_point_select` is equal in throughput.
- **Robust to the first block.** Repetition 0 began with b0 right after the load, and that block's TiKV CPU is 10-30%
  below the later blocks' at equal throughput (e.g. `oltp_point_select` at 64 threads: 557 CPU seconds against 805
  and 790). Without repetition 0 (n = 6 per workload, 18 and 24 per tool), B1's sysbench cost stays: throughput
  0.973 [0.939, 0.991], `oltp_read_write` 0.935 [0.898, 0.983], p99 1.038 [1.009, 1.073], CPU per transaction
  1.040 [1.019, 1.103] (`oltp_read_write` 1.103 [1.025, 1.170]). go-ycsb stays equal for both builds (b1core
  1.005 [0.989, 1.033], b1 1.009 [0.996, 1.043]).
- **CPU per operation is a weak measure on go-ycsb.** At 16 threads TiKV's background CPU (raftstore ticks,
  compaction, GC) dominates a run's CPU, and per-configuration intervals reach 1.3-1.9. Without repetition 0, both
  builds' pooled go-ycsb CPU ratios move below 1 (0.954 and 0.965). Of the CPU results only sysbench's for B1 holds
  both ways.

**Where B1's sysbench cost can come from (not isolated).** `oltp_read_write` runs explicit transactions, TiDB's
pessimistic path: per transaction several `AcquirePessimisticLock` commands, then `Prewrite` and `Commit`, each
through the scheduler. go-ycsb's optimistic transactions send `Prewrite` only (one-phase commit, §2); its reads, like
`oltp_point_select`'s, do not pass the scheduler. What B1 changes on that path (§3.3):
- the locks are spin locks with no backoff, and the pool cell is one lock per TiKV that every enqueue, dequeue and
  glue drain takes, where TiKV has per-slot `parking_lot` mutexes and hands a ready task straight to its pool;
- after each call into the port the calling thread drains the pool cell, an extra lock round trip per command even
  when nothing is queued;
- pessimistic-lock wake-ups run the port's latches and the fork's resumed-acquire body (TiKV's code inside the port's
  stub).

The loss at 16 threads, with p99 up, points to latency added per command. The loss at 256 threads of
`oltp_update_index`, with CPU up, points to contention. A single-machine profile taken during the smoke
(`oltp_update_index` at 64 threads on four small tables, `perf record` of the one `tikv-server`) put the port's
scheduler and latches at about 1.8% of TiKV's CPU, with no lock among the top symbols. That load was light, and it
does not account for 9%. Isolating the cost needs a profile of b0 and b1 under `oltp_read_write` (16 threads) and
`oltp_update_index` (256 threads) on the cluster. Not run.

So the verified concurrent scheduler runs TiKV's workloads in a three-node cluster with no failure and TiKV's own
scheduler tests passing (§3.3). Its cost is zero within the measurement on go-ycsb, and 2.6% of sysbench's throughput
(5.8% on `oltp_read_write`).

**AWS.** After the run every instance of the experiment (the build machine, the six TiKV nodes of runs 1 and 3, the
PD/TiDB node, the client), its security group and its placement group were deleted (2026-11-03). The
scripts rebuild the cluster: `cluster.py deploy`, `load`, `run`.

## 8. Results: B0, B1 and B3 (AWS, run 4, 2026-11-04)

**Setup.** As §7, with two changes. All three binaries were built on one machine (Ubuntu 24.04, rustc 1.99.1, gcc-11,
`make release`, the same environment as `build_tikv.sh`; §4.1), not on the AWS build machine: sha256 of
`tikv-server` b0 `2b59a0e9`, b1 `baf9247b`, b3 `ecdec48d`. And all five machines were in the placement group again,
the TiKV nodes included (`aws.sh up`). The cluster was deployed and loaded afresh (02:22-02:26 UTC). B3 got a smoke
run on it first (go-ycsb A and sysbench `oltp_read_write`, 64 threads, 30 s each: no errors). Then 189 runs, 02:30-
06:18 UTC, three repetitions in a Latin square (b0, b1, b3 | b1, b3, b0 | b3, b0, b1); none failed, sysbench reported
no ignored errors. On the three TiKV nodes, over the whole run: no FATAL line and no panic; the ERROR lines are TiKV's
ordinary ones (22 "monotonic time jumped back" per node, at the restarts, and 5-8 "failed to schedule split check").
Raw rows `perf-data/cluster-run4.csv`, every table `perf-data/cluster-run4.md`, the figures
`perf-data/perf-run4-throughput.{pdf,png}` and `perf-data/perf-run4-cpu.{pdf,png}`.

**What b3 runs beyond b1** (§4.1): the raft-rs port in place of raft-rs under raftstore, behind the facade. Every raft
group of every region runs the port's code. As `b2-survey.md` §6 says, none of them stays inside the gate.

Pooled ratios, paired by repetition, over each workload's three thread counts (n = 9) and every configuration of a
tool (sysbench n = 27, go-ycsb n = 36); above 1 is more. The last column is B3 against B1, the raft layer's share:

| | b1 / b0 throughput | b3 / b0 throughput | b3 / b1 throughput | b3 / b0 p99 | b3 / b1 p99 |
|---|---|---|---|---|---|
| sysbench, all | 1.009 [0.988, 1.036] | 1.007 [0.984, 1.025] | 1.003 [0.992, 1.018] | 1.000 [0.981, 1.018] | 1.000 [0.976, 1.019] |
| `oltp_point_select` | 0.988 [0.981, 1.036] | 0.993 [0.984, 1.125] | **1.005 [1.002, 1.075]** | 1.000 [0.913, 1.018] | 0.988 [0.880, 1.000] |
| `oltp_read_write` | 1.033 [0.924, 1.081] | 0.972 [0.917, 1.098] | 1.000 [0.888, 1.093] | 1.018 [0.866, 1.056] | 1.018 [0.914, 1.114] |
| `oltp_update_index` | 1.038 [0.991, 1.057] | 1.016 [0.933, 1.049] | 0.992 [0.941, 1.025] | 0.981 [0.820, 1.094] | 1.000 [0.931, 1.075] |
| go-ycsb, all | 1.002 [0.992, 1.013] | 0.998 [0.993, 1.009] | 0.995 [0.989, 1.001] | 1.004 [0.992, 1.015] | 1.000 [0.989, 1.017] |
| A (50% reads, 50% updates) | 0.980 [0.902, 1.015] | *0.975 [0.944, 0.997]* | 0.995 [0.966, 1.038] | *1.015 [1.003, 1.050]* | 0.993 [0.969, 1.035] |
| B (95% reads) | 0.992 [0.975, 1.068] | 0.982 [0.966, 1.048] | 0.988 [0.974, 1.052] | 1.019 [0.984, 1.073] | 1.022 [0.963, 1.054] |
| C (reads only) | 1.014 [0.998, 1.034] | **1.015 [1.001, 1.041]** | 1.000 [0.970, 1.027] | 0.987 [0.973, 1.005] | 0.998 [0.953, 1.016] |
| F (read-modify-write) | 1.007 [0.999, 1.013] | 1.001 [0.996, 1.059] | 0.997 [0.990, 1.020] | 0.998 [0.979, 1.007] | 1.002 [0.984, 1.017] |

Bold: the interval excludes 1 in the build's favour; italic: in the baseline's favour.

- **B3: on par with stock TiKV.** Pooled over every configuration, B3's throughput is 1.007 of B0's on sysbench and
  0.998 on go-ycsb, and its p99 1.000 and 1.004; every pooled interval includes 1. Per workload, two of the seven
  intervals exclude 1, by under 3% and in opposite directions: go-ycsb A 2.5% lower, C 1.5% higher.
- **The raft layer costs nothing measurable.** B3 against B1 (the same transaction layer, the port of raft-rs in place
  of raft-rs) is 1.003 [0.992, 1.018] on sysbench and 0.995 [0.989, 1.001] on go-ycsb. Its p99 is 1.000 on both
  tools. This includes the facade's conversions: every message, entry and Ready crosses between raft-proto's types
  and the port's (§4.1).
- **Per configuration, `oltp_read_write` is noisy.** Its per-repetition ratios swing by ±10-20% and depend on the
  position in the block. For example, b0 opened repetition 0 and was slow at 256 threads, so both builds read 1.22-1.29
  against it there. Without repetition 0, B3's `oltp_read_write` reads 0.94 and 0.92 at 16 and 64 threads, and B1's
  reads 1.06 and 1.02. Three repetitions do not resolve a difference below about 10% on this workload. The pooled
  ratios hold without repetition 0: sysbench B1 0.991 [0.985, 1.033], B3 0.985 [0.952, 1.000]; go-ycsb B1 0.998
  [0.988, 1.005], B3 0.997 [0.986, 1.003].
- **CPU per operation**: B3 against B1 is 0.997 [0.968, 1.061] on sysbench and 0.996 [0.961, 1.019] on go-ycsb.
  Against B0, B3's sysbench CPU per transaction is 6.2% higher (1.062 [1.012, 1.097]) and B1's 2.9% (1.029 [0.980,
  1.048]). As in §7, the measure is sensitive to background CPU, so only the B3/B1 ratios are clean.
- **B1's sysbench cost of §7 does not reproduce.** In run 3, B1 read 0.974 [0.942, 0.995] on sysbench (`oltp_read_write`
  0.942). Here it reads 1.009 [0.988, 1.036] (`oltp_read_write` 1.033 [0.924, 1.081]). Two things differ: run 3's TiKV
  nodes were outside the placement group, and its binaries came from the AWS build machine; here all three come from
  one machine in one session. Run 4's `oltp_read_write` noise (above) is
  as large as run 3's difference, so neither run settles a cost of a few percent on that workload. Pooled over
  sysbench, B1 is within -1.5% to +3.6% of B0 here.

So the verified transaction layer and the verified raft-rs together run TiKV's standard workloads on a three-node
cluster at stock TiKV's throughput and latency, within about 2% pooled. TiKV's own test suites pass on them as on
stock, except the six unsafe-recovery tests that the port's fixes F5-F7 change (§4.1).

**AWS.** `aws.sh down` terminated the five instances and deleted the placement group and the security group
(2026-11-04, 12:00 UTC). The cluster sat idle from the end of the run, 06:18, until then: the session that watched it
restarted, and its waiter was lost.

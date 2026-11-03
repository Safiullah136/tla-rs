# TiKV: the verified components inside a real TiKV cluster

> Started 2026-11-03 (branch `tikv-perf`, from `main` `3f06a92b`, the merge of `tikv-txn`). **Status: B0 builds on Verus's
> rustc (§3); B1's fork, step core, builds and passes TiKV's txn/MVCC tests but the five the fixes change (§3.2);
> the scheduler step is next.** The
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
| **B2** verified raft-rs | TiKV's | the port behind an adapter crate (§4) |
| **B3** both | the port | the port |

All four from the same source tree, toolchain and release profile (TiKV's: thin LTO, one codegen unit), built by
us; B0 is not the released binary.

## 2. Cluster and workloads

- **Cluster** (AWS, one placement group): three TiKV nodes (c6id.4xlarge, the data on the local NVMe), one node
  for PD and TiDB, one client machine. Deployed with `tiup cluster` at v8.5.8 with the build's `tikv-server`
  (the witnesses of `fixes.md` ran a patched binary the same way, under `tiup playground --kv.binpath`).
- **go-ycsb** against TiKV's transactional API (client-go, optimistic transactions: `Prewrite` / `Commit`):
  workloads A (50% reads, 50% updates), B (95/5), C (reads only), F (read-modify-write); Zipfian keys.
- **sysbench through TiDB** (TiDB's default pessimistic transactions: `AcquirePessimisticLock`, `Prewrite` with
  the pessimistic checks, `Commit`; the PL line's commands): `oltp_point_select`, `oltp_read_write`,
  `oltp_update_index`.
- **Load levels**: closed-loop client threads from light to saturation (e.g. 16, 64, 256, 1,024), as the raft-rs
  study's group 4; throughput and latency (p50, p99) per level; CPU of the TiKV processes.
- **Method**: one data set loaded once per cluster; the builds swapped in turn on the same data (the port does not
  change the storage format), their order rotated per repetition; repetitions, paired ratios and bootstrap
  intervals as in the other studies (`summarize.py`). The number of repetitions is set once a run's length is
  known.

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

## 4. B2: raft-rs in TiKV

An adapter crate with raft-rs 0.7's API over the port, put in place of TiKV's `[patch.crates-io] raft`. Known
obstacles, to be sized by the interface survey of `../raftrs/roadmap.md` §4 (1-2 days) before any code:
- **types**: TiKV uses raft-proto's protobuf types throughout (kvproto's `RaftMessage` carries an
  `eraftpb::Message`); the port has its own `eraftpb`. Every message and every entry batch crosses the boundary,
  and a conversion that copies would be charged to the port;
- **features outside the gate** that TiKV uses: snapshots (new peers, after splits), joint consensus, the
  asynchronous Ready (`on_persist_ready`), `skip_bcast_commit`, priorities. Their code is in the port (it is the
  whole crate) but not proved; the adapter calls the unchecked entry points (`step`, not `step_checked`, which
  refuses a snapshot), so those paths run unverified port code;
- **the `Storage` trait** differs from raft-rs's (the port models only what the proof needs); the adapter
  implements it over TiKV's `PeerStorage`;
- **contract B45**: TiKV's leader sends its messages before persisting, which the gate excludes
  (`../raftrs/perf.md` §6.4 measures that cost on raft-rs alone).

## 5. Order

1. The environment with B0: the build machine, our build of v8.5.8, the cluster, go-ycsb and sysbench, the run
   scripts; a smoke run.
2. B1: the feasibility day, the fork, its tests, then B0 against B1.
3. In parallel with 2: the raft-rs interface survey; then a decision on B2 and B3.

The local machine cannot build TiKV (a release build needs 20-40 GB; 13 GB are free): builds run on AWS.

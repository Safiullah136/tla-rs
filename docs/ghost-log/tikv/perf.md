# TiKV: the verified components inside a real TiKV cluster

> Started 2026-11-03 (branch `tikv-perf`, from `main` `3f06a92b`, the merge of `tikv-txn`). **Status: plan; B0
> builds on Verus's rustc (§3); the fork of B1 is next.** The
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

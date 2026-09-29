# Category 1, slice "transactions, replication, storage coordination": summary

Surveyed 2026-09-29. Per-candidate files are in this directory. Method for counts: shallow/sparse clones
under `../../repos/`, test modules stripped by `../../tools/notest.py` into `../../nt/`, then `cloc`
(code lines) and `grep -rEo '<pattern>' | wc -l`. Raw issue/PR dumps are in `../../data/`.

| candidate | stars / downloads | core LOC (non-test) | async fn / .await / unsafe / atomics in core | crisp safety property | spec source | bug signal | verdict |
|---|---|---|---|---|---|---|---|
| **TiKV txn (Percolator 2PC)** `src/storage/txn/actions` + commands | 16,889 ★; runs under TiDB | 2,017 (actions) / ≈4.6K with command logic + MvccTxn; ≈7.3K with reader + txn_types | **0 / 0 / 0 / 0** in actions and commands (the 10 "Atomic" hits are the name `RawAtomicStore`). Host scheduler: 6/17/7/15. ConcurrencyManager (async commit): SeqCst `AtomicU64 max_ts` + skiplist, unsafe in key_handle | atomicity (primary decided once, no commit/rollback mix) + snapshot isolation | **authors' TLA+** `pingcap/tla-plus/DistributedTransaction.tla` (891 lines, TLC, 10 invariants; opt+pess 2PC, CheckTxnStatus). No spec for async commit/1PC/shared locks | 65 `type/bug`+`sig/transaction` (14 critical, 29 major); about 23 safety bugs, e.g. #16620 atomicity (2024), #7364, #10468 Jepsen, #19864 (2026, open) | **Recommended** |
| **Materialize persist** (+ txn-wal) | 6,376 ★; not on crates.io; BSL licence | state.rs transitions 642; with Spine + diffs about 4–5K; all persist files 11,170; txn-wal 3,471 | state.rs 2/3/0/0; trace.rs and state_diff 0/0/0/0; all files 123/223/0/0 (2 atomic Ordering); txn-wal 50/114 | definiteness: append only when lower == upper; contents at t fixed once upper > t; exactly-once under Indeterminate CaS; since holds | normative state-machine list in `doc/developer/design/20220330_persist.md` §"Allowed state transitions"; Maelstrom list-append harness; no formal model | issues disabled; 129 merged "persist…fix" PRs, about 12 protocol-state (#12133, #15989, #22603 epoch fencing, #26969) | **Optional** |
| **delta-rs** commit + ConflictChecker | 3,328 ★; `deltalake` 3.14M dl | 1,875 (conflict_checker 555 sync) | checker 1/1/0/0; commit loop 3/24/0/0 | gap-free versioned log, each version written once; (write-)serializable per isolation level | Delta PROTOCOL.md + **Vanlightly TLA+** `delta_lake.tla` (651 lines, `ConsistentRead`) | 36 concurrency-titled bug issues; #3622 "Concurrent overwrite doesn't fail conflict checking" (2025), #1254, #3049 | **Optional** |
| **garage** layout migration + quorum tables | 4,602 ★ (mirror); garage_rpc 44.9K dl | 690 sync tracker core; 5,529 in the surveyed set | tracker core 0/0/0/**Relaxed AtomicUsize ack_lock**; set: 42/56/0/4 | read-after-write across layout changes (read ≥ acked write in CRDT order) | none (talks + in-repo Jepsen harness) | Forgejo `kind/correctness` 12, `scope/layout` 4; #495 RAW across layout change, #151 GC (open) | Optional (low) |
| **pgdog 2PC** coordinator | 5,534 ★ | about 1.8K | 33/82/0/5 (+ global Mutex singleton) | atomic commitment across shards; WAL recovery | textbook TwoPhase.tla only | young (2025-09); #1175 WAL cleanup on SIGTERM | Optional (bug-hunt only) |
| **neon safekeeper** | 23,154 ★; **repo frozen** (1 commit since 2026-06-29) | about 650 acceptor logic (safekeeper.rs 1,093 incl. codec); **proposer is 2,233 lines of C** | 8/20/0/0 (awaits only on trusted storage; tokio RwLock held across handler) | committed WAL never truncated; one leader per term | **authors' TLA+** static 517 + reconfig 350 lines, TLC logs (2.46B distinct states) | 43 "safekeeper in:title label:t/bug", mostly operational | No |
| **tikv/client-rust** | 427 ★; `tikv-client` 562K dl | 3,809 | 68/203/0/0 | (client half of Percolator) | same as TiKV | not assessed | No (async; production client is Go) |
| **fluvio** SPU replication | 5,260 ★ (now fluvio-community); `fluvio` 291K dl | 2,025 | 57/94/0/0 + 25 Mutex/RwLock | none maintained: **no epoch, no truncation** in code | Kafka TLA+ (Vanlightly) does not match | 21 "replica in:title", operational; dormant since 2026-05 | No |
| chroma wal3 | 29,407 ★ (Chroma) | 9,121 (manifest.rs 636 sync) | 314/390/2/9 | setsum-balanced manifest, no lost append | README invariants only | not assessed | No / weak Optional |
| quickwit ingest v2 | 11,685 ★ | 4,977 (+377 checkpoint) | 70/136/0/0 | (replication removed 2026-08-18) | none | not assessed | No |
| GreptimeDB region migration | 6,722 ★ | 4,504 | 73/132/0/0 | one writable leader per region (lease-based) | none | not assessed | No |
| Tansu/Nisshi | 1,875 ★ | protocol in SQL | 389+256+91 async fn | producer fencing (in SQL) | none | not assessed | No |

## Ranked recommendation (top 3 in this slice)
1. **TiKV transaction layer (Percolator 2PC)**. Pure sync per-command handlers, executed atomically
   under latches, with zero async/unsafe/atomics in the core. Raft-rs-sized, with an authors'
   model-checked TLA+ that names this module, and a live stream of critical atomicity bugs. It also
   stacks on our raft-rs result.
   *Biggest risk:* state outside the snapshot. The ConcurrencyManager (in-memory lock table + SeqCst
   `max_ts`) that async commit/1PC rely on, and raftstore's in-memory pessimistic locks, are shared
   cross-thread structures that the 2021 spec does not model. Mitigation: scope phase 1 to optimistic
   + pessimistic 2PC with those features gated off, and extend the spec (route A) for async commit later.
2. **Materialize persist**. The cleanest "one linearizable CaS per step" shape with pure transitions
   and a normative state-machine doc.
   *Biggest risk:* antichain/lattice genericity (`T: Timestamp + Lattice`, `Antichain`) plus the `Spine`
   would need a verified frontier library first. The BSL licence may also block publishing the port.
3. **delta-rs**. Very popular, with a sync conflict checker, a third-party TLA+ (Vanlightly) and a 2025
   conflict-checking bug.
   *Biggest risk:* the checker's soundness depends on DataFusion/Arrow predicate pruning that would
   have to be trusted wholesale, and the distributed part is thin (put-if-absent on the next version).

## Could not determine
- Which production users run async commit/1PC vs plain 2PC (TiDB defaults enable async commit and 1PC
  since v5.0, from memory; not verified here).
- Materialize bug history before issues were disabled (only PR titles used). Garage issue history only
  via Forgejo labels (unlabelled bugs are missed).
- Whether `wal3` on crates.io is Chroma's crate. pgdog/garage/materialize production-user lists.
- Whether the delta-rs non-DataFusion "no read-predicate conflict" branch is reachable (flagged, not verified).
- Qdrant, RisingWave, Databend, SurrealDB, sled were not cloned (reasons in `others-dropped.md`).

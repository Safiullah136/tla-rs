# TiKV transaction layer (Percolator 2PC) + tikv/client-rust

Surveyed 2026-09-29. Clone: `repos/tikv` (sparse: `src/storage`, `components/txn_types`,
`components/concurrency_manager`), HEAD 7709ab9d (2026-09-29). Test modules stripped with
`tools/notest.py` (drops `#[cfg(test)] mod …{}` and top-level `mod tests {}` blocks) into `nt/tikv`,
then `cloc`.

## Identity
- https://github.com/tikv/tikv: 16,889 stars, last push 2026-09-29, not archived, Apache-2.0
  (`gh api repos/tikv/tikv`). 70 commits between 2026-06-29 and 2026-09-29 (`commits?since=`). CNCF
  graduated. Runs in production under TiDB (PingCAP Cloud and many large deployments).
- The server side (this code) is the lock/commit participant of Percolator. The coordinator is the
  client: mostly Go (`tikv/client-go`, used by TiDB). There is also a Rust client, see the end of this file.

## Core protocol code (non-test code lines)
| part | files | code |
|---|---|---|
| Percolator actions | `src/storage/txn/actions/{prewrite 784, acquire_pessimistic_lock 473, check_txn_status 362, commit 191, cleanup 109, common 66, check_data_constraint 32}` | **2,017** |
| (other actions, out of scope) | flashback_to_version 285, gc 101, mvcc(debug) 55, mod 11 | 452 |
| per-command logic | `src/storage/txn/commands/{prewrite 811, acquire_pessimistic_lock 190, …_resumed 215, check_secondary_locks 203, check_txn_status 145, commit 81, cleanup 73, rollback 67, resolve_lock 134, resolve_lock_readphase 90, resolve_lock_lite 78, pessimistic_rollback 134, txn_heart_beat 109}` | 2,330 (+727 dispatcher in `mod.rs`) |
| write buffer | `src/storage/mvcc/txn.rs` (`MvccTxn`) | 265 |
| MVCC reads | `src/storage/mvcc/reader/reader.rs` 802, `point_getter.rs` 355 | 1,157 |
| types | `components/txn_types/src/{lock 925, write 316, types 505, timestamp 143}` | 1,889 |
| scheduler (host) | `src/storage/txn/{scheduler.rs 2,017, latch.rs 176}` | 2,193 |

Whole dirs, non-test: actions 2,469; commands 4,263; mvcc 4,084; txn_types 2,009 (`cloc` per dir on
`nt/tikv`). **Core to verify ≈ 2.0K (actions) to ≈ 4.6K (actions + command logic + MvccTxn)**. MVCC
reader and the lock/write encodings can sit behind trusted specs. That is raft-rs scale.

### Shape (grep -rEo … | wc -l on the non-test tree)
| scope | async fn | .await | tokio:: | unsafe | Atomic | Ordering:: | Mutex/RwLock | unwrap() | expect( | panic! | unreachable! | dyn |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| actions/ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 1 | 2 | 4 | 0 |
| commands/ | 0 | 0 | 0 | 0 | 10* | 0 | 0 | 12 | 2 | 3 | 5 | 3 |
| mvcc/ | 0 | 0 | 0 | 1† | 13† | 18† | 0 | 57 | 3 | 4 | 3 | 1 |
| txn_types/ | 0 | 0 | 0 | 2‡ | 2‡ | 0 | 0 | 30 | 1 | 5 | 3 | 1 |
| scheduler.rs (host) | 6 | 17 | 2 | 7 | 15 | 13 | 9 | 37 | 0 | 5 | 4 | 0 |

\* all 10 are the identifier `RawAtomicStore`, not atomics. † `consistency_check.rs` (off-core) and
`mvcc_read_tracker.rs` (Relaxed metrics counters), plus `cmp::Ordering`. ‡ `vec_transmute` in
`timestamp.rs` (a `TsSet` helper), plus an `AtomicBool` debug flag.
Other macros inside actions: `fail_point!` ×10, metrics counters ×65.

### How pure is the handler?
- Every action is a **synchronous function** of the form
  `fn commit<S: Snapshot>(txn: &mut MvccTxn, reader: &mut SnapshotReader<S>, key, commit_ts, …) -> MvccResult<…>`.
  It reads a consistent engine snapshot through `SnapshotReader` (`load_lock`, `get_txn_commit_record`,
  `seek_write`, …) and appends `Modify`s to `MvccTxn.modifies`. It does no I/O of its own.
- Each command implements `trait WriteCommand { fn process_write(self, snapshot: S, context) -> Result<WriteResult>; }`
  (`commands/mod.rs:876`), which is also synchronous.
- The scheduler is **async host code around a sync core**. It acquires per-key-hash **latches**
  (`latch.rs`: FIFO queues per slot, all-or-nothing acquire, `scheduler.rs:406/672`), takes a snapshot,
  runs `process_write`, submits `WriteResult` through `async_write` (Raft propose/apply), and releases
  latches after apply (`on_write_finished`). So **a command executes atomically with respect to every
  other command on its keys**. That gives one atomic spec action per command per region leader, with
  raft-rs (our previous case) underneath providing the replicated log.
- Exceptions that break "pure over snapshot":
  1. **ConcurrencyManager** (`components/concurrency_manager`, 1,346 lines). Async commit and 1PC need
     `max_ts` (`AtomicU64`, `fetch_max(SeqCst)`) plus an in-memory lock table (crossbeam skiplist, with
     `unsafe` in `key_handle.rs`). Prewrite calls `futures_executor::block_on(cm.lock_key(key))`
     (`actions/prewrite.rs:938`) and reads `max_ts` to compute `min_commit_ts`. Readers on other threads
     bump `max_ts` and check memory locks. This is the one real cross-thread interaction. The accesses
     are SeqCst and linearizable, so they can be modelled as atomic spec actions, but the async-commit
     proof has to reason about it.
  2. **In-memory pessimistic locks** (`PeerPessimisticLocks` in raftstore). Pessimistic locks may live
     only in leader memory rather than in CF_LOCK. Recent bugs involve exactly this (#19864, #16340,
     #18799).
  3. **Pending-lock overlay** in `MvccTxn` (`get_pending_lock_bytes`, used by batched resolve_lock).

## Crisp safety property
Transaction atomicity plus snapshot isolation: **for every start_ts, the primary key's fate is decided
exactly once (never both a commit record and a rollback record). Every key of a committed transaction is
eventually committed at the same commit_ts and none is ever rolled back. A read at ts sees exactly the
writes of transactions committed with commit_ts ≤ ts.**
The per-server fragments are `UniqueCommitOrAbort`, `CommitConsistency`, `AbortConsistency`,
`UniqueLockOrWrite`, `UniqueWrite`, and `Optimistic/PessimisticReadSnapshotIsolation` in
DistributedTransaction.tla.

## Spec availability (route B, partially)
`pingcap/tla-plus` (313 stars, last commit 2022-04-21; history from `gh api …/commits`):
| spec | lines | covers | model-checked |
|---|---|---|---|
| `DistributedTransaction/DistributedTransaction.tla` | 891 | optimistic + pessimistic 2PC, lock_key, prewrite (opt/pess), commit, rollback, **CheckTxnStatus**, collapsed/protected rollbacks, min_commit_ts, SI read checks. States in its README that it abstracts `src/storage/txn` | yes, TLC Test1–Test5 (2–3 keys, 3 clients); invariants: TypeOK, UniqueCommitOrAbort, CommitConsistency, AbortConsistency, WriteConsistency, UniqueLockOrWrite, UniqueWrite, Optimistic/PessimisticReadSnapshotIsolation, MsgTsConsistency |
| `Percolator/Percolator.tla` | 415 | classic Percolator, SI | TLC, 2018 |
| `ConcurrentPercolator`, `OptimizedCommitTS`, `CollapseRollbacks` | 455 / 459 / 507 | variants | TLC, 2018–2019 |
| `ResolvedTS/ResolvedTS.tla` | 240 | resolved-ts (stale-read watermark) | TLC MC.cfg, 2022 |
| `RaftMerge/RaftMerge.tla` | 538 | region merge | TLC, 2018 |
| `TwoPC/` | 178 + Coq | textbook 2PC with a TLAPS/Coq proof | proved |

**Not covered by any spec**: async commit, 1PC (`grep -ric 'async\|1pc\|secondaries' */*.tla` gives 0 in
every file), shared locks (added Jan 2026, tikv#19087 "Support shared lock for foreign key"), pipelined
DML (`flush`, generation), assertions, `last_change`. Async commit has a prose spec only
(`tikv/sig-transaction/design/async-commit/spec.md`, 9.5 KB, plus `parallel-commit-known-issues-and-solutions.md`).
Normative background: the Percolator paper (OSDI'10). Prior testing: Jepsen's TiDB 2.1.7 analysis
(2019), and PingCAP's own Jepsen/Elle-style testing (`tipocket`, list-append), which found #9208, #10468
and #10552.

## Bug signal
Query: `gh issue list -R tikv/tikv --label type/bug --label sig/transaction --state all` returns
**65 issues** (search API: severity/critical 14, major 29, moderate 14, minor 2). By title, about **23
are protocol-safety bugs in or next to this code**:
- #7364 (2020, critical) "Txn: collapsing the rollback record of pessimistic lock could cause inconsistency"
- #8589 (2020, major) "Async commit does not ensure linearizability"; #9526 (critical) "incompatibility between gc and async commit"
- #10468 (2021, critical) "Anomaly found by jepsen append workload"; #10552 "Lost update was detected by jepsen append"
- #14311 (2023, major) "Replayed pessimistic lock requests using `WakeUpModeForceLock` may lead to correctness issue"
- **#16620 (2024, critical) "`CheckTxnStatus` on primary key of optimistic transaction writing non-protected rollback can break transaction atomicity"**. This is exactly the kind of bug the invariant catches.
- #17728 (2024) "Resolved-ts must be strictly smaller than locks' min_commit_ts"; #18117 (2025) "Reads with max-ts may not see previous writes when async-apply-prewrite is enabled"
- #19393 (2026-02) "TiKV may return wrong `_tidb_commit_ts` for point-get and reverse-scan"; **#19864 (2026-07, open)** "Raft fallback can leave a stale in-memory pessimistic lock shadowing CF_LOCK"

Others in the 23: 7070, 8964, 9069, 9208, 10570, 11187, 11440, 14715, 15066, 16634, 16882, 18249.
Code age: actions date from the 2020 refactor (file headers say "Copyright 2020"). The Percolator core
is about 8 years old, but it is **still churning**: shared locks in 2026-01 (#19237, #19271, #19282,
#19304, #19313, #19402). 133 `shared_lock|SharedLocks|Either::` hits in actions alone. The project is
stable (v8.x), not 0.x.

## Effort and blockers
- **Port**: about 4–5K lines of sync code. Friction: generics over `S: Snapshot`, `tikv_util::Either`,
  a large `ErrorInner` enum, `fail_point!`/`info_or_error!`/metrics macros, protobuf types from
  `kvproto` (`Context`, `Assertion`, `PrewriteRequestPessimisticAction`). The reader (`SnapshotReader`,
  cursors over write CF) and lock/write encoding go behind `external_body` with specs over an abstract
  `(lock: Map<Key, Lock>, write: Map<(Key, commit_ts), Write>, data: Map<(Key, start_ts), Value>)`.
- **Spec**: start from DistributedTransaction.tla (route B) for optimistic/pessimistic 2PC and
  CheckTxnStatus. Async commit, 1PC and shared locks would need route A (write it ourselves), or be kept
  out by a gate (as with B-assumptions in raft-rs).
- **Composition**: one "node" per region leader. Clients (Go) are environment actions in the spec. SI
  and atomicity need client discipline (commit secondaries only after the primary, commit_ts from TSO).
  The spec already models clients, so this matches its structure. Nice narrative: the region's log is
  the raft-rs log we already verified.
- **Biggest blocker**: the state is not only CF_LOCK/CF_WRITE. The **in-memory lock table and max_ts of
  ConcurrencyManager** (async commit/1PC) and the **in-memory pessimistic locks** in raftstore are
  shared, cross-thread structures outside the snapshot. Either scope them out (optimistic + pessimistic
  2PC only, async commit/1PC/in-memory-pessimistic-lock disabled by config gate), or model them as
  linearizable atomic objects and extend the spec. Second risk: the spec is from 2021 and the code has
  moved on (shared locks, pipelined DML), so coupling will need spec widening.
- Rough effort: comparable to raft-rs A0–A6 for the 2PC subset. Async commit + 1PC is a second phase
  of similar size.

## Verdict: **Recommended** (top of this slice)
Pure synchronous handlers with an atomic-per-command execution model, zero async/unsafe/atomics in the
core, raft-rs-sized code, an authors' own model-checked TLA+ spec that names this exact module, and a
steady stream of critical atomicity bugs (#16620, #7364, #19864) show it fits the method well. It also
composes with our existing raft-rs result. The cost is scoping: async commit/1PC depend on a shared
in-memory ConcurrencyManager and have only a prose spec.

---

## tikv/client-rust (Rust transaction client / 2PC coordinator)
- https://github.com/tikv/client-rust: 427 stars, last push 2026-09-16, 11 commits since 2026-06-29.
  crates.io `tikv-client`: 562,116 downloads (136,904 recent), v0.4.0 (2026-02-07)
  (`curl https://crates.io/api/v1/crates/tikv-client`).
- `src/transaction/` non-test: **3,809 code lines** (transaction.rs 1,331, requests.rs 840, lock.rs 666,
  buffer.rs 520, …).
- Shape (non-test): `async fn` 68, `.await` 203, `tokio::` 17, `unwrap()` 87. The `unsafe` hits are
  the name `unsafe_destroy_range`, and the atomics are in tests. The 2PC coordinator (`Committer`:
  prewrite primary/secondaries, commit primary, then secondaries) and the lock resolver are
  **async state machines** spread across `.await` points.
- Verdict for this method: **No as a standalone target**. The logic is spread over async fns, and
  TiDB's production coordinator is client-go (Go), not this crate. It is useful only as the
  model/reference for the client environment actions in a TiKV spec.

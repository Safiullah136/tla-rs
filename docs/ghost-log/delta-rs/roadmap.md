# delta-rs: roadmap

delta-rs is one of the four case studies added for OSDI '27 (`../case-studies/selection.md` §0.1, user,
2026-11-03). The phase-0 study is `../case-studies/survey/round8/data-systems.md` §3. This file is the plan and
the record of the case. It starts with phase 1.

## 0. What the case is

**It is a transaction protocol, but not the same kind as TiKV's.** Delta Lake gives one table ACID writes on
plain object storage. A table's history is a log of numbered JSON files, `_delta_log/<v>.json`. A writer reads
snapshot r, prepares its actions, and tries to create version r+1 with a put-if-absent write. If another writer
won that version, the writer loads the winning commits, runs a conflict check against what it read, and retries at
the next version. The default isolation level is WriteSerializable; Serializable is optional.

| | TiKV's transaction layer (on `main`) | delta-rs |
|---|---|---|
| Concurrency control | Percolator two-phase commit with locks, optimistic and pessimistic | Optimistic: no locks, a conflict check on every retry |
| Scope of a transaction | Many keys across regions | One table |
| Order | Timestamps from PD | The version numbers of one log |
| Commit point | The primary key's commit record | One put-if-absent write to the object store |
| Isolation | Snapshot isolation | WriteSerializable (default) or Serializable |
| Participants | Client, TiKV stores, PD | Independent writer processes and one object store; no server |

So the two cases are different protocol families. The table can list delta-rs under "transactions" next to TiKV, or
as its own domain (lakehouse storage); that is a paper decision.

## 1. Pins

| What | Pin |
|---|---|
| delta-rs | `460c9040` (main, 2026-11-03; `deltalake-core` 2.0.0, not released), `../../../third_party/delta-rs.lock` |
| Delta protocol | `delta-io/delta` `PROTOCOL.md` at `6a62fd86` (2026-09-30) |
| `object_store` | 0.13.2 (its retry layer decides what `AlreadyExists` can mean) |
| Latest releases | `rust-v1.1.2` (2026-10-17), `python-v1.6.6` (2026-09-24). Neither contains the `Committer` trait (#4710, 2026-09-27) or descends from the pin |

## 2. Scope

The core is about 2.0K code lines (phase 0, §3.1):
- the retry loop, `PreparedCommit::into_future` (`kernel/transaction/mod.rs`);
- the conflict checker (`kernel/transaction/conflict_checker.rs`);
- the protocol checker (`kernel/transaction/protocol.rs`);
- the committer (`logstore/committer.rs`) and the commit-entry glue in `logstore/mod.rs`.

Host contracts, trusted and written down:
- **Object store.** `put_opts(PutMode::Create)` is a per-key put-if-absent register. Its answer is `Ok`,
  `AlreadyExists` or an error with an unknown effect. Because `object_store` retries 5xx, 429 and 408 responses,
  `AlreadyExists` can mean that an earlier attempt of the same request landed.
- **Listing.** `get_latest_version(start)` returns a version between `start` and the true latest.
- **Snapshot replay.** The snapshot at v is the replay of `log[0..v]` (delta-kernel, `buoyant_kernel` 0.28).
- **Predicates.** DataFusion's predicate evaluation is a pure function of file statistics and partition values.

Out of the first cut: checkpoints, log cleanup, vacuum (the natural second step), catalog-managed commits.

## 3. Properties (from `PROTOCOL.md`, phase 0 §3.3)

1. **Single serial history.** Versions are contiguous, and no writer overwrites an existing entry.
2. **Report consistency** (ours). `Ok(version v)` means `log[v]` is this transaction and no other version holds
   it; a conflict error means no version holds it; any other error means at most one version holds it.
3. **Serializable writes.** The committed history is equivalent to the serial order of versions, under the
   checker's rules (files read or removed, read predicate, metadata and protocol changes, `txn` app ids).
4. **Protocol evolution.** A writer commits only if it supports the protocol in force at v-1 (#3665).
5. **One reconciling action per key** in an entry. **5b** (added in phase 1): every Remove names a live file.
6. Domain metadata conflicts, as a guarded obligation (unreachable today).

The formal statements, and which are proved, are in `spec.md` §4.

## 4. Bug evidence and leads

- **#3665** (open; both halves fixed on `main` by 2026-09-23, `python-v1.6.3` and earlier carry both): a
  re-injection target for property 4.
- **D1, ambiguous conditional PUT: witnessed** (`findings.md` D1, W1–W4, at the pin and on `rust-v1.1.2`). The
  committer treats `AlreadyExists` as another writer's win, and `object_store`'s retries give that answer when the
  writer's own PUT landed. Phase 0 expected duplicated rows from the append alone. In fact log replay keeps one add
  per path, so the snapshot is unchanged and only by-version readers see the rows twice (W1). The real damage needs a
  concurrent writer in the retry window: with OPTIMIZE the rows are duplicated (W2), with DELETE deleted rows return
  (W3). A landed DELETE is reported as a conflict (W4).
- **D2, the version-0 race: witnessed** (`findings.md` D2, W5–W6). A creator that loses the race for version 0
  commits its Protocol and Metadata on top of the other writer's table with no check. "Create if not exists" and
  `ErrorIfExists` both succeed and replace the table's id, schema and properties (`delta.appendOnly` dropped).
- **D3, removes with `dataChange = false` ignored: witnessed, known** (`findings.md` D3; #4851, open). Found while
  writing the spec's rules from Spark's checker. A full overwrite or a DELETE without a predicate that commits after
  a concurrent OPTIMIZE keeps the old rows. No fault is needed. 1.2.1, before #3982, conflicts correctly.

## 5. Phase 1 (two to three days)

1. **Witness D1.** Done 2026-11-03: at the commit-API level on the pin and on `rust-v1.1.2`, and end to end with
   PyPI `deltalake` 1.6.6, real data, moto's S3 server and a proxy that answers 503 after the server applied the
   PUT (`findings.md` D1).
2. **Witness D2.** Done 2026-11-03, at both levels (`findings.md` D2). Not run: the `write_deltalake`-to-a-new-path
   variant (#3505's scenario).
3. **Spec draft.** Done 2026-11-04: `src/protocol/Delta/` (`spec.md`). The conflict rules are Spark's, so
   serializability is a theorem, not a guard. P1, P2, P4 and P5 are proved from one inductive invariant (12 verified,
   0 errors, default rlimit); P3 and P5b are stated, with their proofs in phase 2. Writing the rules from Spark
   exposed D3 (known upstream as #4851).
4. **Port boundary.** Done 2026-11-04 (§6).
5. **Decision: go** (2026-11-04, §7). Stop conditions checked: the port needs no logic change beyond the D1–D3
   fixes; the spec's cheap properties took hours and P3 is estimated at about a week; the loop separates from its
   host calls at its awaits. rumqttc stays the backup.

## 6. Port boundary (phase 1)

Measured at the pin, non-test code only.

| File | Code lines | In scope | Constructs Verus rejects or the port must shim |
|---|---|---|---|
| `kernel/transaction/conflict_checker.rs` (lines 1–742) | 569 | `TransactionInfo`, `WinningCommitSummary` (its `try_new` reads the winning entry: host), the six checks, `can_downgrade_to_snapshot_isolation` | 52 lines of iterator chains (`iter/filter/map/filter_map/find/collect`), 27 closures, 13 `cfg`/`cfg_if` (the `datafusion` variant is the one Python ships), `HashSet<String>` |
| `kernel/transaction/protocol.rs` (1–352) | 296 | `ProtocolChecker::can_write_to`, `can_commit` and the feature sets | 25 hash-collection uses (`HashSet<TableFeature>`), 12 closures, 8 tracing lines |
| `kernel/transaction/mod.rs`, `PreparedCommit::into_future` (795–1048) | 216 | the retry loop | `Box::pin(async move { … })` in an `IntoFuture` impl, 11 `.await`s, 18 tracing lines (`info_span`, `instrument`, `warn!`) |
| `logstore/committer.rs` (1–183) | 130 | `FileSystemCommitter::commit`, `abort` (the `AlreadyExists` mapping of D1) | `#[async_trait]`, `Arc<dyn ObjectStore>` |

**Treatment.**
- **async.** The openraft port keeps `async fn`s (`src/ports/openraft`), which is the precedent. The loop's
  `Box::pin(async move …)` becomes an `async fn` with the same body (syntax; T ledger).
- **Iterator chains.** Become loops that keep order, early exits and error propagation (T ledger), unless the
  vstd iterator specifications cover them, as in kad's port.
- **Tracing.** No-op shims.
- **Kernel action types** (`Add`, `Remove`, `Metadata`, `Protocol`, `Txn`, `CommitInfo`). Ported with their fields,
  without serde attributes. Partition values and statistics stay opaque.
- **Host.** The object store, listing, snapshot replay (delta-kernel `EagerSnapshot`), DataFusion's predicate
  evaluation and JSON serialization of the entry (`CommitData`, `update_retry_count_in_bytes`) are trusted, with
  the contracts of §2. `dyn ObjectStore`, `dyn LogStore` and `dyn Committer` are reached only through these trusted
  calls.
- **No concurrency in the core.** Each writer is one async task; writers share only the object store.

**Verbatim estimate.** About 1,200 code lines in scope. The iterator rewrites (about 110 lines with their
continuations), the async wrappers and the `cfg` arms change about 150 lines, so roughly 85–90% verbatim. To be
measured after the port.

## 7. Decision and plan (2026-11-04)

**Go.**
- Three bugs, all witnessed on the latest Rust and Python releases: D1 and D2 new, D3 known.
- A spec with half its properties already proved.
- A port boundary with no locks, no `unsafe` and no logic that must change except the fixes.

| Step | Dates | Content |
|---|---|---|
| DL1 port | 11-04 – 11-08 | **done 11-04** (`port-audit.md`): conflict checker, commit loop, committer in `verus!`, protocol checker trusted; 85.4% verbatim; 114 verified, 0 errors (termination, no overflow or panic under the gate) |
| DL2 coupling | 11-08 – 11-13 | ghost history per writer, `StateMatch` (snapshot view = `live`), `IOMatch` (each PUT and its answer, each report), the incremental-check lemma (the loop checks r..latest, then latest..v with the updated snapshot) |
| DL3 P3, P5b | 11-10 – 11-16 | the serializability theorem and the commutation lemma (spec.md §4), in parallel with DL2 |
| DL4 fixes | 11-14 – 11-18 | verified fixes for D1 (recognise one's own entry), D2 (check against 0..latest), D3 (count every Remove in the remove-vs-remove check; decision B keeps #3982's read-vs-remove filter); the refinement closes on the fixed port; witnesses rerun on the fix |
| DL5 performance | 11-18 – 11-21 | original vs fork with the verified files: commit-heavy micro (many small appends, N writers on moto and on a local store) and `crates/benchmarks` write/merge |
| DL6 gate and table row | 11-21 – 11-24 | gate green; Table 1 row (stars, verbatim, LoC, external contracts, bugs 3 total / 2 new) |

## 8. Record

| Date | Step | Commit | Note |
|---|---|---|---|
| 2026-11-03 | Case taken (user: "你就负责delta-rs吧"); branch `delta-rs`, pin recorded | `ba275d83` | Phase 1 starts |
| 2026-11-03 | Phase 1 steps 1–2: D1 (W1–W4) and D2 (W5–W6) witnessed on the pin and on `rust-v1.1.2`; no upstream report found | `62326042` | Harness `scripts/bench/delta-rs/witness/`, outputs `evidence/` |
| 2026-11-03 | D1 and D2 witnessed end to end with PyPI `deltalake` 1.6.6 (W2: 40 rows of 30; W3: deleted rows back; W5: B's rows read as null) | `53bbf507` | `witness/e2e/` (moto S3 + fault proxy) |
| 2026-11-04 | D3 (`dataChange = false` removes ignored; known, #4851) witnessed on the pin, `rust-v1.1.2` and 1.6.6, with a 1.2.1 control; spec draft `src/protocol/Delta/` with P1, P2, P4, P5 proved | this commit | `findings.md` D3, `spec.md` |
| 2026-11-04 | Phase 1 steps 4–5: port boundary (§6), decision **go**, plan DL1–DL6 (§7) | this commit | Phase 1 done |
| 2026-11-04 | DL1: the port (`src/ports/deltars`, `port-audit.md`): 114 verified, 0 errors, 85.4% verbatim | this commit | Next: DL2 coupling |
| 2026-11-04 | DL2 step 2: the six checks' facts, `lemma_checker_sound`, `lemma_d3` | `cfab0963` | `coupling.md` §4 |
| 2026-11-04 | DL2 step 3a with D1's and D2's fixes: at most once and P2 on the commit loop (ghost `StoreView`); negative control d1 | `5861d6ec`, `b200d0ba` | `coupling.md` §4, `fixes.md` |
| 2026-11-04 | D3's fix in the port; negative control d3 | `d3091725` | `fixes.md` |
| 2026-11-04 | Decision B (user): the read-vs-remove check and the spec's rule keep #3982's `dataChange` filter, D3's fix is the remove-vs-remove check only (as #4943), P3 at the level of content; `lemma_d3` now the remove-vs-remove counterexample; 131 verified, 0 errors; port 83.1% verbatim | `cdd13d1b` | `fixes.md`, `spec.md` §2, §4 |
| 2026-11-04 | Gate green on `cdd13d1b` (6/6; rolling 8,837 verified, 0 errors) | `cdd13d1b` | test and drift needed the transpiler pre-built (empty target dirs) |
| 2026-11-04 | DL2 step 3b: the landing obligation (`no_conflict` at the landed version) on the commit loop; spec log of the history, replay and DataFusion contracts, rely `env_ok`; read coverage under decision B (`lemma_removed_once`); creators with r0 = -1; negative controls d2, nocheck; 167 verified, 0 errors (full crate too); port 82.4% verbatim | `49859adb` | `coupling.md` §4 |
| 2026-11-04 | DL2 step 3c part 1: spec composition (`theorem_compose`), the writer's guarantee for every outcome (`lands`), rely out of the store contract, blind claim in the model | `f323e278` | `coupling.md` §4 |
| 2026-11-04 | DL2 step 3c part 2: the put record (IOMatch: `puts_ok`, `put_lost`, `writer_ok`) and the composition at the store (`theorem_store`: P1, the rely by induction, the run, the reports incl. delayed puts); the `LogProtocol` instance (`Delta/ghost_log.rs`: the table's ghost log refines through the shared core); O1 (`isBlindAppend` from the application); 263 verified, 0 errors stand-alone (with the shared core), delta-rs modules 195 verified, 0 errors in the full crate | `275c9a9e` | `coupling.md` §4, `findings.md` O1 |
| 2026-11-04 | Gate green on `275c9a9e` (6/6; rolling 8,901 verified, 0 errors; no auto triggers): DL2 complete | `275c9a9e` | |
| 2026-11-04 | DL4: upstream-style patches for D1, D2, D3 (`reports/upstream-drafts/delta-rs/`, not posted); the witnesses as regression tests (`FIXED=1`): 8/8 on the fix `206dee95`, 0/8 on the pin; delta-rs library tests unchanged (same 32 environmental failures on both) | `ed32b01f` | `fixes.md`, `evidence/regression-*.txt` |
| 2026-11-04 | DL3: P3 at the level of content (`content.rs`: Serializable, WriteSerializable modulo blind appends, snapshot isolation) and P5b in `inv`; `lemma_next` split per action (rlimit); spec negative controls `spec-d3`, `spec-noread`; 274 verified stand-alone, delta-rs modules 206 verified in the full crate, 0 errors | `ed32b01f` | `spec.md` §4 |
| 2026-11-04 | Gate green on `ed32b01f` (6/6; rolling 8,912 verified, 0 errors; no auto triggers) | `ed32b01f` | |
| 2026-11-04 | DL6 (in part): the case's numbers (`docs/ghost-log/paper/numbers/delta-rs.md`): sizes by `paper_table.py`'s rules (Spec 192, Safety 698, Instance 446, Impl-side proof 2,438, Impl 1,499, Trusted 862, Unverified 436), retention 82.4%, gate conditions by category (1a 4, 1b 8, 2 6, 3a 3, 3b 0; 3a 4 since the log-cleanup row), bugs 3 / new 2; audit size and performance still TODO | this commit | |
| 2026-11-04 | DL5: the fork (the verified port's executable code in the fixed tree, `scripts/bench/delta-rs/fork/`), validated (library tests and witnesses as on the fix); commit benchmarks (contention M1–M5, L1–L2; lag D1–D4) and a checker micro-benchmark (K1–K3) on pin, fix and fork. End to end, fork / fix 0.987–1.008 (lag) and 0.943–1.033 (contention), within the spread; the checker alone 5–11% slower in K1/K2 (the read set materialized, T4), on par in K3. Replaces the plan's moto and `crates/benchmarks` runs: a commit's own cost is what the verified code changes | this commit | `perf.md` |
| 2026-11-04 | DL6 (in part): audit size 212 SLOC (IOMatch 184, LogRefines 11, the theorem's statement 17; `scripts/locality/audit_deltars.py`) and the channel completeness of the port's 81 public functions (one gap: `PostCommit`'s snapshot and metrics are not tied to the spec); performance in the numbers (§9). Left: the gate, the table row | this commit | `docs/ghost-log/paper/numbers/delta-rs.md` §5, §9 |
| 2026-11-04 | DL5 on AWS (c6id.4xlarge, 16:43–17:44 UTC, terminated): ordinary operations cost nothing (delta-rs's own `write`/`merge`, fork/fix geometric means 0.980/0.993); commits that check thousands of files cost 3–5% (D3 1.032, M4 1.050, M5 1.040), the checker alone 4–32% (K1–K3); cause the T4 read-set `Vec` with cloned paths, a one-loop move recovers most in an experiment (not in the port). S3 not measured (the IAM user has no S3 permissions). Patch 0003 gained #4943's test update (29/0 checker tests on the fix) | this commit | `perf.md` §5, numbers §9 |
| 2026-11-04 | P1 (port): the read-vs-remove loop drains the read files and moves the paths (`port-audit.md` §2); 274 verified stand-alone, negative controls as before; gate green on `2b28ad46` (6/6; rolling 8,912 verified, 0 errors, no trigger notes). Rerun on AWS (terminated): fork/fix lag 0.955–0.997, contention 0.991–1.028 (within spread), checker alone 1.03–1.17; S3 replaced by request counts (fork = fix) and an S3-like throttled store (fork/fix 0.992–1.000; the fixes +9% wall under 8-writer contention there, D1's read-back) | this commit | `perf.md` §6, numbers §9 |
| 2026-11-16 | DL7 spec side: the distributed spec (`Delta/dist.rs`), its composition instance and safety (`dist_compose.rs`: `theorem_dist_safety`), the writer's log operations through the handle (`dist_log.rs`) | `9ac679e9`, `37f0ff32` | §9 |
| 2026-11-17 | DL7 port side: the writer's log in the commit loop (`coupling/writer.rs`), the send interface requires the record, IOMatch both halves, the store view behind handles, the run-model bridge and `theorem_exec_delta` (`coupling/dist_bridge.rs`); five negative controls; 464 verified, 0 errors stand-alone | `d0f79f1b` .. this commit | §9.1 |
| 2026-11-17 | Gate on `4eb6ff6c`: format, test, lint, rolling (9,770 verified, 0 errors, no trigger notes), mako pass; drift failed in the full run on a cargo registry race with the test job (`clap` unpack, "File exists"), and passes rerun alone on the same checkout | `4eb6ff6c` | logs `~/gate-logs/delta-rs-4eb6ff6c`; not merged into main |
| 2026-11-17 | Merged into main with quinn (the user asked; branch `merge-quinn-delta`, no conflicts). Gate green on the merged tree: 6/6 in one run, rolling 10,247 verified, 0 errors, no trigger notes. Two resource limits raised in the merged crate (raft-rs `RawNode::ready` 20 to 40, quinn `received_max_stream_data` 30 to 60) | `081ea03d` | logs `~/gate-logs/merge-qd-081ea03d` |
| 2026-11-17 | `theorem_store`, `world_ok` and their lemmas removed (the user asked); `table_refines` added to `theorem_dist_safety` and `theorem_exec_delta`; the audit script reads `theorem_exec_delta`; 458 verified, 0 errors stand-alone; gate green on `8722423f` (6/6, rolling 10,241 verified, 0 errors, no trigger notes), merged into main (the user asked) | `8722423f` | §9.1; logs `~/gate-logs/dl7-drop-8722423f` |

## 9. DL7: the case on the current framework (planned 2026-11-16; the user's six points)

The user asked (2026-11-16) to bring delta-rs and quinn to the framework as it stands on main: (1) ghost state
behind an interface, (2) IOMatch complete, (3) a network wrapper, (4) tickets with permissions where there are
tickets, (5) the segment certified as an action before its message is sent, the close showing only that what was
permitted was recorded, (6) the composition theorem to a refinement of the distributed spec.

**Where the case stands.** The proof of DL2 goes from the store's history and each writer's evidence at its return
(`WriterRun`: its put record, its view, its report) to a run of the abstract model (`theorem_store`), under a
closed-world premise (`world_ok`: every version is some writer's put). It is a composition of its own: the writer
keeps no log, has no segments, and what it certifies before a PUT is one predicate (`lands`). Points 4 to 6 ask for
the framework's shape instead:

- **DL7-1, the distributed spec** (`protocol/Delta/dist.rs`). Nodes: the writers and the store. Messages: a PUT
  request (version, commit bytes), its response, and the history the store hands a reader. The store's actions:
  land a request at the next version, refuse one below it, serve its history. A writer's actions: learn a history
  (its view grows by prefix), attempt (send a PUT request at the version after its view; the guard is today's
  `lands`, the writer's certification, and "not already in the history", D1's fix), report. Safety: the store's
  history is a run of the abstract model (`model::is_run`, `safety::inv`), by the argument of `theorem_store`
  restated as the distributed invariant (a request lands only when the store's history is the view it was
  certified against).
- **DL7-2, the writer's log.** The commit loop keeps a `GLog` (A21): the attempt's segment is opened, certified
  with its permission (label, post state, the one PUT request), the request is recorded (`send`), handed to the
  store through the send interface, and the segment closed; what comes back (the response, the history read) is
  recorded as receipts. `lands` becomes the certification's action.
- **DL7-3, the store.** Not our code: its log is a host contract (class 2), one certified node of the composition.
  It replaces `world_ok`.
- **DL7-4, the I/O records and the ghost state.** `StoreView`'s `h` and `puts` become handles (`GHist`): the
  requests sent, the responses and histories received. The send interface (`put_opts`, `commit`) writes the first,
  the read interfaces the second.
- **DL7-5, composition.** `DeltaDist` as a `ComposeProtocol` (and the run model's bridge): the library's
  `theorem_compose` and run theorem give a behavior of the distributed spec from the writers' certified logs and
  the store's; DL7-1's safety gives the abstract model's properties and the reports.

Order: DL7-0 main merged into the branch (done 2026-11-16, 2 conflicts, both "both sides"; 9,718 verified), then
DL7-1, DL7-5 (the spec side, before the port is touched), DL7-2 to DL7-4 (the port), the negative controls and the
gate. quinn (Q8) is done first: it already has the framework's shape.

### 9.1 Record (2026-11-16/17)

What was built, against the six points. Sizes: spec side 1,195 lines (`dist.rs` 430, `dist_compose.rs` 565,
`dist_log.rs` 200); port side 747 (`coupling/writer.rs` 352, `coupling/dist_bridge.rs` 395); the stand-alone
build verifies 464 obligations, 0 errors (440 before DL7).

| Point | What stands | Where |
|---|---|---|
| 1. Ghost state behind an interface | The writer's log is a `GLog<DeltaD>` (`WLog::log`): it changes only through the handle's operations, whose type invariant is the log's legality and the send rule. Its receive record is a `GHist`. The store view's history and put record (`StoreView::h`, `puts`) are `GHist`s too: verified code cannot rewrite them, only the store's shims extend them | `coupling/writer.rs`, `coupling/store.rs` |
| 2. IOMatch complete | Both halves, in the coupling the loop keeps (`io_ok`): the receive record is the receipts the log names; the sends the log records are the puts the store was handed, in order, with their versions and bytes. At a boundary between a record and its put the log is ahead by that one request (`io_le`) | `coupling/writer.rs`, `coupling/dist_bridge.rs` |
| 3. Network wrapper | The send interface is the store's `put_opts` and `FileSystemCommitter::commit`: both take the writer's log and require `put_recorded` (the request for this version with these bytes is the last segment's send). They no longer take the transaction or require `lands`: the record carries it | `shims/object_store.rs`, `logstore/committer.rs` |
| 4. Tickets and permissions | No tickets in this case: a writer's segments do not interleave (one loop, one request at a time), so each segment is certified whole, with its permission (label, post state, the one request), before its send | `protocol/Delta/dist_log.rs` (`wl_segment`) |
| 5. Certify before send; close checks only | `wl_segment`: open, write the node's state, `certify` (the handle checks `node_step` from the segment's start state), `send`, `close`. The close's precondition is only that the state and the sends are the permission's. `lands` is what certifies an `Attempt` (`lemma_guar`: `lands` gives the spec's `guar`) | `dist_log.rs`, `coupling/writer.rs` (`wl_put`) |
| 6. Composition to the distributed spec | `DeltaD` is a `ComposeProtocol` and a `RunProtocol`; `DeltaWire` is its `ExecBridge`. `theorem_exec_delta`: a store that keeps its contract and writers whose loops are the verified ones, under P1 to P3, form a behavior of the distributed spec; it ends in a state that satisfies the distributed invariant, so the store's log is a run of the abstract model (`theorem_dist_safety`) and every writer's report agrees with it | `protocol/Delta/dist_compose.rs`, `coupling/dist_bridge.rs` |

**The distributed spec (DL7-1).** Nodes: the store (node 0) and the writers. Messages: `Put { from, v, d }` and
`Hist { to, h }`. The store lands a request at its next version, refuses one below it, serves a prefix of its
history. A writer learns a history that extends its view; attempts at a version `v` at or below its view's length,
under `guar` (if the history below `v` satisfies the rely, its commit lands at `v`; today's `lands`), when its view
shows it nowhere and every earlier request is lost; tells `Committed(v)` when its view shows its commit at `v`,
`Conflict` when it is in no version and every request is lost. Differences from the plan of §9: there is no
response message (a writer learns whether its request landed from the history it reads next, which is what the
loop's proof already uses: `lemma_landed`, `lemma_not_landed`), and an attempt may be at a version below the view's
end (the loop retries at the version it computed before it read further).

**The store (DL7-3).** `store_ok`: its final log is certified as the spec's store (`node_cert_from`), and its calls
keep the run model's per-call guarantees. This is gate class 2 (the object store's conditional put and its
listing), stated as one certified node. The closed world of `compose.rs` (`world_ok`: every version is some
writer's put, every view a prefix of the store's history) is no longer a premise of the end-to-end theorem: it
follows from the store's log and P2/P3. `theorem_exec_delta` is the case's theorem. `theorem_store`, `world_ok`
and their lemmas were removed on 2026-11-17 (the user asked); its LogRefines conclusion (the table's ghost log
refines the abstract spec) moved into `theorem_dist_safety` and `theorem_exec_delta` (`table_refines`).
`writer_ok` stays: the loop's postcondition still gives it.

**The loop (DL7-2).** Two record points, both ghost: `wl_put` before each of the two puts (the writer learns the
history the loop has read, then attempts), and `wl_finish` once, after the retry block returns (it learns and
tells `report_of(result)`). The coupling `wl_coupled` joins the two loop invariants and the pre- and
postconditions of `commit_with_retries`; `lemma_wl_push` and `lemma_wl_grow` sit beside `lemma_puts_push` and
`lemma_puts_grow`. No executable line changed apart from the argument passed to `commit` (the writer's log in
place of the ghost transaction) and the new parameter `wl` (a struct of ghost fields; `port-audit.md` §2).

**Negative controls** (`scripts/deltars/negative_controls.py`, each must fail):

| Control | Mutation | Rejected at |
|---|---|---|
| `dl7-norecord` | the loop puts without `wl_put` | `commit`'s precondition (`put_recorded`) |
| `dl7-version` | the record is for version `v - 1` | `wl_put`'s precondition (`lands` at that version) |
| `dl7-nolands` | `wl_put` does not require `lands` | `lemma_guar`'s precondition: the segment cannot be certified |
| `dl7-conflict` | `Conflict` told while a request may still land | `wl_finish` (`put_lost`) |
| `dl7-vacuity` | `assert(false)` at the end of `theorem_exec_delta` | not proved (resource limit) |

The handle's own controls (`scripts/glog_negative_controls.sh`: a private field written, a send in an uncertified
segment, a history rewritten) cover `WLog` and `StoreView` as they cover every case; the sites that install a fresh
handle (in `WLog::new` and `StoreView::new`) are on its list.

**Left open.** (a) The glue (`IntoFuture`, ordinary builds only) starts every commit from an empty view and a
fresh log, as it did for the view before DL7; the preconditions of `into_future_body` are the caller's. (b) The
store view's `me` is still a plain ghost field (a constant: every function that takes the view ensures it kept).
(c) The verbatim share was not recomputed (the original sources are not checked out in this worktree); DL7 adds
lines and changes the two `commit` call lines, which were diff-2 lines already. (d) The fork generator of DL5
(`scripts/bench/delta-rs/fork/make_fork.py`) strips the store view by line patterns; it was not extended to the
transaction argument of SB-4 or to the writer's log of DL7, so the fork must be regenerated with those patterns
added before the next performance run (the executable code is unchanged, so the measured fork stands).

## 10. DL8: the I/O boundary on the library's records (2026-11-21, the user)

A24's step 2 for delta-rs (`theory/contract-framework.md` §8.5, after step 1's raft-rs, smoltcp, quinn and Qdrant): the
writer's I/O records as the library's `IoRec`, the store's shims as verified wrappers around trusted forwarding
calls, the steps stating both directions in the library's words, and the real entry's ghost arguments as a named
host contract instead of `Ghost::assume_new()`. Branch `deltars-io` from origin/main `e228947f`.

### 10.1 Before (read from the code at `e228947f`)

- **Out.** The commit loop (`kernel/transaction/mod.rs`, `commit_with_retries`) puts each attempt through
  `FileSystemCommitter::commit` (`logstore/committer.rs`), which calls the object store's `put_opts`
  (`shims/object_store.rs`). `put_opts` is trusted (`external_body`, the host's object store). Its precondition is
  the send rule (`put_recorded`: the request stands in the writer's log as its last segment's send); its
  postcondition `grows_except(old, new, Some((v, b)))` both grows the writer's view of the store `h` and appends
  `(h.take(v), b)` to the send record `StoreView::puts` (a `GHist`): the equation on the record is assumed.
- **In.** `LogStoreHandle::read_commit_entry(v, sv)` (trusted) returns a version's bytes and grows `h`
  (`grows_except(.., None)`); `get_latest_version` (trusted, listing) returns a version and touches no ghost state.
  The receive record the run model reads is `WLog::recvd` (a `GHist<DMsg>`): the `Hist` messages the writer's log
  receives, appended by the ghost `wl_learn` at two points (`wl_put`, before each put; `wl_finish`, at the
  return), each the whole view the writer then has (`Hist { to: me, h: dh(sv.h) }`). No read crosses it.
- **The view `h` is the store's prefix the writer is entitled to, not only what it read.** The put shim grows it on
  any answer (an `AlreadyExists` gives `v < h.len()`), the read shim by other writers' entries too. The commit
  loop's proofs (landing, the conflict loop, D1's read-back) use those growth facts throughout.
- **IOMatch over the lifetime** (`io_ok`, inside `wl_coupled` / `wl_done`): `recvd == recv_rec(log)`, and the
  log's sends are the puts, in order.
- **Paths past.** `write_commit_entry` / `abort_commit_entry` (the `TmpCommit` strategy) carry no record; the
  verified `commit` requires `ConditionalPut`, so they are unreachable from verified code. `object_store()` hands
  out the raw store; no verified code calls it.
- **The real entry.** `IntoFuture::into_future` (external glue) calls `into_future_body(&mut StoreView::new(),
  &mut WLog::new(Ghost::assume_new()))`. `into_future_body`'s precondition (the log coupled to this transaction,
  the view the history the snapshot was read at, no puts, the owner's version absent) is nobody's obligation.
- **The run model** (`coupling/dist_bridge.rs`): `sent` is `puts` (as the spec's `Put` requests), `recvd` is
  `WLog::recvd`. The store is a contract node (gate class 2): it serves prefixes of its log (`Serve`) and lands or
  refuses puts.

### 10.2 Decisions

- **The send record: `StoreView::puts`, an `IoRec<(Seq<Bytes>, Bytes)>`** (the history below the version, and the
  bytes; unchanged element).
- **The send wrapper: the `put_opts` shim, verified.** Its body becomes a call of a new trusted `host_put_opts`
  (the object store's put; its contract keeps only the view's growth and the answer, not the record), followed by
  the crossing. The request crosses on every answer: a put may land after an error answer (D1's retried 5xx), so
  the record gains it in every case, as today. The committer's call `self.store.put_opts(..)` is unchanged.
- **The real entry as a host contract.** `into_future_body` builds the writer's records itself (`IoRec::new()`
  in a listed constructor), from ghost arguments the glue passes: the history the snapshot was read at and the
  writer's constants. The glue's obligation is then one named predicate on those ghost values (the snapshot's
  history, this transaction's identity), stated as `into_future_body`'s precondition; `Ghost::assume_new()` stays
  only where the glue makes them, and the predicate is listed as a host contract.
- **The receive side: two ways** (§10.3, the user's choice).

### 10.3 The receive side

The spec's writer learns by `Hist` messages (the store hands a prefix); the code learns by single reads and by put
answers, and its view also grows by what the store's contract entitles it to know. Two designs:

- **(A) The store's answers cross the receive record.** `WLog::recvd` becomes an `IoRec<DMsg>` crossed by the
  read and put shims (verified wrappers around trusted forwarding calls) at each answer, with the answer's reading
  as the spec's message: `Hist { to: me, h: dh(view after the answer) }` (a `Serve` the store may always send).
  `io_ok`'s receive half becomes membership (every receipt of the log is one of the record's messages: the
  log learns at `wl_put` / `wl_finish` the view the last answer left). The run model keeps reading `recvd`; its
  messages are now crossings. Cost: the two shims, `io_ok` and the `lemma_wl_*` family, the bridge's `bound_ok`,
  the commit loop's call sites of the read (three). About a day on top of the send side.
- **(B) The send side and the entry contract only.** The receive record stays the ghost learning record, named as
  such in §8.5 (the writer's receipts are the spec's `Hist` messages; the reads are checked against the view by the
  read shim's contract, not recorded). Cost: half a day.

(A) is what "the reads against `recvd`" in §8.5's plan asks for. Neither changes the view's growth facts the
commit loop's proofs use (making reads the only source of the view would be a rewrite of those proofs, not
proposed).

The user chose (A) (2026-11-21).

### 10.4 As built

- **DL8-1, the send side** (`e43afc3d`). `StoreView::puts` is an `IoRec<(Seq<Bytes>, Bytes)>`, made by
  `IoRec::new()` in `StoreView::new` (listed as a fresh constructor in `scripts/io_boundary_lint.py`). The
  `put_opts` shim is verified: it calls the new trusted `host_put_opts` (the store's answer and `view_grows`; the
  record is framed) and crosses the request `(h.take(v), b)` on every answer; its contract states
  `sent_gains(old.puts, new.puts, [(h.take(v), b)])`. `grows_except` is `view_grows` plus the old equation on
  `puts`, now proved at the wrapper instead of assumed.
- **DL8-2, the receive side (design A).** One deviation from §10.3: the record is on the store's view, not on the
  writer's log, and it keeps the answers, not their readings.
  - **The record.** `StoreView::recvd: IoRec<SAns>`. An `SAns` is the answer (`Read { v, got }`,
    `Replay { v }`, `Put { v, landed, taken }`, and `Snapshot` for the entry, DL8-3) with `known`, the view the
    answer left. `rx_known(sv)`: the record is not empty and its last answer's `known` is the view.
    `rx_grows(a, n)`: the record grew (prefix) and `rx_known(n)`.
  - **The wrappers.** Four functions that were trusted are verified wrappers around new trusted forwarding calls
    (contract unchanged, plus `recvd` framed): `LogStoreHandle::read_commit_entry` (`host_read_commit_entry`),
    `EagerSnapshot::try_new` and `update` (`host_snapshot_try_new`, `host_snapshot_update`; the snapshot's replay
    reads the log too, a call site §10.3 did not count), and the `put_opts` shim (its answer). Each crosses one
    `SAns` and states `recvd_gains(old.recvd, new.recvd, [x])` and `rx_grows(old, new)`. `get_latest_version`
    (listing) still touches no ghost state: its answer is a number the loop reads back through the reads.
  - **The log's side.** `WLog::recvd` is gone, and `wl_learn` (`protocol/Delta/dist_log.rs`) no longer extends a
    record. IOMatch's receive half (`io_ok`): `rx_known(sv)`, and `recvs_answered(wl, sv)`: every receipt the
    log names is `ans_msg(me, a) = Hist { to: me, h: dh(a.known) }` for some answer `a` of the record. The log
    learns at `wl_put` / `wl_finish` the view the last answer left (`lemma_answered_learn`); growth keeps the
    receipts answered (`lemma_answered_grow`, and the broadcast `lemma_answered_prefix` for the two `.await?`
    exits of the commit loop, which return the callee's error with no proof block).
  - **The run model** (`dist_bridge.rs`): `w_run.recvd` is `ans_msgs(me, sv.recvd)`, the answers' readings, so a
    receipt of the log is one of the run's messages by `recvs_answered`; the run starts from an empty record.
  - **Callers.** `committer.commit` and `WinningCommitSummary::try_new` state `rx_grows` (their callees cross);
    the commit loop's proof blocks are unchanged except the lemma preconditions they already discharge.
  - **Two Verus notes.** A `broadcast use` inside `commit_with_retries` (a function nested in `into_future_body`)
    did not reach its `.await?` exits; at module level it does. The lemma's own proof needed the prefix spelled
    out (`subrange`) to be stable.
- **DL8-3, the real entry.** `PreparedCommit::into_future_entry(self, h0, i)` (verified) is the glue's body now. It
  makes the view with `StoreView::new(h0, me)` (the history the transaction was prepared against, its id, empty
  records), crosses the store's first answer (`Snapshot`, `known = h0`: the host read that snapshot before the
  commit), makes the writer's log with `WLog::new(wconsts(i, me, K))`, proves the coupling (`lemma_wl_fresh`) and
  runs `into_future_body`. Its precondition is one named host contract, `entry_ok(h0)`: the configuration gate
  (`gate_ok`), the preparation against `h0` (`prepared`) and the fresh transaction id (`absent(h0, txn_owner)`).
  Its postcondition is `into_future_body`'s theorem from `h0` (`writer_ok`, `wl_done`), with the final view and log
  returned as ghost values. The glue (`IntoFuture::into_future`, external) passes `Ghost::assume_new()` for the
  two erased ghost arguments: what it owes is `entry_ok`, and the writer's index is free. Until DL8-3 the glue
  made the view and the log itself, and `into_future_body`'s whole precondition was nobody's obligation (the log's
  constants came from `Ghost::assume_new()`). `into_future_body`'s contract is unchanged.
  - One Verus note: a `Ghost(x)` pattern in an async fn's parameter list is an internal Verus error
    ("ill-formed unwrap_parameter header"); the entry takes plain `Ghost<_>` values.
- **DL8-4, the checks.** `scripts/io_boundary_lint.py` lists delta-rs's wrappers (`put_opts`,
  `read_commit_entry`, the snapshot's `try_new` and `update`, `into_future_entry`), its fresh constructor
  (`StoreView::new`) and record fields (`StoreView.puts`, `StoreView.recvd`). `scripts/ghost_fields_lint.py`:
  `StoreView.recvd` is IO, `WLog.recvd` is gone. `scripts/glog_negative_controls.sh`: `writer.rs` makes no
  `GHist` any more. **No row in `step_contracts.py` yet.** The checker's step is a `&mut self` method whose premise
  names the invariant; delta-rs's writer has one host-facing step, the entry (by value), and the run model's steps
  are segments inside the commit loop (between `wl_put` / `wl_finish`), not functions. Each store call states its
  crossing in the library's words at the wrapper (`sent_gains`, `recvd_gains`); a whole transaction's gain would
  be "what it crossed", which adds nothing to `io_ok`. Left to A24 step 4 (the checker, strict, every case), which
  needs a notion of step for this shape.
- **DL8-5, controls** (`scripts/deltars/negative_controls.py`, `dl8-*`): the put's crossing removed
  (`dl8-put-nocross`), a read's (`dl8-read-nocross`), the snapshot update's (`dl8-replay-nocross`), an answer
  crossing with the view from before it (`dl8-stale`), the entry without the snapshot's answer (`dl8-noentry`), the
  run model reading an answer as a history it did not tell (`dl8-reading`), and a crossing outside the wrappers
  (`dl8-lint`: it verifies, the lint reports it). All rejected (2026-11-21), and the earlier eleven still are:

  | control | mutation | rejected by |
  |---|---|---|
  | `dl8-put-nocross` | `put_opts` does not cross the request | `grows_except` and `sent_gains` at `put_opts` |
  | `dl8-read-nocross` | `read_commit_entry` does not cross the answer | `recvd_gains` at `read_commit_entry`; `lemma_rx_cross` |
  | `dl8-replay-nocross` | the snapshot's `update` does not cross | `recvd_gains` at `update`; `lemma_rx_cross` |
  | `dl8-stale` | the put's answer crosses with the view before it | `lemma_rx_cross` (`known` is not the view) |
  | `dl8-noentry` | the entry runs without the snapshot's answer | `lemma_wl_fresh` (`rx_known`) |
  | `dl8-reading` | an answer read as the empty history | `lemma_answered_learn` (the learned view is no answer's reading) |
  | `dl8-lint` | a crossing in `committer.commit` | `io_boundary_lint.py` (`commit` is not a listed wrapper) |

- **Gate** on `e92bf816` (the six jobs, clean pushed tree): green, 10,433 verified / 0 errors, 0 trigger notes;
  logs in `~/gate-logs/deltars-io-dl8-e92bf816`. Not merged into main (waits for the user).

## 11. DL9: IOMatch at the step, against the log (2026-11-24; `theory/contract-framework.md` §8.6)

The last case of §8.6. Branch `deltars-iomatch-step` from origin/main `93d11477`.

**What a step is here.** The case has one: a commit, `PreparedCommit::into_future_entry`. It makes the store view
with its two records (`StoreView::new`, empty) and the writer's log (`WLog::new`, empty) and returns them as ghost
values. So what the records gained in the call is the records, and what the log gained is the log: the step's
statement against the log is the invariant's at the return (`io_ok`, inside `wl_done`), restated over a gain from
the empty record. It was there in the case's own words; it is now in the library's.

**`io_step(wl, sv)`** (`coupling/writer.rs`, opaque; `lemma_io_step` from `io_ok`), ensured by the entry:

- what crossed: `sent_gains(empty, puts, puts)`, `recvd_gains(empty, recvd, recvd)`;
- send, *equal*: `sent_equal(empty, puts, put_view(i), sent_rec(log))`: the puts the store was handed, read as the
  writer's requests (`put_msg`), are the messages the log records as sent, in order;
- receive, *among*: `recvd_among(empty, recvd, 0, log, rx_reads(i))`: every receipt of the log reads an answer the
  store gave in this call (`ans_msg`). Among, not equal: the writer reads the store more often than the spec's
  writer learns from it (a replay or a read that tells nothing new records no receipt).

**The step check.** delta-rs is in `scripts/locality/step_contracts.py` (it was not: the entry takes the prepared
commit by value and the check looked for `&mut self`; `by_value`, and `only` to keep the file's other functions
out). Its row: `into_future_entry`, send `=log`, receive `in log`. Its "invariant" is the host's premise before
(`entry_ok`) and the writer's theorem after (`wl_done`). The growth cell is an accepted gap: the log is made in
the call, so there is none before it to grow from.

**What it does not change.** No executable line. The shims' wrapper contracts, the loop's `io_ok` and the run
theorem are as they were.

**Controls** (`scripts/deltars/negative_controls.py`):

  | control | what is undone | what fails |
  |---|---|---|
  | `dl9-put-view` | a put read as another writer's request | `lemma_io_step` (the send half, equal) |
  | `dl9-rx-reads` | the receive reading asks that every receipt read the snapshot's answer | `lemma_io_step` (the receive half) |
  | `dl9-nostate` | the step's statement without `io_ok` | `lemma_io_step` |
  | `dl9-step` | the entry does not state `io_step` | `step_contracts.py --check` (the entry, send and receive) |

- **Gate** on `2fa71102` (this branch with `origin/main` `499d603f` merged in, which brought Timely's step): all six
  jobs pass, 10,622 verified, 0 errors, 0 trigger notes. The three verifier controls were run on the branch before
  the merge (`730149f4`'s tree), `dl9-step` on `2fa71102`: 4 of 4 rejected. Logs in
  `~/gate-logs/deltars-iomatch-step-2fa71102`.

## 12. DL10: the channels other than the store's requests and answers (2026-11-28, the user; raft-rs A26's kinds)

raft-rs's A26 asks that every crossing of the node's boundary be a recorded I/O tied to the log, a query that is a
stated projection of the replay, or an exclusion with its reason. delta-rs's storage was already recorded I/O (§10,
§11). This section closes what the survey of 2026-11-28 found open for the writer.

**The application channel, out.** What the commit returns to its caller was a fact of the log (`told`, written by
`wl_finish`) with no record of what really crossed. Now:
- `WLog::told` is an I/O record (`IoRec<Outcome>`), made empty by `WLog::new` and extended by `wl_finish` only, where
  the log records the telling (the lint lists both).
- `told_step(wl)`: the record is exactly what the log says the writer told (one outcome at the return, none before).
  It is a clause of `wl_done`; `wl_coupled` (while the loop runs) says the record is empty.
- The entry states the crossing in the result's terms: `out.2@.told@@ == seq![report_of(out.0)]`.
- `report_of` reads a result as its version, a conflict, or nothing. `PostCommit`'s other fields (`data`, the metrics)
  are not read: the specification's outcome has no such part. Excluded for that reason.

**The listing.** `get_latest_version` was a trusted call whose answer entered no record. It is now a receive wrapper as
`read_commit_entry`: it forwards to `host_get_latest_version` (trusted, the same contract) and the receive record
gains `SAnswer::List { from, got }` with the history the writer knows, which the listing does not change (`h`, `me`
and `puts` are as they were). The loop passes its view (one ghost argument, diff-2). The reading of an answer as the
specification's message does not depend on its kind (`ans_msg`), so the run model's premise is unchanged.

**Excluded, with the reason.**
- `Snapshot::conflict_read_set`: trusted, and its contract says its result is a reading of the snapshot it is called
  on (`crs_h(c) == snapshot_h(self)`), which crossed when the snapshot was read (`try_new`, `update`). No new answer.
- `write_commit_entry`, `abort_commit_entry`, `committer.abort` on a temporary commit: not reachable under the gate
  (`LogBytes` with a conditional put; `port-audit.md` §5).
- The post-commit hooks (checkpoint, log cleanup): not in the port (§2).
- The application channel, in: the prepared commit is the entry's one host contract (`entry_ok`); its snapshot half
  already crosses as the store's first answer (§10). Recording the rest needs the preparation step, which is not in
  the port.
- Queries (`commit_or_bytes`, `strategy`, `payload_kind`): the commit's own constants. `object_store()` hands out the
  raw store: a host that uses it goes past the wrappers (a host contract, as before).

**Verified.** The 44 delta-rs modules: 263 verified, 0 errors (261 before). Controls `dl10-told-nocross` (the outcome
told and returned without crossing), `dl10-told-wrong` (another outcome crosses), `dl10-list-nocross` (the listing's
answer returned without crossing): each rejected, the first two at `wl_finish`, the third at the wrapper. Control `d2`
follows the listing's new signature.

**Gate.** On `50692ed5`: format, test, rolling (10,624 verified, 0 errors, 0 trigger notes; the audit surfaces match,
step contracts no new gap, harness 671 lines identical), Mako and drift pass; lint failed on one thing, the new ghost
field `WLog.told` not yet in the ghost-field table. `dd1bb0c5` adds that row (no other change), and the lint job passes
on it. Logs: `~/gate-logs/deltars-channels-dd1bb0c5`.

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
4. **Port boundary.** List the functions in scope and the constructs Verus rejects (async, iterators, closures,
   path sets, the DataFusion predicate), and estimate the verbatim share. The openraft port keeps `async fn`s
   (`src/ports/openraft`), which is the precedent for the loop.
5. **Decision: go or stop.** Stop if the port needs a logic change, if the spec proof (property 3 is the costly
   one) looks longer than two weeks, or if the loop cannot be separated from its host calls. rumqttc is the first
   backup.

## 6. Record

| Date | Step | Commit | Note |
|---|---|---|---|
| 2026-11-03 | Case taken (user: "你就负责delta-rs吧"); branch `delta-rs`, pin recorded | `ba275d83` | Phase 1 starts |
| 2026-11-03 | Phase 1 steps 1–2: D1 (W1–W4) and D2 (W5–W6) witnessed on the pin and on `rust-v1.1.2`; no upstream report found | `62326042` | Harness `scripts/bench/delta-rs/witness/`, outputs `evidence/` |
| 2026-11-03 | D1 and D2 witnessed end to end with PyPI `deltalake` 1.6.6 (W2: 40 rows of 30; W3: deleted rows back; W5: B's rows read as null) | `53bbf507` | `witness/e2e/` (moto S3 + fault proxy) |
| 2026-11-04 | D3 (`dataChange = false` removes ignored; known, #4851) witnessed on the pin, `rust-v1.1.2` and 1.6.6, with a 1.2.1 control; spec draft `src/protocol/Delta/` with P1, P2, P4, P5 proved | this commit | `findings.md` D3, `spec.md` |

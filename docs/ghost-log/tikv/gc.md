# Garbage collection: what it does to the history, and what its safety rests on

> [GC-1] Written 2026-10-26 against TiKV `a1fdd6a` (v8.5.8, `third_party/tikv`), TiDB `release-8.5`
> (`pkg/store/gcworker`, `pkg/domain/infosync`) and client-go `tidb-8.5` (`tikv/kv.go`,
> `txnkv/txnlock/lock_resolver.go`, `txnkv/transaction/2pc.go`, `txnkv/txnsnapshot`). The question: GC deletes
> history — versions, rollback records, fences — that every certificate of the port reads. Which deletions, under
> which premise, and who establishes the premise. Then: what the spec and the proof will say (GC-2 onwards).

## 1. Why GC is the step after the async line

The whole port rests on two monotonicities: a record, once written, stays (`installed`, `rollback`, `fence` only
grow in the spec, the Couple reads them off the view), and the resolvers' authority to roll back is a record
(a rollback on the primary, a fence on a secondary). GC is the one mechanism that removes records. It runs outside
the scheduler, under no latch, on a background thread (the `gc` action through `modify_on_kv_engine`) or inside
RocksDB compaction (the compaction filter), and its correctness is argued entirely from a **safe point**: a timestamp
below which no transaction acts and no read happens. TiKV does not enforce that; the clients and PD do. So GC is
where the proof's premises about the environment carry the most weight, and where the TiKV side has nothing to say.

## 2. The mechanism at the pin (TiKV)

### 2.1 The `gc` action (`src/storage/txn/actions/gc.rs`)

Per key, from the newest version downwards (`seek_write` from `TimeStamp::max()`), a three-state machine:

| state | on a write at `commit_ts` | 
|---|---|
| `Rewind(sp)` | `commit_ts > sp`: keep, stay; `commit_ts <= sp`: go to `RemoveIdempotent` and re-step |
| `RemoveIdempotent` | `Rollback` / `Lock`: delete; `Put`: keep it, go to `RemoveAll(None)`; `Delete`: go to `RemoveAll(Some(this))` (deleted at the end, after everything older) |
| `RemoveAll(_)` | delete |

So at or below the safe point: every `Rollback` and `Lock` record goes; the newest `Put` stays and everything older
goes; a newest `Delete` goes **with** everything older (the key has no version at or below `sp` afterwards). A
deleted `Put` with a long value also deletes its default-CF entry (`delete_value(key, start_ts)`). Nothing above
the safe point is touched; the lock CF is never touched. The batch is bounded by `MAX_TXN_WRITE_SIZE` (a key may
be left half-collected, `is_completed = false`; the next round continues).

### 2.2 The compaction filter (`src/server/gc_worker/compaction_filter.rs`)

The production path (`enable_compaction_filter`, default on). `WriteCompactionFilter::do_filter` makes the same
decision per record over the compaction's input stream, newest first per key (`remove_older`, reset at each key):
`commit_ts > sp` → keep; `Rollback` / `Lock` at or below → remove; `Put` → keep and remove all older in the
stream; `Delete` → keep it and remove all older, and, **only at the bottommost level**, remember the key
(`mvcc_deletion_overlaps`) and hand it to the worker as `GcTask::GcKeys` — which runs the `gc` action on it with the
full view, removing the `Delete` too. A removed `Put` with a long value queues its default-CF deletion
(`handle_filtered_write` → the write batch; `OrphanVersions` for the rest). The filter sees one SST stream, not
the whole key: it deletes a version only when a newer `Put`/`Delete` at or below `sp` precedes it *in that stream*,
and never deletes a `Delete` itself. So every decision of the filter is one the `gc` action would make: the filter
refines the action (GC-5 proves exactly this).

### 2.3 The worker and the manager (`gc_worker.rs`, `gc_manager.rs`)

`GcTask::Gc { region, safe_point }` (legacy, region-wide: `gc` → `scan_keys` → `gc_keys` → `gc_key`),
`GcTask::GcKeys { keys, safe_point }` (from the filter), `OrphanVersions`, `UnsafeDestroyRange` (TiDB's drop
table: a range deletion, out of scope), `PhysicalScanLock` (the GC worker's lock scan for the resolve phase),
`RawGcKeys` (RawKV, out of scope). The writes go to the engine directly: `flush_txn` → `engine.modify_on_kv_engine`
— **no scheduler, no latch, no concurrency-manager interaction**. `GcManager` polls PD for the safe point
(`try_update_safe_point`), panics if it ever decreases, and runs `gc_a_round` over the regions. The safe point the
filter reads is the manager's `Arc<AtomicU64>`; `check_need_gc` skips an SST whose `min_ts > safe_point`.

### 2.4 `gc_fence` (`components/txn_types/src/write.rs`)

An overlapped rollback (T3b-5: a rollback at a timestamp where a commit record already sits) rewrites the commit
record with `has_overlapped_rollback` and `gc_fence = commit_ts of the next Put/Delete version` (or 0 if none).
A reader that finds a record with `gc_fence = c`, `0 < c <= read_ts`, and no version at `c`, treats the record as
already collected (`check_gc_fence_as_latest_version`: a follower may apply the rewrite after GC removed both).
The port models the fence pointer (`fence_target` in `views.rs` / `couple.rs`). This is a replication artefact (a
follower's apply lag); with one store and no replication it is a consistency condition on the view, which GC keeps:
a record at or below `sp` is deleted only when a newer version at or below `sp` exists, which is where its fence
points (or further), so a surviving fenced record's target survives or the record goes with it.

## 3. The safe point's life (TiDB, client-go, PD)

### 3.1 Computation (`pkg/store/gcworker/gc_worker.go`, release-8.5)

`calcNewSafePoint`: `now - tikv_gc_life_time` (default 10 min, floored at 10 min), clamped by
`calcSafePointByMinStartTS` to `globalMinStartTS - 1` where `globalMinStartTS` is the minimum over
`/tidb/server/minstartts/<instance>` in etcd, and by PD's service safe points (`UpdateServiceGCSafePoint`: CDC, BR,
… each publish a floor with a TTL; the GC worker's own is the computed value). Never decreases.

### 3.2 What each TiDB instance reports (`pkg/domain/infosync/info.go`)

`ReportMinStartTS`, every 30 s (`ReportInterval`): the minimum start timestamp over its process list and its
internal sessions, **ignoring transactions older than `tidb_gc_max_wait_time` (default 24 h)**
(`startTSLowerLimit = now - GCMaxWaitTime`), written under the instance's etcd session lease
(`clientv3.WithLease(is.session.Lease())`, `util.SessionTTL`). An instance whose session expired has no entry; an
instance that is partitioned from etcd but not from TiKV protects nothing.

### 3.3 A round (`runGCJob`)

1. `resolveLocks(safePoint)`: `tikv.ResolveLocksForRange` over the keyspace with max version = the safe point:
   every lock at or below it is found (`PhysicalScanLock`) and resolved through `BatchResolveLocks` — the status
   from `getTxnStatus(txnID, primary, callerStartTS = 0, currentTS = MaxUint64, rollbackIfNotExist = true,
   forceSyncCommit = false)`: every lock is treated as expired; a missing primary lock without a record is rolled
   back (a protected rollback is written); an async-commit primary goes through `checkAllSecondaries` (the fence
   protocol of T3b-3/4), and `forceSyncCommit = true` only after a `nonAsyncCommitLock` reply (a fallen-back
   transaction). **So after this phase no lock at or below the safe point exists, and every transaction at or below
   it is decided** (committed with all keys installed, or rolled back).
2. `saveSafePoint` (etcd `tikv.GcSavedSafePoint`): what the clients' `CheckVisibility` caches read.
3. `time.Sleep(GcSafePointCacheInterval)`: the clients' caches turn over (the sleep is the cache interval itself).
4. `deleteRanges` / `redoDeleteRanges` (`UnsafeDestroyRange`).
5. `uploadSafePointToPD`: PD publishes it; TiKV's `GcManager` polls it (§2.3) and the compaction filter and the
   `Gc` tasks start deleting below it.

Two safe points in effect: the one the clients check against (etcd, step 2) and the one TiKV deletes below (PD,
step 5), the former first. (9.0 splits them explicitly into a txn safe point and a GC safe point.)

### 3.4 What the clients check (client-go `tidb-8.5`)

| path | check | when |
|---|---|---|
| `Get`, `BatchGet` (`txnsnapshot/snapshot.go`) | `store.CheckVisibility(start_ts)` | **after** the RPC returned, before the value is used |
| scans (`txnsnapshot/scan.go`, `getData`) | the same | after each scan RPC |
| stale reads | the same (`CheckVisibility` regardless of `isStaleness`) | after the RPC |
| prewrite, commit (`transaction/2pc.go`, `txn.go`) | **none** | — |
| commit (`execute`) | `IsExpired(start_ts, MaxTxnTimeUse = 24 h)` → "txn takes too much time", the transaction cleaned up | after prewrite succeeded and the commit timestamp was fetched, before the commit |

`CheckVisibility` (`tikv/kv.go`): fails closed if the cached safe point is older than
`GcSafePointCacheInterval - gcCPUTimeInaccuracyBound` (`ErrPDServerTimeout`), else `start_ts < cachedSafePoint` →
`ErrGCTooEarly`. The cache is refreshed by `runSafePointChecker` from etcd (`loadSafePoint`).

**TiKV checks nothing.** No prewrite, commit, rollback, resolve or read compares a timestamp with the GC safe point
(`grep safe_point src/storage` finds the `gc` action and the MVCC-properties plumbing only).

## 4. What GC's safety rests on: the premises

Let `sp` be the safe point TiKV deletes below (§3.3 step 5). The deletions of §2 are invisible to a transaction
`t` and a read at `r` iff `t > sp` and `r > sp`: a prewrite of `t` reads the lock (untouched), the newest version's
timestamp (the newest at or below `sp` is kept, so the newest overall is unchanged; the one exception, a newest
`Delete` removed with everything older, leaves "no version", which the prewrite treats the same way since both are
below `t`), and the rollback / fence records of `t` itself (above `sp`); a read at `r > sp` sees the newest version
at or below `r`, which is the newest at or below `sp` or above it, both kept, or nothing where a `Delete` was. The
premises, numbered for the proof:

| | premise | who establishes it at the pin | kind |
|---|---|---|---|
| P-GC1 | no transaction at or below `sp` prewrites, commits, rolls back, pushes or is resolved after `sp` is published to TiKV | TiDB's min-start-ts reports (§3.2) and the 24 h backstop (`MaxTxnTimeUse`, after prewrite); **no server-side check** | client contract |
| P-GC2 | no read at or below `sp` is served after `sp` is published | client-go `CheckVisibility` after the RPC, fail-closed on a stale cache (§3.4) | client contract |
| P-GC3 | when `sp` is published to TiKV, no lock at or below `sp` exists and every transaction at or below `sp` is decided and resolved | the resolve phase (§3.3 step 1) before the upload (step 5) | the GC worker's order |
| P-GC4 | the safe point never decreases, and TiKV's copy is at or below the clients' | `GcManager` panics on a decrease; etcd before PD (§3.3) | the GC worker's order |

P-GC3 is what makes the record deletions harmless to the *resolvers*: a resolver learns a transaction's status from
its primary's records (`check_txn_status`: a lock, a commit record, a rollback record, or nothing → `rollback_if_not_exist`
writes a rollback). After GC the commit record of a committed `t <= sp` may be gone (a newer version at the
primary); a resolver asking then would roll back a committed transaction. Nobody asks because no lock of `t`
survives (its keys were all resolved in step 1), and a lock is the only reason to ask.

## 5. Where a bug can hide

Ranked by the author's judgement after this survey; none witnessed.

1. **A write transaction below the safe point.** Nothing on the write path checks the safe point (§3.4); a
   transaction's protection is its instance's min-start-ts entry in etcd, which lives under a session lease and is
   reported every 30 s, with a 24 h lower limit. An instance partitioned from etcd (not from TiKV) for longer than
   the session TTL, or a transaction older than `tidb_gc_max_wait_time`, is unprotected while it can still prewrite
   and commit (the 24 h abort is after prewrite, and only at 24 h). What then goes wrong, concretely: (a) a key
   whose newest version at or below `sp` was a `Delete` at the bottommost level has **no version** after GC; a
   prewrite of the unprotected `t` (start below the `Delete`'s commit) finds no conflict where it should have found
   one — a lost update over a delete; (b) `t`'s own rollback record at its primary (written by a resolver that
   found it expired, step 1 of some round) is collected; `t`'s late prewrite of the primary then succeeds and `t`
   commits the primary while its secondaries were rolled back — a partial commit. Both need the instance's report to
   be missing while the instance is alive: the lease, not a check, is the protection. *2026-10-27: the mechanism
   is now verifier-checked — client-model.md §5, `theorem_lapse_witness`: with the session lapsed, the client's
   own procedures lead to a `Prewrite` the spec refuses and no check of the client's stops; the row-resurrection
   consequence was witnessed on a live v8.5.8 cluster the same day, §9: the row is resurrected.*
2. **The two safe points' order under failure.** Step 2 (etcd) precedes step 5 (PD) within one round, but the
   round can fail between them and be re-run; and TiKV's `GcManager` keeps the last PD value across TiDB GC-leader
   changes. Whether every path keeps "clients' ≥ TiKV's" is a protocol question across three components.
3. **The resolve phase vs. a late prewrite of the same transaction** (the same shape as 6c-2's premise, with the GC
   worker as the resolver): `BatchResolveLocks` treats every lock at or below `sp` as expired
   (`currentTS = MaxUint64`) and, for a missing primary lock, writes the rollback; a prewrite of `t <= sp` landing
   after that at a secondary is rolled back by nobody (its lock is above the scan's max version? no: the lock's
   `ts = t <= sp`, it is found by the next round) — benign if P-GC1 holds, and P-GC1 is item 1.
4. **The compaction filter's partial view**: a `Delete` kept at a non-bottommost level, its older versions removed —
   the key then reads as deleted (correct); the `GcKeys` re-run at the bottom later removes the `Delete`; an
   `OrphanVersions` task for long values. The invariant "every removed version had a newer one at or below `sp` in
   the DB" holds per stream; a bug would be in the stream's ordering assumptions (`split_ts`, the key-prefix
   switch), which the pure-function port of `do_filter` can state exactly.
5. **`gc_fence` under replication** (§2.4): out of the port's model (one store).
6. `UnsafeDestroyRange` (drop table), RawKV GC: out of scope.

## 6. The plan

| step | content | trusted |
|---|---|---|
| GC-1 | this document; the roadmap rows | — |
| GC-2 | the spec: `safe_point` in the environment; `AdvanceSafePoint { sp }` (an environment event: `sp >= old`, no lock at or below `sp`, every transaction at or below `sp` decided — P-GC3 as the event's premise); every transaction action and `Snapshot` / `ReadKey` guarded by `> safe_point` (P-GC1, P-GC2 as guards: the spec refuses what the clients promise not to do); node actions `GcVersion { txn, key }` (an installed record at or below `sp` with a newer one at or below `sp`, or a `Delete` with none older — `Intent` gains `deletes`), `GcRollback { txn, key }` (= `Collapse`, already there), `GcFence { txn, key }`; the invariants weakened where a record may be gone (`commit_ready`, `wf`'s `installed`/`rollback`/`fence` clauses, `latest` for a collected `Delete`); safety re-proved | — |
| GC-3 | the ghost-log layer: labels, `local_guard` / `local_apply` / `local_cert` for the three actions and the event; the composition (`compose.rs`) | — |
| GC-4 | the `gc` action ported (`actions/gc.rs`, verbatim; `MvccTxn::delete_write` / `delete_value` exist) with its certificate `gc_outcome(v, k, sp, batch)`: each deleted record is a spec `Gc*` action in order; the Couple under deletion (`installed` ⇔ the view's records stays exact; the primary-store clauses gain "or collected": `commits(t) ⇒ installed ∨ decided ∨ commits[t] <= horizon`); the segments and the composition; a driver `drive_gc` over the sequential store | — |
| GC-5 | the compaction filter ported (`do_filter`'s state machine as a pure function over a stream): each decision is a `Gc*` action; the `GcKeys` hand-off is GC-4's action | — |
| GC-6 | the hosts: GC as an unlatched store step under the engine's lock (`CHost::env_gc`), the token slices generalized to agreement above the safe point (`key_same_above`; the certificates' rebase lemmas read nothing at or below a live transaction's start), the premise P-GC1/2 as the step's and the arrivals' premises, P-GC3 as the event's; harness scenarios: GC racing commits and reads, a collected rollback with a late prewrite refused by the premise | P-GC1..4 listed |

What the proof will *find*: in GC-2/3 the exact guard set (which actions must be above the safe point — the
answer to "which paths must check"); in GC-6 whether any in-flight certificate reads a record below its own start
timestamp (if one does, GC racing it is a server-side bug, not a client one).

## 7. GC-2: the spec (2026-10-26)

`src/protocol/TiKV/model.rs`, safety re-proved in `safety.rs`, the witness `gc_instance.rs` (a 23-step behaviour
through every new action: two commits on one key, the second a `Delete`, an async primary fenced and rolled back,
the safe point advanced to 9, the four collections and a collapse, then a read seeing no value).

**The state.** `safe_point: int` (the environment's); `Intent.deletes ⊆ data_keys` (which versions read as no
value: the one piece of the request the spec did not need before).

**The actions.** `AdvanceSafePoint { sp }`: `sp >= safe_point` and no standing lock at or below `sp` (P-GC3 as the
event's guard). `GcVersion { t, k }`: an installed data version at or below the safe point with a newer installed
data version at or below it. `GcDelete { t, k }`: an installed `Delete` at or below the safe point, the oldest
installed data version of the key (the bottommost case: nothing older is left; until 2026-12-03 the guard read "the
only one at or below the safe point", which a store cannot establish from an old reading of the safe point:
dist-spec.md §7.14). `GcNeutral { t, k }`: a
neutral (`Lock`-mutation) record at or below the safe point, unconditionally. `GcFence { t, k }`: a fence at or
below the safe point. The plain rollback's collection is `Collapse`, already there and unguarded.

**The guards — the answer to "which actions must be above the safe point".** Exactly four transaction actions and
the reads: `Prewrite` / `PrewriteAsync` (`prewrite_ok`: `t > safe_point`), `AbortPrimary` (`t > safe_point`: the
code decides an abort from the primary's records, which a collection may have removed), `FenceSecondary`
(`t > safe_point`: a fence is a claim that the transaction never commits, read off records), and `Snapshot` /
`ReadKey` / `ReadThrough` (`ts > safe_point`). Every other action needs no guard: `CommitPrimary`, `IssueCommit`,
`DecideAsync`, `PushMin`, `ResolveCommit` hold a lock, and every standing lock is above the safe point (`wf`);
`ResolveAbort`, `Cancel`, `ObserveStatus`, `AuthorizeBypass`, `Collapse` read or write nothing a collection
disturbs. So the server-side obligation on the client (P-GC1) is narrower than "no action below the safe point":
no *prewrite*, no *abort decision*, no *fence*, no *read* below it — what the resolve phase cannot be asked to
cover, since each of these starts from a transaction nobody has resolved.

**The invariants that bend.** `installed` is no longer monotone (`step_monotone` drops it; `commits`, `aborted`,
`cancelled`, `reads` stay). `wf`: a committed transaction's primary is installed, or decided, *or at or below the
safe point*; a rollback record's transaction is aborted, cancelled, fenced, *or at or below the safe point and
uncommitted* (its fence may be collected: a fenced transaction never commits, and one at or below the safe point
holds no lock, so it never commits later); every lock is above the safe point. `commit_ready`: every key of a
committed transaction is installed, owned, *or the commit is at or below the safe point*. New: `gc_sound` — a
committed data version neither installed nor owned is at or below the safe point and shadowed, by an installed data
version between it and the safe point or by a collected `Delete` at or above it with nothing installed at or below
that `Delete` (the second disjunct is stated against the `Delete`'s timestamp, not the safe point: it has to survive
the safe point's advance). `latest` / `local_latest`: a read may report no value when the newest visible version is
a `Delete`, installed or collected; `repeatable_snapshot` becomes `same_value` (the same writer, or no value and a
`Delete` writer). `read_correspondence` (the local answer is the logical one) goes through `gc_sound`: a collected
version is below the local newest (its shadow is installed and at or below the read, or is a collected `Delete`
above which nothing is installed).

What this fixes for the port (GC-4/6): the Couple's primary-store clauses must admit "or collected" exactly where
`wf` does; a certificate for an abort decision must carry `t > safe_point`; and the hosts must take P-GC1 for
prewrites, aborts, fences and reads only.

## 8. GC-3: the ghost-log layer and the composition (2026-10-26)

`ghost_log.rs`: the projection carries `safe_point` (the environment node's; a store's stays 0, `store_ok`),
`Field::SafePoint`, and `Field::Installed(t, k)` set to `None` now removes the record (it was a no-op: nothing
removed a record before). The five actions are supported, with their local guards: `AdvanceSafePoint` at the
environment node, `sp` at or above its own safe point, the stores' locks above `sp` as the event's *claim*
(`Ev.locks_above`, checked on the composed state by `ev_ok` — P-GC3 is an environment-level fact no single node
sees); the four collections at the key's store, their timestamps read off the records (`installed[(t, k)]` is the
commit timestamp, which the partition ties to the primary store's `commits`), the safe point read as evidence
(`Ev.safe_point`, checked against the environment's). `compose.rs`: `global.safe_point` is the environment node's;
five lift lemmas (`lemma_compose_advance_safe_point`, `_gc_version`, `_gc_delete`, `_gc_neutral`, `_gc_fence`).

**The evidence of being above the safe point.** The spec's guards (§7) need `t > safe_point` at a prewrite, an
abort decision, a fence, and `ts > safe_point` at a read; a store does not know the safe point, so the fact is
evidence: `Ev.above_sp`, required by those five local guards and checked by `ev_ok`. In the port it costs nothing
new to carry: `begun(env, t)` — the evidence every prewrite, abort decision and fence already has — now *means*
"the TSO began `t`, and the safe point has not passed it" (`replay(env).initial_floor ∋ t && t > replay(env).safe_point`),
and `snapshotted(env, ts)` likewise. So every command's stable evidence is above the safe point by definition, the
evidence constructors set `above_sp`, and the bridge's `lemma_ev_*` discharge `ev_ok` as before. What changes hands:
the environment events `Begin { t }` / `Snapshot { ts }` require `t` / `ts` above the safe point (the TSO's clock
is: the safe point is behind the clock — the hosts' `env_begin` / `env_snapshot_ts` premises), and an advance past
`t` takes the evidence from every command of `t` — which is what P-GC3 says never happens to a live one (GC-6: the
host's premise on the advance, as `effect_disjoint` was on the async prewrite until C-2 discharged it). Verified: the protocol layer and the
bridge 125/0 (`lemma_compose_*` for the five actions first try), the whole crate below.

## 9. The cluster experiment (2026-10-27): the lapse witness on a live cluster

`scripts/exp/gc-lease/run.sh v8.5.8` on the proof machine (TiUP playground: 1 PD, 1 TiKV with the write-CF
compaction filter off, 2 TiDB; `tidb_gc_life_time` = `tidb_gc_run_interval` = 10 min, their minimum; everything
else default). The transcript and the log excerpts are in `scripts/exp/gc-lease/results/2026-10-27-v8.5.8/`.

| time (UTC) | who | what |
|---|---|---|
| 02:28:40.7 | A (TiDB on 4001) | `BEGIN OPTIMISTIC`; `SELECT v FROM t WHERE k = 1` → 100; start_ts 470042049432780803 |
| 02:28:48 | B (TiDB on 4000, the GC leader) | `DELETE FROM t WHERE k = 1`, autocommit: its commit_ts is above A's start |
| 02:38:09 | B | GC round: safe point 02:28:09 (= now − life time, 31 s below A's start; the min-start-ts clamp was not yet needed) |
| 02:39:49 | — | `SIGSTOP` A: its etcd session (TTL 90 s) lapses, its `/tidb/server/minstartts/<id>` entry expires |
| 02:48:09 | B | GC round: safe point **02:38:09**, above A's start, A's transaction open; `resolveLocks` finds nothing (A holds no lock yet) |
| 02:49:49 | B | the safe point sent to PD (after the 100 s `gcSafePointCacheInterval` sleep) |
| 02:49:52 | — | `SIGCONT` A. A logs `etcd-cli put kv failed … key=/tidb/server/minstartts/… value=470042049432780803 … requested lease not found` and `reload schema in loop, schema syncer need restart` (the `restartSchemaVer` path of client-model.md §5) |
| 02:49:54 | TiKV | `gc_worker: auto gc starts [safe_point=470042198448537600]` (= 02:38:09), 66 regions: k's `Delete` and the older `Put` are collected |
| 02:50:37 | A | `SELECT v FROM t WHERE k = 1` → 100 — answered from client-go's per-snapshot cache, no RPC (not a control; below) |
| 02:50:39 | A | `INSERT INTO t VALUES (1, 101)` (the constraint check is lazy, so no read); `COMMIT` → OK, 0.03 s |
| 02:50:48 | B | `SELECT * FROM t` → `(1, 101)` |

**What it establishes.** A transaction that began before B's delete committed an insert of the deleted key after
it. The correct outcome of A's prewrite was `WriteConflict` (B's `Delete` is newer than A's start); TiKV found no
conflict because GC had removed the `Delete` — the row is resurrected. This is item 1(a) of §5 on default settings
(the two 10-minute minimums and the compaction filter only change *when* the versions go, §2.2), and the route is
the lease, not `tidb_gc_max_wait_time`: A was 21 minutes old, the 24 h limit nowhere near. In the spec's terms,
`theorem_lapse_witness` (client-model.md §5) is the mechanism — a `Prewrite` of a transaction at or below the safe
point, which `prewrite_ok` refuses and no client check stops — and this run is its consequence in the
implementation: the refused action was executed, and `latest` (a reader above B's commit sees no version of k) is
false for every reader after 02:50:39.

**Attribution.** The finding is verification's: P-GC1 (every live transaction is above the safe point) is a listed
premise of the port, and C-1's attempt to discharge it from the client's own procedures proved it only under
`session_held` (`theorem_report_protects`); the condition that could not be removed is the bug, `theorem_lapse_witness`
is the obligation's failing instance, and this run is its consequence on the implementation. The survey (§5) had
ranked the place first; the proof is what established that nothing on the client's side closes it.

**What it does not establish.** (i) Item 1(b), the partial commit over a collected rollback: not tried (A would
have to prewrite its secondaries before the freeze, and the 02:48 round's resolver roll back its primary). (ii) The
read control: the resumed `SELECT` was served from client-go's `KVSnapshot` cache (the key had been read in the same
transaction), so it says nothing about `CheckVisibility`; a read of a different key would. (iii) `SIGSTOP` stands in
for a partition from etcd; the mechanism (the lease expires while its holder lives) is the same, the operational
likelihood is not measured here.

**For a re-run.** TiKV saw the new safe point 105 s after B's round (the 100 s sleep before PD is told, then the
10 s poll); the script's 90 s wait was short, and the run succeeded because A's resume and reconnection took
another 45 s — the wait is now 150 s. With the compaction filter on, a compaction must precede A's commit
(`tikv-ctl compact`); the script does not do that.

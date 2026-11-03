# Findings in TiKV's transaction layer from the verified port

Status as of 2026-11-02 (T-7 added, contract-exposed, witnessed; 2026-11-01: T-4, T-5, T-6 added; T-3's second variant witnessed). On `main` since 2026-11-01 (merged from
branch `tikv-fix`): T-4 fixed and T-3 fixed in part (the acquire's check and the commit's reply), both verified and
tested against TiKV v8.5.8 and master (`fixes.md`). T-1, T-2, T-5 and T-6 have no fix in the port. Pins: TiKV `a1fdd6a` (v8.5.8, `third_party/tikv`), TiDB `release-8.5`, client-go
`tidb-8.5` (gc.md's header). The survey and the proof steps behind each finding are in `gc.md` (GC-1..3, §9),
`client-model.md` (C-1) and the roadmap rows of 2026-10-26/27. Reproduction artifacts:
`scripts/exp/gc-lease/` (the script, `README.md`, `results/<date>-<version>/`). Upstream issue drafts (2026-11-01, not
posted): `reports/upstream-drafts/tikv/` (T-1 as a comment on pingcap/tidb#69833; T-3's two variants, T-4, T-5, T-6 as
tikv/tikv issues; T-2 not drafted, fixed upstream).

## How a finding is made here, and what "found by verification" means

The port of TiKV's transaction layer is verified in Verus with a ghost-log refinement proof against an abstract
Percolator spec (`src/protocol/TiKV/model.rs`). Everything the proof takes from outside the verified region is a
listed **premise** (`src/ports/tikv/surface/trusted.txt`, host-contract.md): a statement the hosts, the clients or
the environment are trusted to establish. A premise is a proof obligation handed to someone else. When we try to
discharge one from *their* code and the proof goes through only under an extra condition, that condition is a
statement of the form "the system is safe unless X" that nothing in the system guarantees — the verifier has
named the defect. Whether ¬X is reachable is a separate step, as in the raft-rs line (`raftrs/findings.md`): a
deductive verifier does not produce the counterexample, so each finding is followed by a **witness** on an
unmodified cluster. The verifier does the discovery; the witness confirms reachability and shows the consequence.

The counting rule (the user's, 2026-10-06, reaffirmed 2026-10-27): an obligation the verifier cannot prove counts
as a verification finding, whoever noticed the place first.

Two kinds of finding (the user's distinction, 2026-10-29):

- **Verification findings.** The verifier fails on code inside the verified region, or on a Verus model of the
  outside code (`src/ports/tikv/client/`): the failed obligation names the defect. T-1 is one (P-GC1 is unprovable in
  the GC client model without `session_held`).
- **Contract-exposed findings.** The proof cannot discharge a premise inside its region and hands it outward as a
  constraint on code it does not verify; checking that code against the constraint, by reading it, exposes a path that
  violates it. The verifier does not run on the faulty code; what it contributes is the constraint, which says where
  to look and what to check. T-2 is one (the one-phase decision's `!cancelled`, checked against client-go).

## Finding T-1 — a live transaction commits below the GC safe point once its TiDB instance's etcd session lapses (a deleted row is resurrected)

| | |
|---|---|
| status | **witnessed** on TiDB/TiKV v8.5.8, default settings, 2026-10-27 (`scripts/exp/gc-lease/results/2026-10-27-v8.5.8/`) |
| effect | lost update over a delete: a committed `DELETE` is undone by the later commit of an older, still-running transaction; every reader afterwards sees the deleted row with the old transaction's value. Snapshot isolation's write-conflict rule is violated (the old transaction's prewrite should have failed) |
| where | the write path's protection against GC is a liveness-coupled lease, not a check: TiDB `pkg/domain/infosync` (`ReportMinStartTS` under the instance's etcd session, TTL 90 s), TiDB `pkg/store/gcworker` (`calcSafePointByMinStartTS`), client-go `txnkv/transaction/2pc.go` (prewrite: no safe-point check), TiKV `src/storage/txn/actions/prewrite.rs` (no safe-point check), TiKV `gc.rs` (collects the `Delete` and everything older) |
| trigger | the instance stays alive and keeps its client connections and its TiKV connections, but does not renew its etcd session for longer than the session TTL: a partition from etcd/PD only, a stop-the-world pause (the witness uses `SIGSTOP`), an etcd outage longer than 90 s |
| time to reach | one GC round after the lapse: with default `tidb_gc_run_interval` = 10 min, within 10–20 minutes of the lapse; the transaction's age is irrelevant (the witness's was 21 min; the 24 h `tidb_gc_max_wait_time` limit plays no part) |
| known reports | the contract gap is pingcap/tidb#69833 (2026-07-14, open, severity/critical: a transaction older than `tidb_gc_max_wait_time` loses protection); the fixes proposed are tikv/tikv#20228 (2026-10-25: a server-side safe-point check at prewrite) and tikv/client-go#2145 (`CheckVisibility` before prewrite; its author notes the race). None mentions the session lapse, which reaches the gap in minutes instead of 24 hours and on default settings |
| reported upstream | not yet (the user decides at the line's end) |

### The verification side

- **The obligation.** The port's premise P-GC1 (gc.md §4): every transaction that can still prewrite or commit
  has `start_ts > safe_point`. It is what the spec's guard set demands — GC-2 (`model.rs`) proved that `Prewrite`,
  `PrewriteAsync`, the abort decision and the fence must be above the safe point for safety, i.e. it is the
  prewrite that has to be guarded, and `prewrite_ok` refuses one at or below `safe_point`.
- **The attempt to discharge it from the clients' code.** C-1 (`src/ports/tikv/client/gc_safe_point.rs`) translates
  TiDB's and client-go's own procedures into spec functions: `reports` (`ReportMinStartTS`), `store_min_start_ts`
  (the etcd put under the session lease), `lease_expires`, `global_min_start_ts`, `safe_point_by_min_start_ts`,
  `calc_new_safe_point`, `run_gc_job`, the schema validator's `Stop`/`Restart`/`Update`/`Check`, `reconnect`,
  `max_txn_time_use`.
- **What could be proved.** `theorem_report_protects`: the next safe point is below every live transaction's start
  — **under `inst.session_held`** (and within `tidb_gc_max_wait_time`, and `t > 0`). The hypothesis `session_held`
  cannot be removed: without it the instance's entry is absent from etcd and the clamp does not see its
  transactions.
- **The failing instance.** `theorem_lapse_witness`: a legal execution of the clients' own procedures — instance A
  reports its transaction, its lease lapses, the GC leader's next round computes a safe point above A's start — ends
  in A issuing a `Prewrite` that `prewrite_ok` refuses, while every check the committer runs afterwards (the schema
  validator after reconnection via `restartSchemaVer`; the 24 h limit) passes. The spec's `enabled(AdvanceSafePoint)`
  holds and `enabled(Prewrite{t})` is false: the premise and the clients' protocol are inconsistent at exactly this
  arrival.
- **Status of the proof.** C-1 verified, gate-ts74 green (5,635 / 0, no trigger notes) at `39c80974`; the spec
  steps GC-2 (`0a9a59d7`) and GC-3 (`cbf93dda`, gate-ts73 green) carry the guard set. The port still lists P-GC1 as
  a premise: the proof is sound; the finding is that the system does not establish what the proof assumes.

### Root cause

TiKV's GC removes every version of a key at or below the safe point that is shadowed by a newer version at or
below it, and a `Delete` at or below it together with everything older (`gc.rs`; the compaction filter does the
same at the bottommost level). This is correct only if no transaction that can still write has a start below the
safe point, because a prewrite's only conflict check is "no write with `commit_ts > start_ts`" — a collected
`Delete` is a write it can no longer see. TiDB keeps that invariant by *reporting*: each instance writes its minimum
open start timestamp to `/tidb/server/minstartts/<id>` every 30 s under its etcd session lease, and the GC leader
clamps the safe point below the global minimum. The entry lives exactly as long as the lease (etcd's semantics).
An instance that is alive but has not renewed the lease for the TTL (90 s) is dropped from the minimum while its
transactions continue; nothing on the write path — not client-go's 2PC, not TiKV's prewrite — consults the safe
point afterwards. The read path has `CheckVisibility` (client-go, after the RPC); the write path has nothing but
the 24 h age limit, checked after prewrite.

### Reproduction

**Setup** (`scripts/exp/gc-lease/run.sh v8.5.8`): `tiup playground v8.5.8 --db 2 --kv 1 --pd 1`; TiKV with
`gc.enable-compaction-filter = false` (the legacy per-key `gc` action, so that collection follows the safe point
within TiKV's poll rather than at the next RocksDB compaction — this changes *when* the versions go, not whether);
`SET GLOBAL tidb_gc_life_time = '10m'; SET GLOBAL tidb_gc_run_interval = '10m'` (their minimum; defaults 10m/10m
in 8.5 — the script sets them explicitly); a table `gcx.t (k INT PRIMARY KEY, v INT)` with `(1, 100)`. B is the
TiDB holding the GC leadership (`mysql.tidb`'s `tikv_gc_leader_desc`, matched by pid), A the other. The
transaction on A is optimistic; its final write is an `INSERT`, which under the default lazy constraint check
reaches TiKV only at prewrite (an `UPDATE` would first read `k` at the start timestamp, and that read is the
client's `CheckVisibility`'s business, not the write path's).

**Steps.**

1. A: `BEGIN OPTIMISTIC; SELECT v FROM t WHERE k = 1;` (→ 100; start_ts `S`).
2. B: `DELETE FROM t WHERE k = 1;` (autocommit; commit_ts `c > S`).
3. Wait one GC round: the safe point is below `S` (A is reporting).
4. `kill -STOP <A's pid>`: A's etcd session lapses after 90 s, its `minstartts` entry expires.
5. Wait for the next GC round: its safe point is above `S` (and above `c`). TiDB tells PD 100 s later
   (`gcSafePointCacheInterval`); TiKV's `GcManager` polls PD every 10 s and runs `gc` over all regions: `k`'s
   `Delete` (commit `c ≤ sp`) and its older `Put` are removed, leaving `k` with no version.
6. `kill -CONT <A's pid>`; A: `INSERT INTO t VALUES (1, 101); COMMIT;`
7. B: `SELECT * FROM t;`

**Expected** (step 6): `ERROR 9007 Write conflict` — B's `Delete` at `c > S` conflicts with A's prewrite; `t` stays
empty. **Observed:** `Query OK`; B reads `(1, 101)`.

### The trace (2026-10-27, UTC; TSO physical time = `ts >> 18` ms)

| time | actor | event | source |
|---|---|---|---|
| 02:26:34 | — | playground started; A = TiDB `127.0.0.1:4001` (pid 3281262), B = TiDB `:4000` (pid 3281250), the GC leader (`tikv_gc_leader_desc` = `host:zoo-002, pid:3281250, start at 2026-10-27 02:28:08`) | run.log |
| 02:28:08 | B | `[gc_worker.go:195] [start] [uuid=685ecbeeb040002]` | tidb-B-gc-worker.log |
| 02:28:40.700 | A | `BEGIN OPTIMISTIC`; `SELECT v FROM t WHERE k = 1` → `100`; `SELECT @@tidb_current_ts` → **470042049432780803** (= `S`) | a.out |
| 02:28:48 | B | `DELETE FROM t WHERE k = 1` (autocommit) → `SELECT COUNT(*) FROM gcx.t` = 0 | run.log |
| 02:38:09.721 | B | GC round 1: `starts the whole job [safePoint=470042041123078144]` = 02:28:09.001, 31 s below `S` (= now − life time; the min-start-ts clamp not yet needed); `finish resolve locks [regions=66]` | tidb-B-gc-worker.log |
| 02:39:49 | script | `tikv_gc_safe_point` = `20261027-02:28:09.001 +0000` read back, below `S`; **`kill -STOP 3281262`** | run.log |
| 02:39:50.130 | B | `sent safe point to PD ["safe point"=470042041123078144]` (100 s after the round) | tidb-B-gc-worker.log |
| 02:39:53.455 | TiKV | `gc_worker: auto gc starts [safe_point=470042041123078144]` … `auto gc finishes [processed_regions=66]` (nothing of `k` is at or below this safe point) | tikv-gc.log |
| ~02:41:20 | etcd | A's session (TTL 90 s) expires; `/tidb/server/minstartts/f76d96f5-…` is gone (inferred from the TTL and A's put failure at resume, below) | — |
| 02:48:09.599 | B | GC round 2: `starts the whole job [safePoint=470042198448537600]` = **02:38:09.150 > S**, A's transaction open on A; `finish resolve locks [regions=66]` (A holds no lock: optimistic, not yet prewritten) | tidb-B-gc-worker.log |
| 02:48:22 | script | `tikv_gc_safe_point` = `20261027-02:38:09.150 +0000` read back: passed `S` (= 2026-10-27 02:28:40.700) | run.log |
| 02:49:49.935 | B | `sent safe point to PD ["safe point"=470042198448537600]` | tidb-B-gc-worker.log |
| 02:49:52 | script | **`kill -CONT 3281262`** | run.log |
| 02:49:52.088–.100 | A | `etcd session done, refresh it` (bindinfo, stats, ddl owner managers); `[domain.go:1172] reload schema in loop, schema syncer need restart` | tidb-A-resume.log |
| 02:49:52.683 | A | `[WARN] [util.go:364] etcd-cli put kv failed [key=/tidb/server/minstartts/f76d96f5-35c0-482b-a13f-cb2e6b9a1f5d] [value=470042049432780803] [error="etcdserver: requested lease not found"]` — A re-reports `S` on the dead lease (retried at .941 and 53.166, same error); `refreshServerIDTTL succeed` | tidb-A-resume.log |
| 02:49:54.071 | TiKV | `gc_worker: auto gc starts [safe_point=470042198448537600]` … `all regions task are scheduled [processed_regions=66]` … `auto gc finishes` — `k`'s `Delete` (commit 02:28:48 ≤ 02:38:09) and the older `Put` collected | tikv-gc.log |
| 02:50:37 | A | `SELECT v FROM t WHERE k = 1` → `100` (answered from client-go's per-snapshot cache: the key was read at step 1 in the same transaction; no RPC — not a read-path control) | a.out |
| 02:50:39 | A | `INSERT INTO t VALUES (1, 101)` → `Query OK, 1 row affected`; **`COMMIT` → `Query OK, 0 rows affected (0.03 sec)`** | a.out |
| 02:50:48 | B | `SELECT * FROM gcx.t` → **`1 101`**; verdict line: `k RESURRECTED by A: the live transaction committed below the safe point` | run.log |

A's session transcript (`a.out`, `mysql --batch -n -vvv`, blank lines dropped; the final `EXIT` error is the
client's, not the server's):

```
BEGIN OPTIMISTIC
Query OK, 0 rows affected (0.00 sec)
SELECT v FROM t WHERE k = 1
+------+
|  100 |
+------+
1 row in set (0.01 sec)
SELECT @@tidb_current_ts AS start_ts
+--------------------+
| 470042049432780803 |
+--------------------+
1 row in set (0.00 sec)
SELECT v FROM t WHERE k = 1
+------+
|  100 |
+------+
1 row in set (0.01 sec)
INSERT INTO t VALUES (1, 101)
Query OK, 1 row affected (0.00 sec)
COMMIT
Query OK, 0 rows affected (0.03 sec)
```

### Why no existing check stops it

- **client-go's `CheckVisibility`** runs on reads, after the RPC, against the client's cached safe point. The
  write path (`twoPhaseCommitter.prewriteMutations` → `commitMutations`) never calls it. The resumed read in the
  trace did not even reach it (snapshot cache).
- **`MaxTxnTimeUse`** (24 h) is checked after prewrite and is nowhere near.
- **The schema validator** restarts after the session lapse with `restartSchemaVer` = the current version;
  `Check` fails only if the schema version moved — no DDL here, so the commit passes (`validator_check` in C-1).
- **TiKV's prewrite** checks `WriteConflict` against the newest write of the key and `AlreadyExist` for an
  insert; both look at records GC has removed. TiKV holds the safe point (`GcManager`) but does not consult it
  on the write path.
- **The resolve-locks phase** of the GC round rolls back locks at or below the safe point; an optimistic
  transaction has none before its commit, so there is nothing to roll back. (A pessimistic transaction, or one
  that had prewritten, would have had its locks rolled back and its commit refused — the lease route is specific
  to transactions with no lock at the time of the round.)

### What would close it

The spec's guard set (GC-2) names the one place: the prewrite must be refused at or below the safe point. A
server-side check at prewrite against `GcManager`'s safe point (the shape of tikv/tikv#20228) closes the write
path for every client; a client-side `CheckVisibility` before prewrite (client-go#2145) narrows the window but
races the round (the author says so). Aborting every open transaction of an instance whose etcd session lapsed
(TiDB, at `Restart`) would close this route only, not #69833's.

### Not established

1. Variant (b) of gc.md §5 item 1 (a partial commit: `t`'s rollback record at its primary collected, its late
   prewrite of the primary succeeding while the secondaries were rolled back): not tried; it needs `t` to have
   prewritten before the lapse and the round's resolver to have rolled back the primary.
2. The read-path control: the resumed `SELECT` came from client-go's snapshot cache; a read of a key not read
   before would exercise `CheckVisibility`.
3. The operational likelihood of a 90 s lapse without losing the TiKV/PD connections; `SIGSTOP` is a stand-in.

### Artifacts

`scripts/exp/gc-lease/run.sh` (the script; ≈ 25 min once the components are cached), `README.md`,
`results/2026-10-27-v8.5.8/{run.log, a.out, tikv.toml, tikv-gc.log, tidb-B-gc-worker.log, tidb-A-resume.log}`;
the proof: `src/ports/tikv/client/gc_safe_point.rs` (`theorem_report_protects`, `theorem_lapse_witness`),
`src/protocol/TiKV/model.rs` (the guard set), `docs/ghost-log/tikv/gc.md` §4–5, §9, `client-model.md` §5.

## Finding T-2 — a one-phase commit whose response was lost is reported as an ordinary failure after a Region split (known upstream, fixed)

| | |
|---|---|
| status | **rediscovered** 2026-10-29 from a proof obligation; **known upstream**: tikv/client-go#2062 (2026-09-11), fixed by client-go#2063 (merged 2026-09-23) and cherry-picked to `tidb-8.5` (#2085, 2026-09-23) and the v8.5.6 / v8.5.8 hotfix branches (#2102, #2117, October). TiDB v8.5.8 as released pins client-go `c3b50791` (2026-08-03), before the fix; the dated tag `v8.5.8-20261021-849a85c` pins `6ea7c1662c95`, the merge of #2117 (checked 2026-10-29: no v8.5.9 yet). Not witnessed by us |
| effect | the client returns an ordinary error (not `ErrResultUndetermined`) and runs failure cleanup for a transaction that TiKV has committed in one phase; TiDB skips its undetermined-result handling, and an application that retries applies the transaction twice |
| where | client-go `txnkv/transaction/prewrite.go` `handleSingleBatch` (pinned commit): the deferred undetermined check reads the committer's current flags, `c.isAsyncCommit() \|\| c.isOnePC()`; on `EpochNotMatch` the batch is relocated and retried through `doActionOnMutations` with `actionPrewrite{retry: true}`, whose `checkOnePCFallBack` (`2pc.go`) turns one-phase commit off when the keys now span two Regions. `execute`'s deferred cleanup then takes the two-phase branch (`2pc.go`, `!committed && !undetermined`) |
| trigger | a one-phase transaction without async commit (async commit off, or over its key-count / key-size limits: 1PC has no such limit), its prewrite executed by TiKV but the response lost (an RPC error), the Region split before the retry, and the two-phase retry failing for any ordinary reason (cancellation by `KILL` or a statement timeout, backoff exhausted, a lock it cannot resolve in time). A retry that succeeds is harmless: TiKV answers a two-phase prewrite on the transaction's own commit record with "committed" (`check_committed_record_on_err`) |

**How the proof reached it.** 1PC-3b certifies a one-phase write as `PrewriteAsync` per key, the store's
`DecideAsync`, and `ResolveCommit` per key (`surface/onepc.rs`). `DecideAsync`'s guard includes
`!cancelled(t)`, and nothing at the store establishes it: at every command boundary a one-phase transaction holds no
minimum, so the spec's `Cancel{t}` — the client gives up on `t` — is enabled while a one-phase request is still in
flight, and the server commits it regardless. The premise left for the client (`lemma_onepc_composed`, roadmap row
1PC-3b) is "a client does not give up on a one-phase transaction whose request may still be executed, or has been".
Checking client-go against it located the path above: the only places that decline to record the uncertainty are the
`prewriteCancelled` exemption (unreachable with one batch) and the flag check that a split-induced fallback falsifies.
The fix in client-go#2063 is the premise: it reads the request's own `TryOnePc` and keeps the uncertainty when a
fallback retry succeeds or fails (`handleRegionErr`, "Successful 2PC prewrites do not determine whether an earlier 1PC
request committed").

**Counting.** A contract-exposed finding (above), not a verification finding: client-go is outside the verified
region and was checked against the premise by reading. Not new either: the upstream report predates ours by seven
weeks. It is evidence that the premise the proof isolates is the one the system needed. Making it a verification
finding would take a Verus model of client-go's one-phase commit path (as `client/lock_resolver.rs` for the resolver)
that fails to prove "an ordinary error only for a transaction that is not, and will not be, committed" at `c3b50791`
and proves it with #2063.

## Finding T-3 — a late fair-locking request locks a key over its transaction's own commit; a rollback of the transaction there then crashes TiKV (verification finding, known upstream)

| | |
|---|---|
| status | **verification finding, known upstream** (the user's ruling, 2026-10-30). **TiKV side witnessed** on v8.5.8, 2026-10-30 (`scripts/exp/p1-stale-lock/`, `results/2026-10-30-v8.5.8/`), with a client that plays the late request and the rollback. **The state is known upstream**: tidb#43540 (2023, closed) is the same late request over a committed primary; its fix guarded `CheckTxnStatus` and `CheckSecondaryLocks`, not the acquire nor `rollback_lock`'s other callers. A stock TiDB / client-go sequence reaching the crash is not known. Not reported upstream (the user decides) |
| effect | the key holds the transaction's pessimistic lock over its own commit record (a state the spec excludes); a `BatchRollback` (likewise `Cleanup` with `current_ts` 0, or a rolling-back `ResolveLock`) of the transaction on the key makes TiKV panic in `rollback_lock` (`txn record found but not expected`) and exit. The lock goes through Raft, so the state outlives the crash. The resolvers' path (`CheckTxnStatus`, then commit or `PessimisticRollback`) removes the lock correctly |
| where | TiKV `src/storage/txn/actions/acquire_pessimistic_lock.rs` (under `allow_lock_with_conflict` the newest record above the request's `for_update_ts` is not checked against the transaction itself), `src/storage/txn/actions/check_txn_status.rs` `rollback_lock` (the panic on the transaction's own commit record) |
| trigger | a `PessimisticLock` request in `WakeUpModeForceLock` (TiDB's fair locking) executed after its transaction committed the key — a retried or delayed copy, which TiKV's own code expects (`actions/prewrite.rs:476-500`, tikv#14311) — and later a rollback of that transaction on that key, which a correct client does not send. Any client with access to TiKV's gRPC port can produce both: five valid requests bring a node down |

**The obligation that failed.** The spec's `AcquirePessimistic` excludes a key the transaction installed, and on the
primary a transaction committed or aborted. The acquire's certificate (`lemma_acquire_cert`, T4b-3c) cannot
discharge those clauses from TiKV's acquire and holds only under the premise `acquire_pending` (port-audit §4.82): the
acquire grants a lock over the transaction's own records. Two variants come out of the obligation: over the
transaction's own commit (this finding's witness), and on an aborted transaction's primary past a collapsed rollback.
[2026-11-02] The first variant is fixed (fixes.md §2). The second variant's state is now admitted by the proof (PL-2,
pessimistic.md §5.9): P-1 is withdrawn, and its harm, a commit of the given-up transaction, is excluded by the client
contract TiKV states for `BatchRollback` (no commit after the client's own rollback). The acquire's certificate no
longer needs a premise.
Order of events, as a fact: the candidate had been listed in the survey (pessimistic.md §5.7, P-1) before the
certificate was written; the experiment established the TiKV side; the upstream search found the state's report.

**Classification.** A verification finding, known upstream: the state is tidb#43540's, whose atomicity harm upstream
fixed in `CheckTxnStatus` / `CheckSecondaryLocks`. The path from it to a node crash (`rollback_lock` under
`BatchRollback` / `Cleanup` / a rolling-back `ResolveLock`) is unguarded; with stock clients it needs a rollback a
correct client does not send (a robustness issue, reachable by a misbehaving or malicious client).

**The second variant, witnessed 2026-11-01: a commit that replies success for a transaction it does not commit.** Found
while proving the reply obligation (IOMatch's output half, coupling.md §4.38, CS-3): a commit reply of success at the
transaction's primary must come with the commit in the store, and TiKV's commit, meeting the transaction's own
pessimistic lock, removes it, commits nothing and returns success (`actions/commit.rs`, "rollback a pessimistic lock
when trying to commit"). The obligation needs that lock excluded at a rolled-back transaction's primary, which the store
keeps only through P-1 and the spec does not. Witness (`scripts/exp/p1-commit-reply/`, v8.5.8): `BatchRollback` of `T`
on `k` with no lock there writes `T`'s rollback record unprotected; another transaction's `BatchRollback` on `k`
collapses it; `T`'s late `PessimisticLock` on `k` (a fresh `for_update_ts`) is granted; `T`'s `Commit` on `k` replies
success with its commit timestamp and leaves no commit record; a resolver's `CheckTxnStatus` then reports `T` rolled back
(`LockNotExistRollback`). Without the collapse the acquire is refused (`PessimisticLockRolledBack`) and the commit fails
(`TxnLockNotFound`). The state is tikv#7364's family (2020; the fix protects a primary's rollback only when its lock is
present, `rollback_lock`'s `protected`, not on the missing-lock path); the success reply without the commit was not
found reported. As with the first variant, the harmful step — a commit after the client's own rollback — is not one a
correct client sends; a delayed acquire reaches the state. Not reported upstream (the user decides).


## Finding T-4 — a pessimistic async / one-phase commit is computed from the request's `for_update_ts`, not the converted lock's: a commit below the version the transaction locked (verification finding; TiKV side witnessed, stock TiDB keeps the contract in the tested flows)

| | |
|---|---|
| status | **verification finding** (the certificate of T4d-3, 2026-10-31). **TiKV side witnessed** on v8.5.8, 2026-10-31 (`scripts/exp/p3-pess-async-min/`, `results/2026-10-31-v8.5.8/`), with a client that sends the prewrite at the transaction's old `for_update_ts`. **Stock TiDB keeps the contract** in the two flows tried end to end (a statement woken from a lock wait by the conflicting commit, as the transaction's last locking statement, `UPDATE` and `SELECT ... FOR UPDATE`): its commit lands above the conflicting one. Not found upstream (searches of the TiKV / TiDB / client-go trackers, 2026-10-31); related: tikv#14311 (a replayed force-lock request, closed by `expected_for_update_ts`), tikv#13298 (fair locking returns the actually locked timestamp to the client). Not reported upstream (the user decides); counting is the user's call |
| effect | the transaction's commit timestamp is at or below `C2`, the commit it locked (and read) through `LockedWithConflict`: its version of the key is ordered below the version it read — the update is lost (the key's latest value stays the other transaction's) — or, at `C2` exactly, two write records collide at `(k, C2)` |
| where | TiKV `src/storage/txn/actions/prewrite.rs` `write_lock`: the record carries `for_update_ts_to_write = max(request, lock)`, but `async_commit_timestamps(.., self.txn_props.for_update_ts(), ..)` takes the request's, so the minimum is `max(lock.min_commit_ts, max(max_ts, start, request for_update_ts) + 1)` (unchanged on master). Under `allow_lock_with_conflict` the acquire raises the lock to the conflicting commit `C2` but pushes `max_ts` to the request's `for_update_ts` only, and keeps the request's `min_commit_ts` (`acquire_pessimistic_lock.rs`) |
| trigger | a pessimistic transaction, fair locking on, a key locked with conflict at `C2`, then an async-commit or one-phase prewrite whose `for_update_ts`, `min_commit_ts`, the lock's minimum and TiKV's `max_ts` are all below `C2`. The prewrite's expected `for_update_ts` constraint, when sent, is `C2` itself and passes |

**The obligation that failed.** The spec's `PrewritePessimisticAsync` requires the minimum above the lock's conflict
point (`pess[k]`), which the Couple ties to the lock record's `for_update_ts`. The conversion's certificate
(`lemma_conversion_async_cert`, T4d-3a) proves every other clause from TiKV's prewrite (the start, the floor through the
lock's minimum, the reads through the manager) and this one only under a premise: the request's `for_update_ts` is at
least each converted lock's. TiKV writes the larger of the two into the record and computes the minimum from the
smaller.

**The witness** (`main.go`, `results/2026-10-31-v8.5.8/async.out`, `onepc.out`): B commits `k` at `C2`; A, its
`for_update_ts` `F < C2`, force-locks `k` (`LockedWithConflict`, `locked_with_conflict_ts = C2`, value B's), then
prewrites `k` at `F` with `ExpectedForUpdateTs = C2`: accepted, `min_commit_ts = C2 - 1` (async) and
`one_pc_commit_ts = C2 - 1` (1PC). After A's commit the key holds A's version at `C2 - 1` under B's at `C2`, and a read
returns B's value.

**Stock TiDB** (`e2e.sh`, `e2e-update.out`, `e2e-sfu.out`): with fair locking, async commit and 1PC on (the defaults),
A's last locking statement waits on B's lock, is woken by B's commit at `C2`, and A commits at `C2 + 2`; the `UPDATE`
variant ends with the correct value (B's `+10`, then A's `+1`). This matches the client side read in client-go: a retry
after `LockedWithConflict` fetches a fresh `for_update_ts`, and `filterAggressiveLockedKeys` refuses a retry whose
`for_update_ts` is below a previous `LockedWithConflictTS`. The contract is the client's to keep, and stock TiDB keeps
it on these paths; TiKV does not check it although it holds the lock's `for_update_ts` at the prewrite. The one-line
TiKV-side closure is to compute the minimum from `for_update_ts_to_write`.

**Classification.** A verification finding on TiKV's code (the obligation fails inside the verified region and leaves a
client premise), with the TiKV side witnessed and no stock-TiDB path found that violates the premise. Other clients
(client-java, client-rust, client-c) and other TiDB paths (a statement finishing with a key locked with conflict and no
later `for_update_ts`) were not examined.

## Finding T-5 — a re-lock that falls back to Raft leaves the older in-memory pessimistic lock in front: a pessimistic rollback deletes the newer lock, a heartbeat regresses it (found while replacing the rely RL1; witnessed; not found upstream)

| | |
|---|---|
| status | **witnessed** on v8.5.8, 2026-10-31 (`scripts/exp/im1-stale-lock/`, `results/2026-10-31-v8.5.8/`), with a client that sends the requests directly. Found by reading TiKV's in-memory lock code against what the port's rely RL1 (the table holds nothing, `reader.rs` `load_in_memory_pessimistic_lock`) would have to become under the default configuration (pessimistic.md §5.8, IM-1). The table was not modeled (the user's decision, 2026-10-31): a contract-exposed finding at most; counting is the user's call. Not found upstream (the in-memory lock tracking issue tikv#11452 and its 14 PRs, RFC 0077, searches 2026-10-31). Not reported upstream (the user decides) |
| effect | the transaction's own pessimistic lock is deleted by a `PessimisticRollback` whose `for_update_ts` is below the lock's (TiKV keeps such a lock), or its `for_update_ts` and TTL are regressed by its own `TxnHeartBeat` / a `CheckTxnStatus` (they write back the lock they read). No other transaction's state changes; prewrite's `DoPessimisticCheck` and the `for_update_ts` constraints turn the damage into a retry or an abort |
| where | `src/storage/txn/scheduler.rs:1787`: a write marks a table entry deleted (and removes it at apply) only for `Put` / `Delete` on CF_LOCK; a re-lock's `Modify::PessimisticLock` (`actions/acquire_pessimistic_lock.rs:447-448`) is not matched. `src/storage/mvcc/reader/reader.rs:233-256`: `load_lock` reads the table first |
| trigger | a key whose lock is in the table, re-locked by the same transaction at a larger `for_update_ts` while the table cannot take the batch: its memory limits (per peer 512 KiB by default; the witness lowers it to 1 KB), a leader transfer in progress (status `TransferringLeader`), or `pessimistic-txn.in-memory` switched off online (every remaining entry then shadows later re-locks) |

**The witness.** `T` locks `k` at `F1` (into the table), then re-locks `k` at `F2` together with 16 new 200-byte keys: the
batch exceeds the 1 KB table and goes through Raft, the stored lock becomes `F2`. A `PessimisticRollback` at `F1 < Fmid <
F2` then removes `k`'s lock entirely; a `TxnHeartBeat` instead writes the lock back at `F1`. The control (the re-lock of
`k` alone, which fits the table) keeps the lock at `F2` under the same rollback.

**Classification.** Not a safety violation shown: the lock is the same transaction's throughout and prewrite's backstop
holds. A defect in the table's coherence that the code's own comment rules out ("for write commands that are executed in
serial, it should be impossible to read a deleted lock" covers the deleted flag; this entry is not even flagged). The fix
is local: mark (or overwrite) the table entry for `Modify::PessimisticLock` as for `Put` / `Delete` on CF_LOCK.

## Finding T-6 — a pessimistic one-phase commit replaces another transaction's rollback record at its commit timestamp: the rolled-back transaction can lock and commit again (verification finding; witnessed; not found upstream)

| | |
|---|---|
| status | **witnessed** on v8.5.8, 2026-10-31 (`scripts/exp/p4-1pc-rollback/`, `results/2026-10-31-v8.5.8/`), with a client that sends the requests directly. Found at T4d-5c: the one-phase history's `ResolveCommit` on a converted key needs no record at the commit timestamp, which the port's code (inside the verified region) does not establish; the certificate takes it as a premise (`premise_pess_1pc_fresh`, host-contract.md §3.u) — an obligation the verifier could not discharge (candidate P-4, pessimistic.md §5.7). Not found upstream (searches 2026-10-31; related below). Not reported upstream (the user decides) |
| effect | the rollback record TiKV writes for a rolled-back transaction `U` at `(k, U.start)` — "in case that a stale prewrite command is received after a cleanup command" — is overwritten by another transaction's one-phase commit record at the same timestamp, with no overlapped-rollback flag. A later prewrite of `U` at `k` then succeeds, a resolver finds `U` alive, and a commit of `U` succeeds: a transaction its client rolled back commits |
| where | `src/storage/txn/commands/prewrite.rs:971-991` (`handle_1pc_locks`: `put_write` at the commit timestamp unchecked; its comment: "Transactions committed with 1PC should be impossible to overwrite rollback records"); `src/storage/txn/actions/prewrite.rs:192, :897-905` (a pessimistic prewrite with `DoPessimisticCheck` skips `check_for_newer_version`, which is what keeps an optimistic one-phase commit above every record of its keys) |
| trigger | a pessimistic one-phase commit `T` of a key `k` it holds; another transaction `U` rolled back at `k` (a `BatchRollback` or cleanup with `T`'s lock in place inserts the record at `(k, U.start)`) before `T`'s prewrite; `T`'s commit timestamp `max_ts + 1` equal to `U.start` (TiKV's `max_ts` at `U.start - 1`: a read at that timestamp, a TSO value one below `U`'s) |

**The witness.** `T` locks `k` at `S`; `U` (start `u`) is refused at `k` and rolls `k` back (a rollback record at `(k, u)`);
a read at `u - 1` sets TiKV's `max_ts`; `T`'s one-phase prewrite commits at exactly `u`, and `k` then holds `T`'s commit
record at `u` alone. `U`'s late prewrite of `k` succeeds, `CheckTxnStatus` reports `U` alive (`MinCommitTSPushed`), and
`U`'s commit succeeds: `k` ends with `U`'s value. The control (the read at `u + 5`, `T` committing at `u + 6`) keeps the
rollback record; the late prewrite is refused (`WriteConflict`), `U` stays rolled back and its commit is refused
(`TxnLockNotFound`).

**Classification.** A verification finding (the obligation inside the verified region). TiKV's design argument that a
commit never overwrites a rollback record (tikv/sig-transaction#46, from the async-commit work) relies on checks the
pessimistic one-phase path skips. Related, not the same: tikv/tikv#7364 (a collapsed rollback record lets a pessimistic
transaction commit). Not shown: that stock TiDB / client-go send `U`'s late prewrite and commit (the experiment's client
plays both), or how often `c = U.start` occurs under load. The fix is local: check the write at `(k, c)` in
`handle_1pc_locks` (mark an overlapped rollback, as a two-phase commit does) or fall back when one is there.

**Design note (2026-11-01, found while drafting the upstream report).** TiKV allows an *unprotected* rollback record
to be overwritten: `mark_rollback_on_mismatching_lock` returns early for it ("A non-protected rollback record is ok to
be overwritten", `mvcc/txn.rs:215-218`). TiKV keeps *protected* records by pushing `max_ts` before writing them:
`Cleanup` ("It is not allowed for commit to overwrite a protected rollback. So we update max_ts", `commands/cleanup.rs:52-58`)
and `CheckTxnStatus` (`max_ts` to at least `lock_ts`, `commands/check_txn_status.rs:88-95`). After such a push, a
one-phase commit lands above `U.start`. The witness's record is `BatchRollback`'s, which is unprotected
(`commands/rollback.rs:59-62`) and does not push `max_ts`. The harm therefore needs `U`'s client to commit after its
own `BatchRollback`, the same client step as T-3's second variant. A resolver's rollback is protected and is not
overwritten this way. The finding stands as a verification finding, because the spec's abort is final and TiKV's is
final only for protected records. Upstream, it reads as a question about the intended contract, together with the
inaccurate comment in `handle_1pc_locks` (`reports/upstream-drafts/tikv/05-…`).

**Same overwrite elsewhere (2026-11-02, PL-9(i)).** An async-commit transaction's commit at its decision can land on another
transaction's unprotected rollback record the same way (the decision is a maximum of minima, not a TSO ticket; a protected
record there is marked on the lock and survives as the commit's flag, which the port now proves). The port keeps it as the
residual premise of the commit arms (`commit_overlap_ok`, host-contract.md §3.w); not witnessed, not separately counted.

## Finding T-7 — shared-lock waiters woken together are re-locked exclusively in one resumed command: each is told it holds the key, only the last one's lock remains, and it is exclusive (contract-exposed; witnessed; outside the gate; unreachable from stock client-go, which never sends the combination; not found upstream)

| | |
|---|---|
| status | **witnessed** on v8.5.8, 2026-11-02 (`scripts/exp/sl1-shared-wakeup/`, `results/2026-11-02-v8.5.8/`, three runs of each mode), with a client that sends the requests directly. Found at PL-6: the verified resumed acquire needs its items' keys distinct (`res_gate`; items on one key would each lock it at the same snapshot), the port states that as a host contract on the lock-wait queues (host-contract.md §3), and the queues' code does not keep it for shared-lock waiters — a contract-exposed finding (the premise checked against unverified code), not a verification finding. Outside the gate (shared locks are excluded). Not reported upstream (the user decides). Upstream (2026-11-02): no issue or PR found (tikv/tikv searches for shared lock / force lock / wake-up / resumed; the feature's tracking issue tikv/tikv#19087 lists fair-locking compatibility as done); TiKV master `29448fd` has the same code |
| effect | two transactions waiting for a shared lock on a key are both answered with success when the blocking lock is released; the key then holds one lock, the last woken transaction's, and it is **exclusive**. The other transaction holds nothing: its pessimistic prewrite of the key fails (`PessimisticLockNotFound`, `LockTsMismatch`), and the protection a shared lock gives (no writer while it is held) is gone once the other transaction finishes; the exclusive lock blocks later shared requests |
| where | `src/storage/lock_manager/lock_waiting_queue.rs` (`pop_for_waking_up_impl`: after the first entry, every following entry with `is_shared_lock` is popped too); `src/storage/txn/scheduler.rs:2130` (`is_shared_lock` is the waiter's own request's flag, though the field's comment says the blocking lock's), `:1130-1200` (`on_release_locks`: the resumable entries go into one `AcquirePessimisticLockResumed`); `src/storage/txn/commands/acquire_pessimistic_lock_resumed.rs` (each item acquired with `is_shared_lock_req = false` on the same snapshot); `src/storage/txn/commands/mod.rs:216-231` (a shared lock request in force-lock mode is accepted) |
| trigger | two or more shared pessimistic lock requests on one key in force-lock wake-up mode (`WakeUpModeForceLock`, fair locking), waiting behind an exclusive lock, woken by its release within their wait timeout |

**The witness.** H locks `k` exclusively; A and B request shared locks on `k` in force-lock mode and wait; H rolls back.
A and B are answered with success at the same instant; `k` holds B's exclusive pessimistic lock; A's pessimistic prewrite
fails. The controls: with exclusive requests one waiter is woken (the other answered `KeyIsLocked` naming the new holder
at its timeout); with shared requests in the normal wake-up mode both are answered `WriteConflict` and nothing is locked.

**Classification.** TiKV relies on a client contract its own client keeps: client-go leaves fair locking for a lock in
share mode (`txn.go`, `exitAggressiveLockingIfInapplicable`: `len(keys) > 1 || lockCtx.InShareMode`), so a stock
TiDB / client-go never sends a shared pessimistic lock in force-lock mode, and TiKV's own comment marks the combination as
unsupported ("this assertion need to be changed when force locking is compatible with shared locks",
`make_lock_waiting_after_resuming`). The server neither rejects the combination (`commands/mod.rs:216-231` accepts it) nor
handles it: a client outside that contract (the witness's) gets two grants and one exclusive lock. In the gate taxonomy
a category-2 contract (the client's to keep) that the owner's client keeps; a hardening issue on the server side, not a
defect reachable from stock TiDB. The fix is local: reject a shared lock request in force-lock mode, or have the resumed
command keep the item's shared flag.


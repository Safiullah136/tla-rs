# The client side: discharging the host premises from a model of TiDB / client-go

> Written 2026-10-27, after the user's decision to put the client side before the rest of the GC port (gc.md
> §6, roadmap §5). Every contract-level premise the TiKV proof has had to take — the resolvers' order against
> the same transaction's async prewrite (`effect_disjoint`, host-contract.md §3.u), the safe-point premises
> P-GC1..3 (gc.md §4), P1 / P2 (read-paths.md) — is a statement about *which commands the client issues when*.
> TiKV's side of each is proved; the client's side is where the proof has not looked, and where every candidate
> bug of the last two steps sits. This document plans the client model: what it is, what it proves, where it
> can fail, and the order.

## 1. What the premises are, read from the client's side

| premise | what TiKV assumed | the client code that is supposed to make it true |
|---|---|---|
| `effect_disjoint` (6c-2) — **discharged by C-2, §6** | a rollback-resolve of `t` at its primary with bare `begun` evidence is not live while `t`'s async prewrite is in flight | `lock_resolver.go`: a resolve is issued only after `CheckTxnStatus` replied (`getTxnStatusFromLock`, rollback written by TiKV when the lock is missing and the TTL expired: `rollbackIfNotExist`) or, for an async primary, after `checkAllSecondaries` (the fence) — so a resolver's rollback always carries a record or a fence, never bare `begun` |
| P-GC1 (no prewrite / abort decision / fence of `t ≤ sp`) | the write path checks nothing | no check at all on writes; the instances' min-start-ts reports (`info.go: ReportMinStartTS`, 30 s, under the etcd session lease, lower limit `tidb_gc_max_wait_time`) clamp the safe point (`gc_worker.go: calcSafePointByMinStartTS`); `MaxTxnTimeUse` = 24 h after prewrite |
| P-GC2 (no read `≤ sp`) | nothing | `kv.go: CheckVisibility` after every `Get` / `BatchGet` / scan RPC, fail-closed on a stale cache |
| P-GC3 (no lock `≤ sp` when `sp` reaches TiKV) | nothing | `gc_worker.go: runGCJob`: `resolveLocks(sp)` over the whole keyspace before `uploadSafePointToPD` |
| P1 (stale read's `max_ts`) | the manager's fence | the resolved-ts advancer's push (TiKV side, out of the port's gate) |
| P2 (leader change) | the manager's fence | `max_ts_sync_status` (TiKV side, out of the port's gate) |

Each row's right-hand side is a program: a decision procedure over replies from TiKV and facts from PD/etcd. A
model of it is a node that *issues commands with evidence*; the theorem is that the evidence it attaches is what
the hosts' arrival preconditions (`cmd_stable`, `read_snap`'s premises, the environment events' premises) require.
The hosts already state the interface — this is the other half.

## 2. The model: client nodes in the composition

The composition has `n` stores and one environment node (the TSO's and the clients' spec actions: `Begin`,
`Snapshot`, `IssueCommit`, `Cancel`, `DecideAsync`, `AdvanceSafePoint`). The client model does not change the
spec. It adds, beside the hosts, a *client* that holds client-go's state (the lock resolver's cache of resolved
statuses, the committer's mutations and phase, the GC worker's safe point and leadership, the instance's session
and its reported min start ts) and produces (a) the environment events the spec already has, with their guards,
and (b) the commands the hosts take, with their evidence. Its verification obligation is the hosts' precondition
at every issue point. No new spec, no new coupling: the client's "certificate" is the host's `requires`.

What is ported, and how. client-go and TiDB are Go, so this is a translation, not a port in the raft-rs sense:
the control flow of the decision procedures is carried line by line into Verus `exec` code over the port's own
types (`Command`, `Lock`, `TimeStamp`, the replies' shapes), with a fidelity ledger (as `port-audit.md` keeps for
TiKV) naming every place the translation departs from the Go. The RPC layer, region routing, backoff and
metrics are stripped. What remains is small: `resolveLocks` and its closure, `getTxnStatusFromLock` /
`getTxnStatus`, `resolveAsyncCommitLock` / `checkAllSecondaries` / `resolveLock` (≈ 400 lines of Go);
`execute` / `prewriteMutations` / `commitMutations` / `cleanup` of the committer (≈ 500); `runGCJob`,
`calcNewSafePoint`, `calcSafePointByMinStartTS`, `resolveLocks` of the GC worker and `ReportMinStartTS`
(≈ 250); `CheckVisibility` (20).

The environment the client needs that TiKV did not: **PD / etcd**. Two facts: the TSO (already the spec's
clock) and the etcd session lease under which an instance's min-start-ts entry lives. The lease is modelled as
it is: an entry exists while its session is held; a session *lapses* (the instance alive, its entry gone) as a
nondeterministic event — a partition from etcd, or a pause longer than the TTL. That event is the point: the
safe-point theorem (§3) is stated with "no lapse during a live transaction" as a hypothesis, and the lapse
behaviour is given as a witness that the hypothesis is necessary — the verifier then confirms what gc.md §5
item 1 conjectures, in the form "P-GC1 follows from the report protocol iff the session does not lapse".

## 3. The theorems

**C-2, the resolver's evidence.** For every `ResolveLock` / `ResolveLockLite` with `commit_ts = 0` (a
rollback-resolve) the client issues at transaction `t`'s primary: the resolver has a `CheckTxnStatus` reply
for `t` that was rolled back (TiKV wrote or found the rollback record), or a `CheckSecondaryLocks` reply that
fenced a secondary. In the hosts' terms: the arrival evidence is `abort_auth ∋ t` or `fenced_at(log, t)`, never
bare `begun`. With that, `lemma_stable_kept`'s disjointness hypothesis for async prewrites (6c-2's
`effect_disjoint`) is no longer needed: the kept lemma's Lite / ResolveLock arms go through on the fence or the
authority, and the premise is withdrawn from `ghost_ctx_effect`. If the client has a path that issues a
rollback-resolve on weaker evidence — `getTxnStatusFromLock`'s `rollbackIfNotExist` path when the primary lock
is *missing* and the TTL expired is the one to check: TiKV then writes the rollback itself, which is the
authority; `resolveAsyncCommitLock` when `status.IsStatusDetermined()` from the resolver's *cache*
(`getResolved`) is the other — the theorem fails there and names the path.

**C-1, the safe point.** The GC worker's round establishes P-GC3 (every lock at or below `sp` resolved
before the upload: `resolveLocks` returns only when `ResolveLocksForRange` found none left, under the resolver's
theorem) and, with the instances' reports, P-GC1: a transaction `t` live at instance `i` has `i`'s reported
min start ts `≤ t` while `i`'s session holds, so the computed safe point is `< t`. The hypothesis "the session
holds" is where the model is honest: the lapse event breaks it, and the witness behaviour (A reports, lapses,
B's round passes A's `t`, A resumes and prewrites) is `gc.md` §5 item 1 as a verified counterexample to the
unconditioned theorem. `tidb_gc_max_wait_time`'s lower limit (pingcap/tidb#69833) is the same witness with a
different trigger (the report omits `t` because `t` is older than the limit).

**C-3, reads and writes.** `CheckVisibility` after the RPC gives P-GC2 for every read the client serves (the
cache staleness bound is a hypothesis about the clock: the cache was refreshed within `GcSafePointCacheInterval
- gcCPUTimeInaccuracyBound`). For writes the theorem is the absence: no check, so P-GC1 for prewrites rests on
C-1 alone; `MaxTxnTimeUse` only bounds the damage (after prewrite, before commit).

## 4. Order and cost

| step | content | estimate |
|---|---|---|
| C-1 | the GC worker and the report protocol: safe point computation, the resolve phase (over a minimal resolver: `CheckTxnStatus` with `currentTS = ∞`, rollback or commit resolve), the upload; the etcd session with a lapse event; theorems P-GC3 and conditional P-GC1 with the lapse witness | 4–5 days |
| C-2 | the lock resolver: `resolveLocks`, `getTxnStatusFromLock` / `getTxnStatus` (with the resolved-status cache), `resolveAsyncCommitLock` / `checkAllSecondaries` / `resolveLock`; the evidence theorem; `effect_disjoint` withdrawn | 5 days |
| C-3 | the committer's `execute` with the 24 h check, `CheckVisibility` on reads; P-GC2; the write-path absence stated | 3 days |
| GC-4 (after) | the `gc` action ported with its certificate; `store_facts` and the Couple under collection; a driver with `advance_safe_point` (single store: the no-lock claim from the store's own locks) | 1–2 days |

Not planned: the compaction filter (GC-5; a paragraph in gc.md §2.2 says why it refines the action), GC in the
concurrent host (GC-6), 6c-3 (the verified store with fence tokens). The cluster experiment of gc.md §5 item 1
(`scripts/exp/gc-lease/`) was run on 2026-10-27, after C-1, with TiUP on the proof machine once the user allowed it:
the row is resurrected (gc.md §9). Whether the lapse route is reported upstream is the user's decision at the
line's end.

## 5. C-1, done 2026-10-27: `src/ports/tikv/client/gc_safe_point.rs`

The translation is into spec functions (the decision procedures are read-only computations over state the client
holds; a spec-level translation keeps the control flow and is what the theorems and the witness compose with).
The ledger of departures from the Go:

| | departure | why |
|---|---|---|
| L1 | physical time and TSO timestamps are one integer line (`now`, `lifeTime`, `GCMaxWaitTime`, the schema lease, `MaxTxnTimeUse` as offsets) | `oracle.GoTimeToTS` / `GetTimeFromTS` are monotone conversions; nothing in these procedures mixes the two lines except through them |
| L2 | an instance's transactions are one set of start timestamps (the process list's `CurTxnStartTS` with DDL sessions skipped, the cursors', the internal sessions', the recent info schema TS — `ReportMinStartTS` folds all four the same way) | one loop over four sources, the same test on each |
| L3 | `storeMinStartTS` without a live session does not write (`PutKVToEtcd` with a dead lease fails; the Go logs the error) | the put's lease is the session's |
| L4 | `calcGlobalMinStartTS` reads every entry as a number (unparsable entries are skipped with a warning in the Go) | no instance writes a non-number |
| L5 | `Check`'s `isRelatedTablesChanged` is an input (`related_changed`), not translated | it is a DDL question; the witness has no DDL (`false`) |
| L6 | `runGCJob` is the record's three writes; `resolveLocks`, `deleteRanges` and the cache wait are not modelled | `resolveLocks` is the hosts' side (the spec's `AdvanceSafePoint` guard); the rest is out of scope |
| L7 | `reconnect` is `loadSchemaInLoop`'s `syncer.Done()` branch as one step: `Stop`, the syncer restart, `mustReload` (`Reset` on a full load, `Update` with the fresh lease grant), `Restart` at the reloaded version | the branch runs to completion before any session's commit is checked again |
| L8 | `execute` is reduced to the order of its checks for a classic two-phase transaction: prewrite, commit timestamp, `checkSchemaValid`, the 24 h age check, commit; async commit / 1PC / pipelined branches dropped | the question is what stands before and after the prewrite |

**What the verifier established.**

- `theorem_report_protects` (P-GC1, conditional): while an instance's session holds, every transaction it runs
  that is younger than `tidb_gc_max_wait_time` is above any safe point the worker computes — the entry is at
  most the transaction's start, the global minimum at most the entry, the safe point at most the minimum less
  one. The hypothesis is the protocol's: *the session holds*.
- `theorem_lapse_witness`: with the session lapsed and the instance alive, a legal client execution — A reports
  `t`, A's lease expires, B's round finds no entry and computes `now - lifeTime >= t`, publishes it (the spec's
  `AdvanceSafePoint`, enabled: no lock stands), A reconnects (validator stopped, schema reloaded, validator
  restarted at the unchanged version), A's committer runs `execute` — issues `Prewrite { t, k }` as its first
  step, which the spec refuses (`prewrite_ok` requires `t > safe_point`); and the checks the committer runs after
  a prewrite, the schema validator (`Succ`: no DDL, the lease just renewed; `Restart`'s `restartSchemaVer`
  guard, written to abort stale write transactions, bites only when the schema version moved) and the 24 h age
  limit, would have let the commit through. The server has no check (gc.md §3.4), and the port's hosts take
  `begun(env, t)` — now false — as the prewrite's arrival premise: the obligation is unsatisfiable at exactly
  this arrival.

So, in the verifier's terms: TiKV's safety proof rests on P-GC1; the client's protocol establishes P-GC1 only
while every instance's etcd session holds (and within the 24 h limit, pingcap/tidb#69833); a lapse during a live
transaction — an instance partitioned from etcd but not from TiKV, or paused past the session TTL — produces a
prewrite the spec cannot admit and the server cannot refuse. The cluster experiment (`scripts/exp/gc-lease/`,
run 2026-10-27, gc.md §9) shows the consequence — the row is resurrected on v8.5.8 with default settings; the model
shows the mechanism and that none of the client's own checks stand in the way. What would close it: a server-side safe-point check at prewrite (TiKV sees the safe
point: `GcManager`'s copy), as #69833 proposes — that is the one guard the spec's `prewrite_ok` names.

## 6. C-2, done 2026-10-27: `src/ports/tikv/client/lock_resolver.rs`, and the port's half

**The claim.** Every rollback-resolve the client issues for a transaction `t` — a `ResolveLock` with
`commit_version = 0`, at `t`'s primary or elsewhere — is issued with the store's abort authority for `t`
(`CheckTxnStatus` wrote or found the rollback record) or a fence of `t` (`CheckSecondaryLocks` fenced a
secondary or found the record) in hand. Never on bare `begun`. Verified: `theorem_resolver_evidence` (the
`resolve` closure of `resolveLocks`: the cached-status route, the `CheckTxnStatus` route, the
`checkAllSecondaries` route) and `theorem_batch_resolve_evidence` (the GC worker's `BatchResolveLocks`), with
`cache_sound` kept by every route; `theorem_evidence_kept` says the evidence, once held, is held at every later
history (the facts only grow). 8 items, 0 errors.

**The port's half (the same step).** The resolver's arrival evidence at a primary was `begun ∧ (own async lock ⇒
fenced)`, a clause an effect can falsify: the transaction's own late async prewrite installs the lock after the
arrival. 6c-2 therefore assumed at every effect that an async prewrite in flight shares no transaction with a live
command or a pending arrival (`effect_disjoint`). Now `resolver_abort_evidence_keys` and `resolve_evidence_at`
ask, at the primary, `begun ∧ (abort_auth ∋ t ∨ fenced_at(t))` — what C-2 shows the client has — and the kept
lemmas (`lemma_stable_kept`, `lemma_ready_kept`'s Lite arm, `lemma_resolve_evidence_frame`) need no clause on the
locks: the authority is untouched by every effect (`log_frame`), the fences grow. The certificate side admits the
new case: a rollback at the primary under the authority with the transaction's own async lock standing and no fence
— `abort_action(cfg, k, t, ev)` is `ResolveAbort{t, primary}` there (the spec's guard: the authority and
`aborted`, which `store_facts` gives from the authority), `AbortPrimary{t}` as before otherwise; `abort_ev` carries
the authority as `decided_against` and claims the fence only without it; `lemma_abort_cert` certifies both; the
chain lemmas take a weaker premise (`abort_chain_premise_keys`: at the primary, own async lock ⇒ fenced ∨
authorized), which the resolver's evidence implies (`lemma_chain_premise_of_resolver`) and the client's rollback
evidence implies over classic locks (`lemma_resolver_evidence_of_client`, as before); `run_wf` gains "an
abort-authorized transaction never commits" (`lemma_no_decided_of_auth`: not decided either). `effect_disjoint` and
the `assume` in `ghost_ctx_effect` are deleted; the manifest is 303 items. Verified: abort, compose_bridge, ready,
effects, drivers, sched_store, sched_ghost — 224 items, 0 errors, no trigger notes.

**What is taken from TiKV, listed in the file.** (i) `check_reply_sound`: a `CheckTxnStatus` reply with TTL 0,
commit 0 and a rollback action means the store's abort authority holds `t`; one with a commit version means the
commit authority. (ii) `sec_reply_sound`: a `CheckSecondaryLocks` reply with fewer locks than keys and no commit
means a fence of `t` or the abort authority (TiKV wrote the rollback — `FenceSecondary` — or found a record a
resolver or the client wrote under the authority or a fence; `t` is async-commit on this route, so never a
cancelled transaction's). (iii) A reply with TTL 0 and commit 0 carries a rollback action (TiKV's reply shapes:
`LockNotExistDoNothing` and `MinCommitTsPushed` come with a TTL). The port's `CheckTxnStatus` and
`CheckSecondaryLocks` certificates are these facts' proofs on the server's side; the bridge from the port's reply
binding to `Facts` is not written (a C-3-sized step).

**The ledger (departures from the Go).**

| | the Go | the model | why |
|---|---|---|---|
| L1 | `lr.mu.resolved` is an LRU of `ResolvedCacheSize` entries | `cache: Map<int, TxnStatus>` with no bound | forgetting an entry only costs a re-query; `cache_sound` is kept by forgetting |
| L2 | `saveResolved` panics on an undetermined status or a differing existing entry | `save_resolved` keeps the existing entry, ignores an undetermined one | the panics are the Go's own assertions of what the model states |
| L3 | `getTxnStatusFromLock` loops on `TxnNotFound` with backoff, flipping `rollbackIfNotExist` after the TTL; `primaryMismatch` for pessimistic locks | the loop's exit is one reply (`Some`) or the error path (`None`, nothing issued); the request flags are TiKV's business, the reply carries their effect | only the reply reaches a decision |
| L4 | `addKeys` processes regions in arrival order; the first missing lock fixes `commitTs`, later ones must agree or error | a fold from the last region; a missing lock's `commit_ts` wins | equal under the agreement the Go enforces; the error path is not modelled |
| L5 | `resolveAsyncCommitLock` resolves region by region (`resolveRegionLocks`), possibly asynchronously (`asyncResolveAll`) | one `Issue` over the secondaries and the primary | per-region splitting and the goroutine change neither the keys nor the commit timestamp |
| L6 | `resolveLock` (non-lite) resolves the whole region and records it in `cleanRegions` | `keys` empty = the region's locks of `t`, found by TiKV | the evidence is per transaction |
| L7 | pessimistic locks go to `resolvePessimisticLock` (`PessimisticRollback`); shared locks are an error | `None` | `PessimisticRollback` is not in the port's command set |
| L8 | `BatchResolveLocks` collects a `txnInfos` map and sends one `ResolveLock` with it | per lock, one `Issue` with the transaction's status | the batch is the union |
| L9 | TTL and timestamps are `uint64` | `int`; `ttl != 0` where the Go says `> 0` | no sign in the model |

**What it decides.** `effect_disjoint` was not a bug: the client never resolves a primary by rollback on evidence
weaker than the record or the fence, so the arrival evidence survives the transaction's own late prewrite, and the
premise is gone from the host. The one route the plan flagged — a determined status from the resolver's cache
(`getResolved`) feeding `resolveAsyncCommitLock` — is covered by `cache_sound`: a cached rolled-back status was
read from a sound reply or verdict. Not covered: the commit side of the cache (a committed entry from
`checkAllSecondaries` without a missing lock is the client's own `DecideAsync`, the environment's event — C-3's);
a resolve of a transaction at or below the safe point (its fence collected, `GcFence`): the spec refuses it by
`begun`'s safe-point clause, and TiKV finds no lock to roll back — out of C-2's claim.

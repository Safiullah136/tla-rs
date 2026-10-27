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
| `effect_disjoint` (6c-2) | a rollback-resolve of `t` at its primary with bare `begun` evidence is not live while `t`'s async prewrite is in flight | `lock_resolver.go`: a resolve is issued only after `CheckTxnStatus` replied (`getTxnStatusFromLock`, rollback written by TiKV when the lock is missing and the TTL expired: `rollbackIfNotExist`) or, for an async primary, after `checkAllSecondaries` (the fence) — so a resolver's rollback always carries a record or a fence, never bare `begun` |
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
(`scripts/exp/gc-lease/`) runs beside C-1 when a machine with TiUP or docker is at hand; its outcome decides
whether the lapse witness is reported upstream as a new route to #69833.

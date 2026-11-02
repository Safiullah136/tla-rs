# Pessimistic transactions (T4): survey, spec design, plan

Status: T4a done (spec, safety, ghost-log layer, composition), 2026-10-29; T4b next. The pessimistic protocol is TiDB's default transaction mode (`tidb_txn_mode`
default `pessimistic`, TiDB v8.5.8 `pkg/sessionctx/vardef/tidb_vars.go`). New clusters also turn on fair locking
(`tidb_pessimistic_txn_fair_locking`: the global default is `OFF`, but new installs set `ON`,
`pkg/sessionctx/variable/sysvar.go`), under which TiKV acquires a pessimistic lock over a newer commit instead of
failing (`allow_lock_with_conflict`). Everything verified so far (classic 2PC, async commit, one-phase commit, GC) is
the optimistic protocol.

## 1. What changes

The optimistic protocol is snapshot isolation by validation at commit: a prewrite fails on a commit above the
transaction's start (`WriteConflict`), so two committed transactions writing a key never overlap
(`write_conflict_free`: one commits at or below the other's start). The pessimistic protocol locks keys during
execution, at a fresh timestamp `for_update_ts`, and checks write conflicts against it, not against the start: a
transaction may write a key that another transaction committed after its start, provided it locked the key after
that commit. Its DML reads the key at `for_update_ts` under the lock (a current read); plain reads stay snapshot
reads at the start. This is InnoDB's repeatable read, not multi-version two-phase locking: reads take no locks, and
the protocol is not serializable.

## 2. The safety property

Every committed write of transaction `t` at key `k` has a *conflict point* `cp(t, k)`: the `for_update_ts` at which
`t` held `k` locked from then until its commit (raised to the conflicting commit under fair locking), or `t`'s start
for an optimistic write. The write-conflict rule becomes

    committed t != u, both writing k  ==>  commit(t) <= cp(u, k)  or  commit(u) <= cp(t, k)

which is `write_conflict_free` when every conflict point is the start. With the current read at `cp(t, k)`, it is
the absence of lost updates: the value `t` overwrites is the one it read. Snapshot reads keep their property
(`snapshot_safe`) unchanged.

## 3. Spec design (a conservative extension of `src/protocol/TiKV/model.rs`)

One spec for both protocols (the user's decision, 2026-10-29): the store holds both kinds of locks and the
resolvers, GC and reads see both, so the interactions are where the bugs would be. The extension is conservative:
the new state is empty initially, the old actions keep their guards and effects but where a pessimistic lock is
concerned, and for transactions that never lock pessimistically the old statements hold as before.

State:
- `pess: Map<int, int>` — key -> the `for_update_ts` of the pessimistic lock standing there (present iff the lock
  at the key is a pessimistic one; the lock's owner is `locks[k]` as for any lock).
- `cp: Map<(int, int), int>` — (transaction, key) -> the conflict point of the transaction's lock on the key, kept
  after the commit (a history field, as `installed`); absent means the start.

Config: `Intent.lockable` — the keys a transaction may lock pessimistically, a superset of `keys`: a statement may
lock a key and the transaction then not write it (a stale pessimistic lock, removed by the client's pessimistic
rollback or by a resolver after the commit, §5.4).

New actions:
- `AcquirePessimistic { txn, key, fut }` — the guard `prewrite_ok`'s with the conflict check at `fut` (every
  installed version at or below `fut`), `fut >= txn`, and the key unlocked or the transaction's own pessimistic lock
  (a re-lock, `fut` raised). Effect: the lock, `pess[key]`, `cp[(txn, key)]`.
- `PrewritePessimistic { txn, key }` — the transaction's own pessimistic lock becomes a prewrite lock.
- `PrewritePessimisticAsync { txn, key, min }` — the same with a minimum above the conflict point and every read
  served at the key (the async fence).
- `PessimisticRollback { txn, key }` — the transaction's own pessimistic lock removed, no record: the client's
  `PessimisticRollback`, and `Commit` / `ResolveLock` (committed) / `CheckTxnStatus` with `resolving_pessimistic_lock`
  meeting a pessimistic lock (each deletes it with no record, §5.4).

A prewrite whose pessimistic lock is missing and is amended (`DoPessimisticCheck`, §5.2: no record at or above the
start) is certified as `AcquirePessimistic` at the start followed by `PrewritePessimistic`: the two guards are the
checks TiKV makes on that path, so the spec needs no conflict-point prewrite of its own. `DoConstraintCheck` is the
optimistic prewrite (a record above the start is a conflict). `SkipPessimisticCheck` (TiDB's non-unique index keys)
makes no conflict check at all outside a retry (§5.2): its key's conflicts are the row key's, which the transaction
locked — a covering relation of TiDB's, not of the store. First cut: out of the gate; then `Intent.covered` (an
unchecked key and the checked key covering it) as a client contract, and a prewrite without a conflict check.

Changed actions:
- `IssueCommit` — every lock of the transaction on its keys prewritten (no `pess`), the ticket above every conflict
  point.
- `CommitPrimary`, `ResolveCommit` — the lock prewritten (a pessimistic lock is never committed: §5.4).
- `AbortPrimary`, `ResolveAbort` — the pessimistic lock goes with the lock; the rollback record as for a prewrite
  lock (protected at the primary, §5.4).
- `FenceSecondary` — also over the transaction's own pessimistic lock, which goes (`check_secondary_locks` writes a
  protected rollback over it, §5.4).
- Async and one-phase prewrites of a pessimistic key: the minimum above the conflict point. TiKV computes it from the
  request's `for_update_ts` (§5.2), so the request's must be at least every conflict point of the transaction — a
  client contract TiDB keeps by retrying a statement that locked a key with conflict (`txn_driver.go:407-424` turns a
  lock-with-conflict into `WriteConflict`; the retry re-locks at a fresh TSO timestamp).
- `readable` — a pessimistic lock does not block a read (`check_ts_conflict`): sound because the lock's
  transaction obtains its commit timestamp after its prewrite, hence after the read (classic), or computes a
  minimum above every read served at the key (async, one-phase).

Invariants: `write_conflict_free` and `lock_order` read the conflict point instead of the start (`cpt(s, t, k)`: the
recorded one, or the start); `wf`'s lock clause admits a pessimistic lock on a lockable key that is not one of the
transaction's keys. New well-formedness `pess_wf`:
- a pessimistic lock is a lock with no minimum, its `for_update_ts` its owner's conflict point on the key, at or
  above the start; and it is never on a key of a ticketed, unaborted transaction (every such key is prewritten:
  `IssueCommit`'s guard, and nothing locks a prewritten key pessimistically);
- a conflict point is a begun transaction's, at or above its start, on a lockable key;
- an async minimum is above the conflict point of its lock (`PrewritePessimisticAsync`'s guard; an optimistic
  async prewrite clears the point);
- an unaborted transaction's ticket is above its conflict points on its keys (a commit's among them, `wf`).

### 3.1 As verified (T4a)

`model.rs`, `safety.rs`: `theorem_safety` over the extended spec; `step_pess` keeps `pess_wf`; the other step
lemmas take the new actions (the pessimistic-lock facts they need: `lemma_no_pess` — a ticketed unaborted
transaction holds no pessimistic lock on its keys; `lemma_ticket_above_cpt`; `lemma_cpt_above`).
`corollary_optimistic` recovers the old statements for writers without a conflict point on the key: snapshot
isolation's first-committer-wins, and a lock at or above every installed version at its start.
`repeatable_snapshot` was split (`lemma_repeatable_core`, no invariant in context) for the resource limit.

The ghost-log layer (`ghost_log.rs`) and the composition (`compose.rs`):
- A store's projection gains `pess` (key -> `for_update_ts`) and `cp` ((txn, key) -> conflict point). A `Lock(k)`
  set writes a lock record of a prewrite, which carries no conflict point (`cp[(t, k)]` cleared); a `Lock(k)`
  removal takes the pessimistic mark with it, as it takes the minimum. Two new fields, `Pess(k)` and `Cp(t, k)`.
- `TCfg.pessimistic`: the pessimistic transactions, a client's choice per transaction as `one_pc` (a request of
  one carries a non-zero `for_update_ts`). Only they acquire; `store_ok` ties every pessimistic lock and conflict
  point to one.
- `IssueCommit`: a pessimistic transaction's commit request carries the claim `cp_ok` (every key prewritten, the
  commit timestamp above the conflict points: the prewrite replies and the TSO's order over the `for_update_ts`
  the client locked at), checked on the composed state. An optimistic transaction needs none: it holds no
  pessimistic lock and has no conflict point (`store_ok`), and its ticket is above the clock, hence its start.
- `CommitPrimary`, `ResolveCommit` keep their local guards: the spec's new "not a pessimistic lock" follows from
  `pess_wf` on the composed state (a ticketed, or committed, transaction holds none on its keys).
- Local guards of the new actions: `AcquirePessimistic` — `Prewrite`'s record checks on a lockable key of a
  pessimistic transaction, the key free or the transaction's own pessimistic lock, every installed version at or
  below the lock's `for_update_ts` (from the commit timestamps the records carry); on the primary, the transaction
  neither aborted nor committed (so a fresh lock's minimum, the start's floor, is `lower[t]`).
  `PrewritePessimisticAsync` — `PrewriteAsync`'s minimum clauses, above the lock's `for_update_ts`, and at least the
  lock's own minimum: TiKV's prewrite inherits a pushed `min_commit_ts` (`prewrite.rs:526-528`) and the async
  minimum is at least it (`:945`), so on the primary the push and the floor stay one.
  `PessimisticRollback` — the transaction's own pessimistic lock, and not a pushed primary (below).
- `FenceSecondary`'s local guard stays "not locked by the transaction": the fence over a pessimistic lock is the
  spec's, certified when T4b ports `check_secondary_locks`'s pessimistic branch.
- The ports: `single(cfg)` (the ports' configuration) now also says no transaction is pessimistic; the bridge reads
  the absence of pessimistic locks and conflict points from it (`lock_order` at a lock is at its start;
  `fallen_back`'s witness is not a pessimistic lock). T4b/T4c lift the clause.

**A pushed pessimistic primary, rolled back** (raised in T4a, settled at the start of T4b, below): the ghost layer
certifies `PessimisticRollback` of an unpushed primary only; with pushes on pessimistic locks kept out of the ghost
state, a pessimistic primary is never pushed there, so the restriction never bites.

## 4. Plan

- **T4a** (done, §3.1) the spec and its safety (`model.rs`, `safety.rs`), the old statements recovered as
  corollaries for transactions without conflict points; then the ghost-log layer and the composition
  (`ghost_log.rs`, `compose.rs`).
- **T4b** the code: port `acquire_pessimistic_lock` (action and command), `pessimistic_rollback`, the pessimistic
  branches of `prewrite` and of the abort-side commands; their certificates.
  Read of the action for the certificates (2026-10-29):
  - The fresh lock's conflict check reads the newest record of any type (`seek_write(key, max)`: a Rollback or a
    Lock record above `for_update_ts` is a conflict too) — stricter than the spec's check over installed versions,
    which is all a refinement needs. Under `allow_lock_with_conflict` the lock's `for_update_ts` is that record's
    commit timestamp; the spec's `fut` is the effective value.
  - The re-lock of the transaction's own pessimistic lock makes no conflict check and rewrites the lock only when the
    request's `for_update_ts` is larger: sound because no version of the key can be installed while the lock stands
    (`lock_order`: every installed version is at or below the lock's conflict point), which the certificate reads from
    the store's facts. The spec's `raise(pess[k], fut)` is exactly the kept-or-rewritten value.
  - Own rollback at the start (`PessimisticLockRolledBack`), `should_not_exist` (`AlreadyExist`),
    `lock_only_if_exists` without a value, another transaction's lock (`KeyIsLocked`), its own prewrite lock
    (`LockTypeNotMatch`): errors, stutters.
  - Shared locks (`is_shared_lock_req`, `SharedLocks` in CF_LOCK) are out of the gate.
  - **Decision (2026-10-29): a push on a pessimistic lock is physical only.** A transaction whose primary is still a
    pessimistic lock has no commit timestamp (`pess_wf`), and the one it will draw from the TSO is above the
    pushing reader's timestamp; so the push needs no trace in the spec's `lower[t]`. The Couple leaves a pessimistic
    record's `min_commit_ts` unconstrained (a fresh lock's `lock_min` is the start's floor; a push on the record is a
    stutter). At the conversion the record's minimum becomes the prewrite lock's (`max(request's, lock's)`,
    `prewrite.rs:528`): when it is above the floor, the conversion of the primary is certified as `PushMin` to it,
    then `PrewritePessimistic`, both existing ghost actions (the floor unpushed until then, so `PushMin`'s guard
    holds); a secondary's record is not pushed (`check_txn_status` pushes the lock that names itself primary — a
    client contract for the conversion of a secondary). A pessimistic transaction's floor (`initial_floor`) is its
    prewrite requests' `min_commit_ts`, `for_update_ts + 1` of the committer (client-go `buildPrewriteRequest`: the
    same for every batch of a non-async commit), the existing request-shape premise. No spec or composition change;
    the push-loss case never reaches the ghost state.
  - The fact behind the decision: the pessimistic lock record carries the request's `min_commit_ts`, and client-go
    sets it to `for_update_ts + 1` (`txnkv/transaction/pessimistic.go`, `actionPessimisticLock.handleSingleBatch`, at
    TiDB v8.5.8's pin `c3b50791`): never zero, so `check_txn_status` does push a pessimistic primary, and a later
    re-lock (which writes the request's minimum) or pessimistic rollback loses the push. Tying the record's minimum to
    `lower[t]` would have needed `PushMin` to only raise, a per-transaction lag clause in `lock_min_ok`, and new
    port facts about `pushed`; the decision above needs none.
- **T4b-1** (done) the action and the three commands seeded and wired. **T4b-2** (done) the action in `verus!`,
  verified against `acquire_step` (port-audit §4.79).
- **T4b-3** the surface for pessimistic records, then the certificates:
  1. the engine's `Modify::PessimisticLock(k, pl)`: a CF_LOCK put of `pl.into_lock()`'s bytes (`apply_modify`,
     `concerns`; the harness's engine the same; pipelined locks are not taken);
  2. `view_ok` admits pessimistic records (`for_update_ts` at or above the start, not async, no secondaries) and a
     prewrite record's `for_update_ts` (a converted lock keeps the larger of the request's and the lock's);
  3. the Couple: `pess[k]` present iff the record is pessimistic, with its `for_update_ts`, which is `cp[(t, k)]`;
     a pessimistic record's `lock_min` is the start's floor (its own minimum unconstrained, §4 decision); the
     client contract on a lock's kind (data or not) for prewrite records only;
  4. `store_facts`: every installed version at a pessimistically locked key is at or below the lock's
     `for_update_ts` (`lock_order` at the conflict point), which the re-lock's certificate reads;
  5. the acquire's certificate (`acquire_step` to `AcquirePessimistic`) and the pessimistic rollback's.

  Done (port-audit §4.80–§4.82): 1 and 3 as planned; 2 as `view_ok_p`, a widened view beside the strict `view_ok`
  that the hosts keep until T4c (the readers and the acquire read the widened one; a prewrite record's
  `for_update_ts` waits for the conversion); 4 as `pess_facts` (also: a pushed transaction does not hold its primary
  pessimistically, a new `store_ok` clause, with `PushMin` refused on a pessimistic primary); 5 as
  `lemma_acquire_cert` and `lemma_pess_rollback_cert`. The re-lock needs no record checks in the local guard (TiKV
  makes none; the spec's follow from `wf`). The fresh acquire's certificate needs one premise the code does not
  check, `acquire_pending` (P-1, §5.7).
- **T4c** every existing command under the widened `view_ok` (the paths of §5.4 become live: the point getter lets a
  pessimistic lock through; the prewrite's pessimistic branches, `PrewritePessimistic(Async)` and the amend; commit and
  resolve deleting a stale pessimistic lock, `PessimisticRollback`; cleanup / rollback / check over a pessimistic lock,
  `AbortPrimary` / `ResolveAbort`, the check's push a stutter; `check_secondary_locks`' fence over one, which widens
  `FenceSecondary`'s local guard), then the hosts and harness scenarios.
  Done to the actions and certificates (2026-10-30, port-audit §4.83–§4.89), staged: every action reads the widened
  view `view_ok_p` and proves its pessimistic paths, while the hosts keep the strict `view_ok`.
  - T4c-1 commit: a stale pessimistic lock removed with no record (certified as `PessimisticRollback`).
  - T4c-2 the abort side: `rollback_lock` / `cleanup` lock-kind agnostic; the pessimistic primary's check verified
    (stale or resolving: the unlock alone; expired: the rollback; alive: the push, a stutter).
  - T4c-3 `check_secondary_locks` over the transaction's pessimistic lock: the unlock, then the fence
    (`PessimisticRollback` then `FenceSecondary` — the ghost-log `FenceSecondary` is not widened). The store fact it
    reads: a pessimistic lock's transaction has no rollback nor fence on the key; for it the fresh acquire's local
    guard now refuses after the transaction's rollback (TiKV's `PessimisticLockRolledBack`), a `store_ok` clause.
  - T4c-4 the resolve: G1 lifted; TiKV's skip of a vanished pessimistic lock admitted.
  - T4c-5a the optimistic prewrite under the widened view; T4c-5b the pessimistic transaction's two-phase prewrite
    (`DoPessimisticCheck`): the conversion (`PrewritePessimistic`; a pushed primary's then `PushMin`) and the amend
    (`AcquirePessimistic` at the start then `PrewritePessimistic`, with no P-1 premise: the amend's check is stronger).
  Remaining, the host step: the hosts' invariant moved to `view_ok_p` with `pess_facts` kept by every effect (a frame
  lemma for the effects that touch no pessimistic mark); the commands `AcquirePessimisticLock`,
  `PessimisticRollback` and the pessimistic `Prewrite` (`Prewriter<Pessimistic>`) in the hosts (readiness, drivers,
  effects, the request contracts: `fut >= start`, lockable keys, the P-1 premise at the acquire); the existing
  commands' pessimistic branches wired to the certificates above; the resolve readiness's "no pessimistic lock" lifted;
  harness scenarios (acquire, convert, commit; a stale lock removed by commit / resolve; a pessimistic rollback; the
  check over a pessimistic primary; the fence over one).
  A trial switch (2026-10-30, not committed: `view_ok` made the widened view everywhere, `view_ok_p` folded in) left
  18 functions failing out of ~1,400. Four were restatements of the old lock clause in certificates (the prewrite's,
  the async prewrite's, the push's, the one-phase fallback's: mechanical). Three were the commit and resolve commands'
  "other keys untouched" proofs, which need the unlock-only case (`lemma_unlock_keeps_untouched`), and one the check
  command's gate (the primary-name clause for a pessimistic lock). The rest are the host step proper: the ghost logs
  a command's certificate builds (`commit_log`, `csl_log`, the check's and the resolve's) must pick each key's label
  by the lock the action met — `PessimisticRollback` for a stale pessimistic lock at a commit or a resolve, the unlock
  then the fence for the transaction's own pessimistic lock at `check_secondary_locks`, the unlock alone at the check —
  which gives the log builders the view as an argument and reaches every stability and frame lemma over them
  (`segments.rs` `lemma_commit_segments`, `abort.rs` `lemma_csl_chain_segments` / `lemma_check_batch_view` /
  `lemma_resolve_chain_segments`, `compose_bridge.rs` `lemma_csl_chain_composed`, `drivers.rs` `drive_csl`,
  `effects.rs` `lemma_cmd_gate` for `csl_pess_clean`); and `pess_facts` joins the hosts' store invariant
  (`store_inv`), kept by every effect. Two async-prewrite segment lemmas need the optimistic duplicate's lock stated
  as a prewrite lock (`prewrite_step`: an optimistic prewrite fails on a pessimistic lock).
  Done 2026-10-30 as H1 (no composition facts beyond `store_facts`) and H2 (one view, the hosts' pessimistic branches
  staged on `single`; gate-ts86), and H-3a–d (the staged branches wired: the resolve's and the commit's stale lock as
  `PessimisticRollback`, the check's pessimistic primary, the fence over the transaction's own pessimistic lock;
  port-audit §4.92; gate-ts87), H-3e (`single` without its pessimistic clause, §4.93) and H-3f-1 (the pessimistic
  rollback command verified and in both hosts, §4.94), H-3f-2 (the acquire: its errors are never the shared-lock
  refusal, three trusted conversion facts by decision, §4.95; the command verified, §4.96; in the sequential host with
  the P-1 premise, §4.97). H-3g (the pessimistic prewrite command verified,
  §4.98; in the sequential host, §4.99). H-3h (the
  pessimistic ticket issue, §4.100). H-3i (the transaction frame on
  the concurrent host's effects, §4.101). H-3j (the acquire in the scheduler's sequential host `Host`; the concurrent host
  `CHost` admits none, §4.102). H-3k (the pessimistic prewrite in `CHost`, which runs the prewrites, §4.103). H-3l (a
  secondary's pessimistic floor in the Couple, from the acquire's request contract; no view premise left, §4.104). H4
  (harness scenarios AJ–AP, §4.105). T4c complete. No scheduler host runs a whole pessimistic transaction yet (`Host` runs no prewrite,
  `CHost` no acquire); the drivers do. [PL-3, 2026-11-02] `CHost` runs the acquire (P-1 withdrawn at PL-2, its readiness is
  static): a whole pessimistic transaction runs through the concurrent host (harness scenario AX).
- **T4d** a pessimistic transaction's async-commit and one-phase prewrites (TiDB's default: pessimistic mode with async
  commit and 1PC on). The spec has had `PrewritePessimisticAsync` since T4a (guard: the minimum above the lock's
  conflict point `pess[k]`, the start and the lock's own minimum, and above every read served at a data key unless the
  transaction fell back; its composition lemma and the safety proof cover it); the port uses none of it yet: the
  pessimistic arm of `prewrite_gate` / `write_lock` / `kind_ok` is two-phase only and `async_commit_timestamps`
  requires `for_update_ts == 0`. Plan (2026-10-31):
  - T4d-1 the action: the pessimistic arm admits async commit (secondaries); `async_commit_timestamps` without the
    zero `for_update_ts` (its minimum is above the request's `for_update_ts`); the step's async record (the async shape
    at the converted lock's `for_update_ts`) and its fallback (`CommitTsTooLarge`: the two-phase record).
  - T4d-2 the command: `kind_ok` admits a pessimistic request with secondaries; the chain; the command's fallback.
  - T4d-3 the certificate: `PrewritePessimisticAsync{t, k, min}` for a converted lock, `PrewriteAsync` for an amended
    one; the reads served through the manager's `max_ts` (as T3b). Watch item: TiKV computes the minimum from the
    *request's* `for_update_ts` (`async_commit_timestamps(.., self.txn_props.for_update_ts(), ..)`) while the record
    carries `max(request, lock)` (`for_update_ts_to_write`); the spec needs the minimum above the lock's. If the
    certificate needs "the request's `for_update_ts` at least the lock's", that is a client contract (TiDB sends the
    transaction's latest `for_update_ts`), and a lock above it — fair locking's `LockedWithConflict` raises the lock to
    the conflicting commit — is candidate P-3 until its reachability is settled.
  - T4d-4 hosts and drivers: the async pessimistic prewrite in `drive_prewrite_pess` and `CHost`; the decision of a
    pessimistic async transaction. Done 2026-10-31: T4d-4a the driver `drive_prewrite_pess_async` (port-audit §4.116),
    T4d-4b both hosts' effects (`lemma_pa_effect`, port-audit §4.117).
  - T4d-5 one-phase: the pending lock with the pessimistic flag (`put_locks_for_1pc(.., has_pessimistic_lock)`),
    `handle_1pc_locks` deleting the converted lock, `fallback_1pc_locks` (`is_new_lock = !flag`); the one-phase history
    over the virtual view with `PrewritePessimisticAsync` per converted key. Split (2026-10-31): T4d-5a the action, T4d-5b
    the command (done: port-audit §4.118); T4d-5c the one-phase history (done: port-audit §4.119; candidate P-4, §5.7) (`onepc.rs`'s analog: per pending key the async
    record over the virtual view — the converted key's pessimistic lock replaced, the amended key's acquired first —
    `DecideAsync` at the store, `ResolveCommit` per key; the physical batch is the records plus the converted keys'
    `Delete`); T4d-5d the fallback's history (`onepc_fb.rs`'s analog: the pending locks as two-phase pessimistic
    records; done: port-audit §4.120); T4d-5e the hosts (done: port-audit §4.121; the sequential driver stays two-phase and
    async, the one-phase request runs through the hosts' effects).
  - T4d-6 harness scenarios; gate. Then the in-memory pessimistic locks (§5.6).
- Scope: lock waiting stays the gate's shim (a conflict is an error; the resumed acquire after a wake-up is the
  acquire again). [PL-6, 2026-11-02] The resumed acquire is ported and verified: `AcquirePessimisticLockResumed`, built by
  the wait queues from the waiters a release wakes, runs each item's acquire (`allow_lock_with_conflict` set, so a waiter
  whose `for_update_ts` is below the holder's commit takes the lock at that commit timestamp, `LockedWithConflict`) with
  a transaction buffer per run of items of one transaction; its certificate is the acquire's chain with the request read
  per item, folded into one `AcquirePessimistic` segment per lock written (`surface/resumed.rs`). Both hosts admit it.
  The queues themselves stay a host contract (`host-contract.md` §3: one waiter per released key, so the items' keys
  are distinct); waiting, wake-up order, deadlock detection and timeouts are liveness, not claimed. [PL-7, 2026-11-02]
  Pipelined locks (`pessimistic-txn.pipelined`, TiKV's default) in `CHost`: an acquire (and a resumed acquire, both
  `can_be_pipelined` with `ResponsePolicy::OnProposed`) replies at its proposal (`early_response`) and finishes at the
  write's end; a proposal may be refused (a host event, `Engine::proposal_refused`), after or before it was made. Refused
  after: the client holds a reply for a lock that was never written. No spec action is needed for it: the store's history
  records no acquire (the write did not happen), and the client's later prewrite with `DoPessimisticCheck` amends the
  missing lock (`amend_pessimistic_lock`: refused on a newer write, else the lock taken then, the `AcquirePessimistic`
  segment of the verified amend) — the harness shows it (scenario AZ). An acquire's reply is not part of IOMatch's output
  (only a commit's status reply is), so the reply ahead of the write asks nothing of the refinement. `Host` stays
  unpipelined. [PL-8, 2026-11-02] The in-memory table (TiKV's default): RL1 is gone. The snapshot's lock column is the
  effective one (the table over CF_LOCK, what `load_lock` reads), a direct CF_LOCK read misses the table's keys
  (`raw_cf`; a read passes a pessimistic lock either way), and an acquire's batch goes into the table when it can
  (`try_write_in_memory`, `InMemory` mode, in which no acquire is pipelined). Two host-contract rows are 3b by the user's
  decision: the table holds a key only where CF_LOCK has none, and a Raft write to CF_LOCK drops the key's entry
  (findings.md T-5). [PL-8c] The table's loss (a step-down, a flashback) is the spec's `PessimisticRollback` of each lost
  lock (`mem_table.rs`), modeled between the sequential host's steps; the transaction's later prewrite amends the lock or
  is refused (scenario BB). In-memory pessimistic locks (the default, §5.6) are a second lock table read before CF_LOCK; the
  first cut takes `pessimistic-txn.pipelined = false` (every pessimistic lock in CF_LOCK, through Raft) and models the
  table afterwards. Shared locks are out (they are a separate type, excluded by the gate).

## 5. Survey of TiKV's behaviour (`third_party/tikv`, v8.5.8 `a1fdd6a`, non-test code)

### 5.1 Acquire (`src/storage/txn/actions/acquire_pessimistic_lock.rs`)

- Another transaction's lock: `KeyIsLocked` (`:373-375`); the transaction's own prewrite lock: `LockTypeNotMatch`
  (`:376-383`); its own pessimistic lock: no conflict check, rewritten only if the request's `for_update_ts` is larger
  (`:388-453`).
- No lock: the newest record of any type is compared with the request's `for_update_ts` (`:171-194`): above it,
  `WriteConflict{PessimisticRetry}`, or under `allow_lock_with_conflict` the lock with `for_update_ts := that
  commit_ts` (`is_locked_with_conflict`, result `LockedWithConflict`). Then the transaction's own rollback at its
  start: `PessimisticLockRolledBack` (`:199-226`); `should_not_exist`: `AlreadyExist` (`:229-244`).
- `need_value` / `should_not_exist` / `need_check_existence` push `max_ts` to the request's `for_update_ts`
  (`:78-82`). The command clears the batch on `KeyIsLocked` and waits (`commands/acquire_pessimistic_lock.rs`); a
  legacy waiter gets `WriteConflict` on wake-up, a force-lock waiter is re-run (`AcquirePessimisticLockResumed`).

### 5.2 Prewrite of a pessimistic transaction (`src/storage/txn/actions/prewrite.rs`)

The request is pessimistic iff its `for_update_ts != 0`.
- `DoPessimisticCheck`: another transaction's lock, `PessimisticLockNotFound{LockTsMismatch}` (`:445-455`); a missing
  lock is amended (`amend_pessimistic_lock`, `:985-1036`) — it fails on any record at or above the *start*, and does
  not re-check `should_not_exist`.
- `SkipPessimisticCheck`: no newer-version check unless `is_retry_request` (then a non-rollback record above
  `for_update_ts` is `PessimisticLockNotFound{NonLockKeyConflict}`, `:594-631`).
- `DoConstraintCheck`: a record above the start is `WriteConflict{LazyUniquenessCheck}`.
- `for_update_ts_constraints`: the lock's `for_update_ts` must equal the expected one (`:477`; the request's doc says
  "not greater than"). [PL-5, 2026-11-02] Admitted: the request's constraints name its mutations (`constraints_in_range`,
  the request shape TiDB sends); each mutation's expected value is the last constraint naming it (`expected_of`, the
  conversion's trusted contract, `into_prewriter`); the check itself (`check_lock`) was verified already and refuses
  with an ordinary error, which the chain takes as a stutter.
- Conversion: the pessimistic lock overwritten by the prewrite lock, `for_update_ts := max(request, lock)`
  (`:650-770`). One-phase: the pending tuple's third field marks a converted pessimistic lock, which
  `handle_1pc_locks` deletes. Async: `min_commit_ts = max(max_ts, start, request for_update_ts) + 1` (`:662-667`).

### 5.3 `PessimisticRollback` (`commands/pessimistic_rollback.rs`)

Deletes the transaction's own pessimistic lock iff `lock.for_update_ts <= request for_update_ts`; no record.

### 5.4 The other commands on a pessimistic lock

- `Commit`, one-phase commit, `ResolveLock` (committed): delete it, no write record (`actions/commit.rs:95-129`; the
  `min_commit_ts` check runs first, so removing a leftover lock can fail with `CommitTsExpired`).
- `Cleanup`, `Rollback`, `ResolveLock` (rolled back): `rollback_lock` writes a Rollback, protected iff the key is the
  primary (`actions/check_txn_status.rs:299-357`).
- `CheckSecondaryLocks`: a protected Rollback over it (`commands/check_secondary_locks.rs`).
- `CheckTxnStatus` on an expired pessimistic primary: with `resolving_pessimistic_lock` only the unlock
  (`TxnStatus::PessimisticRollBack`), otherwise a protected Rollback (`TtlExpire`); a stale lock-with-conflict primary
  of a decided transaction is just unlocked.

### 5.5 Reads

A pessimistic lock never blocks a read (`Lock::check_ts_conflict`, `components/txn_types/src/lock.rs`); the point
getter reads CF_LOCK; the concurrency manager's memory lock table never holds a pessimistic lock.

### 5.6 In-memory and pipelined locks

`pessimistic-txn.pipelined = true` and `in-memory = true` by default (`src/server/lock_manager/config.rs:22-74`):
the lock is a `Modify::PessimisticLock` kept in the region leader's `PeerPessimisticLocks` table with no Raft write,
read live by `load_lock` before CF_LOCK; cleared on step-down and flashback, proposed best-effort before a leader
transfer and before a merge, moved on split. Without in-memory mode it is a CF_LOCK put through Raft (pipelined:
replied at propose). `ResolveLockReadPhase` does not see the table; `scan_locks` prefers the stored copy.

### 5.7 Candidates for later (reachability not established)

- **P-1** (T-3; **fixed in part 2026-11-01**, `fixes.md` §2: the acquire refuses a key its transaction committed, and a
  commit at the primary over a bare pessimistic lock errs; the premise keeps its primary half) `rollback_lock` panics when the transaction's own commit record exists (`check_txn_status.rs:311-322`). Under
  `allow_lock_with_conflict`, an acquire that arrives after the transaction committed the key is granted (the commit is
  above the request's `for_update_ts`; no check that the newest record is the transaction's own), leaving a stale
  pessimistic lock over the transaction's own commit. `CheckTxnStatus` and `CheckSecondaryLocks` special-case such a
  lock; `cleanup` does not, so a `Cleanup` / `Rollback` / `ResolveLock` (rolled back) of the committed transaction on
  that key panics. A resolver does not roll back a committed transaction; a client that misjudges its commit (T-2)
  does. The spec's `AcquirePessimistic` excludes a key the transaction installed, so the acquire's certificate will
  fail exactly here. **Confirmed by T4b-3c (2026-10-29):** the fresh acquire's certificate needs `acquire_pending` —
  no record of the transaction on the key, and on the primary the transaction neither committed nor aborted — and the
  code establishes neither (port-audit §4.82). The second clause adds a case: an acquire of an aborted transaction's
  primary whose rollback record was collapsed (a rollback written unprotected, e.g. by the client's own `Rollback`
  with the lock missing) passes the rollback check. Reachability not established: a stale acquire must be executed
  after its transaction's decision (a request delayed or retried past the client's commit or rollback). TiKV's own
  code expects stale acquires under `allow_lock_with_conflict`: the comment on the prewrite's `for_update_ts`
  constraint (`actions/prewrite.rs:476-500`) walks through "a stale pessimistic lock request of `T1` ... (maybe
  because of retrying due to network issue)" acquiring a lock past a newer version while the transaction goes on —
  the same mechanism, there arriving before the commit; P-1 asks for it after.
  **TiKV side witnessed, 2026-10-30, v8.5.8** (`scripts/exp/p1-stale-lock/`): a force-lock acquire sent after the
  transaction committed the key is granted (`LockedWithConflict` at the transaction's own commit timestamp), the lock
  stands over the transaction's own commit record, and a `BatchRollback` of the transaction on the key then makes TiKV
  panic in `rollback_lock` and exit. A resolver's `CheckTxnStatus` handles the lock correctly. Not shown: that stock
  TiDB / client-go send a rollback of a committed transaction (the experiment's client plays it). The state is known
  upstream (tidb#43540, 2023: a stale fair-locking request over a committed primary; fixed in `CheckTxnStatus` /
  `CheckSecondaryLocks`, not in the acquire); the unguarded rollback paths are what the experiment adds (findings.md
  T-3).
  **Second variant witnessed, 2026-11-01, v8.5.8** (`scripts/exp/p1-commit-reply/`, findings.md T-3): the aborted
  transaction's primary past a collapsed rollback — `BatchRollback` with the lock missing writes the primary's rollback
  unprotected, another transaction's rollback collapses it, the transaction's late acquire is granted, and a commit of the
  transaction then removes that lock and replies success with nothing committed (found through the commit reply's
  IOMatch obligation, CS-3).
- **P-2** `zip(pessimistic_actions)` drops mutations when the action list is shorter (`commands/mod.rs:188-194`).
- **P-3** (T-4; **fixed 2026-11-01**, `fixes.md` §1: the premise is gone) A pessimistic async-commit / one-phase prewrite computes its minimum from the *request's* `for_update_ts`, not
  from the converted lock's (2026-10-31, found at T4d-1/T4d-3: the spec's `PrewritePessimisticAsync` needs the minimum
  above `pess[k]`, which the Couple ties to the lock record's `for_update_ts`). In `write_lock` the record carries
  `for_update_ts_to_write = max(request, lock)`, but `async_commit_timestamps(.., self.txn_props.for_update_ts(), ..)`
  takes the request's: `min = max(lock.min_commit_ts, max(max_ts, start, request for_update_ts) + 1)` (v8.5.8
  `actions/prewrite.rs:661-707, :939-941`; unchanged on master, read 2026-10-31). A lock's `for_update_ts` exceeds the
  request's under fair locking: `allow_lock_with_conflict` raises it to the conflicting commit `C2`
  (`acquire_pessimistic_lock.rs:171-183`) while `max_ts` is pushed to the request's `for_update_ts` only, and before the
  raise (`:76-82`), and the lock keeps the request's `min_commit_ts` (`:292-300`). If none of the request's
  `for_update_ts`, the request's minimum, the lock's minimum or `max_ts` reaches `C2`, the transaction's commit
  timestamp is at most `C2`: its version of the key is ordered before (or collides with, at `C2`) the version it read
  through the lock — a lost update, or two write records at `(k, C2)`.
  Client side (client-go master, read 2026-10-31): the prewrite's `ForUpdateTs` is `committer.forUpdateTS`, the last
  `LockKeys`' `ForUpdateTS` (`prewrite.go`); a key locked with conflict records `ActualLockForUpdateTS = C2` and is sent
  as the prewrite's `ExpectedForUpdateTs`, so the constraint check passes; `committer.maxLockedWithConflictTS` is
  recorded (`txn.go: DoneAggressiveLocking`) but never read (`2pc.go`), and `checkAsyncCommit` / `checkOnePC` do not
  consult it. The client's minimum is `max(minCommitTSMgr, forUpdateTS + 1, startTS + 1)`. Open: whether TiDB commits
  after a statement whose last attempt returned `LockedWithConflict` without a newer `forUpdateTS` (TiDB's
  `adapter.go` counts statements "finished when some of the keys are locked with conflict in the last retry" as fair
  locking taking effect, which suggests it does; its write-conflict branch takes a fresh PD timestamp precisely
  because a conflict commit timestamp under async commit breaks linearizability). The certificate states the client
  contract it needs: the request's `for_update_ts` is at least each converted lock's. A TiKV-side witness (the P-1
  harness, `scripts/exp/p1-stale-lock/`: commit `k` at `C2`, force-lock `k` at `F < C2`, async-prewrite with
  `for_update_ts = F` and `ExpectedForUpdateTs = C2`, commit at the reported minimum, read `k` above `C2`).
  **Run 2026-10-31 (findings.md T-4):** the TiKV side reproduces (async and 1PC: commit at `C2 - 1`, the key's latest
  value stays B's); through stock TiDB (a statement woken by the conflicting commit, `UPDATE` and `SELECT ... FOR UPDATE`)
  the commit lands at `C2 + 2`: TiDB takes a fresh `for_update_ts` after the conflict and keeps the contract.
- **P-4** (T-6; not fixed) A pessimistic one-phase commit writes its records at the commit timestamp `c` without looking at the key's
  versions there (2026-10-31, found at T4d-5c: the one-phase history's `ResolveCommit` needs no version at `c` on each
  key). An optimistic one-phase prewrite checks every newer version (`check_for_newer_version`: none above the start), so
  nothing sits at `c > start`; a pessimistic prewrite with `DoPessimisticCheck` skips the check (`skip_constraint_check`
  is true, `actions/prewrite.rs:192, :897-905`) and `handle_1pc_locks` puts the commit record at `(k, c)` unchecked
  (`commands/prewrite.rs:971-991`, its comment: "Transactions committed with 1PC should be impossible to overwrite
  rollback records"). Installed versions are below `c` (the lock order: every committed version of a pessimistically
  locked key is at or below the lock's `for_update_ts`, below the minimum), but a rollback record of another transaction
  `u` at `(k, u.start)` may stand above the start on the converted key (an optimistic `u` whose prewrite met the lock and
  that rolled back its keys writes one there: `cleanup` with the lock missing inserts a rollback record, protected or not,
  "in case that a stale prewrite command is received after a cleanup command", `check_txn_status.rs:287`); if
  `u.start = c`, the commit record replaces it, and TiKV's two-phase commit would instead mark the overlap. The
  certificate takes "no rollback record at `c` on a converted key" as a host premise (as `cmd_overlap_free` for a
  commit). Reachability not established: `c` must equal the rolled-back transaction's start exactly (`c` is a computed
  `max_ts + 1`, a TSO value in principle); the consequence (the record that should refuse a stale prewrite of `u` at `k`
  is gone) not studied.
  **Run 2026-10-31 (findings.md T-6, `scripts/exp/p4-1pc-rollback/`):** reproduced on v8.5.8 with `max_ts` set to
  `u - 1` by one read: the one-phase commit lands at `u`, `U`'s rollback record is replaced, `U`'s late prewrite and then
  its commit succeed; the control keeps the record and refuses both.

### 5.8 In-memory pessimistic locks: the survey (2026-10-31)

Read from v8.5.8 (`a1fdd6a`, raftstore v1; raftstore-v2 not read). `S` = `src/storage/txn/scheduler.rs`, `R` =
`src/storage/mvcc/reader/reader.rs`, `X` = `components/raftstore/src/store/txn_ext.rs`, `F` = `.../store/fsm/peer.rs`,
`P` = `.../store/peer.rs`.

- **Write.** An `AcquirePessimisticLock` (or its resumed form) whose modifies are all `Modify::PessimisticLock` goes into
  the leader's `PeerPessimisticLocks` table instead of Raft when the mode is `InMemory`, no shared lock is involved, the
  table is `Normal` at the request's term and region version, and the batch fits both memory limits (per peer 512 KiB,
  per instance 100 MiB; all-or-nothing) (S:1609-1615, 2058-2080; X:159-179). `insert` overwrites an existing entry and
  clears its `deleted` flag (X:176-179). Otherwise the batch goes through Raft as a normal write (in `InMemory` mode not
  pipelined, S:1963-1964). Latches are released after the in-memory insert, or after apply for any Raft write.
- **Deletion marking.** A scheduler write whose modifies hold `Put(CF_LOCK, k)` or `Delete(CF_LOCK, k)` sets `k`'s entry
  `deleted` at proposal and removes it in `on_applied` (term and version checked) (S:1774-1834). `Modify::PessimisticLock`
  is not matched (S:1787). A rejected or epoch-failed write leaves the flag set.
- **Read.** `load_lock` reads the live table first (deleted-flagged entries included), then CF_LOCK (R:233-256, 445-460);
  every write command and `buffer_batch_get` use it. `scan_locks` merges table and storage with storage winning (R:376-403).
  `ResolveLockReadPhase` and flashback read storage only. Point gets, scanners and the coprocessor never read the table
  (pessimistic locks do not block reads).
- **Lifecycle.** Step-down and flashback clear the table without writing anything (P:2466, 6080-6086; F:7274-7288). A
  leader transfer proposes the non-deleted entries as `Put(CF_LOCK)` with no callback, then a TransferLeader command;
  the entries stay in memory (F:3838-3977). Prepare-merge proposes all entries after a fence (P:4526-4615). Split moves
  entries to the new regions' tables (F:4549-4556, X:248-265).
- **The backstop.** Prewrite's `DoPessimisticCheck` and the `for_update_ts` constraints turn a lost or replaced lock into
  an abort, so no lost lock becomes a wrong commit.

Candidates (none is a safety violation; each loses or regresses a lock of the same transaction, or aborts it):
- **IM-1 (D1) a re-lock through Raft leaves a stale same-transaction entry.** A key with an in-memory lock `L1` is re-locked
  while the table is not writable (a leader transfer in progress, the memory limit hit by a batch containing the key,
  in-memory mode switched off online); the new lock `L2` goes to CF_LOCK through Raft as `Modify::PessimisticLock`, which
  the marking skips: `load_lock` keeps returning `L1`. Effects: a `PessimisticRollback` between the two `for_update_ts`
  deletes the real lock `L2`; `TxnHeartBeat` / `CheckTxnStatus` write `L1`'s fields back to CF_LOCK; a smaller TTL lets
  another transaction roll it back early; a prewrite expecting `L2`'s `for_update_ts` fails.
  **Witnessed 2026-10-31 (findings.md T-5, `scripts/exp/im1-stale-lock/`):** with the per-peer limit at 1 KB, the
  rollback at `F1 < Fmid < F2` removes the lock, the heartbeat writes it back at `F1`; the control keeps it at `F2`.
- **IM-2 (D2) a stale `deleted` flag** after a rejected or epoch-failed write; the next transfer skips the lock (lost).
  The comment at R:452-455 ("impossible to read a deleted lock" for serial writes) does not hold then (the value read is
  right: the deleting write failed).
- **IM-3 (D3) the transfer's lock proposal dropped silently** (a pending split or merge; an oversized command): every
  in-memory lock lost at the transfer.
- **IM-4 (D5) a same-term step-down (CheckQuorum)** clears the table at the same term, so an in-flight command reads an
  empty table without `StaleCommand` (the term check at R:259-262 is meant to prevent this). Narrow.
- Split peers that never become leader, and `result.is_some()` at split, drop moved locks; `scan_locks` and `load_lock`
  disagree on precedence; async-apply prewrite with a dropped callback (off by default) — unclear, probably ruled out.

Modeling note. The port keeps `process_write` and the async write path as host steps (`scheduler.rs` header; Verus does
not enter `async fn`), and the table's decision and marking code live there. A model of the table in the port states
what the host must do — the effective lock view (the table over CF_LOCK) after each write — and checking TiKV's host code
against that contract exposes IM-1: a contract-exposed finding, not a verification finding.

### 5.9 PL-1: an aborted transaction's lock at its primary (2026-11-02)

The question of the PL plan's first step (`roadmap.md` §5): P-1 keeps the Couple's T1c clause ("the lock on a
transaction's primary is not an aborted transaction's") true across the acquire, and TiKV does not check it. What
TiKV does instead, and what a proof without P-1 needs.

**Where such a lock comes from (TiKV v8.5.8).**
- A rollback over a lock that names the key as its primary always writes a protected record
  (`rollback_lock`: "The primary key of any transaction needs to be protected", `actions/check_txn_status.rs:332`).
  A protected record is never collapsed, and the acquire refuses after it (the exact seek at `start_ts`).
- A rollback that finds the primary's lock missing writes a protected record from `CheckTxnStatus` and `Cleanup`
  (`MissingLockAction::ProtectedRollback`), and an unprotected one from `cleanup(.., protect_rollback = false)`:
  `BatchRollback` (`commands/rollback.rs:59-62`, "Rollback is called only if the transaction is known to fail. Under
  the circumstances, the rollback record needn't be protected."), `ResolveLock` and `ResolveLockLite`. The resolvers
  roll back only after the primary's status check, which has left a protected record or found one.
- So an unprotected record at a pessimistic transaction's primary is written by its own client's `BatchRollback`
  while the primary's lock is missing: typically while the acquire of the primary is still in flight. Another
  transaction's rollback of the key may collapse it; the late acquire is then granted (T-3's second variant), and a
  late pessimistic prewrite converts that lock (the conversion checks no rollback).

**What the spec says.** The spec already admits this state: `acquire_ok` asks for no rollback record of `t` at the
primary, not for `pending`, and `PrewritePessimistic` / `PrewritePessimisticAsync` ask only for `t`'s own pessimistic
lock. What it forbids is a later step that treats `t` as live: `CommitPrimary`, `DecideAsync` and `PushMin` require
`pending`.

**Each command over such a lock, and what excludes the forbidden step.**

| Command | What TiKV does | Spec step | Excluded by |
|---|---|---|---|
| The client's `Commit` at the primary | commits a converted lock; [fix T-3] errs on a bare pessimistic one | `CommitPrimary` | Only a new client contract: no commit request for a transaction after the client's own rollback of it. This is TiKV's stated assumption above. The present contracts admit the client's primary rollback with `begun` alone, and TiDB does roll back after taking a commit timestamp (e.g. the schema check failing before the commit is sent), so `Cancel` cannot stand for it |
| `CheckTxnStatus`, lock alive | pushes the lock's `min_commit_ts` past the caller (`:192-200`, pessimistic locks included) | `PushMin` (needs `pending`) | Nothing in TiKV. A spec widening fits: pushing an uncommitted, aborted transaction's floor changes nothing that can still commit (`PushMin` for `lower.dom().contains(t) && !commits.dom().contains(t)`) |
| The conversion at the primary (a late pessimistic prewrite) | converts, raising the record's minimum | `PrewritePessimistic(Async)` then `PushMin` | The conversion is admitted already; the push as the row above |
| `CheckTxnStatus`, lock expired | rolls the lock back (protected), or with `resolving_pessimistic_lock` unlocks it | `AbortPrimary` again / `PessimisticRollback` | Admitted already (`AbortPrimary` needs no `pending`) |
| `CheckSecondaryLocks` and the resolver's async commit | commits if every key holds an async lock | `DecideAsync` (needs `!cancelled`) | The present client contract `decide_fresh` (category 2). Not established: whether client-go's resolver can meet a given-up transaction whose keys were all locked again by late async prewrites after their rollbacks collapsed (each key needs its own collapse and a late request) |
| A one-phase prewrite | commits directly | `DecideAsync` | The present 1PC contract (host-contract §3.v: a client does not give up while a one-phase request may execute) |
| `TxnHeartBeat`, `PessimisticRollback`, reads | extend the TTL; unlock; a converted lock blocks a read until resolved | no step / `PessimisticRollback` / the read's resolution | Admitted already |

**The design for PL-2 (needs the user's decision on two points).**
1. *The client contract.* A commit request for `t` is sent only if the client has not rolled `t` back (TiKV's stated
   assumption; category 2, kept by TiDB by construction: client-go cleans up only when `!committed && !undetermined`
   and does not commit afterwards). It replaces P-1's primary half, a 3b row, so the gate loses its last 3b row of T-3.
2. *The spec widening.* `PushMin` for an uncommitted transaction rather than a pending one. Shuai's model is unchanged
   otherwise; the safety proof is re-run for the invariants that read `lower`.

The port's side:
- the client's `Rollback` at a primary records the give-up (a ghost fact of the store's log);
- the T1c clause is weakened to "the lock on an aborted transaction's primary is that of a transaction its client gave
  up, its primary's record collapsed", and `prim_lock_live` with it;
- the commit certificate reads `!aborted` from the lock (the weakened clause) and the new contract;
- `acquire_pending` is withdrawn, and the acquire's readiness is then stable, which PL-3 needs for `CHost`.

Estimate 3–5 days, more than the plan's first guess: the give-up has to be recorded in the store's log, and the
certificates that read the clause (commit, conversion, `lemma_installed_below_commit`, the CS-3 replies) change with it.

**Implemented, PL-2 (2026-11-02; the user approved both points).** The record: `Proj::gave_up`, written by an
`AbortPrimary` over a missing primary lock for a transaction not aborted before (`Ev::gave_up` from `abort::rb_gives_up`).
The Couple's T1c clause became `giveup_lock`, kept by `giveup_plain`, `giveup_gone` and `push_held` (coupling.md §4.39).
The acquire's local guard on the primary asks "not committed, not pushed" instead of P-1's "neither aborted nor
committed"; the certificate proves it from `push_held` and the acquire's rollback check. The contract enters where a
commit, a resolver's commit or a one-phase write takes effect (`ready::cmd_not_given_up`): the drivers carry it in their
readiness, and both scheduler hosts read it through one trusted premise (`ready::premise_not_given_up`, manifest 328).
`PushMin` admits an uncommitted transaction in the spec (Shuai's safety proof re-verified unchanged otherwise).
`acquire_pending` and `prim_lock_live` are gone. Verification: the protocol modules 172 / 0, the port's modules
684 / 0 and 921 / 0; the audit index 939 items. Six proofs unrelated to the change needed `spinoff_prover`, a split
assertion or more rlimit (the projection and the Couple grew); each is marked `[PL-2]`.

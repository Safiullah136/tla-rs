# The host contract of the TiKV port (T1c)

What the verified region of `src/ports/tikv` takes from its host — TiKV's I/O, codec, scheduler and the client — and
where each item is stated. The rows of [gate.md](gate.md) are the normative list (G: the requests; RL: the store's
state; C: the codec and the cursor; H: the host's switches); this page groups them by the host component and names
the verified interface each one meets. Everything the verifier takes on faith is also one line of
`src/ports/tikv/surface/trusted.txt` (the manifest, checked by `scripts/trusted_manifest_lint.py`).

## 1. The storage engine (`surface/store.rs`: the `Engine` host trait)

| what the host provides | the verified side reads it as | stated in |
|---|---|---|
| a snapshot of the applied MVCC state | `Snapshot::mvcc_view()`: the three column families as maps (`MvccView`); `snapshot()` returns the store's current view | `Engine::snapshot`, `Snapshot` (host trait) |
| the applied state is well formed and carries none of the excluded features | `view_ok(v)` (`surface/views.rs`): every lock / write record decodes; no shared, pessimistic, async-commit or 1PC locks; no GC fences, last-change hints, overlapped rollbacks or rollback timestamps; TTLs below 2^63; no secondaries | RL2, G7 |
| the write-effect event applies a batch atomically | `Engine::write(batch, log2, sched2)`: the view becomes `view_after(view, batch)`; the certified history that explains it becomes the store's (its obligation: `store_inv` of the new history and view, `store_composed` with the environment's) | `Engine::write`, roadmap §3.3 |
| a completion without a write; the primary's reply | `Engine::complete`, `Engine::observe` (`ObserveStatus{t}` appended) | `Engine::complete`, `Engine::observe` |
| [T2] the ownership tokens' authority: every token's value is the applied view's slice of its hash | `Engine::toks_id` (the map's location); `fresh_tokens` (the whole map, valued at the current view; a new epoch); `agree(toks)` (the held tokens read the current slices); `write_held(batch, toks)` (the effect under the latches: the batch writes held hashes alone, `batch_held`, and their tokens take the new slices). The token-free `write` closes the epoch, so a run mixes the two interfaces into no agreement (`coupling.md` §4.8) | `Engine::{toks_id, fresh_tokens, agree, write_held}` |
| [PL-7] a write's proposal may be refused (Raft drops it: the region's leader or epoch changed), before or after the proposal was made (its `Proposed` event fired); a refusal reports a determined error and writes nothing | `Engine::proposal_refused`: `Some((error, proposed_first))` with `!undetermined(error)` and the engine's state unchanged; `CHost::effect` then writes nothing (`refused_c`: the command leaves the live set with no segment) and finishes with the error — a pipelined acquire whose proposal was made has replied already (the lost lock: the client's later prewrite amends it, `amend_pessimistic_lock`) | `Engine::proposal_refused` (host trait) |
| the point reader's cursor | a seek lands on the least key at or above the target of the column family, restricted to the builder's range, or reports none / another user key | C2 (`MvccReader`, `Cursor` contracts) |
| [PL-8a; was RL1] the peer's in-memory pessimistic-lock table, reached through the snapshot (`txn_ext`): its locks are pessimistic ones and sit in the effective lock column `load_lock` reads (the table over CF_LOCK); a direct CF_LOCK read (`get_cf`, a cursor) misses them | `Snapshot::mvcc_view().lock` is the effective column; `Snapshot::mem_keys`, with `raw_cf` in `get_cf` / `get_cf_opt` and the cursor builder; `load_in_memory_pessimistic_lock` returns the effective lock at a table key and nothing elsewhere (its term / epoch errors ordinary); `Engine::snapshot` / `read_snapshot` ensure `mem_ok` (the table holds pessimistic locks alone) | `Snapshot`, `Engine` (host traits); `reader.rs` |
| [PL-8a; 3b, the user's decision of 2026-11-02] the table holds a key only where CF_LOCK has no lock. TiKV inserts a re-lock into the table over the transaction's own older CF_LOCK lock (taken through Raft while the table was full or not writable); when the table is dropped (a step-down) the older lock reappears with a smaller `for_update_ts`. Harmless — the transaction held the key throughout — but the spec never lowers a pessimistic lock's `for_update_ts` | `raw_cf`: a direct CF_LOCK read finds nothing at a table key | `views.rs` (`raw_cf`) |
| [PL-8b] an acquire's batch goes into the table when the table can take it: the mode `InMemory` (the pipelined and in-memory switches on, the feature gate open), the table writable at the request's term and epoch, the batch — pessimistic locks alone — within the table's memory limits; otherwise the batch goes through Raft, not pipelined | `Engine::try_write_in_memory`: `true` with `write_held`'s contract (the effective view after the batch, the certified history), `false` with nothing changed; `CHost::effect` tries it for the acquire kinds in `InMemory` mode (`in_memory_for`, `effect_mem_c`), then the proposal | `Engine` (host trait); `scheduler.rs` |
| [PL-8b; 3b, the user's decision of 2026-11-02; findings.md T-5] a write through Raft that writes CF_LOCK at a key drops the key's table entry, so the effective view is the batch's (`write_held`'s contract). TiKV marks and drops the entry for `Put` / `Delete` on CF_LOCK alone: a re-lock that fell back to Raft (`Modify::PessimisticLock`) leaves the older table entry in front | `write_held` / `write`: the view after is `view_after(view, batch)` | `Engine` (host trait) |
| [PL-8c] the table's keys are distinct, hosted here, encoded, each holding a pessimistic lock in the effective column; the table can be lost (a step-down: `clear_in_memory_pessimistic_locks`; a flashback), its locks leaving the effective column with nothing written | `Engine::mem_seq`, `Engine::table_facts` (`table_ok`); `Engine::lose_mem_locks` (the T1 interface, as `write`: the history it is given explains the lost view, a `PessimisticRollback` per lost lock, `mem_table.rs`); the sequential driver `drive_lose_mem_locks` | `Engine` (host trait) |
| [PL-8c] the concurrent host's table is not lost while it runs commands: a step-down is modeled between the sequential host's steps (`drive_lose_mem_locks`). In TiKV a step-down makes every in-flight proposal fail (the term changed: PL-7's refusal) and a read of the table after it fail its term check (`StaleCommand`); modeling it in `CHost` would have the loss change the slices of keys another command holds, which the latches' tokens forbid | — (not modeled in `CHost`) | `scheduler.rs` |
| range scans (`scan_locks_from_storage`) | not read by the verified region: the read phase of a resolve (`ResolveLockReadPhase`) is a trusted `ReadCommand`; what the write phase needs of its result is the write phase's gate | G12; roadmap (open items) |

## 2. The codec (`surface/codec.rs`)

| what the host provides | the verified side reads it as | stated in |
|---|---|---|
| the key encoding (`Key::from_raw`, `append_ts`, `decode_ts`, `truncate_ts`, `is_encoded_from`) | `enc_key` / `dec_key` / `with_ts` / `ts_of` / `user_of`: injective, order-preserving, inverses (`axiom_*` in `codec.rs`) | C1 |
| the record encodings (`Lock::to_bytes` / `parse`, `WriteRef::to_bytes` / `parse`) | `lock_of` / `write_of` read the bytes back as the record; the size bounds `lock_bytes_len` / `write_bytes_len` (`LOCK_BYTES_OVERHEAD`, `WRITE_BYTES_OVERHEAD`) | C1; `trusted.txt` (`to_bytes`, `parse`, `is_protected`, `protected_marker_vec`) |
| the key hash of the latches (`farmhash`) | `key_hash`: an uninterpreted function (the latch proof needs equality of equal keys only) | T2 (`storage/txn/latch.rs`) |

## 3. The scheduler and the concurrency manager

| what the host provides | the verified side reads it as | stated in |
|---|---|---|
| each command runs under latches on its keys; the latch queue (`Latches`) | the sequential model of `acquire` / `release` (`storage/txn/latch.rs`), which from T2-1 on yields the ownership tokens of the hashes a command owns (`coupling.md` §4.7; T2-2 ties their values to the store's slices); a command's chain certified at its snapshot holds at its effect because the batches in between do not concern its keys (`lemma_*_chain_stable`, `untouched`) | roadmap §3.4, §4.5 |
| the concurrency manager's `max_ts` | bumped (`update_max_ts_*`), never read for a decision under the classic gate; its lock table is empty under the classic gate — [T3b-1] the shim now holds a working table with the fence contract (`shims/concurrency_manager.rs`, roadmap T3b-1), used once T3b-2 widens the gate | `trusted.txt` (`update_max_ts_prewrite`, `_cleanup`, `_check`), RL1's twin |
| the status cache (`TxnStatusCache`) | written with stable facts only (`known_txn_status`: the commits a command performed or found, `theorem_no_reversal`) | `WriteResult.known_txn_status` in the commands' `cert` |
| the process-wide feature switch (`tls_can_enable`) | off: `!features_enabled()` (no last-change hints) | H1 |
| the next command of a multi-phase resolve (`ResolveLockReadPhase` ↔ `ResolveLock`) | built by trusted helpers (`next_read_phase`): a host `Command` | `trusted.txt` |
| [T2-3b] a command finishes on the path that executes it: `on_read_finished` / `on_write_finished` / `check_task_deadline_exceeded` are called for a command whose task the host took (`next_ready`) and which the host is not holding in the pool; the finishing path owns the callback (upstream's `try_own` before processing) | the handlers' preconditions: `slotted(cid)`, `ctx_of(cid).task is None`, `ctx_of(cid).cb is Some`, `cid` in no pooled task | `scheduler.rs` (`requires`); `coupling.md` §4.9 |
| [T2-3b] the engine reports a determined write outcome; a result to reply with exists; no pessimistic lock is acquired by the gated commands | `on_write_finished` requires `result is Err ==> !undetermined(e)` (`is_undetermined_error` reads the engine's kind), `pr is Some \|\| ctx.pr is Some`, `new_acquired_locks` empty; `on_acquired_locks_finished` under an `assume_specification` (returns at once) | `scheduler.rs`; `trusted.txt` |
| [T2-3b] the host's deadline event for a parked command, at any time (`host_deadline_exceeded`); the pre-check and the deadline wait as the parked list (`fail_fast_or_check_deadline`, `SchedPool::parked`) | the callback taken and answered `DeadlineExceeded`; the invariant holds; the woken command finishes with the same error (`acquire_lock_on_wakeup` → `finish_with_err`) | `scheduler.rs` (T9-hook) |
| [T2-3b] the scheduler is built by `new_for_port` on well-formed latches with empty queues (`Latches::new`); the constructor's shims (atomics, mutexes) are outside the verifier's view | the constructor's interface (the given latches, the allocator at zero, the slots and the pool empty) and `lemma_new_inv` | `trusted.txt` (T9-ctor) |
| [T2-3c/d] a request of an admitted kind (a commit, cleanup, rollback, status check or lite resolve) arrives ready at the store with its evidence (`ready.rs::cmd_ready`: the client's and the TSO's facts of §4), acting for transactions no live command acts for; the callback handed to the scheduler is the request's (its result type's variant) | `Host::arrive`'s preconditions; `host_inv`'s live-command clauses (`coupling.md` §4.10) | `scheduler.rs` (`requires`) |
| [T2-3d] the request about to run fits the byte counter at the view it snapshots (a status check's pushed record: `push_cost`) | `Host::run_next`'s precondition (`cmd_view_ok`) | `scheduler.rs` (`requires`) |
| [T2-3c] the host runs the steps one at a time (the pool's tasks, the engine's snapshot and write, the deadline timer) | `Host::{run_next, effect, deadline}`: each an atomic step of the model; the executing path owns the context after its snapshot (`try_own_hook`) | `scheduler.rs`; roadmap §5 T2-3 |
| [PL-6] the lock-wait queues build a resumed acquire (`AcquirePessimisticLockResumed`) from the waiters they wake: one waiter per released key (`pop_for_waking_up`; several only when the waiters' own requests are shared locks — "when multiple entries exist, all must be shared locks", `is_shared_lock` being the request's flag, `scheduler.rs:2130` — and shared locks are outside the gate), so the items' keys are distinct (corrected 2026-11-02: first written as "when the released lock is shared"; TiKV breaks the contract for shared-lock waiters in force-lock mode, findings.md T-7); each item is a woken waiter's own request (its fields the client's: the acquire's request contract of §4, per item) and its transaction began. What the queues do besides — who waits, when a waiter is woken, deadlock detection, timeouts — is liveness and is not claimed: a waiter never woken is a request never answered | the arrival preconditions of both hosts: `cmd_ready` / `cmd_stable` of the resumed acquire is `res_static` (every item's `item_static`, the keys distinct across the items) and `res_begun` (`surface/resumed.rs`); the command's gate `res_gate` follows | `ready.rs`, `resumed.rs` |

## 4. The client (TiDB) and the TSO

| what the host provides | the verified side reads it as | stated in |
|---|---|---|
| timestamps from the TSO | positive, strictly increasing: `Begin{t}`, `Snapshot{ts}`, `IssueCommit{t, ts}` at the environment node (`compose_bridge.rs`: `lemma_env_begin`, `lemma_env_snapshot`, `lemma_env_issue_commit`); a commit timestamp is never a begun transaction's timestamp (`wf`) | roadmap §3.6; `model.rs` |
| [MS-1b] the client's claims at `IssueCommit{t, ts}`, by home: `t` pending and unpushed at its primary's store, every key of `t` locked by `t` at the key's home, no async lock of `t` at any key it may lock (the client asks the TSO only after a fallback), [T4c] a pessimistic transaction's conversion claim at the homes; at a cancellation: pending at the primary's store, no async lock | `issue_premises` / `no_async_lock` / `pess_issue_ok` (`compose_bridge.rs`): the `requires` of `Engine::issue_commit`, `CHost::env_issue_commit`, `drive_issue_commit`; `txn_local` on `drive_run` (a transaction of this store's keys has no lock elsewhere) | port-audit §4.107 |
| [MS-3] another store's step, relayed by the cluster (raftstore): store `j`'s verified instance took a supported action (not `GcFence`) whose local guard held of its projection, with its evidence at the composed run — each store's own proof establishes this of its steps (`lemma_store_segment`) | `other_step_ok` (`compose_bridge.rs`): the `requires` of `Engine::other_step`, `CHost::env_other_step`, `drive_other_step`; the other stores' logs gain the segment (`others_after`), their evidence only grows (`others_grow`) | port-audit §4.110 |
| a prewrite names the transaction's primary, its data keys, a floor (`min_commit_ts`) and a TTL | the request-shape premise of `Prewrite` (`muts_hosted`, `floor_of`, G3, G5, G7) | G3, G5, G7 |
| a commit carries the primary's reply for secondaries | `commit_evidence`: `authorized(log, t, cts)` (the store's `commit_auth` after `ObserveStatus`) | C4 |
| a cleanup / check names the transaction's primary | the request-shape premise (`check_ready`: `k == c[t].primary`); the lock's own `primary` field is checked by `verify_is_primary`, not coupled | G8, G9 |
| a rollback / resolve of a secondary follows a decision against the transaction | the evidence `decided_against`: the primary's abort observed into the store's history (`abort_auth`) or the client's cancellation (`Cancel{t}`, `lemma_env_cancel`) | `abort_evidence_keys`, `resolve_evidence` |
| [T3b-2] a commit timestamp is asked of the TSO for a classic transaction only; the abort-side commands (cleanup, check, rollback, resolve of a rolled-back lock) act on classic locks | `CHost::env_issue_commit` requires "none of `t`'s locks carries a minimum"; `drive_run` requires no minimum in the run; `cmd_view_ok` / the drivers require `classic_lock(v, k)` at the keys the command may roll back (the premise stands until T3b-4 brings the async locks' resolution and `check_txn_status`'s "never roll back an async lock") | `ready.rs` (`cmd_view_ok`), `scheduler.rs`, `drivers.rs`, `views.rs` (`classic_lock`) |
| [T3b-4 step 2a/2b] the async commit's decision: the client (or the resolver) aggregates the prewrite replies — every key of `t` locked by `t` with a minimum — and decides at their maximum, for a transaction it neither committed nor cancelled; a second decider computes the same maximum | `CHost::env_arrive_decided` (since W7 of dist-spec.md §7.16: the decision arrives with the commit command that carries it, and the hook takes that command; it was `env_decide_async`) / `Engine::decide_async` require `decided_at(log, t, ts)` (idempotent: nothing recorded) or `decide_fresh`: the aggregate on the store's projection (`locks[k] == t`, `mins ∋ k`, `mins[k] <= ts`, one `mins[k] == ts`), the primary's lock floor at most `ts`, `begun`, `!cancelled`, `t` neither committed nor aborted; recorded as `DecideAsync{t, ts}` at the primary (`lemma_decide_composed`), which is the commits' authority (`ResolveCommit` at every key, the primary's included); the decision's own ticket replaces the TSO's (`run_wf`: never both) | `scheduler.rs`, `store.rs`, `compose_bridge.rs` |
| [T3b-4 step 2b-3] the resolver's rollback status of an async transaction follows its fence: a resolve (`ResolveLock`, `ResolveLockLite`) rolling back a key of `t` carries, at `t`'s primary, the fence (`fenced_at(log, t)`: `check_secondary_locks` found a secondary unlocked and fenced it) whenever the primary is async-locked by `t`, and elsewhere the decision against `t` or the fence | `resolve_evidence_at` / `resolver_abort_evidence_keys`; the client's own `Rollback` / `Cleanup` keep the classic-lock premise (`rollback_gate`, `cmd_classic`): the client rolls back its async locks only after its fallback | `compose_bridge.rs`, `ready.rs`, `commands/rollback.rs` |
| [T3b-4 step 2b-3] `check_txn_status` with `force_sync_commit` is the client's, after its fallback: the lock it forces the classic path on is a classic one (TiKV's client sets the flag only when its own prewrite fell back) | `check_gate` requires `force_sync_commit ⇒ classic_lock(v, primary_key)`; without the flag an async lock stutters (`lock_exists_outcome`) | `commands/check_txn_status.rs`, `ready.rs` (`cmd_classic`) |
| [T3b-5 step 3c-ii] the mark of a mismatching async lock is no premise: a protected rollback (the check's, the cleanup's, the fence's) marks another transaction's async lock at the key when its minimum is at or below the rollback's timestamp (`mark_rollback_on_mismatching_lock`, verified); what remains classic is the client's own `Cleanup` / `Rollback` (the rows above) | `mark_ok` in the outcomes; `mismatch_classic` / `mismatch_classic_t` deleted from every gate and chain; the byte room for the mark joins `cmd_view_ok` (§3.y) | `surface/abort.rs`, `ready.rs` |
| [T4c] an optimistic request (no `for_update_ts`) is an optimistic transaction's: the optimistic and one-phase prewrite requests, and the commit timestamp the classic line asks of the TSO, are of a transaction outside `cfg.pessimistic` (a pessimistic transaction's prewrite always carries its `for_update_ts`) | `prewrite_ready`, `prewrite_ready_1pc`, `prewrite_static`, `prewrite_static_1pc`: `!cfg.pessimistic.contains(start_ts)`; [T4c-H3h] the ticket issue by the kind: a pessimistic transaction's `pess_issue_ok` (no pessimistic lock left at its keys, the commit timestamp above their conflict points: the client asks for it after its prewrite replies and its last acquire) | port-audit §4.93 |
| [T4c; **withdrawn at PL-2, 2026-11-02**] P-1: a pessimistic lock is acquired only while its transaction is pending at the store. The fix of T-3 took the half on the key's own records (the acquire refuses its transaction's commit); PL-2 took the primary's half: a late acquire on the primary of a transaction its client gave up is now part of the proof (the Couple's `giveup_lock`), and the row below is what excludes its harm | — | `pessimistic.md` §5.9 |
| [PL-2] the client does not commit a transaction after its own rollback of it, and a resolver commits only on a commit status (TiKV's stated assumption: `BatchRollback` is "called only if the transaction is known to fail", so its record is not protected and may be collapsed) | at the effect of a commit, a resolver's commit and a one-phase write: the transaction is not one its client gave up (`cmd_not_given_up`; the store records the give-up when the client's rollback finds the primary's lock missing: `Proj::gave_up`). The scheduler hosts read it at the effect (`ready::premise_not_given_up`, trusted, as the T9 premises); the drivers carry it in their readiness (`commit_ready`, `lite_ready`, `resolve_ready`) | `ready.rs`, `pessimistic.md` §5.9 |
| [T4c] a pessimistic transaction prewrites at its latest `for_update_ts`, and its acquires' and prewrite's minima are `for_update_ts + 1` (client-go): so the transaction's pessimistic lock at a secondary carries a floor no higher than the prewrite's (the transaction's floor), which TiKV's conversion keeps as the larger of the two | [T4c-H3l] the acquire's request: its minimum puts a floor at most its transaction's (`acq_static`: `floor_of(start_ts, min_commit_ts) ≤ initial_floor`, a static premise checked at arrival). The Couple carries it: a pessimistic lock record at a secondary has a floor at most its transaction's (`lemma_pess_floor`), which the conversion reads. No view premise on the prewrite (`pp_premises` reads no view), nothing assumed at the concurrent host's snapshot (until H-3l: `pp_premises`' view clause, and on `CHost` `cmd_view_ok`'s `pp_floor`) | port-audit §4.99, §4.103, §4.104 |
| [T3b-5 step 3c (C)] a prewrite's `primary` is the transaction's primary key (TiDB names its primary in every prewrite; the lock written on the primary then names the key, which is what `rollback_lock` protects): the lock on a transaction's primary names it | `prewrite_static` / `prewrite_ready` require `kid(enc_key(primary)) == cfg.c[t].primary`; the Couple's clause `enc_key(lock.primary) == kof(k)` on a primary's own lock, established by the prewrite certificates and read by `lemma_own_protected_of_couple` | `ready.rs`, `drivers.rs`, `couple.rs`, `abort.rs` |
| [T3b-4 step 2b; T3b-6] the async run's fence: the manager's token (read-paths.md). Every read pushes `max_ts` to its timestamp and checks the memory lock table before its snapshot, and the store keeps the fence token of every read it records; the async prewrite's minimum is above every recorded read at its data keys (`fenced`, off the key guards it hands the write) | `read_snapshot` takes the read's `Fence` (`cm_peek_key`, the lock found let through); the engine's `fenced(g)`: a trusted host contract (the manager's argument, `lemma_fence`, applied to the kept tokens); the premise "no read at a key of `t`" withdrawn; `drive_async_run` still requires a fresh run (no rollback or fence record at those keys) | `store.rs`, `drivers.rs`, `shims/concurrency_manager.rs` |
| [T4d-4] the manager's fence over the protected rollbacks: TiKV's writers of a protected rollback (`Cleanup`, `CheckTxnStatus`, `CheckSecondaryLocks`) push `max_ts` to the rolled-back transaction before writing it, and an async lock's minimum is above the `max_ts` it read, so no protected rollback at the lock's key stands at or above its minimum (what an unmarked async record needs, `lock_marks_ok`). A host contract by the user's decision (2026-10-31); a ghost `max_ts` through the three commands would prove it | `Engine::rb_fenced(g)` (`store.rs`): `no_protected_rb_from(view, g.key, published minimum)`; read by `drive_prewrite_pess_async` for each converted async record (`pa_pre`); [T4d-4b] the hosts' effects: `premise_pess_async_rb` (§3.u), every async record of the chain, guarded or not | `store.rs`, `pess_async.rs`, port-audit §4.116–§4.117 |
| [T4d-4] client contract P-3 (findings.md T-4): a pessimistic transaction's async-commit (or one-phase) prewrite carries a `for_update_ts` at least each of the transaction's own pessimistic locks' on its keys. TiKV computes the async minimum from the request's `for_update_ts` while the record keeps the larger; stock TiDB keeps the contract on the paths tried (it takes a fresh `for_update_ts` after `LockedWithConflict`) | the `requires` of `drive_prewrite_pess_async`; `pa_pre`'s P-3 clause; [T4d-4b] the hosts: `cmd_view_ok`'s `pp_p3` (§3.y), carried by `exec_ok`; [T4d-5e] the one-phase request's too (`onepc_p_chain_pre`) | findings.md T-4, port-audit §4.116–§4.121 |
| [T3b-6, P1] a stale read (`ctx.stale_read`) does not push `max_ts`; its timestamp is at or below the region's `safe_ts ≤ resolved_ts`, and the resolved-ts advancer pushes `max_ts` to its PD timestamp before advancing (`components/resolved_ts/src/advance.rs:124`, closed on failure) — the fence is the advancer's | outside the port's read gate (`pg_gate`: no stale reads); recorded, not proved (read-paths.md §1) | — |
| [T3b-6c-1] a read's timestamp is the TSO's (`Snapshot{ts}` on the environment's log, `snapshotted`) and its key is hosted by the store: the environment's premises on the concurrent host's `read_snap`, like a command's arrival premises | `CHost::read_snap` requires `snapshotted(env, ts)` and `mine(cfg, 0, kid(key))` on the locked engine | `scheduler.rs` |
| [T3b-6c-2] ~~a client resolving an async-commit transaction's primary by rollback does so after the transaction's prewrite replied: no resolver of `t` is live while `t`'s async prewrite is in flight~~ — **withdrawn by C-2 (2026-10-27)**: the resolver's arrival evidence at a primary is the store's abort authority or a fence (client-model.md §6), which no effect takes away | ~~`effect_disjoint` assumed at the effect~~ (none) | — |
| [T3b-6, P2] after a leader change the new leader serves no async-commit / 1PC prewrite until its `max_ts` is synced from PD (`max_ts_sync_status`, `commands/prewrite.rs:569` at the pin) | one store's manager in the port; a leader change is outside T3 (read-paths.md §1) | — |
| [T3b-4 step 2b] the sequential host's commands are TSO-ticketed (`Host::arrive`, `theorem_host`): a decided timestamp may coincide with another transaction's commit timestamp, which the sequential host's kept-readiness argument (exclusion by timestamp) does not cover | `cmd_ticketed(env, cmd)` on arrival and in `host_inv`; the concurrent host (`CHost`) carries the stable part alone and takes decided commits (its evidence: `commit_evidence_at` = the ticket, or the decision with the primary's authority) | `ready.rs`, `scheduler.rs` |
| [T4a; superseded by T4b–T4d] the ports' transactions are optimistic: no request carries a `for_update_ts` (the spec's pessimistic actions are not ported yet) | `single(cfg)` (the ports' configuration) has `cfg.pessimistic` empty; the bridge reads from it that no pessimistic lock or conflict point stands (`lock_order` at a lock is at its start; a fallback's witness is not a pessimistic lock), and `IssueCommit` needs no `cp_ok` claim | `compose_bridge.rs` (`single`); lifted in T4b / T4c (pessimistic.md §4) |
| a resolver carries each transaction's status read at its primary | `ResolveLockLite`'s / `ResolveLock`'s status (G11, G12): a commit timestamp above the start timestamp, or none | G11, G12 |
| the clock a request carries (`current_ts`) | the TTL check compares the lock's physical time plus TTL with it; not modelled as a spec clock (a host fact: the reply when not expired) | `cleanup_outcome`, `lock_exists_outcome` (`expired`) |
| the key type of the status map obeys the hash-table key model | `obeys_key_model::<TimeStamp>()` (an `assume`, vstd's requirement for a user key type) | `trusted.txt` |

## 5. What is not taken on faith

The certificates (`surface/couple.rs`, `surface/abort.rs`), the bridges (`surface/segments.rs`, `surface/abort.rs`), the
composition (`surface/compose_bridge.rs`, `protocol/TiKV/compose*.rs`) and the drivers (`surface/drivers.rs`) are
verified at Verus's default resource limit; the spec's safety (`protocol/TiKV/safety.rs`) is proved, not model
checked. The audit index ([audit-surface.md](audit-surface.md)) lists every definition the final theorem's
statement depends on; the manifest every trusted item.

### 3.x [T2-4b] The allocator does not wrap

The concurrent scheduler's cid allocator (`CParts::gen_id`, upstream's `AtomicU64::fetch_add(1)`) is assumed never to reach `u64::MAX` within a run (an `assume` in the atomic's ghost block, `[T9-assume]`). Upstream wraps silently, after which cids repeat and the task slots' keys collide; the fine invariant bounds every issued, slotted and releasing cid by the allocator, which a wrap would break. 2^64 commands is out of reach in practice; the assumption is listed, not hidden.

### 3.y [T2-4c] The check's byte bound at its snapshot

`CHost::run_next` assumes `cmd_view_ok(cmd, v)` of the view it snapshots (`check_view_ok`: for a `CheckTxnStatus`,
the pushed lock record fits the byte counter, `push_cost ≤ usize::MAX`). The sequential host states it as
`run_next`'s precondition; on the concurrent host no caller can state a premise of the shared view, and the bound
is not framed by other commands' effects (a push at the same primary re-encodes the lock), so it stays a premise
at the point where the view is read. The other premises of the sequential host's steps (readiness, disjoint
transactions) are the arrival event's preconditions under the engine's lock (coupling.md §4.14); this one is the
remaining listed assumption of the concurrent host.

[T3b-5 step 3c-ii] The bound covers the mark of a mismatching async lock as well: for a `CheckTxnStatus` the
rollback record and the marked lock (`rollback_cost + mark_cost(kb, lock)` under a lock at the primary), for a
`CheckSecondaryLocks` the fences and the marks (`csl_keys_cost + csl_marks_cost(keys, v)`); the cleanup action's
bound is conditional on a mark being due (`marks ∧ protect_rollback`), which every caller discharges — the
resolver's cleanups are unprotected, the client's `Cleanup` keeps its classic premise.

[T4c-H3k] widened the assumption with a pessimistic prewrite's floor premise (`pp_floor`); [T4c-H3l] removed it again.
The floor is now the Couple's, established from the acquire's request contract (port-audit §4.104), so the assumption
covers the byte bounds alone, as before.

[T4d-4b] widened it with the client contract P-3 for a pessimistic prewrite (`pp_p3`, §3's table: the transaction's own
lock at each of the request's keys was taken at a `for_update_ts` no larger than the request's). It is a statement about
the client's request against the view, like the byte bounds; `exec_ok` carries it from the snapshot to the effect.
[fix T-4] (2026-11-01, `fixes.md` §1) removed P-3: the port computes the minimum from the converted lock's
`for_update_ts`. In its place `pp_futs` (`own_futs_ok`) bounds the transaction's own locks' `for_update_ts` below the
maximum timestamp, an arithmetic premise of the same kind as the byte bounds.

### 3.z [T2-4g] The prewrite's premises at the arrival event

A prewrite delivered to the concurrent host (`CHost::env_arrive`) carries, as the stable part of its readiness:
the request's shape (`prewriter_gate`'s static clauses: an optimistic request with no secondaries and no 1PC, the
assertion level off, the mutations encoded, distinct, plain, within the byte counter in any order, the TTL below
the bound), its mutations hosted here for a known transaction with the configured floor, and the evidence
`begun(env, start_ts)` (the TSO began the transaction). [T3b-5] The keys need no freshness for the start timestamp:
a commit record at it is TiKV's overlapped write, which the node-log guard admits (`installed[(u, k)] <= t`). The
pessimistic lock-wait queues are the gate's empty shim (`LockWaitQueues::new_for_port`), so the scheduler's finish
asks nothing of a prewrite's new locks.

### 3.u [T3b-6c-2] The async prewrite in the concurrent host: two premises (the first discharged, F-WR)

**The fallback's record.** The port's `prewrite` action ensures of every error that nothing was written, or that
the fallback's classic record was (`prewrite_step`'s `Err` clause). Its `write_lock` puts the classic record before
returning `CommitTsTooLarge` (its postcondition: `too_large(r) ==> lock_batch(..)`), and no other path of the action
yields that error. Until F-WR the action's early error paths — `load_lock`, `check_lock`, `check_for_newer_version`, the
codec's `to_raw`, `update_max_ts_prewrite`: nine `?` sites — left their error kinds unconstrained, so the stronger
clause (the fallback error only with the record written) was not carried through `prewrite`'s contract. The effect's
async arm needs it of the chain's fallback step: the fallback's record is the witness the classic steps after it
refer to (`fb_witness`). It was stated once as a trusted proof function, `premise_fallback_wrote`, called by both hosts'
effects; witnessed at runtime by harness scenario AG (a request whose `max_commit_ts` is below its minimum falls back,
and its lock lands classic).
**[F-WR] Discharged, 2026-10-31.** `mvcc::ordinary_err(e)`: neither `NotInShrinkMode` nor `CommitTsTooLarge`. The three
admitted conversion facts (`axiom_error_from_kv` / `_codec` / `_txn_types`, already there for `NotInShrinkMode`) now
state `ordinary_err`, as do the reader's thirteen error clauses, `next_last_change_info`, the prewrite's trusted helpers
(`update_max_ts_prewrite`, `box_error`, `other_error`, `lock_info`, `write_conflict_error`: each builds one fixed kind) and
the verified checks (`from_mutation`, `check_lock`, `check_for_newer_version`, `amend_pessimistic_lock`). The four step
specs' `Err` clause then reads `(new == old && !too_large(r)) || (too_large(r) && <the record written>)`, and the four
statements follow from the chains alone: `lemma_fallback_wrote`, `lemma_1pc_fallback_wrote` (`surface/effects.rs`),
`lemma_pess_fallback_wrote` (`surface/pess_async.rs`), `lemma_pess_1pc_fallback_wrote` (`surface/onepc_pess_host.rs`), proof
functions with the premises' statements (trusted manifest 332 -> 328). The trust left is per conversion or helper, each a
one-line body that builds a fixed error kind.
[1PC-4b] The one-phase request needs the same of its chain (`lemma_1pc_fallback_wrote`, `onepc_fb_wrote`): the
fallback step that reports `CommitTsTooLarge` wrote its classic record (the witness of the raised secondaries'
`fallen_back` is the primary, whose record is then classic), and no step after it reports that error — after the
fallback the request is two-phase and `write_lock` computes no minimum.
[T4d-4b] A pessimistic transaction's async request needs the same of its chain (`lemma_pess_fallback_wrote`,
`pess_fallback_wrote`, `surface/pess_async.rs`): the pessimistic branch of `write_lock` puts the two-phase record before
returning `CommitTsTooLarge`. It needs one more: the manager's fence over the protected rollbacks (the row of
`Engine::rb_fenced` in §3's table) for every async record the chain wrote, those before a fallback included — the command
drops their key guards on the fallback, so `rb_fenced`, read off a guard, does not reach them; the effect writes them all.
Stated of every chain the certificate exhibits (`premise_pess_async_rb`, `pess_async_rb`); TiKV's argument is the
guarded one's (the record's minimum is above the `max_ts` it read, a protected rollback's writer pushes `max_ts` first,
the latches keep the key's records from the snapshot to the effect). Both hosts' effects call the lemma and the premise; the
sequential driver (`drive_prewrite_pess_async`) ends its run at a fallback instead, writing nothing.
[T4d-5e] A pessimistic transaction's one-phase request needs three (`surface/onepc_pess_host.rs`): the fallback's record and
no later `CommitTsTooLarge` (`lemma_pess_1pc_fallback_wrote`, as `lemma_1pc_fallback_wrote`; a premise until F-WR); the manager's fact over the
protected rollbacks at each step's reported minimum (`premise_pess_1pc_rb`, as `premise_pess_async_rb`); and no rollback
record at the one-phase commit timestamp on a converted key (`premise_pess_1pc_fresh`). The last is TiKV's own claim — its
comment on `handle_1pc_locks`: "Transactions committed with 1PC should be impossible to overwrite rollback records" — which
the optimistic prewrite secures by its newer-version check and the pessimistic one skips for a key it holds (candidate P-4,
pessimistic.md §5.7). Both hosts' effects call the three (the first a lemma since F-WR).

**No live command of an async prewrite's transaction.** The resolvers' evidence for a rollback at a transaction's
primary (`resolver_abort_evidence_keys`, `resolve_evidence_at`: `begun`, and a fence if the transaction's own async
lock stands there) is stable under the other effects because no effect installs an async lock of *that*
transaction — until its own async prewrite does. A `ResolveLockLite` / `ResolveLock` rolling back transaction `t`
at its primary, arrived before `t`'s async prewrite lands, would then roll back an async primary lock without a
fence: TiKV's `cleanup` (the resolve's rollback path) does not read `use_async_commit`; what prevents it is the
client — TiDB's resolvers of an async-commit transaction follow `CheckTxnStatus` (which leaves the rollback record,
the fence, when the primary's lock is missing) or `CheckSecondaryLocks`, both after the prewrite's reply. The
atomic invariant takes it as a premise at the effect (`effect_disjoint`: an async prewrite in flight shares no
transaction with another live command or pending arrival; `sched_ghost.rs::ghost_ctx_effect`, an `assume`); the
sequential host has it from `host_inv`'s `txns_disjoint`. Contract-level, as P1 and P2: not a TiKV bug, a
dependency on the client's order, made explicit by the proof.

**[C-2, 2026-10-27] The premise withdrawn.** The client's order is now a theorem (client-model.md §6,
`lock_resolver.rs`): a rollback-resolve is issued only with the abort authority or a fence of its transaction. The
port asks exactly that at the arrival (`resolver_abort_evidence_keys`, `resolve_evidence_at`: at the primary
`begun ∧ (abort_auth ∋ t ∨ fenced_at(t))`, no clause on the locks), which every effect keeps — the authority is
untouched by `log_frame`, the fences grow — so `lemma_stable_kept` needs no disjointness and `effect_disjoint` is
gone, with its `assume`. The certificate admits the case the old clause excluded: a rollback at the primary under
the authority with the transaction's own async lock standing is `ResolveAbort{t, primary}` (the spec's guard:
the authority and `aborted`), not `AbortPrimary` (`abort_action` takes the evidence). TiKV's `cleanup` still
does not read `use_async_commit` on that path; what makes it safe is that an abort-authorized transaction never
commits (`run_wf`, from `authority_sound` and `wf`), so the async lock it releases is not a decided one.

### 3.v [1PC-4c] One-phase requests in the concurrent host: no host event cancels

A one-phase request's readiness reads `!cancelled(t)` (`cmd_stable`): the store decides the transaction, and the spec's
`DecideAsync` refuses a cancelled one. Readiness must survive every environment event, so `env_grows` now keeps the
cancelled set equal rather than growing: none of the host's events (`begin`, `snapshot_ts`, `issue_commit`) cancels. A
host that adds a cancellation event must give it the client contract the proof isolates — a client does not give up on
a one-phase transaction whose request may still be, or has been, executed (findings.md T-2, client-go#2062). The
store's half also carries `onepc_prims_ok` (no one-phase transaction holds its primary with a minimum), kept by every
effect through `mins_frame` and the one-phase effect's end state, and assumed of the store a host starts from
(`Host::new`, `CHost::new`).

### 3.w [T3b-5] The overlapped-rollback premise at the snapshot (until T3b-5 step 3)

`cmd_view_ok` gains `cmd_overlap_free(cmd, v)`, assumed with it at the view a command snapshots (`CHost::run_next`,
§3.y's `assume`) and carried in `exec_ok` to the effect: a commit writes at a version of each key holding no
rollback of that timestamp's transaction (`!rolls_back`), a rollback (cleanup, rollback, check, the fence, a resolve
without a commit timestamp) at a version holding no commit record (`slot_free`). TiKV handles both cases — the
commit sets `has_overlapped_rollback` on its record when the lock was marked, the rollback becomes a flag on the
overlapped record (`make_rollback` with the overlapped write) — and step 3 proves those paths and withdraws the
premise. Until then the freshness facts the certificates read (`fresh_at` at a commit, `fresh_start` at a
rollback) come from this premise and the lock order (`run_wf`: an installed version of a locked key is at or below
the locker's start timestamp, a ticket above its transaction), no longer from the TSO tickets' uniqueness, which a
decided timestamp (T3b-4) breaks.

[T3b-5 step 3c-i] The abort arms of the premise narrowed to `overlap_protected(v, kb, start_ts, protect)`: only where
TiKV's rollback would be unprotected (the transaction's own lock at a secondary; a missing lock under the
`Rollback` / `ResolveLock` / `ResolveLockLite` commands' unprotected cleanup) is "no other transaction's commit record
at the start timestamp" still asked; the protected cases are certified. The commit arm is unchanged until T3b-4's
decided commits.

[T3b-5 step 3c (C)] The abort arms withdrawn: an unprotected rollback over another transaction's commit record
writes no record (the own lock at a secondary goes as `ResolveAbort` then `Collapse`; a missing lock collapses an
earlier rollback or stutters), certified without a premise. `cmd_overlap_free` keeps the commit arm alone
(`!rolls_back` at the commit timestamp, 3b's). What took the premise's place at the primary is a clause of the
Couple fed by the prewrite's client contract (§4: the request's primary is the transaction's).

[PL-9a, 2026-11-02] The commit arm proved for a ticketed commit (its commit timestamp the TSO's ticket): a rollback
record at `(k, commit_ts)` is a spec rollback or a fence of the transaction begun at `commit_ts` (the Couple; `run_wf`:
their transactions began), and a ticket is never a begun transaction's start (`run_wf`, the TSO's uniqueness):
`lemma_commit_overlap_free`. `CHost::run_next` now assumes `view_premise` — `cmd_view_ok` with the overlap freedom of
a ticketed commit left out — and derives `cmd_view_ok` (`lemma_view_ok_of_premise`). What stays assumed of the arm: a
commit at an async decision (its timestamp computed from the locks' minima, so possibly another transaction's start)
and the resolvers' commit arms. TiKV's own answer there: a protected rollback is below every async minimum (the
manager's fence, `Engine::rb_fenced`), an unprotected one may be overwritten ("a non-protected rollback record is ok
to be overwritten", `mvcc/txn.rs:215-218`). `Host` keeps the whole premise as its `run_next` precondition (its caller
states it).

[PL-9(i), 2026-11-02] The commit arms narrowed for every commit (the client's, the lite resolve's, the resolve's
committed locks): `commit_overlap_ok` asks only that where the commit writes (its transaction's prewrite lock, the
minimum at or below the timestamp) a rollback at the timestamp is a protected one over an async lock. That case is
proved: the lock's marks name it (`lock_marks_ok`'s M2', in `view_ok`), the commit flags its record
(`has_overlapped_rollback`) and the rollback survives as the flag (`lemma_commit_marked_from_view`; the folds take
`commit_key_ok` — no installed record at the timestamp, a rollback there marked — instead of the classic freshness,
`lemma_commit_segments_m`, `lemma_commit_log_composed_m`, the resolve's `rl_key_ok_of`). What stays assumed: an
**unprotected** rollback record at a commit's timestamp where the commit writes (and a protected one over a lock without
the async flag, which a ticketed commit never meets and a decided one should not). TiKV overwrites such a record ("a
non-protected rollback record is ok to be overwritten", `mvcc/txn.rs:215-218`) — the overwrite findings.md T-6 describes
for a pessimistic one-phase commit, here at an async decision. It is not modeled as a `Collapse` before the commit: the
Couple's abort clause ("an aborted transaction keeps its rollback record on its primary, or a version above its start")
would have to admit a version *at* the start, and with it the prewrite certificate would lose "not aborted" at the
primary — TiKV indeed accepts the rolled-back transaction's late prewrite after the overwrite, which the spec's final
abort does not. Harmless under the client contract of §4 (PL-2: no commit after the client's own rollback), but outside
the spec as it stands: the residual premise names it.

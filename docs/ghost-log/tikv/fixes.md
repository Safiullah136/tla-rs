# Fixes of the TiKV findings in the verified port

The fixes were made on branch `tikv-fix`, from `tikv-txn` `823c6ddd` (the source tree of `a0807fd9`, gate-ts102
green), and merged into `main` with the line on 2026-11-01. The port before them, `tikv-txn`'s, is a verbatim port: no
logic change, only syntax that Verus rejects. Each fix here changes TiKV's logic
on purpose. It is recorded with:
- the original line it replaces;
- the gate row it removes (`numbers/tikv.md` §6 on branch `paper-numbers`);
- the proof changes that make the fixed code verify;
- the patch against upstream master (`reports/upstream-drafts/tikv/patches/`).

The findings are those of `docs/ghost-log/tikv/findings.md`.

## 1. T-4: the async / one-phase minimum computed from the converted lock's `for_update_ts`

**The fix.** In `write_lock` (`storage/txn/actions/prewrite.rs`), `async_commit_timestamps` is passed
`for_update_ts_to_write` instead of `self.txn_props.for_update_ts()`:
- `for_update_ts_to_write` is the larger of the request's `for_update_ts` and the converted lock's;
- the converted record already carries this value.

So the minimum commit timestamp of a pessimistic async-commit or one-phase prewrite is now above the
`for_update_ts` of the lock it converts. One line upstream:
`reports/upstream-drafts/tikv/patches/03-async-min-from-converted-lock.patch`, against master `2ee9caf`; it is the
same line on v8.5.8.

The port also computes `for_update_ts_to_write` with the verified `ts_max` instead of `std::cmp::max`. The port's
specification of `cmp::max` is only "one of the two", which is the reason for the change. It is the same function and
a T9-call change (port discipline). The async path already uses `ts_max` for the same reason.

**The gate row removed.** P-3 (§6, 3b), the client contract "a pessimistic async or one-phase prewrite carries a
`for_update_ts` at least each converted lock's", is gone from every place it was stated:
- `cmd_view_ok`'s `pp_p3`, assumed at the concurrent host's snapshot (`CHost::run_next`) and carried in `exec_ok`;
- the precondition of `drive_prewrite_pess_async`;
- `pa_pre` and `lemma_pa_async_rec` (`surface/pess_async.rs`);
- `onepc_p_chain_pre` (`surface/onepc_pess.rs`);
- the requires of `lemma_pp1_effect` (`surface/onepc_pess_host.rs`).

**What replaces it.** An arithmetic bound: the transaction's own locks sit at a `for_update_ts` below `u64::MAX`.
TSO timestamps satisfy it, and the conversion computes `.next()` above the lock's value, which upstream asserts.
- **Where it is stated.** `own_futs_ok` (`actions/prewrite.rs`, opaque) is in the pessimistic prewriter's gate
  (`prewriter_gate`) and in `cmd_view_ok` (`pp_futs`), where it is read at the snapshot like the byte bounds.
- **Its gate category.** 3a row 10, the arithmetic and resource bounds.
- **What it leaves out.** It is no client contract: a client that sends an old `for_update_ts` no longer leads to a
  commit below the version it locked.

**The proof changes.**
- `write_lock` requires the converted lock's bound and ensures, for the async and the one-phase record, that the
  minimum is above the converted lock's `for_update_ts`.
- `prewrite_step_pess` (its async branch) and `prewrite_step_pess_1pc` gain the clause
  `own ==> min > l0.for_update_ts`, so the certificates read the fact off the step instead of off P-3:
  - `lemma_conversion_async_cert`'s premise `lock_floor(l) > lock.for_update_ts`, which is unchanged;
  - the one-phase chain's conversion.
- `prewrite` and `prewrite_with_generation` require `own_fut_ok` at their key for a pessimistic request.
  `Prewriter::prewrite` carries `own_futs_ok` in its requires and its loop invariant, and reveals it at each key.
- `pp_ready`'s universally quantified gate now takes `own_futs_ok` at the view as an antecedent.
  `pp_async_premises` and `lemma_pp1_effect` carry `pp_futs` at the snapshot, from `cmd_view_ok`.
- `lemma_pa_base`'s fallback branch spells out `pa_chain_inv`'s conjuncts, and the lemma gets
  `#[verifier::spinoff_prover]`. Without the P-3 clause in `pa_pre` the whole assertion no longer went through,
  although each conjunct did.

**Verified** with `verus-1018` at the default resource limit, the modules' own `rlimit` attributes unchanged: the 78
TiKV modules, 739 / 0 and 508 / 0, the same counts as at `a0807fd9`. The trusted manifest is unchanged at 328 items.
The `run_next` `assume` stays; it now holds the byte bounds, the overlap arm, `cmd_classic` and the `for_update_ts`
bound, and no longer P-3.

**Upstream checks:** §3.

## 2. T-3: the acquire refuses a transaction that committed the key; a commit at the primary replies success only for a transaction committed there

**The fixes.** Two local changes.
- **(a) The acquire** (`storage/txn/actions/acquire_pessimistic_lock.rs`). After its rollback checks, on a key whose
  newest record lies above the transaction's start, it looks up the transaction's own commit record
  (`get_txn_commit_record`). If there is one, it refuses with `Committed`, where it used to lock the key over that
  record:
  - under `allow_lock_with_conflict`, at the commit's timestamp;
  - otherwise, when the request's `for_update_ts` was at or above it.

  The state of the first variant (a pessimistic lock beside the transaction's own commit) no longer arises, nor
  does `rollback_lock`'s panic on it. Patch: `patches/01-acquire-refuses-own-commit.patch`.
- **(b) The commit** (`storage/txn/actions/commit.rs`). On the transaction's pessimistic lock at the lock's primary
  (`key.is_encoded_from(&lock.primary)`), it removes the lock and succeeds only if the transaction's commit record
  is there. Otherwise it replies `TxnLockNotFound` and writes nothing. At a secondary the stale lock goes as before,
  which is what resolve-lock needs. The second variant's harmful step, a success reply for a commit that did not
  happen, is gone. Patch: `patches/04-commit-primary-pessimistic-lock.patch`.

**The gate row narrowed.** P-1 (`acquire_pending`, §6 3b) keeps only its primary half: a fresh lock on a primary is
of a transaction neither committed nor aborted. Its other half, no record of the transaction on the key, is now the
acquire's own check (`no_own_commit` in `acquire_facts`, from which `lemma_acquire_cert` reads `!installed`).

**What stays, and why.**
- **The remaining state.** The primary half covers the second variant's state: an aborted transaction's
  rollback record on its primary, unprotected (`BatchRollback` with no lock there) and collapsed by another
  transaction's rollback, then the transaction's late acquire there. TiKV cannot see the abort once the record is
  gone.
- **Why the port needs the clause.** The Couple's clause "the lock on a transaction's primary is not an aborted
  transaction's" (T1c) is what certifies `CommitPrimary`.
- **The two ways out.**
  - Protect the missing-lock rollback that `BatchRollback` writes. This is TiKV's performance choice ("the rollback
    record needn't be protected").
  - Move "not aborted" from the Couple into the commit request's evidence. This restructures the coupling.
- **Taken at PL-2 (2026-11-02, not a fix: TiKV is unchanged).** The second way: P-1 is withdrawn. The store records a
  transaction its client gave up (the rollback that finds the primary's lock missing), the Couple says an aborted
  transaction's lock on its primary is a given-up one's (`giveup_lock`, with `giveup_plain`, `giveup_gone`,
  `push_held`), and the commit reads `!aborted` from that and the client contract TiKV states for `BatchRollback`: no
  commit after the client's own rollback (`cmd_not_given_up`; category 2). `prim_lock_live` left `store_facts`
  (pessimistic.md §5.9; coupling.md §4.39).

  Neither is done here.
- **What the fix still removes.** With (b), the harm the witness shows (a success reply with nothing committed) is
  gone. The state that remains is a stale pessimistic lock, which resolvers remove (`CheckTxnStatus`, then a
  pessimistic rollback).

**The proof changes.**
- `acquire_facts` gains `no_own_commit(v, kb, t)`, and `acquire_pending` drops its first conjunct.
- `get_txn_commit_record` (both readers) states its error contract (`ordinary_err`), which the acquire's needs.
- `commit_outcome`'s pessimistic arm gains `kb == enc_key(lock.primary) ==> exists c. installs(v, kb, t, c)`. The
  transfer lemma (`lemma_commit_outcome_stable_same`, `surface/abort.rs`) carries it.
- `lemma_commit_reply` (`surface/replies.rs`) excludes the pessimistic lock at the primary by that record and
  `store_facts` (a locker has no record on its key). It no longer reads `prim_lock_live`.
- CS-3's `prim_lock_live` stays in `store_facts`, true by P-1's remaining half. Taking it out made three unrelated
  proofs flaky (`onepc_fb`, `onepc_pess`), so it was kept.

**Verified:** the 78 TiKV modules, 739 / 0 and 508 / 0, with `verus-1018`, together with T-4.

(b) applies to a plain lock only: a sub-lock of shared locks keeps its behaviour. Shared locks are outside the
port's gate, and TiKV's shared-lock test (`test_commit_stale_pessimistic_lock_preserves_other_shared_locks`) expects
that behaviour. The port carries the same condition; `actions::commit` verifies with it.

**Upstream checks:** §3.

## 3. Upstream checks: TiKV's tests and the witnesses on a patched TiKV (2026-11-01)

The three fixes were applied to TiKV v8.5.8 (`a1fdd6a`) and to master (`2ee9caf`), each with regression tests, and
built in `/dev/shm`. The patches are in `reports/upstream-drafts/tikv/patches/`:
- `v8.5.8-fixes-and-tests.patch` and `master-2ee9caf-fixes-and-tests.patch`, each tree's full change;
- `01-…`, `03-…`, `04-…`: the master change split by finding, each fix with its tests.

The result lines are in `patches/test-logs/`.

**Build notes.** Toolchain `nightly-2026-01-30` (the repository's). `grpcio-sys` 0.10.3 does not build with
GCC 13 unless `CXXFLAGS="-include cstdint"`. Debug builds.

**Regression tests,** each failing without its fix and passing with it:
- `test_stale_lock_request_after_own_commit_is_refused` (T-3 (a)): force-lock and normal-mode requests of a committed
  transaction get `Committed`, and a rollback of it then gets an error, not a panic;
- `test_commit_pessimistic_lock_at_primary_without_commit_record` (T-3 (b)): the primary's bare pessimistic lock
  gets an error and stays, a secondary's goes as before, and a committed primary's stale lock goes;
- `test_pessimistic_async_min_commit_ts_above_converted_lock` (T-4): the async minimum is above the lock's conflict
  timestamp.

**Existing tests the fixes change** (updated in the patches):
- `mvcc::txn::tests::test_commit_pessimistic_lock` asserted T-3's second-variant behaviour: a commit at the primary
  over a bare pessimistic lock succeeds and writes nothing. It now expects the error, and keeps the secondary
  case.
- `acquire_pessimistic_lock::tests::test_pessimistic_lock` asserted the first variant's state, after an upstream
  comment "Currently we cannot avoid this.": the transaction locks the key again after committing it, at a larger
  `for_update_ts`. It now expects the refusal.
- `acquire_pessimistic_lock::tests::test_lock_with_conflict` committed and then acquired with the same
  `start_ts`. The committing transaction now has `start_ts` 5.
- `check_txn_status::tests::test_check_txn_status_resolving_primary_pessimistic_lock` and
  `check_secondary_locks::tests::test_check_async_commit_secondary_locks` built a stale lock over the
  transaction's own commit with the force-lock acquire. That is the pingcap/tidb#43540 defence, which the acquire
  now refuses. The tests put the lock directly (`mvcc::tests::must_put_stale_pessimistic_lock`, new), so the
  resolvers' handling stays tested.

**Results.**

| Tree | `storage::` with the fixes | the `tikv` library's unit tests with the fixes | without the fixes (tests kept) |
|---|---|---|---|
| v8.5.8 | 399 passed, 0 failed | 661 passed, 12 failed | 655 passed, 18 failed |
| master `2ee9caf` | 411 passed, 0 failed | 750 passed, 14 failed | 747 passed, 17 failed |

- **Failing with and without the fixes:** the coprocessor plugins, the status server (pprof, metrics), the GC
  worker with a Region info provider, and `import::raft_writer`. These are environment-dependent, on this
  machine.
- **Failing only with the fixes on master:** three timing- or sampling-dependent tests. Each passes 3 times out
  of 3 when run alone with the fixes: `test_row_bernoulli_sample_collector`, `test_auto_gc_rewinding`,
  `test_write_admission_delay_past_deadline_is_not_scheduled`.
- **Failing only without the fixes:** the three regression tests and the two updated tests that assert the
  fixed behaviour, plus one sampling or compaction-timing test per run.

**The witnesses on a patched TiKV.** The setup: a debug `tikv-server` (v8.5.8 plus the fixes) under
`tiup playground v8.5.8 --kv.binpath`, with v8.5.8's PD. Outputs are in
`scripts/exp/{p1-stale-lock,p1-commit-reply,p3-pess-async-min}/results/2026-11-01-v8.5.8-fixed/`.
- `p1-stale-lock` (all four modes):
  - the late force-lock request gets `Committed`, and no lock is left;
  - `rollback` gets `Committed`, and the node keeps running (it used to panic);
  - `check` and `cleanup` run normally.
- `p1-commit-reply`:
  - `collapse`: the late acquire is still granted, which is P-1's remaining half. The commit gets
    `TxnLockNotFound` (it used to reply success), and the stale lock stays for the resolvers (`MinCommitTSPushed`).
  - `control`: as before.
- `p3-pess-async-min`: `async` and `onepc` commit at `C2 + 1` (they used to commit at `C2 − 1`), and the read
  returns A's value.

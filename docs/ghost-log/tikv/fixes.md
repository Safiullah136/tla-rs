# Fixes of the TiKV findings in the verified port (branch `tikv-fix`)

This branch starts from `tikv-txn` `823c6ddd`, whose source tree is that of `a0807fd9` (gate-ts102 green). The port
on `tikv-txn` stays a verbatim port: no logic change, only syntax that Verus rejects. Each fix here changes TiKV's logic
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

**Not run:** TiKV's own test suite with the patch, and the witness (`scripts/exp/p3-pess-async-min/`) on a TiKV built
with it.

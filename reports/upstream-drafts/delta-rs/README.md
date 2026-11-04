# delta-rs: upstream patches for D1, D2, D3 (drafts, not posted)

Patches against delta-rs `460c9040` (the pin, `third_party/delta-rs.lock`), one per finding
(`docs/ghost-log/delta-rs/findings.md`). They carry the fixes that the verified port has
(`docs/ghost-log/delta-rs/fixes.md`), written in delta-rs's own style. Nothing here has been posted:
reporting upstream is the maintainer's (our) decision.

| Patch | Finding | Change |
|---|---|---|
| `0001-fix-core-recognise-one-s-own-commit-after-an-ambiguo.patch` | D1 (new) | `CommitData::new` puts a fresh `txnId` into the commitInfo (Spark's field). On `Conflict` / `AlreadyExists`, the commit loop and the creator's branch read the version back (`is_own_commit`) and report it as committed when it carries this transaction's id. Both payload kinds (`LogBytes`, `TmpCommit`) |
| `0002-fix-core-fail-the-creator-that-loses-the-race-for-ve.patch` | D2 (new) | The creator that loses version 0 to another creator, and finds version 0 is not its own, reports `CommitConflict(MetadataChanged)`, the verdict of the check against version 0. It no longer continues from a snapshot at the latest version |
| `0003-fix-core-count-every-Remove-in-the-remove-vs-remove-.patch` | D3 (known: #4851) | The remove-vs-remove check counts every Remove, whatever its `dataChange`. Same change as the open PR #4943, with its update of #4568's two tests |

Applied in order, the three patches give the scratch clone's branch `ghostlog-fixes-split` (`f1025b66`). Its library
code is that of commit `206dee95`, which the tests below and the performance runs (`docs/ghost-log/delta-rs/perf.md`)
used; patch 0003 has since gained the two tests' update (2026-11-04).

## Tests

The witnesses (`scripts/bench/delta-rs/witness/commit_witness.rs`) double as regression tests:
- with `FIXED=1`, `run.sh` sets `DELTA_WITNESS_FIXED`, and each scenario asserts the correct outcome instead of
  the bug;
- the scenarios and their printed `WITNESS` lines are unchanged.

| Run | Result | Evidence |
|---|---|---|
| fix `206dee95`, `FIXED=1` | 8 passed | `docs/ghost-log/delta-rs/evidence/regression-fix-206dee95.txt` |
| pin `460c9040`, `FIXED=1` | 8 failed | `docs/ghost-log/delta-rs/evidence/regression-pin-460c9040.txt` |
| pin `460c9040`, witnesses | 8 passed (the bugs) | `docs/ghost-log/delta-rs/evidence/witness-pin-460c9040-rerun-2026-11-04.txt` |

On the fix:
- **D1.** A landed append is reported at its own version (W1 v1, W2 v3, W3 v2) and is in the log once, with no
  duplicated or resurrected file. A landed DELETE is reported committed (W4).
- **D2.** The losing creator reports `MetadataChanged` under `Ignore` and under `ErrorIfExists`, and the table keeps
  its id, schema and `appendOnly` (W5, W6).
- **D3.** The overwrite and the predicate-free DELETE report `ConcurrentDeleteDelete` against the OPTIMIZE (W7, W8).

delta-rs's own library tests (`cargo test -p deltalake-core --lib`): 548 passed and 32 failed on the fix, and the
same on the pin. The 32 failures are the same set on both, test-data paths relative to the workspace root. The 19
`kernel::transaction` tests, which include the conflict checker's, all pass.

With the `datafusion` feature, 1,253 passed and 122 failed on `206dee95`. Two of the failures are in the checker:
`test_compaction_remove_does_not_conflict_with_real_delete` and `test_concurrent_compaction_double_delete_still_conflicts`.
They are #4568's tests of the behaviour D3 fixes, and assert that a compaction's `dataChange = false` Remove does
not count in the remove-vs-remove check. Patch 0003 now changes them as #4943 does: both expect
`ConcurrentDeleteDelete`, and the first is renamed `test_compaction_remove_conflicts_with_real_delete`. With them,
the checker's tests pass: 29 passed, 0 failed (`cargo test --release -p deltalake-core --features datafusion --lib
kernel::transaction::conflict_checker`, `docs/ghost-log/delta-rs/evidence/regression-fix-checker-tests-2026-11-04.txt`;
the one ignored test is the performance micro-benchmark). The other 120 failures are test-data paths.

Not run: the end-to-end scenarios with the Python package (they need a wheel built from the patched tree).

## Cost (2026-11-04, `docs/ghost-log/delta-rs/perf.md` §5–§6)

The fixes cost nothing measurable in delta-rs's own write and merge benchmarks, in lagged commits, or under contention
on in-memory and local stores. Under contention with S3-like latencies (8 writers; GET 15 ms, PUT 30 ms, LIST 25 ms per
call), the run takes 9% longer with them, and the commit latency distribution changes: median 148 ms against 977 ms,
p99 11.6 s against 2.3 s. This is patch 0001's read-back: one GET per lost race. A variant could reuse the read of the
winning commit that the conflict check makes anyway. Worth stating in the PR for 0001.

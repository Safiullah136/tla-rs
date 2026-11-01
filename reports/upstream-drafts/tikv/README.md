# TiKV issue drafts (2026-11-01)

These are drafts for tikv/tikv, plus one comment for pingcap/tidb. **None has been posted.** Each draft
corresponds to one of our findings (`docs/ghost-log/tikv/findings.md`):
- Five drafts are new tikv/tikv issues. They follow the repository's bug-report template, with the
  sections of our smoltcp drafts (`reports/upstream-drafts/smoltcp/`) added.
- One draft is a comment on an open TiDB issue, because the defect it shows is already reported there.

| File | Finding | Post to | Priority |
|---|---|---|---|
| 06-tidb-69833-comment.md | T-1 | comment on pingcap/tidb#69833 | high (a deleted row is resurrected, on default settings) |
| 01-force-lock-over-own-commit-panics.md | T-3, first variant | tikv/tikv | high (five valid requests crash a node) |
| 02-relock-behind-in-memory-lock.md | T-5 | tikv/tikv | medium (the in-memory lock table is incoherent under the default configuration) |
| 03-pessimistic-async-min-commit-ts.md | T-4 | tikv/tikv | medium (an update is lost if a client sends an old `for_update_ts`; stock TiDB does not) |
| 04-commit-success-without-commit.md | T-3, second variant | tikv/tikv | low (a success reply without a commit) |
| 05-1pc-overwrites-rollback-record.md | T-6 | tikv/tikv | low, and possibly by design (see below) |

Two caveats apply before posting:
- Only T-1 (06) is shown with stock TiDB.
  - The crash (01), the wrong reply (04) and the rolled-back commit (05) each need a client to send a request
    that a correct client does not send.
  - For 02 we have not shown a stock-TiDB sequence.
  - For 03, stock TiDB keeps the condition in the flows we tried.

  The drafts say so.
- 04 and 05 both start from the unprotected rollback record that `BatchRollback` writes. TiKV's own comments
  treat that record as allowed to be overwritten:
  - `mark_rollback_on_mismatching_lock` says "A non-protected rollback record is ok to be overwritten";
  - `Cleanup` and `CheckTxnStatus` push `max_ts` so that no commit lands on a protected record.

  We found this while writing 05. It means the harm in 05 needs a client to commit after its own
  `BatchRollback`, as in 04. 05 is therefore drafted as a question about the intended contract, together with
  the inaccurate comment in `handle_1pc_locks`. Posting 05 is optional; posting 04 is low priority.

Verified fixes (branch `tikv-fix`, merged into `main` 2026-11-01): 01, 03 and 04 carry a "Formally verified fix"
section with a patch against TiKV master `2ee9caf` (`patches/`). Each patch is the change made in the Verus port, where
it verifies with the corresponding gate row removed or narrowed (`docs/ghost-log/tikv/fixes.md`). The patches were
built into TiKV v8.5.8 and master with regression tests: the `storage::` tests pass, five existing tests were updated,
and the witnesses rerun on a patched v8.5.8 show the fixed behaviour (`fixes.md` §3, `patches/test-logs/`). 02 (T-5),
05 (T-6) and 06 (T-1) have no fix.

Provenance:
- **Programs.** Each draft's program is the witness under `scripts/exp/` (`p1-stale-lock`, `im1-stale-lock`,
  `p3-pess-async-min`, `p1-commit-reply`, `p4-1pc-rollback`), copied verbatim with three kinds of change:
  - the header comment and the usage line;
  - a `go.mod` with module `repro`;
  - one inaccurate code comment, corrected in 04.

  On 2026-11-01, each program built from its draft's `go.mod` with `go mod tidy && go build`.
- **Outputs.** The quoted outputs come from the witnesses' `results/` directories on v8.5.8.
- **Code locations.** We compared the code paths with TiKV master `2ee9caf` (2026-10-28) by reading the
  source: they are unchanged, and the drafts give master's line numbers where they differ. We did not re-run
  the witnesses on a nightly build.
- **T-1's script.** The script in 06 is `scripts/exp/gc-lease/run.sh`, with its internal references removed.

Not drafted:
- T-2: already reported and fixed upstream (tikv/client-go#2062, fixed by #2063 and back-ported to the 8.5
  branches).

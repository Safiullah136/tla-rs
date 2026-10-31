# openraft issue drafts (2026-10-31)

Drafts for databendlabs/openraft, posted on 2026-10-31 as written: 01 as
[#2245](https://github.com/databendlabs/openraft/issues/2245), 02 as
[#2246](https://github.com/databendlabs/openraft/issues/2246). Each draft corresponds to one of our findings
(`docs/ghost-log/openraft/findings.md`), was re-checked on upstream `main` 1aa68b0 (2026-10-31) with the test
adapted to main's test fixtures (`scripts/bench/openraft/witness/upstream/`), and carries that test. The pinned
copy the proof works against is `49488dd5` (2026-10-04).

Both fixes are verified (branch `openraft-fix`, `docs/ghost-log/openraft/fixes.md`): each patch is the same change
as the one made in the Verus port, where the verifier proves the property the finding broke and rejects upstream's
code against the same contract. F-O3's first fix (e1e00652) was wrong: it still dropped covered requests whose
responses had not arrived (fixes.md §2). It is replaced by per-response attribution, proved across calls.

On `main` 1aa68b0 with both current patches (2026-10-31): upstream's `make verify` passes (671 library tests; the
F-O3 patch replaces five unit tests with four), and so do the `replication`, `client_api` and `append_entries`
integration suites (21, 42, 13). The F-O3 witness reproduces 20/20 on main, and with the patch the read fails with
`QuorumNotEnough` after its 5 s wait.

| File | Finding | What breaks |
|---|---|---|
| 01-stream-commit-from-later-term.md | F-O1 | State Machine Safety: a follower applies an overwritten entry |
| 02-ack-credited-with-later-sending-time.md | F-O3 | the ReadIndex contract: a read is answered without a quorum acknowledgement of any RPC sent after it (pipelined streams only) |
| 03-snapshot-below-uncommitted-tail.md | F-O5 | a debug-build panic in `LogIdList::purge` when a snapshot from an older term replaces a newer term's uncommitted entries (Engine; release builds unaffected). Not posted; the revised test is to be re-run (without the patch, and `make verify` with it) |

Not drafted:
- F-O2 (a restored leader reuses a lost entry's log id): already reported upstream by @nremond as #2167
  (2026-10-17, found by deterministic simulation), fixed by #2236 "re-elect former leaders during startup"
  (2026-10-30). Our witness (`run.sh`, 20/20 on the pin) predates the report by eight days but was not posted.
- F-O4 (`change_membership` without the own-term barrier from a joint parent): fixed on main by #2194 "require
  a committed blank log to change membership" (2026-10-20), whose rationale is the same scenario (two children
  of a committed joint `[c0, c1]` with disjoint quorums); no issue was filed for it. Our witness (`run_f_o4.sh`,
  20/20 on the pin) is against the pre-fix code.

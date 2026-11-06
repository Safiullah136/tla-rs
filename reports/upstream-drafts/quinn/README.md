# quinn-proto issue drafts (2026-11-06)

Drafts for quinn-rs/quinn. **Not posted.** Each draft corresponds to one or two of our findings
(`docs/ghost-log/quinn/findings.md`).

**Re-checked on upstream `main` 765abecf (2026-11-06).** Its `quinn-proto/src/connection/streams/` is unchanged since
our pin `aea1e538`, and the code the drafts quote is the same in release quinn-proto 0.11.19. The findings were
witnessed on 0.11.19 too (`evidence/q5-witnesses.txt`).

**Tests.** Each draft carries its tests, taken from `scripts/bench/quinn/upstream_issue/`. They are the witnesses W3,
W4, W5, W8 and W9 with three changes:
- new header comments, without our finding ids;
- neutral print labels;
- `let _ =` on results the tests ignore.

They assert the correct behaviour: each fails on main and passes with the draft's patch.

**Patches.** Each draft carries its patch, taken from `scripts/bench/quinn/fixes/`. `q8.patch` and `q9.patch` are the
two halves of `q8-q9.patch`. `upstream_issue/run_all.sh` runs everything.

**Run on 2026-11-06** (rustc 1.98.1, `evidence/q7-upstream-drafts.txt`):
- On main, every test fails as each draft describes, in debug and in release builds. There is one exception:
  `received_data_counter_overflow` passes in release, which has no overflow checks, as 01 says.
- With each patch, its draft's tests pass, and so does quinn-proto's whole suite: 351 unit tests and 3 doc tests.

| File | Finding | What breaks | Priority |
|---|---|---|---|
| 01-fin-below-received-data.md | Q4, with Q5 as a note | A peer's FIN below data already received is accepted, and that stream never finishes. A RESET_STREAM after it panics in debug builds and switches off connection-level flow control in release builds | high |
| 02-retransmitted-reset-stream.md | Q8 | A conforming peer's retransmitted RESET_STREAM closes the connection with FLOW_CONTROL_ERROR (finite `receive_window`) | medium |
| 03-receive-window-shrink-then-grow.md | Q9 | Shrinking and then growing the receive window raises MAX_DATA with nothing read, without bound | medium |

**Posting.** Post 01, 02 and 03 in that order, as issues only, not PRs: each issue carries its patch. 02 mentions the
open PR #2954.

**Not drafted:**
- **Q1:** fixed on main by `6c69f9f4` (#2953, 2026-10-20). Not yet released: 0.11.19 still has it.
- **Q2:** GHSA-53rm-773f-4q8c, fixed in 0.11.19.
- **Q3:** #2650 is open, with PRs #2652 and #2918.
- **Q5:** included in 01. It is in the same function, and minor.
- **Q6 and Q7:** optional, not drafted unless the user decides otherwise (2026-11-06).
  - Q6 is contract-exposed: only a direct quinn-proto user who addresses a peer's stream by id can reach it.
  - Q7 is a conformance departure that only tolerates a misbehaving peer.

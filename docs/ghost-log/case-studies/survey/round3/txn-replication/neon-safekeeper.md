# neon safekeeper (re-scored as a non-Raft candidate)

Surveyed 2026-09-29. Clone: `repos/neon` (sparse: `safekeeper`, `libs/safekeeper_api`,
`libs/walproposer`, `pgxn/neon`, `docs`), HEAD fa504217 (2026-08-31). Test modules stripped with
`tools/notest.py`.

## Identity
- https://github.com/neondatabase/neon: 23,154 stars, last push 2026-08-31, Apache-2.0.
- **The public repo is effectively frozen.** Only 1 commit since 2026-06-29
  (`gh api repos/neondatabase/neon/commits?since=2026-06-29`). The last 10 commits span 2025-09-26 to
  2026-08-31 and are mostly typo and README fixes. After the Databricks acquisition (2025), development
  is not public ("HADRON" markers in `timeline.rs` show internal Databricks code was merged back once).
- Not a crates.io crate. Production: Neon serverless Postgres, now Databricks Lakebase.

## Core protocol code (non-test code lines)
| file | code | role |
|---|---|---|
| `safekeeper/src/safekeeper.rs` | 1,093 | acceptor state machine `SafeKeeper::process_msg` (Greeting / VoteRequest / Elected / AppendRequest / Flush). About 530 lines of logic (l. 893–1420); the rest is message parse/serialize and `TermHistory` |
| `safekeeper/src/state.rs` | 211 | persistent state, `membership_switch`, `finish_change` |
| `safekeeper/src/control_file.rs` | 171 | control-file persistence (trusted) |
| `safekeeper/src/wal_storage.rs` | 551 | WAL storage trait + impl (trusted) |
| `libs/safekeeper_api/src/membership.rs` | 117 | membership `Configuration` / generation |
| `safekeeper/src/timeline.rs` | 976 | host: `tokio::sync::RwLock<SharedState>` around `process_msg` |

**The proposer is C**: `pgxn/neon/walproposer.c` + `walproposer.h` = 2,233 code lines. It runs inside
Postgres compute. `libs/walproposer` (950 lines) is only Rust bindings to that C code for simulation.

### Shape (grep -rEo on non-test files)
| file | async fn | .await | tokio:: | unsafe | Atomic | Ordering:: | Mutex/RwLock | unwrap() | expect( | panic!/bail! | dyn |
|---|---|---|---|---|---|---|---|---|---|---|---|
| safekeeper.rs | 8 | 20 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 32 | 0 |
| state.rs | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 3 | 0 |
| wal_storage.rs | 13 | 40 | 5 | 0 | 1 | 0 | 0 | 6 | 0 | 11 | 2 |
| timeline.rs (host) | 34 | 47 | 8 | 0 | 11 | 9 | 12 | 1 | 2 | 17 | 0 |

Every `.await` in `safekeeper.rs` is a call into a storage trait (`wal_store.write_wal/flush_wal/truncate_wal`,
`state.finish_change/flush/membership_switch`). `Timeline::process_msg` holds
`self.mutex.write().await` (a tokio RwLock) **across the whole handler** (`timeline.rs:1110–1136`), so
each message is handled atomically per timeline. In effect this is a sync core with awaited trusted I/O.
Porting means dropping `async` and putting storage behind `external_body`. That is feasible.

## Crisp safety property
**A WAL record that was acknowledged as committed (commit_lsn reached a quorum) is never truncated, and
at most one proposer is elected per term.** These are `LogSafety`, `CommittedNotTruncated` and
`ElectionSafety` in the spec.

## Spec availability (route B)
`safekeeper/spec/` (in-repo, authors' own):
- `ProposerAcceptorStatic.tla` 517 lines. Invariants: TypeOk, ElectionSafety(Full), LogIsMonotonic,
  LogSafety, CommittedNotTruncated.
- `ProposerAcceptorReconfig.tla` 350 lines, an `INSTANCE` of the static spec plus
  `FinishChange`/`AbortChange`. Adds `ConfigSafety`. This models the 2024–25 membership change
  (generation, joint conf; RFC `docs/rfcs/035-safekeeper-dynamic-membership-change.md`).
- TLC results are checked into `spec/tlc-results/`. Examples: static p2/a3/t4/l4: 2,461,362,509
  distinct states, depth 67, "Finished in 20h 32min" (2024-11-07). Reconfig p2/a2/t2/l2/c3: 1,121,659
  distinct states, 33 s (2024-12-11).
- The protocol is Paxos-flavoured but **Raft-shaped**: terms, a term history per acceptor, truncation
  to the highest common point, and a leader that picks the most advanced log. The proof would largely
  repeat the raft-rs log-matching argument.

## Bug signal
`gh issue list -R neondatabase/neon --state all --search 'safekeeper in:title label:t/bug'` returns
**43**. Almost all are operational (fd leaks, slow sync, thread limits, deadlocks #12875/#12876 in
`acquire_term`). Few touch safety: #2432 "Replacing all safekeepers may delete WAL without backups",
#1059 "race condition with premature safekeepers disconnections", #8212 "`write_wal rewrites WAL written
before` error". The core is from 2021–2024. Neon also has deterministic simulation (`libs/desim`) and
the TLC runs above.

## Effort and blockers
- Port: small (about 650 lines of acceptor logic + membership). Spec: ready (route B).
- **Biggest blocker**: the proposer (election, choosing the truncation point, computing commit_lsn) is
  **C inside Postgres**. A ghost-log proof covers only the acceptor half. System safety would have to
  assume the proposer as spec-level environment, which gives a much weaker end-to-end theorem than
  raft-rs. Second, the upstream repo is frozen, so there is little community payoff or bug-report
  channel. Third, it is still consensus and close to Raft, so it adds little novelty over raft-rs.

## Verdict: **No** (was "lightly surveyed" as consensus; now scored lower)
The Rust part is clean and well specified, but it is only the acceptor half of a Raft-like protocol.
The proposer is C, and the public repo stopped moving in late 2025. It fits neither "non-Raft" nor
"real ongoing influence" well. Keep it only as a fallback if a small, fully specified acceptor-only
refinement is wanted.

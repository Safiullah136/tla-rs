# pgdog cross-shard two-phase commit coordinator

Surveyed 2026-09-29. Clone: `repos/pgdog` (depth 1, HEAD 2026-09-29). Newly found in this slice; it
was not in the brief.

## Identity
- https://github.com/pgdogdev/pgdog: 5,534 stars, last push 2026-09-29, AGPL-3.0. A Postgres pooler,
  load balancer and sharding proxy (successor of pgcat by the same author). Not on crates.io.
  Commercial backing (PgDog Inc.).
- 2PC was added late: 21 commits on
  `pgdog/src/frontend/client/query_engine/two_pc` between 2025-09-09 and 2026-09-13. Its WAL (coordinator
  durability) has 7 commits between 2026-04-27 and 2026-09-13 (`gh api repos/pgdogdev/pgdog/commits?path=…`).

## Core protocol code (non-test)
`two_pc/`: manager.rs 328, wal/{live_segment 184, checkpoint 109+89, recovery 106, writer 104, segment
82, segment_registry 67, record/* 160}, mod.rs 66, transaction.rs 39, statement.rs 29, others; plus
`end_transaction.rs` 101. **About 1.8K lines in total.**
Shape: `async fn` 33, `.await` 82, `tokio::`/spawn 17, `unsafe` 0, `Atomic` 5 (AtomicBool, `Ordering` 3),
`Mutex/RwLock` 11 (parking_lot `Mutex<Inner>` in a global `static MANAGER: Lazy<Manager>`), `unwrap()` 17.
The participants are PostgreSQL servers (`PREPARE TRANSACTION` / `COMMIT PREPARED` /
`ROLLBACK PREPARED`). Only the coordinator is Rust.

## Crisp safety property
**Atomic commitment: for each global transaction, no shard executes COMMIT PREPARED while another
executes ROLLBACK PREPARED. Once the coordinator logs a commit decision (WAL) and acknowledges the
client, recovery completes the commit on every shard.**

## Spec availability
The textbook one: Lamport/Gray `TwoPhase.tla`/`TCommit.tla`, and pingcap's `TwoPC` with a TLAPS/Coq
proof. Nothing from the authors.

## Bug signal
The code is young. Issues: #206 "Support 2-phase commit" (2025-06), #911 "[Sharding] Persist 2pc
transaction state to disk" (2026-04), #1035 "Add 2pc support during resharding" (2026-06), **#1175
(2026-07) "[2pc] SIGTERM may not clean up transactions saved in 2pc WAL"**
(`gh issue list -R pgdogdev/pgdog --search '2pc OR "two-phase" OR "two phase"'`).

## Effort and blockers
- About 1.8K lines, but async throughout. The manager is a global mutex-protected singleton driven by
  tokio tasks and a maintenance loop (`MAINTENANCE: 333ms`), and the decision/WAL/recovery path spans
  `.await`s. The participants are external (C Postgres), so they become trusted environment.
- **Biggest blocker**: logic spread over async code with a global shared manager. Second: the protocol
  is textbook 2PC, so the novelty lies only in bug-finding (crash/recovery of the coordinator WAL).

## Verdict: **Optional (bug-hunting track only)**
It is young, popular and has a crisp property, but the shape is async and the protocol is standard.
It fits the "young code, find bugs" track (like the noraft/toydb idea) better than a flagship case.

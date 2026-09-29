# fluvio SPU replication

Surveyed 2026-09-29. Clone: `repos/fluvio` (depth 1), HEAD 2026-05-14.

## Identity
- `gh api repos/infinyon/fluvio` redirects to **fluvio-community/fluvio**: 5,260 stars, last push
  2026-08-30. **0 commits since 2026-06-29**. The last 10 commits (2026-02-04 to 2026-05-14) are
  dependabot bumps plus one clippy fix. Issue #4625 is titled "rebuild build/release workflow for
  community Fluvio", so InfinyOn has handed it to the community. The project is in maintenance mode.
- crates.io `fluvio`: 291,400 downloads (42,388 recent), max v0.50.1 (2025-07-04). `fluvio-spu`: 8,583.

## Core protocol code
`crates/fluvio-spu/src/replication/` + `storage/mod.rs`, non-test: **2,025 code lines**. Main files:
leader/replica_state.rs 463, follower/controller.rs 373, follower/state.rs 221, leader/connection.rs
155, leader/leaders_state.rs 141, storage/mod.rs 138, follower/sync.rs 136, leader/kv.rs 127.

Shape (non-test, `grep -rEo`):
| scope | async fn | .await | tokio/fluvio_future/spawn | unsafe | Atomic | Mutex/RwLock | unwrap() | dyn |
|---|---|---|---|---|---|---|---|---|
| replication/ | 57 | 94 | 8 | 0 | 0 | 25 | 1 | 1 |
| storage/ | 8 | 12 | 0 | 0 | 0 | 7 | 0 | 0 |

The logic sits **across `.await` points with several independent async RwLocks**. In
`LeaderReplicaState` the `followers` map and `storage` are locked separately:
`update_states_from_followers` takes `followers.write().await`, then `update_hw(..).await`, then
`notify_followers(..).await`. So one node's handler is not atomic. Only `compute_hw` (about 35 lines)
is a pure function.

## Protocol substance
- `grep -rniE 'epoch|truncat' crates/fluvio-spu/src/replication` returns **nothing**. There is no
  leader epoch and no log truncation on leader change. The follower simply skips a batch whose
  `base_offset != leo` (`follower/state.rs:249-256`) and adopts the leader's hw if it is ≤ its leo.
  Leader election is done by the SC (controller), outside this module.
- So the Kafka-style safety property ("records below the high watermark are never lost or diverge
  across a leader change") is **not something the code tries to enforce**. The code has no fencing
  mechanism to verify. It might make a bug-hunting target, but not a refinement target.

## Spec availability
No in-repo spec. Kafka's ISR replication has public TLA+ by Jack Vanlightly (`Vanlightly/kafka-tlaplus`,
90 stars: `kafka_data_replication/kraft/v3.5`, `kip-966`). Those specs model leader epochs and
truncation that fluvio does not implement, so they would not couple.

## Bug signal
Search API on `repo:fluvio-community/fluvio is:issue`: `replication` 51, `replica in:title` 21,
`label:bug` 315. Examples: #3788 "Offset::end() with topic replicas reads from beginning", #4084
"Replicas are not being syncing on kubernetes", #4401 "File replica is not registered if partitions were
corrupted", #4465 "Fluvio leaking file descriptors when using replicas". These are operational, not
formal-safety reports. The project is 0.x.

## Verdict: **No**
The logic is spread over async functions with separate locks, there is no epoch/truncation mechanism
and so no crisp safety property the code maintains, and the project is dormant with community
handover.

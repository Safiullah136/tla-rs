# StreamHouse — Kafka-compatible streaming on S3 with partition leases and epochs

- **Repo**: https://github.com/gbram1/streamhouse, pinned `cbca01ebcb5ce7910c3e4526d6eb1802b7deeed9`
  (2026-03-24; `pushed_at` 2026-05-21). Clone: `repos/other-gbram1_streamhouse`.
- **What**: agents acquire time-based partition leases in a metadata store (SQLite/Postgres) with an epoch
  that is bumped on takeover (`INSERT … ON CONFLICT … epoch = CASE … THEN partition_leases.epoch + 1`,
  `crates/streamhouse-metadata/src/postgres.rs:1189–1207`), plus lease transfer (`initiate_transfer`,
  `complete_transfer`, `accept_transfer`, `crates/streamhouse-agent/src/lease_manager.rs:322–423`).
- **Family**: sharding / ownership handoff with epochs and fencing.

## Numbers
68★, created 2026-01-22. crates.io `streamhouse` 1,530 total. No evidence of users.

## Shape
`streamhouse-agent`: 3,573 code lines, `async fn` 70, `.await` 171, `tokio::` 39, atomics 9, `Mutex/RwLock`
38, `Arc<` 55 (`shape.sh`). The workspace is 67.8K code lines. Fails criterion 1.

## Lead
| # | check | evidence | verdict |
|---|---|---|---|
| S1 | The fencing epoch is checked at the write | The module doc promises "Include epoch in all writes, reject stale epochs" (`lease_manager.rs:12`), but `grep -rn epoch crates/streamhouse-storage/src` finds only timestamp comments, and `ensure_lease` is called only by `assigner.rs:442`; the writer path does not receive or check the epoch. `ensure_lease` also trusts a cached lease until its *local* expiry (lease_manager.rs:144–163) | suspicious from reading (not traced end to end) |

## Verdict
Reject: async-heavy, no users, activity stopped in May 2026. Bug likelihood 4/5 but not worth a case study.

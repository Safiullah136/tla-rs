# Quick rejects in the DB/storage-coordination slice (2026-09-29)

Counts: sparse depth-1 clones under `<scratchpad>/cat2/repos/`, test modules stripped with
`tools/notest_db.py`, `cloc` code lines, `tools/shape.sh` (grep -oE of `async fn`, `\.await`,
`tokio::`, `\bunsafe\b`, `Atomic*`, `Ordering::*`, `Mutex|RwLock`, `spawn(`, `Arc<`). Stars / push from
`gh api repos/o/r`.

| candidate | stars / push | slice measured | code | async fn / .await / unsafe / Atomic / Mutex+RwLock | reason |
|---|---|---|---|---|---|
| qdrant/qdrant shard transfer + replica set | 34,882 / 2026-09-29 | `lib/collection/src/shards/{transfer,replica_set}` @6ab21ca | 5,200 | 100 / 286 / 0 / 6 / 39 | async + shared locks throughout; replica-state changes go through its Raft consensus. Its transfer bugs are cancellation-safety bugs of async futures (#9665, #9745, #10848 "read lock held across consensus-dependent waits"; 36 `label:bug "shard transfer"` issues), which is the multi-threaded/async class this paper excludes |
| databendlabs/databend meta API (txn commit via meta CAS) | 9,452 / 2026-09-29 | `src/meta/api/src` @e933bc6 | 10,702 | 194 / 412 / 0 / 6 / 11 | meta service is openraft (Raft, same family); table commits are single optimistic CAS calls on the meta KV, async; no protocol beyond the CAS |
| readysettech/readyset replicators | 5,283 / 2026-09-29 | `replicators/src` @cea2138 | 9,025 | 101 / 291 / 0 / 0 / 4 | CDC connectors for MySQL binlog / Postgres logical replication, all async; no spec beyond the upstream DBs' replication protocols; the safety story is "dataflow equals upstream at a position", not a crisp bad state |
| tursodatabase/libsql (sqld WAL frame replication) | 17,248 / 2026-09-16 | `libsql-server/src/replication`, `libsql-replication/src` @d6c75af | 5,120 | 79 / 147 / 14 / 0 / 18 | async + SQLite WAL hooks with `unsafe`; 10 commits since 2026-06-29 (development moved to the `turso` rewrite) |
| surrealdb/surrealdb | 33,084 / 2026-09-28 | tree listing | — | — | no distributed protocol of its own: the distributed mode is the TiKV backend (`surrealdb/core/src/kvs/tikv`), others are local engines (rocksdb, surrealkv, mem, indxdb) |
| tikv cdc / backup-stream / gc_worker | see `tikv-resolved-ts.md` | | 4,979 / 8,494 / 3,470 | 11/37/0/41/3; 119/220/4/34/30; 0/1/7/19/15 | shape |
| neon storage controller generations | see `neon-generations.md` | | | | frozen repo, async |
| risingwave hummock version manager | not measured | | | | commit path is part of the barrier protocol above; same shape problems |
| tikv `raft_log_engine` | not measured | | | | storage engine wrapper, not a protocol |

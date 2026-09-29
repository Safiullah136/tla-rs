# Other candidates checked quickly and dropped (or not measured)

All counts are non-test code lines (`tools/notest.py` + `cloc`) and `grep -rEo … | wc -l` on the
stripped copy, as of 2026-09-29.

## chroma wal3 (object-storage WAL with CAS fencing): No / weak Optional
- https://github.com/chroma-core/chroma: 29,407 stars (whole vector DB), Apache-2.0, very active.
  `rust/wal3` HEAD 2026-09-28. A crate named `wal3` on crates.io shows 1,008 downloads; not confirmed to
  be Chroma's.
- `rust/wal3/src` non-test: **9,121 lines**. Main files: repl/manifest_manager 1,484, writer 1,063, lib
  1,018, s3/manifest_manager 715, manifest.rs **636 (sync, 0 async)**, batch_manager 613, gc 536.
- Shape: `async fn` **314**, `.await` 390, tokio/spawn 52, `unsafe` 2, `Atomic` 9 (atomic `Ordering::` 7),
  `Mutex/RwLock` 36, `dyn` 47.
- Property: the manifest's setsum balances (the setsum of fragments + snapshots + pruned = log
  setsum), so no acknowledged append is lost. Single-writer fencing uses S3 conditional writes. There
  is a design README (665 lines) listing invariants, but no formal model.
- Dropped: only `manifest.rs` is a sync core; writer, managers and GC are async with many locks. Same
  shape as slatedb (already Optional) but with more async code.

## Quickwit ingest v2 / checkpoints: No
- https://github.com/quickwit-oss/quickwit: 11,685 stars, active (Datadog-owned).
- **Ingest v2 replication was removed**: `replication.rs` was deleted by "Remove ingest v2 replication
  (#6688)" on 2026-08-18. What remains: `quickwit-ingest/src/ingest_v2` 4,977 lines with 70 `async fn`,
  136 `.await`, 31 `Mutex/RwLock`. The exactly-once source checkpoint (`quickwit-metastore/src/checkpoint.rs`)
  is 377 sync lines, which is too thin to be a protocol case.

## GreptimeDB region migration / failover: No
- https://github.com/GreptimeTeam/greptimedb: 6,722 stars, active.
- `src/meta-srv/src/procedure/region_migration*` + `src/meta-srv/src/region`: **4,504 lines**, `async fn` 73,
  `.await` 132, `Mutex/RwLock` 8. It is a persisted async procedure framework. Safety ("at most one
  writable leader per region") rests on wall-clock region leases. There is no spec.

## Tansu, now "Nisshi" (Kafka-compatible stateless broker): No
- https://github.com/tansu-io/tansu redirects to nisshi-io/nisshi: 1,875 stars.
- Transactions and producer-epoch fencing are delegated to the storage backend (SQL in
  `nisshi-storage-sql/src/sql/txn_status_update.sql`, etc.). Rust crates: nisshi-storage 7,346 lines /
  389 `async fn`, nisshi-storage-sql 14,684 / 256, dynostore 5,450 / 91 (raw `cloc` and `grep` on `src`,
  tests not stripped). The protocol lives in SQL, and the Rust code is async.

## delta-kernel-rs: No (for now)
Sync by design (`Transaction::commit(&dyn Engine)`), but it has no conflict checker. A lost
put-if-absent race returns `Conflicted`, so there is no protocol logic to verify. See `delta-rs.md`.

## Not measured (reason recorded)
- **neon pageserver "generations"** (attachment fencing for S3 deletions): a crisp fencing property,
  but the neon repo is frozen (see `neon-safekeeper.md`) and the code is in the async storage
  controller/pageserver. Not cloned.
- **TiKV resolved-ts** (`components/resolved_ts`, spec `pingcap/tla-plus/ResolvedTS`, 240 lines) and
  **TiKV region merge** (`RaftMerge.tla`, 538 lines): natural extensions of the TiKV candidate. Not
  measured separately.
- **Qdrant shard transfer/replica states, RisingWave barrier/Hummock, Databend meta, SurrealDB,
  sled**: not cloned. Qdrant and Databend use Raft for metadata (openraft/raft-rs), which is excluded.
  RisingWave's checkpointing is async Chandy–Lamport in the meta service. SurrealDB delegates
  distributed transactions to TiKV/FoundationDB. sled is single-node and lock-free (atomics). None fits
  "sync core + crisp distributed safety property" on its face, but that is an unmeasured judgement.

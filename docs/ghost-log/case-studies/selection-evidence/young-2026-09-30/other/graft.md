# Graft — lazy replication of page volumes over object storage (commit by conditional put)

- **Repo**: https://github.com/orbitinghail/graft, pinned `b07d9312dfdccc0c2de3c49fab890381d3436e0e`
  (2026-06-17; `pushed_at` 2026-09-24 is a branch push). Clone: `repos/other-orbitinghail_graft`.
- **What**: a transactional page store (SQLite VFS on top) where each volume has a remote log in object
  storage. `RemoteCommit` (`crates/graft/src/rt/action/remote_commit.rs`, 345 lines) uploads a segment, then
  writes the commit record at `(log, lsn)` with `if_not_exists` (`remote.rs:190–206`); a collision means
  another writer won that LSN, and `attempt_recovery` (remote_commit.rs:314) reconciles a pending commit.
- **Family**: log replication / optimistic commit over a CAS store (object-store family, like SlateDB).

## Numbers
1,550★, created 2024-09-12. crates.io `graft` 13,039 total / **219 recent** (v0.2.1); `graft-client`,
`graft-core` ~5K total, ~60–225 recent. Last three commits on `main`: 2026-06-12..06-17 (Antithesis badge,
API key, a dependency bump) — development appears to have slowed.

## Shape (`shape.sh crates/graft/src`)
5,680 code lines; `async fn` 14, `.await` 22, `tokio::` 7, **`unsafe` 23** (one in the commit path:
`PageIdx::new_unchecked`, remote_commit.rs:247; others in `core/page*.rs`, `core/lsn.rs`), atomics 4,
`Mutex` 3, `Arc<` 17. Local state in fjall (an LSM with internal concurrency) shared by `Arc<FjallStorage>`.
The protocol actions are small async functions over fjall + object store.

## Safety
A committed LSN of a volume log is written once and never lost; a local commit is either pushed at exactly
one LSN or reported as a conflict; readers see snapshot-consistent pages. Source: the project's design docs
(`docs/`); no model.

## Verdict
Not bug-hunted. Fails "no deterministic simulation" (it is tested under **Antithesis**:
`antithesis.Dockerfile`, README badge) and criterion 1 as written (`unsafe`, fjall as shared storage).
Recent downloads are small. Bug likelihood 2/5 (small commit path, Antithesis). Keep only as a family
reference next to SlateDB.

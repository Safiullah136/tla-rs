# delta-rs (Delta Lake optimistic-concurrency commit) + delta-kernel-rs

Surveyed 2026-09-29. Clones: `repos/delta-rs` (sparse `crates/core/src/kernel`, …; HEAD 2026-09-29) and
`repos/delta-kernel-rs` (depth 1, HEAD 2026-09-29). Test modules stripped with `tools/notest.py`.
Newly found in this slice; it was not in the brief.

## Identity
- https://github.com/delta-io/delta-rs: 3,328 stars, last push 2026-09-29, Apache-2.0 (Linux
  Foundation Delta Lake project). crates.io `deltalake`: **3,137,854 downloads** (536,055 recent),
  v1.1.0. Python `deltalake` is widely used (Polars, Daft, etc.).
- https://github.com/delta-io/delta-kernel-rs: 363 stars. crates.io `delta_kernel`: 3,366,858
  downloads, v0.29.0.

## Core protocol code (delta-rs, non-test code lines)
`crates/core/src/kernel/transaction/`: `mod.rs` 864 (commit builder + retry loop), `conflict_checker.rs`
**555**, `protocol.rs` 292 (reader/writer feature checks), `state.rs` 163 → **1,875**.
Shape: `conflict_checker.rs` has 1 `async fn` (`WinningCommitSummary::try_new`, which reads the winning
commit's log entry), 0 unsafe/atomics/locks, 3 `dyn`. `check_conflicts()` and its six checks
(`check_protocol_compatibility`, `check_no_metadata_updates`,
`check_for_added_files_that_should_have_been_read_by_current_txn`,
`check_for_deleted_files_against_current_txn_read_files`, `…_deleted_files`,
`check_for_updated_application_transaction_ids_that_current_txn_depends_on`) are **sync**. `mod.rs`
has 3 `async fn` and 24 `.await`, in the `IntoFuture` commit loop: write the tmp commit, try
put-if-absent of `N.json`, and on `VersionAlreadyExists` read the winning commit, run the checker,
and retry at N+1.
Dependency: read-predicate matching uses DataFusion (`files_matching_predicate`,
`AddContainer::predicate_matches`) and has to be trusted as an over-approximation.

delta-kernel-rs: `Transaction::commit(self, engine: &dyn Engine)` is **sync** by design (all I/O
through the `Engine` trait), but on a lost race it just returns a `Conflicted` result. There is **no
conflict checker / rebase** in kernel, so the protocol surface is only "blind append via
put-if-absent". Too thin for now.

## Crisp safety property
**The Delta log is a gap-free sequence of versions. Each version is written exactly once
(put-if-absent). The committed history is (write-)serializable at the table's isolation level.** In
particular, a transaction that read files matching predicate P never commits after a concurrent
commit that added or removed a file matching P (Serializable/WriteSerializable). Readers of version N
see exactly the effect of commits 0..N (Vanlightly's `ConsistentRead`).

## Spec availability
- Normative: Delta `PROTOCOL.md` (delta-io/delta) defines log semantics and isolation levels.
- **Third-party TLA+**: Jack Vanlightly, `Vanlightly/table-formats-tlaplus/delta-lake/basic_cow/delta_lake.tla`
  (651 lines, 45 stars, 2024-10). OptimisticTxn with Read/Write/VersionCheck/Commit phases,
  PutIfAbsentSupported / UseCoordination switches, invariant `ConsistentRead`, TLC config with 2
  writers and OpLimit 4. It models conflict checking abstractly. Blog: "Understanding Delta Lake's
  consistency model" (jack-vanlightly.com, 2024-04-29).

## Bug signal
`gh issue list -R delta-io/delta-rs --state all --label bug --search 'concurrent OR conflict OR "commit" OR "data loss" OR "lost"'`
returns 186. Of these, 36 have concurrency/conflict/loss words in the title. Real concurrency-safety ones:
#1254 "Data is replicated when overwriting data concurrently", #2509 "Concurrent delete raises
exception but performs delete", #2643 "Concurrent checkpoint creation leads to corrupt delta table",
#3049 "Write operations with without_files lead to data loss due to checkpointing", **#3622 (2025-07)
"Concurrent overwrite doesn't fail conflict checking"**, #3665 "ConflictChecker::check_protocol_compatibility
doesn't correctly handle concurrent changes …". Unverified observation from reading
`conflict_checker.rs:520–565`: in the non-`datafusion` build, a txn with read predicates that did not
read the whole table checks **no** concurrently added files (`vec![]`), although the comment says "err on
the safe side is to assume all files match". Worth a closer look.
The conflict checker is a port of Spark's `ConflictChecker` (2023). Its current path's history starts
2025-04-11 (29 commits). The crate is 1.x.

## Effort and blockers
- Port: about 1.9K lines. The checker is sync; the commit loop needs de-async (one CaS-like step per
  attempt). The spec is route B-ish (Vanlightly's TLA+), but it would need extending to the actual
  isolation levels and action types (Add/Remove/Metadata/Protocol/Txn).
- **Biggest blocker**: the checker is data-dependent on Arrow/DataFusion structures (`LogData`,
  predicate pruning over stats). Porting near-verbatim means trusting a large DataFusion surface, and
  soundness hinges on that trusted predicate over-approximation. Second: much of the "distributed"
  content is a single put-if-absent register, so the composition is thin. That is similar to slatedb
  and iceberg-rust (iceberg-rust was rejected for I/O interleaving; delta-rs is better separated).

## Verdict: **Optional**
It is popular (3M+ downloads), with a crisp isolation property, a sync conflict checker, a third-party
TLA+ model and live concurrency bugs (#3622 in 2025). But the protocol is essentially "CaS on the next
log version + a data-dependent conflict predicate", and faithful porting drags in Arrow/DataFusion. It
is a good second choice if the category wants a data-lake/table-format representative.

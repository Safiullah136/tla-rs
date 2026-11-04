# delta-rs: findings

Bugs found in the delta-rs case (`roadmap.md`). Each entry gives the code path, the witness, the property it
violates (`roadmap.md` §3), the affected versions and what upstream knows. Nothing here has been reported upstream;
reporting is the user's decision.

**Witness harness.** `scripts/bench/delta-rs/witness/commit_witness.rs`, run by `run.sh` against an unmodified
revision, which `git archive` exports. The witness is copied in as a new integration test,
`crates/core/tests/commit_witness.rs`, and no existing file changes. delta-rs does not commit a `Cargo.lock`; the
resolved locks are kept next to the harness (`Cargo.lock.<sha8>`). The toolchain is rustc 1.96.0, since delta-rs
pins 1.95.0 and 1.95.0 is not installed here. Outputs are in `evidence/`.

**Two levels of witnesses.**
- **Commit API** (`commit_witness.rs`). The scenarios commit explicit `Add` and `Remove` actions through
  `CommitBuilder` on an in-memory object store. No Parquet files exist, so the claims concern the table's file set,
  metadata and log. A store wrapper (`AmbiguousPut`) gives the answers described below.
- **End to end** (`e2e/`). The released Python package `deltalake` 1.6.6 from PyPI writes real Parquet data through
  its own S3 client to moto's S3 server (versions in `e2e/requirements.txt`). It uses `write_deltalake`,
  `optimize.compact`, `delete` and `DeltaTable.create`.
  - Writer A goes through `e2e/fault_proxy.py`, which forwards everything unchanged. For W1–W4 it answers 503 to one
    create-only PUT after the server applied it, and `object_store`'s own retry produces the `AlreadyExists`. For
    W5–W6 it only holds one creator's PUT of v0 until the other has created the table.
  - Writer B goes to the server directly.
  - Run with `e2e/run_e2e.sh <venv>`; output in `evidence/e2e-python-deltalake-1.6.6.txt`.

| Revision | What it is | Result |
|---|---|---|
| `460c9040` | `main`, 2026-11-03 (the pin; `deltalake-core` 2.0.0, unreleased) | W1–W8 witnessed (`evidence/witness-460c9040.txt`) |
| `rust-v1.1.2` (`9308b125`) | latest Rust release, 2026-10-17 | W1–W8 witnessed (`evidence/witness-rust-v1.1.2.txt`) |
| `python-v1.6.6` | latest Python release, 2026-09-24 (PyPI `deltalake` 1.6.6) | W1–W8 witnessed end to end with real data (`evidence/e2e-python-deltalake-1.6.6.txt`) |
| PyPI `deltalake` 1.2.1 | 2025-10-21, before #3982 | control for D3: W7 and W8 fail with a conflict, as they should (`evidence/e2e-python-deltalake-1.2.1-control-d3.txt`) |

**Summary.**

| Bug | What | Needs | Status upstream | Count |
|---|---|---|---|---|
| D1 | A landed commit is retried as another writer's: duplicates, undone deletes, false conflicts | an ambiguous PUT (a 5xx after the PUT was applied) | no report found | new |
| D2 | The creator that loses the race for v0 commits with no conflict check | two creators, no fault | no report found | new |
| D3 | Removes with `dataChange = false` are ignored by the remove-vs-remove check: a full overwrite or a DELETE without a predicate after a concurrent OPTIMIZE keeps the old rows | an OPTIMIZE in the window, no fault | #4851 (open, 2026-10-10), fix PR #4943 open | known |

## D1. A commit that landed is retried as if another writer had won

**Path.** The committer turns the store's `AlreadyExists` into "another writer has this version" without looking at
the existing entry:
- at the pin, `logstore/committer.rs:145` (`Err(AlreadyExists) => Ok(CommitResponse::Conflict { version })`);
- in `rust-v1.1.2`, `logstore/mod.rs:897` and `default_logstore.rs:88` (`VersionAlreadyExists`).

The commit loop (`kernel/transaction/mod.rs:988-997`) then lists the log, loads the "winning" commit, which is its
own, runs the conflict checker against it and, if that passes, commits the same actions again at the next version.

**Why `AlreadyExists` can mean "my own write landed".** `object_store` 0.13.2 retries every response with status
5xx, 429 or 408, whatever the request's idempotency (`src/client/retry.rs:405-411`; the `idempotent` flag only gates
transport timeouts, `:435-441`). The defaults are 10 retries and a 100 ms initial backoff. When the first attempt of a
create-only PUT was applied but its answer was an error, the retried request fails its precondition: S3 and Azure
send `If-None-Match: *`, GCS sends `x-goog-if-generation-match: 0`. `object_store` reports that as `AlreadyExists`
(`aws/mod.rs:188-196`, `gcp/client.rs:410`). `AmbiguousPut` gives exactly this answer: the inner store applies the
PUT, then the caller receives `AlreadyExists`. In W2 and W3 it also pauses in between, and a concurrent writer
commits there; in a real run that window is the backoff plus the retry's round trip.

| Witness | Scenario | Expected | Observed (both revisions) |
|---|---|---|---|
| W1 | A blind append of `f`; its PUT of v1 lands, the answer is `AlreadyExists` | `Ok(1)`, `f` added once | `Ok(2)`; `f` added at v1 and again at v2 |
| W2 | As W1 at v3; before A's retry, an OPTIMIZE that read v3 compacts `g1`, `g2`, `f` into `c` (v4) | `c` live, `f` not | A commits `f` again at v5; live files `{c, f}`, so `f`'s rows are in the table twice |
| W3 | As W1 at v2; before A's retry, a DELETE that read v2 rewrites `f` as `f2` without the deleted rows (v3) | `{g1, f2}` | A commits `f` again at v4; live files `{g1, f, f2}`, so the deleted rows are back |
| W4 | A DELETE that removes `g1`; its PUT of v2 lands, the answer is `AlreadyExists` | `Ok(2)` | `Err(CommitConflict(ConcurrentDeleteRead))`, yet v2 holds A's remove and `g1` is gone |

**End to end (`deltalake` 1.6.6, real data).**
- W1: A is told version 2; the log has three versions of 10 rows each. The snapshot has 20 rows, but a reader that
  consumes the log by version receives 30.
- W2: 30 rows were written and the table has 40; ids 100–109 appear twice.
- W3: the table has 25 rows instead of 15; the five rows the DELETE removed are present.
- W4: `CommitFailedError: ... a concurrent transaction deleted data this operation read`. There was no concurrent
  transaction, and the table is empty.

**Why the checker lets W2 and W3 through.** A blind append reads nothing. Its read set is the files of its read
snapshot, and `f` is not among them, because `f` is the append's own file. So DELETE's removal of `f` does not touch
the read set. OPTIMIZE's removals carry `data_change = false`, which the read-file check ignores
(`conflict_checker.rs:597-606`), and its added files do not conflict with a blind append.

**Consequences.**
- W1: the snapshot is unchanged, because log replay keeps one `add` per path. A reader that consumes the log by
  version, such as a change data feed or a streaming source, sees `f`'s rows twice (by reading; not run).
- W2: streaming appends with a periodic OPTIMIZE is the standard Delta pattern; one ambiguous PUT duplicates a batch.
- W3: a DELETE is undone.
- W4: the caller is told that the delete failed although it is in the table.

**Not exposed.** A transaction that carries a `txn` app id conflicts with its own landed commit
(`conflict_checker.rs:656-670`). Such a writer gets a conflict error for a commit that landed (as in W4) instead of a
second copy (by reading; not run).

**Violates.**
- Property 2 (report consistency) in W1–W4.
- Property 3 (serializable writes) in W2 and W3. The final history is not a serial execution of the submitted
  transactions, each applied once.

**Fix direction.** On `AlreadyExists`, read version v back and compare it with the payload. If it is this attempt's,
report `Committed` at v. The schema already has `commitInfo.txnId` (`kernel/models/fields.rs:75`), but
`TransactionInfo.txn_id` is always `""` (`conflict_checker.rs:161,185`), so a per-transaction id is the cheaper key.
lance fixed the same class (#7722, #8123); tikv/client-rust fixed an RPC analogue (#555).

**Fix.** Patch `0001` in `reports/upstream-drafts/delta-rs/` (not posted): a `txnId` in the commitInfo, and a
read-back on `AlreadyExists`. W1–W4 pass as regression tests on the patched tree (`evidence/regression-fix-206dee95.txt`).

**Upstream.** No report was found (searches of delta-io/delta-rs issues, 2026-11-03: "duplicate commit", "duplicate
rows retry", "ambiguous", "idempotent commit", "AlreadyExists retry commit duplicate", "conditional put retry
duplicate commit"). #2609 has a similar title but a different cause: uncommitted data files of a failed write, which
the maintainers closed as expected behaviour.

## D2. Losing the race for version 0 skips every conflict check

**Path.** `kernel/transaction/mod.rs:818-846`. A writer with no read snapshot, which means it is creating the table,
commits version 0. If that PUT answers `AlreadyExists`, the loop loads the latest snapshot and continues with
`read_snapshot = latest`. The next test, `latest_version > read_snapshot.version()`, is false, so no conflict check
runs against versions 0..latest. The transaction's Protocol and Metadata actions commit on top of the other writer's
table. The arm came from #3513 (merged 2025-12-09), which fixed #3505 ("Initial table creation may fail with multiple
writers") by adding the retry.

No fault is injected: `arm_before` holds one creator's PUT of v0 until the other has created the table, an ordinary
interleaving of two writers.

| Witness | Scenario | Expected | Observed (both revisions) |
|---|---|---|---|
| W5 | Two `CreateBuilder`s with `SaveMode::Ignore` ("create if not exists"). B creates the table (columns `name`, `value`; `delta.appendOnly = true`) and appends `g1`; then A's PUT of v0 meets B's | A returns B's table untouched | A returns `Ok` and commits its definition at v2. The table id changed, the schema is now `[id]`, `delta.appendOnly` is gone, and `g1` (written under B's schema) is still live |
| W6 | Two `CreateBuilder`s with `SaveMode::ErrorIfExists` | A fails: table already exists | A returns `Ok`; v1 is a second CREATE TABLE |

**End to end (`deltalake` 1.6.6).** W5: A's `DeltaTable.create(mode="ignore")` returns normally. The table id
changed, the schema is now `[id]` and `delta.appendOnly` is gone. B's three rows (`name`, `value`) read back as
`{'id': None}` three times, so B's data is no longer visible. W6: `mode="error"` returns normally; the log holds two
CREATE TABLE versions.

**Consequences.**
- Pipelines whose workers each "create if not exists" at start-up silently replace the table's schema, id and
  properties. Dropping `delta.appendOnly` removes a guard that later writers rely on.
- Files written under the earlier schema stay live under the new one.
- A table-id change breaks readers that pin the id (by reading; not run).
- `write_deltalake` to a new path from several workers, #3505's own scenario, takes the same path with its data
  files (by reading; not run).

**Violates.** Property 3. The protocol's rules make a winning commit's Metadata or Protocol action a conflict for any
transaction (`check_no_metadata_updates`, `check_protocol_compatibility`); the loop never applies them to v0..latest.
`CreateBuilder`'s save modes are violated too.

**Fix direction.** After losing v0, check the transaction against versions 0..latest as winning commits. B's v0
carries Metadata and Protocol, so the check fails as a conflict. `CreateBuilder` can then honour its mode, returning
the existing table for `Ignore` and failing for `ErrorIfExists`.

**Fix.** Patch `0002` (not posted): the losing creator reports `MetadataChanged`. W5 and W6 pass as regression
tests on the patched tree.

**Upstream.** No report was found (searches 2026-11-03: "concurrent table creation", "already exists version 0",
"create table concurrently metadata overwritten", "SaveMode::Ignore concurrent create"). The thread of #3505 asked
only for a retry.

## D3. Removes with `dataChange = false` are ignored by the removal checks (known: #4851)

**How we came to it.** Writing the spec's conflict rules from the reference implementation, Spark's
`ConflictChecker` (delta-io/delta `6a62fd86`, `ConflictChecker.scala:170`, `1216-1263`), showed that Spark counts
every `RemoveFile` of a winning commit in both removal checks, whatever its `dataChange`. delta-rs filters both
(`conflict_checker.rs:597-606` and `:638-640`): the delete/read check since #3982 (`6f105c61`, merged
2025-12-21), the delete/delete check since #4568 (`cbdcfae6`, 2026-09-07). OPTIMIZE removes with
`dataChange = false`, so a transaction that removes the same files never sees that OPTIMIZE already removed them.

**Which transactions.** Only those whose added-files check also misses OPTIMIZE's new file, because they have no
read predicate and do not read the whole table: a full overwrite (`mode="overwrite"`, no predicate) and a DELETE
without a predicate. In WriteSerializable, a predicate DELETE, UPDATE or MERGE sees the compacted file in
`changed_data_added_files` (every Add of a non-blind commit, `conflict_checker.rs:356-362`). Its predicate
matches that file, so it fails with `ConcurrentAppend`, as it should. For a DELETE without a predicate, a second change
contributes: since #4117 (`f485cbc8`, 2026-01-24) it commits with no read predicate, while 1.2.1 recorded one that
matched every file.

No fault is injected: `arm_before` (commit API) or the proxy's `before` mode (end to end) holds A's PUT of its
version while B's OPTIMIZE commits that version. This is an ordinary interleaving.

| Witness | Scenario | Expected | Observed (pin, `rust-v1.1.2`, `deltalake` 1.6.6) |
|---|---|---|---|
| W7 | A full overwrite of a two-file table loses its version to an OPTIMIZE of those two files | a conflict | it commits; end to end, the table has 30 rows (20 old, 10 new) instead of the 10 new ones |
| W8 | A DELETE without a predicate, same race | a conflict | it commits; end to end, the table still has all 20 rows |

**Control.** PyPI `deltalake` 1.2.1 (2025-10-21, before #3982) runs the same two scenarios against the same
server. W7 fails with `ConcurrentDeleteRead`, and W8 with `ConcurrentAppend`.

**Violates.** Property 3 (serializable writes). The model's rules are Spark's (`src/protocol/Delta/model.rs`).

**Which filter is the bug (decision B, 2026-11-04, `fixes.md`).** Only the remove-vs-remove filter (#4568), as in
upstream's PR #4943. The read-vs-remove filter (#3982) is sound at the level of content: the OPTIMIZE's new files go
through the added-files check, which catches every transaction whose predicate selected the moved rows. A transaction
with no predicate is caught only because it removes the same files. Both witnesses are of that kind, and the fix makes
both conflict.

**In the proof** (`coupling.md` §4), D3 is a verified theorem, `lemma_d3` in `src/ports/deltars/coupling/checker.rs`.
`check_conflicts` at the pin establishes `facts(c, false)`. The theorem gives inputs for which those facts hold while
the spec's rule says conflict: the winning commit removes, with `dataChange = false`, a file the transaction also
removes (W7, W8). `lemma_checker_sound` derives the absence of a conflict only from `facts(c, true)`, where the
remove-vs-remove check counts every Remove, which is the fix.

**Fix.** Patch `0003`, the same change as PR #4943. W7 and W8 pass as regression tests on the patched tree.

**Upstream.** Reported 2026-10-10 as #4851 by an outside contributor. The report has the same analysis: both
filters; overwrite and DELETE without a predicate; two concurrent OPTIMIZEs duplicating rows, which we did not run.
The fix PR #4943 is open. We count D3 as **known**; our part is the confirmation at the pin, on `rust-v1.1.2` and
end to end on 1.6.6, plus the 1.2.1 control.

**Not run.** A commit-level control at `6f105c61` and its parent: those revisions use `object_store` 0.12, whose
`ObjectStore` trait the harness does not implement.

## Observations (not bugs at the pin)

### O1. `isBlindAppend` is the application's claim, and the checker trusts it

**Found while writing the composition (DL2 step 3c).** Spark computes `commitInfo.isBlindAppend` from the
transaction: no read predicate, only data-change Adds. delta-rs never computes it. `assign_commit_info_metadata`
(`kernel/transaction/mod.rs:375-383` at the pin) copies it from the application's commit metadata
(`CommitProperties.custom_metadata["isBlindAppend"]`, checked only for being a boolean, `python/src/lib.rs:2982`),
and leaves it unset otherwise.

The conflict checker trusts the flag. Under WriteSerializable, a winning commit marked blind has its Adds skipped
(`conflict_checker.rs:349-357`). An application that marks a commit blind although the transaction read data (a MERGE
that inserts when no row matches) lets a concurrent WriteSerializable transaction with an overlapping predicate miss
its rows.

**Status.** A contract-exposed hazard, not witnessed. Unset (the default), the flag is conservative. The verified
port states the contract (`prepared_ok`: a blind claim is true), and the model admits only true claims
(`spec.md`).


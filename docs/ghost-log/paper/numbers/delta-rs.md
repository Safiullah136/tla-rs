# delta-rs: numbers for the paper (2026-11-04)

Part of the case-study numbers (`README.md` on the branch `paper-numbers`: the counting rules, the table and the
summaries across cases are there). Measured on the branch `delta-rs` at `46763014` (DL1–DL4 done; the commit path
is verified with the fixes of D1, D2 and D3). Sources: `docs/ghost-log/delta-rs/{findings,fixes,coupling,spec,
port-audit}.md`. TODO marks what is not yet recorded.

## 1. Spec source

The Delta commit specification (`src/protocol/Delta/model.rs`, `docs/ghost-log/delta-rs/spec.md`), written by us
from the reference implementation's rules: Spark's `ConflictChecker` (delta-io/delta `6a62fd86`) and PROTOCOL.md.
It is abstract: files are integers, a read predicate is its file extension, Metadata and Protocol are opaque
values. Two choices depart from Spark:
- The read-vs-remove rule counts only Removes with `dataChange`, as delta-rs does since #3982 (the author's
  decision B, 2026-11-04). Serializability then holds at the level of rows, not files.
- The commit's `isBlindAppend` is the transaction's claim, required to be true (`txn_ok`). delta-rs takes it from
  the application.

Its safety is proved by us:
- **P1, P2, P4, P5, P5b**: one inductive invariant (`safety.rs`, `live.rs`).
- **P3** (serializable writes, at the level of rows): `content.rs`, under two content contracts (§6, 1b and 2).

## 2. Implementation size

Measured with `scripts/locality/paper_table.py` of `paper-numbers` (`ff4e3529`), with this entry added:

```python
'delta-rs': dict(
    spec=[P + 'Delta/model.rs', P + 'Delta/mod.rs'],
    safety=[P + 'Delta/' + f for f in ('safety.rs', 'live.rs', 'content.rs')],
    instance=[P + 'Delta/' + f for f in ('ghost_log.rs', 'compose.rs')],
    port='src/ports/deltars/',
    proof=['coupling/**'], trusted=['shims/**'], exclude=[]),
```

| Spec | Safety | Instance | Impl-side proof | Proof (instance + impl-side) | Impl | Trusted | Unverified |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 192 | 698 | 446 | 2,438 | 2,884 | 1,499 | 862 | 436 |

Most of the trusted lines are the shims (503: delta-kernel's actions, protocol and features, object_store, DataFusion,
tracing) and the host functions behind the port's boundary (snapshot replay, the log store, JSON). Most of the
unverified lines are the protocol checker, `kernel/transaction/protocol.rs` (283), which stays outside `verus!`
(gate class 1b).

## 3. Proof that the implementation is correct

Verus 0.2026.10.18 at the default rlimit:
- 274 verified, 0 errors in the stand-alone crate (with the shared ghost-log core);
- the delta-rs modules give 206 verified, 0 errors in the full crate;
- gate green at `ed32b01f` (rolling 8,912 verified, 0 errors, no auto-chosen triggers).

What is proved (`coupling.md` §4):
- **Each writer** (`into_future_body`):
  - P2: `Ok(v)` means version v is the transaction's and no other is; a conflict verdict means it is in none;
  - at most one put can land: each put is preceded by `absent`;
  - every put carries the guarantee that its bytes are a landed spec commit (`lands`, `puts_ok`): `txn_ok`'s
    conditions and `no_conflict` over the versions below.
- **The store** (`theorem_store`): from the writers' guarantees, under the closed world (§6):
  - the store's history is the log of a behaviour of the spec;
  - every report agrees with it, a delayed put included.
- **LogRefines through the shared core**: the table's ghost log refines (`ghost_log.rs`, `theorem_log_refines`).

Negative controls (`scripts/deltars/negative_controls.py`). Each undoes one fix or rule, and Verus rejects the named
obligation:

| Control | Rejected obligation |
|---|---|
| `d1` | `put_lost` |
| `d2` | the loop-entry invariants |
| `d3` | the remove-vs-remove invariant |
| `nocheck` | `checked` |
| `spec-d3` | P5b |
| `spec-noread` | P3 |

## 4. Original-code retention

`scripts/port_diff_deltars.py`: 1,709 original lines carried (the conflict checker, the protocol checker, the commit
loop and the committer). 301 do not appear unchanged in the port, so 82.4% are kept verbatim.

| File | Carried | Changed | Verbatim |
|---|---:|---:|---:|
| `kernel/transaction/conflict_checker.rs` | 740 | 224 | 69.7% |
| `kernel/transaction/protocol.rs` | 350 | 7 | 98.0% |
| `kernel/transaction/mod.rs` | 438 | 54 | 87.7% |
| `logstore/committer.rs` | 181 | 16 | 91.2% |

The checker's share is the lowest: 25 combinator chains rewritten as loops (T3), 22 `#[error]` lines (T8). The
changes after DL1 (85.4%) are verification-only:
- `pub` narrowed to `pub(crate)` where a contract names private accessors;
- loop labels;
- named results;
- the store view passed along;
- the fixes' lines.

## 5. Audit size

TODO: the IOMatch, LogRefines and top-level statements, by `README.md` §7 (`theorem_store`'s statement, `writer_ok`,
`world_ok`, `lands`, `landed`).

## 6. External contracts

**Classification** (`README.md` §6). Counted as rows.

| Category | Rows |
|---|---|
| 1a Platform, std, math | 4. The std specifications (`<[T]>::to_vec`, `Option::as_deref` as a function of its argument, `slice::from_ref`, `Arc::as_ref`). `String` and `TableFeature` obey the hash-table key model (T7 axioms). The derived `Clone` of the action and opaque types returns an equal value. A path is one file and an app id one integer (`file_id`, `app_int` injective) |
| 1b Unverified own code | 8. The protocol checker (`protocol.rs`, outside `verus!`). The JSON codec: `get_actions` (`decode`), `get_bytes` (the commit's bytes have its actions' views), the retry-count rewrite (keeps the views and the transaction id), `own_entry`. Fresh ids: `CommitData::new` puts a fresh `txnId` (D1's fix); the writers name new data files (UUIDs). `newly_enabled_features` (a set difference). The operations that prepare a commit (`prepared_ok`): its Removes and OPTIMIZE's named files are live at the read version, one reconciling action per file, a creator writes Metadata and Protocol. The OPTIMIZE contract for P3 (`reorg_ok`: actions without `dataChange` move rows) |
| 2 External contracts | 6. The object store: a create-only put is a put-if-absent register (`put_opts`: `Ok` landed, `AlreadyExists` taken, growth by others only); `read_commit_entry` returns the stored bytes; listing returns a version at or after its argument. delta-kernel's replay: a snapshot is the replay of the store's prefix (`axiom_table_files`, `table_proto`, `table_props`). DataFusion: the matching files include every file the predicate matches (`axiom_matching_files`), and pruning is sound for P3 (`covers`); a parsed predicate is a function of its string. The application: an `isBlindAppend` claim is true (O1) |
| 3a Not covered | 4. The commit strategy: conditional put with byte payloads (`gate_ok`; the rename-based `TmpCommit` stores are not covered). The closed world: every writer of the table is a delta-rs writer on this path (Spark and other engines are not covered), and transaction ids are distinct. Tables configured with snapshot isolation. Log cleanup: the model's log only grows, while `cleanup_expired_logs_for` (a post-commit hook) and VACUUM delete commit files older than the retention below a checkpoint. A writer whose read version is older than the retention can find a version it must check gone. The code then stops with a non-definitive error (`WinningCommitSummary::try_new`: `InvalidVersion`), but the store contract says a version below the history's length is never missing. The post-commit hooks are outside the verified path |
| 3b Known-buggy paths gated | 0. D1, D2 and D3 are fixed in the verified port, not gated |

## 7. Bugs and new bugs, confirmed by verification

| Finding | What | New | Confirmed by verification |
|---|---|---|---|
| D1 | A landed commit is retried as another writer's after an ambiguous create-only put: duplicated rows, deleted rows back, a landed DELETE reported as a conflict | new (no upstream report) | the loop's `absent` / `put_lost` obligation fails on the unfixed loop (`d1`) |
| D2 | The creator that loses version 0 commits with no conflict check: the table's metadata replaced, `ErrorIfExists` succeeds | new (no upstream report) | the loop-entry invariants fail on the pin's creator path (`d2`) |
| D3 | Removes with `dataChange = false` are ignored by the remove-vs-remove check: an overwrite or a DELETE without a predicate after a concurrent OPTIMIZE keeps the old rows | known (#4851, PR #4943) | `lemma_d3` (the pin's facts admit a spec conflict), the `d3` control, and P5b fails under the pin's rule (`spec-d3`) |

**Totals:** 3 bugs, 2 new. All three are witnessed on the pin, on `rust-v1.1.2` and end to end with PyPI `deltalake`
1.6.6 (`findings.md`). Verified fixes are in the port. Upstream-style patches (not posted) pass the witnesses as
regression tests (`reports/upstream-drafts/delta-rs/`).

## 8. Bugs where outside code violates a contract

None confirmed. O1 (`findings.md`) is a contract-exposed hazard, not witnessed: an application can claim
`isBlindAppend` for a transaction that read data.

## 9. Performance

TODO (DL5): the original against a fork whose commit path is the verified port.

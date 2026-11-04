# delta-rs: numbers for the paper (2026-11-04)

Part of the case-study numbers (`README.md` on the branch `paper-numbers`: the counting rules, the table and the
summaries across cases are there). Measured on the branch `delta-rs` at `46763014` (DL1–DL4 done; the commit path
is verified with the fixes of D1, D2 and D3); audit size at `51fa781d`, performance 2026-11-04 (DL5). Sources: `docs/ghost-log/delta-rs/{findings,fixes,coupling,spec,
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
| 192 | 698 | 446 | 2,449 | 2,895 | 1,504 | 862 | 436 |

After P1 (2026-11-04, `port-audit.md` §2: the read-vs-remove loop drains the read files instead of cloning their paths);
before it, impl-side proof 2,438 and impl 1,499.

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

**212 SLOC** under the definition of `README.md` §7 (with its rule on which instance definitions LogRefines counts),
at `51fa781d`, counted by `scripts/locality/audit_deltars.py`.

| Part | SLOC | What |
|---|---:|---|
| IOMatch | 184 | The store (147): which spec commit a version's bytes are (`abs_log`, `abs_commit` and what they read: the codec's result `decode`, the transaction id `owner`, the action views `adds_of`, `removes_of`, `metadatas_of`, `protocols_of`, `app_ids_of`, and `first_commit_info`, `blind_of`, `add_ids`, `remove_ids`, `has_dc_add`, `has_dc_remove`, `meta_id`, `proto_id`, `file_id`, `app_int`): 118. The writer's record of the store (`StoreView`) and what the record says (`puts_ok`, `put_lost`, `puts_lost`, `mine_at`, `absent`): 29. The application (29): what a writer reports (`report_of`, `definitive`, `version_spec`) and its run as the composition reads it (`WriterRun`, `writer_ok`). 8 in the IOMatch clauses of `into_future_body`'s contract |
| LogRefines | 11 | The instance's interface naming the spec (`DeltaP::init_ok`, `DeltaP::next`): 6. The run (`is_run`: `init`, then `next` between consecutive states): 5 |
| The theorem's statement | 17 | `theorem_store` (signature and contract) |

The gate conditions are not in Audit; they are counted in rows, in §6.

Not counted, because the verifier checks them (README §7, counting details):
- the instance's action relation and state update (`init`, `apply`, `enabled`, `action_holds`), checked by
  `lemma_init_ok`, `lemma_action_next` and the log's certification; the instance's types (`Field`, `Value`, `Label`);
- the witnesses the theorem's conclusions are about: the table's ghost log (`glog`, `version_segs`), the run
  (`run_of`, `run_state`, `mid_state`) and the transactions (`txns_of`). The conclusions hold of them whatever they
  are (`log_inv`, `fully_closed`, `is_behavior`, `is_run`), and the replay and the run's last state are pinned to
  `abs_log(h)`, which is counted;
- the guarantee a put carries (`lands`, `landed`, `TxnIn`, `txn_in_of`): the writers prove it and `theorem_store`
  needs it.

Not counted, as for every case: the premises' definitions, which are gate conditions (`world_ok`, `put_at`,
`adds_fresh`: §6, 2 and 3a; `gate_ok`: 3a; `prepared`, `views_eq`: 1b); the coupling's internal invariants
(`rely`, `entry_ok`, the loop invariants), the proofs and the verified code; the spec (`model.rs`) and its safety
(`safety.rs`, `live.rs`, `content.rs`); the shared core.

**Channel completeness.** The port's 81 public functions, by what ties their effect or output to the log:

| Functions | Count | Class |
|---|---:|---|
| `into_future_body` (behind `IntoFuture for PreparedCommit`) | 1 | IOMatch: its puts are recorded (`StoreView.puts`), its result is the report (`report_of`) |
| `CommitBuilder::{with_actions, with_app_metadata, with_max_retries, with_post_commit_hook}`, `build`, `CommitData::new`, `with_read_files`, `PreparedCommit::commit_or_bytes` | 8 | the transaction's inputs: they fix what the writer commits (`txn_in`, under `prepared`: 1b) |
| The store's host functions: `read_commit_entry`, `write_commit_entry`, `abort_commit_entry`, `get_latest_version`, `object_store`, `committer`, `commit_uri_from_version`; the committer's `commit`, `abort`, `new`, `strategy` and `payload_kind` (two) | 13 | the store channel: each call extends the writer's `StoreView` under the store contract (§6, 2) |
| The snapshot (`try_new`, `update` and 13 accessors) | 15 | reads of the store's prefix, under the replay contract (§6, 2) |
| The codec (`get_actions`, `get_bytes`, `update_retry_count_in_bytes`, `own_entry`) | 4 | 1b (§6) |
| The conflict checker's `TransactionInfo`, `WinningCommitSummary`, `ConflictChecker` | 19 | internal, verified: no input or output of their own |
| The protocol checker (`protocol.rs`) | 11 | 1b, outside `verus!` (§6): no input or output of its own |
| Helpers (`kernel/mod.rs`, `protocol_ext.rs`, `state.rs`, `delta_datafusion.rs`, `protocol.rs`) | 10 | pure functions with contracts: no input or output |

**Gap:** `PostCommit` carries more than the version the report names: the snapshot after the commit, the metrics,
and the post-commit hooks' work. None is tied to the spec. The post-commit hooks are a 3a row (§6); the snapshot is
replayed by the host after the verified path returns.

Reproducing, from the repository root:

```bash
mkdir OUT && git archive 51fa781d src | tar -x -C OUT
cp scripts/locality/audit_deltars.py OUT/
git show ff4e3529:scripts/locality/audit_index.py > OUT/audit_index.py
git show ff4e3529:scripts/locality/paper_table.py > OUT/paper_table.py   # then add the delta-rs entry of §2
(cd OUT && python3 audit_deltars.py)
```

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

`docs/ghost-log/delta-rs/perf.md` §5–§6, on dedicated c6id.4xlarge machines (AWS us-east-1), 2026-11-04. There are
three builds:
- the pin;
- the pin with the three fixes (`fix`);
- `fix` with its commit path replaced by the verified port's executable code (`fork`, the verification lines erased
  by the paper table's classifier).

Fork / fix is what verification costs. The fork is the port with P1 (`port-audit.md` §2).

| Measurement | fork / fix | fix / pin |
|---|---|---|
| delta-rs's own `write` (16 cases) and `merge` (17 cases), geometric mean (before P1; P1's loop does not run there: one writer) | 0.980 and 0.993 | 1.010 and 1.002 |
| Commit latency, one writer behind by 10 versions, P = 0 to 10,000 live files (D1–D4) | 0.955–0.997 | 0.963–1.070 |
| Wall time per attempt, 1 or 8 writers appending (M1–M5, L1–L2) | 0.991–1.028 (within the spread) | 0.965–1.002 |
| S3-like latency (in-memory store, 15/30/25 ms per GET/PUT/LIST): lag at P = 1,000 and 10,000; 8 writers | 0.992–1.000 | 1.000–1.003; 8 writers 1.094 |
| Store requests per commit | equal | equal, plus one GET per lost race (D1's read-back) |
| The conflict checker alone (K1–K3, P = 1,000 and 10,000) | 1.030–1.166 | 0.932–0.990 |

Verification costs nothing measurable end to end, on a local store, in memory and on an S3-like store. The checker alone
is 3–17% slower: the port holds the read files in a `Vec` (T4) where the original streams them. P1 removed the larger
part of that cost; before it, a commit checking a read set of thousands of files cost 3–5% (D3 1.032, M4 1.050). S3
itself was not measured (no permissions in the AWS account). The builds make the same requests, so S3's round trips
cost them alike.

The fixes cost nothing measurable except under contention on an S3-like store: 8 writers take 9% longer. D1's
read-back adds one GET per lost race and changes the latency distribution (median 148 ms against 977 ms, p99 11.6 s
against 2.3 s).

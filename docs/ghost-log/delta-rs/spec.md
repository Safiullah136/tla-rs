# delta-rs: the Delta commit spec

The abstract spec that the delta-rs port will refine. It is in `src/protocol/Delta/`: the model is `model.rs` and the
safety proofs are in `safety.rs`. This is the phase-1 draft (`roadmap.md` §5, step 3).

## 1. Sources and what is ours

- **Delta protocol.** `delta-io/delta` `PROTOCOL.md` at `6a62fd86`. It states the goal ("Serializable ACID Writes")
  and the writer requirements: never overwrite a log entry, ratify a version at most once, one reconciling action per
  key, transaction identifiers. It does not state conflict rules.
- **Conflict rules.** Spark's `ConflictChecker`, the reference implementation, at the same commit
  (`spark/.../ConflictChecker.scala:326-357`, `1183-1290`). delta-rs mirrors it in
  `kernel/transaction/conflict_checker.rs`.
- **Ours.** The model, the choice of abstractions, the properties P1–P5b as stated below, and their proofs. Nobody
  has a code-level proof of a Delta writer. The Stateright model that delta-rs once had (removed in `fa028860`,
  2025-11) covered the old S3 lock path, not the checker.

## 2. The model

**State.**
- `log: Seq<Commit>`: version v is `log[v]`.
- `txns`: every prepared transaction, with what it read and what it intends to commit.
- `phase`: `Prepared`, `Committed(v)` or `Failed`.
- `told`: what the writer said to its application.

**Table at version n.** `live(log, n)` is the file set after versions 0..n-1. `meta_at` and `proto_at` are the
Metadata and Protocol in force at that point.

**Actions.**

| Action | Guard | Effect |
|---|---|---|
| `prepare(id, t)` | `id` new; `txn_ok`: read version valid (−1 only on an empty log), added files fresh, removed files among those read, no key both added and removed, a creator carries Metadata and Protocol, the writer supports the protocol at its read version, snapshot isolation only without data change | `txns[id] = t`, `phase[id] = Prepared` |
| `commit(id)` | `phase[id] = Prepared` and no commit after `t.read` conflicts with `t` | `log.push(commit_of(id, t))`, `phase[id] = Committed(len)` |
| `fail(id)` | `phase[id] = Prepared` | `phase[id] = Failed` |
| `respond(id, o)` | not yet told; `Committed(v)` only if `phase = Committed(v)`, `Conflict` only if `Failed`, `Unknown` always | `told[id] = o` |

A writer may fail at any time. So an implementation that detects more conflicts than the rules require still
refines the model, because its extra conflicts map to `fail`. Missing a conflict does not refine.

**Conflict rules** (`conflict(log, t, w)`, for each winning commit w after `t.read`):

| Rule | Spark | delta-rs (`conflict_checker.rs` at the pin) | Model |
|---|---|---|---|
| protocol | `checkProtocolCompatibility` | `check_protocol_compatibility` | `w.proto` set and (t also sets one, or t does not support it) |
| metadata | `checkNoMetadataUpdates` | `check_no_metadata_updates` | `w.meta` set |
| added files | `checkForAddedFilesThatShouldHaveBeenReadByCurrentTxn`: every Add of w, split by `isBlindAppend`; none for snapshot isolation | same, `:515-582` | `added_to_check(t, w)` meets t's predicate (or t read the whole table) |
| removed vs read | `checkForDeletedFilesAgainstCurrentTxnReadFiles`: **every** Remove | only `dataChange = true` removes (`:597-606`, #3982) | every Remove of w **with `dataChange`** meets `reads(t)`, or t read the whole table (delta-rs's rule, decision B) |
| removed vs removed | `checkForDeletedFilesAgainstCurrentTxnDeletedFiles`: **every** Remove | only `dataChange = true` (`:638-640`, #4568) | every Remove of w meets t's removes (Spark's rule) |
| app ids | `checkForUpdatedApplicationTransactionIdsThatCurrentTxnDependsOn` | same | `w.app` meets `t.app` |

The two removal rows differ from Spark. The model takes each from a different side (user decision B, 2026-11-04,
`fixes.md`):
- **Removed vs removed: Spark's rule.** delta-rs's filter there is D3 (`findings.md`), so the port refines the model
  only after the fix.
- **Removed vs read: delta-rs's rule.** A Remove without data change belongs to a commit that moves rows to new files
  without changing them. P3 is therefore stated over row content (§4), where such a commit changes nothing. Domain metadata conflicts (`checkIfDomainMetadataConflict`) are left out, because
delta-rs refuses tables with that writer feature (`protocol.rs`).

**Abstractions.**

| Concrete | Model | Justification |
|---|---|---|
| A file action's `(path, deletion vector)` | an `int` | PROTOCOL.md reconciles actions by this key |
| A read predicate over file statistics and partition values | its extension, a set of files | Conflict checking evaluates the predicate only on files (DataFusion's evaluation is a trusted pure function, roadmap §2) |
| Metadata, Protocol actions | opaque `int`s; `supports` is the writer's set | Version and feature comparison collapses to "supported" |
| Isolation level and Spark's downgrade | the effective `iso` of the transaction | Downgrade (`can_downgrade_to_snapshot_isolation`) is code-level, checked in the coupling. In delta-rs it never fires (`port-audit.md` §7), and the default level is Serializable |
| `commitInfo.isBlindAppend` | the transaction's claim `t.blind`; `txn_ok` asks `t.blind ==> is_blind(t)` | Spark computes the flag by its definition (read nothing, only data-change adds); delta-rs copies it from the application's metadata (`findings.md` O1). Readers trust it, so the model admits only true claims |
| Data files' content | abstract, for P3 only (DL3) | P1, P2, P4, P5 are about the file sets of versions. P3 is about rows: a commit whose actions all lack `dataChange` preserves the content, and a predicate's extension contains every file holding a row it selects (§4) |

**Why serializability is not a guard.** The commit guard is the rule set above, and serializability (P3) is a
theorem about the model. A model whose commit guard said "the result is serializable" would contain the
property to be proved (the transition-relation audit rule).

## 3. Where the known bugs meet the proof

| Bug | Refinement obligation that cannot be discharged |
|---|---|
| D1 (ambiguous PUT) | The retry's commit needs `phase[t] = Prepared`. The ghost history knows that the first PUT landed, because the store contract says only "`AlreadyExists` ⇒ an entry exists at v", so `t` is `Committed`. W4's conflict report needs `phase = Failed`. |
| D2 (version-0 race) | The creator's commit needs `no_conflict` over versions 0..len. Version 0 carries Metadata (`lemma_version0_has_meta`), so the guard is false (`lemma_creator_conflicts`). |
| D3 (`dataChange = false` removes) | The overwrite's commit needs `no_conflict`. OPTIMIZE's Remove of a file the overwrite also removes violates the removed-vs-removed rule. P5b fails as well. |

## 4. Properties

| | Statement | Status |
|---|---|---|
| P1 | `single_history`: every version is one transaction's commit, and a transaction is in at most one version | **proved** (`lemma_safety`) |
| P2 | `reports_ok`: `Committed(v)` ⇒ the transaction is version v; `Conflict` ⇒ it is in no version; `Unknown` ⇒ in at most one (P1) | **proved** |
| P4 | `protocol_ok`: a writer commits version i > 0 only if it supports the protocol in force after versions 0..i-1. A creator commits only version 0 | **proved** (`lemma_commit_protocol` and its helpers) |
| P5 | `one_action_per_file`: no entry adds and removes the same key | **proved** |
| P5b | every Remove of version v names a file live after v-1 | **proved** (in `inv`, DL3): the write takes effect. D3's anomaly is a failure of P5b: the overwrite removes files a concurrent OPTIMIZE already removed |
| P3 | serializable writes, at the level of content (below) | **proved** (`content.rs`, DL3), under the two content contracts |

All proved items are inductive from one invariant (`inv`, `lemma_init`, `lemma_next`, one lemma per action since
DL3). DL3 added two clauses to `inv`: every version passed `no_conflict` over the versions before it, and P5b. They
verify at the default rlimit with verus 0.2026.10.18.

Spec-level negative controls (`scripts/deltars/negative_controls.py`):
- `spec-d3`: the pin's remove-vs-remove rule (only Removes with dataChange). Verus rejects the P5b step of the
  commit (`live.rs`), and `lemma_d3`'s scenario is no longer a spec conflict.
- `spec-noread`: no read-vs-remove rule. `theorem_p3` fails (`content.rs`).

**P3, as proved (at the level of content; `content.rs`, DL3).** The model gets an abstract content layer:
- `rows(f)`, the rows of file f, and `content(n)`, the union of `rows` over `live(log, n)`;
- the writer contract of a commit whose actions all lack `dataChange` (OPTIMIZE): it leaves `content` unchanged;
- the predicate contract: `t.pred` contains every file holding a row that t's row predicate selects. This is the
  contract the coupling already states for DataFusion (`files_matching_predicate` returns at least the matching files).

Let `obs(t, n)` be what t observes at the table after n versions: the rows of `content(n)` its predicate selects (or
all, if it read the whole table) and `meta_at(n)`. The protocol in force is not part of it: a protocol upgrade t
supports passes the checks, as in Spark, and P4 covers the protocol. For every committed t with read version r and
version v:
- **Serializable.** `obs(t, r+1) = obs(t, v)`, so t's actions are what it would have computed at v.
- **WriteSerializable.** The same, except for files added in r+1..v-1 by blind appends. A serial order exists in
  which each blind append b moves after every later-committed transaction that read before b and missed b's files.
- **Snapshot isolation** (OPTIMIZE). Its removes are live at v (P5b) and it changes no data.

**As proved.**
- `theorem_p3` (Serializable and WriteSerializable): every row t observes (`observed`: selected, and under
  WriteSerializable not added by a blind append since r) is in the content at r+1 iff it is at v, and `meta_at` is
  the same.
- `theorem_p3_si`: an OPTIMIZE's own commit leaves the content unchanged.

The contracts are hypotheses of the theorems:
- `reorg_ok` of every version: the writers' `dataChange = false` semantics;
- `covers` for t's selection: DataFusion's pruning soundness, a file whose statistics rule the predicate out holds no
  selected row.

Both are gate class 2 at the coupling. The proof is one induction over the versions r+1..v-1 (`lemma_p3_upto`), with
these cases:
- a selected row leaves the content only through a Remove with dataChange of a file t read (the read-vs-remove rule),
  or through a Remove without it, whose rows the same version re-adds (`reorg_ok`);
- a selected row enters only through an Add, which the added-files rule checks unless the commit is a blind append
  (WriteSerializable).

No commutation lemma was needed in the end. The statement is per transaction (what it observed equals what was
there just before its commit), and the version order is the serial order except for the blind appends that
WriteSerializable exempts.

*The plan, as written before the proof:*  a blind append commutes with a transaction that did not read its files. It
also needs freshness of added files, so a removed file never returns. For the removes without data change (decision
B), the step is: a winning commit that removes a file t read without data change is no blind append, so its new files
are checked against t's predicate. The files that received t's selected rows are in that predicate's extension, so t
conflicts unless the commit moved none of t's rows. Phase 0 estimated the cost as moderate; it is
the main spec-side proof of the case.

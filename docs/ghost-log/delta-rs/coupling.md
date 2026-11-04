# delta-rs: the coupling (DL2)

The plan for DL2 (`roadmap.md` §7), written before the work and updated as it lands. It covers how the ported
commit path (`src/ports/deltars`) refines the Delta commit spec (`src/protocol/Delta`, `spec.md`).

## 1. Shape

Writers never talk to each other; they share only the object store, which is the environment. The proof therefore
has three layers:

1. **The store's history** (host contract, gate class 2). The store holds a ghost history: a sequence of entries,
   each the transaction that put it and its commit. Each store call relates its answer to the history:
   - `put_opts(v, p)` with `Create`:
     - `Ok` means this call appended `p` at `v`, and `v` was the length of the history.
     - `AlreadyExists` means the history is longer than `v`. Each call also returns a ghost `landed` bit that the
       code cannot observe: if set, this call appended `p` at `v`. This is D1's ambiguity, stated as the contract
       allows.
     - Any other error means the same as `AlreadyExists` without the length fact.
   - `read_commit_entry(k)` returns the encoding of entry k (`get_actions` decodes it, trusted).
   - `get_latest_version(c)` returns a version between `c` and the true latest.
   - `EagerSnapshot` at version v exposes the replay of entries 0..v: `live(log, v+1)`, `meta_at` and `proto_at`.
2. **The writer** (verified code). A transaction's ghost record holds:
   - its spec transaction `abs(t)`: read version, predicate extension, actions as file sets, isolation, supported
     protocols;
   - what the writer has done so far.

   The obligations are the spec's guards, at the code points where the effects happen:
   - **At every put of t's commit:** t is in no entry of the history. This is `commit`'s `phase = Prepared`, the
     at-most-once rule.
   - **When a put lands:** no entry after `abs(t).read` conflicts with `abs(t)`: `no_conflict(history, abs(t))`.
     The loop discharges it from the checks it ran on the entries it read, and from the store contract for the rest:
     a landing put found `v == len`, and every entry below v that the loop did not read lies at or below the
     snapshot it checked from.
   - **At every report:** `Ok(v)` means entry v is t; `CommitConflict` means t is in no entry. This is P2.
3. **The composition** (spec lemma, LogRefines). A history whose every entry k is `commit_of(t, abs(t))` for a
   transaction prepared with `txn_ok`, with `no_conflict(history[..k], abs(t))` and each transaction at most once,
   is the log of a run of the spec (`next*` from `init`). Together with the writers' reports, the reports are that
   run's `respond` steps.

## 2. Abstraction (StateMatch)

| Concrete | Spec | How |
|---|---|---|
| `Add.path`, `Remove.path` (+ deletion vector) | file id `int` | `file_id: Seq<char> → int`, injective (trusted codec contract, like TiKV's `kid`) |
| `Vec<Action>` of a commit | `Commit` | `adds = {file_id(a.path) ↦ a.data_change}`, likewise `removes`; `meta`/`proto` from the Metadata/Protocol actions; `app` from the `Txn` app ids; `blind` from `commitInfo.isBlindAppend` |
| `TransactionInfo` | `Txn` | `read` = the snapshot's version; `pred` = the predicate's extension (DataFusion contract: `predicate_matches` and `files_matching_predicate` return at least the matching files); `whole` = `read_whole_table`; `iso` = the checker's isolation level; `supports` = the protocols no stronger than the one at `read` (versions and features), which is what `check_protocol_compatibility` compares |
| `EagerSnapshot` at v | the table after v+1 entries | the replay contract |

## 3. Where the bugs appear

| Bug | Obligation that fails on the unfixed port |
|---|---|
| D1 | The put of the retry: after `AlreadyExists` with an unknown `landed`, "t is in no entry" is not provable. W4: the report `CommitConflict` needs "t in no entry" as well |
| D2 | A landing put of a creator: `no_conflict` over entries 0..v, but the loop checked none of them |
| D3 | The checker's soundness: `Ok` must imply `!conflict(log, abs(t), abs(w))`, but the remove-vs-remove check skips Removes with `dataChange = false`, which the spec rule counts |

The fixes of DL4 are what make these obligations provable:
- **D1:** read entry v back on `AlreadyExists`; if it is this transaction's, report `Committed(v)`. This needs the
  payload to identify the transaction (`commitInfo.txnId`).
- **D2:** check entries 0..latest after losing version 0.
- **D3:** count every Remove in the remove-vs-remove check, as Spark and upstream's PR #4943 do. The read-vs-remove
  check keeps the filter, and so does the spec's rule (decision B, `fixes.md`).

## 4. Status

**Step 2 (checker soundness) landed, 2026-11-04.** 128 verified, 0 errors, no auto-chosen triggers, stand-alone and
in the full crate. The pieces:
- **Each of the six checks has a proved postcondition** stating what it checks over the transaction's and the winning
  commit's actions (`conflict_checker.rs`). `check_conflicts` ensures their conjunction `facts(check_in, false)`
  (`coupling/checker.rs`).
- **Host views the checks read:**
  - the read set (`crs_files`, `matching_files`);
  - the read snapshot's protocol (`crs_protocol`);
  - DataFusion's predicate extension (`expr_matches`, with the contract that an empty `predicate_matches` means no
    file matches);
  - the winning commit's views (`removes_of`, `adds_of`, `metadatas_of`, `protocols_of`, `app_ids_of`).
- **`lemma_checker_sound`.** From `facts(c, true)`, where the remove-vs-remove check counts every Remove, and the
  abstraction (`commit_rel`, `txn_rel`: file ids by path, app ids, protocols, with the predicate and the supported
  protocols constrained on the winning commit's files and protocols), it derives `!model::conflict(log, t, w)`.
- **`lemma_d3`.** The pin's facts `facts(c, false)` hold for a winning commit whose only action is a Remove with
  `dataChange = false` of a file the transaction also removes, while `model::conflict` holds. D3 is thus a theorem
  about the verified code's own postcondition, not only a test. (Before decision B the lemma used a file the
  transaction read; that rule now counts only Removes with `dataChange`.)

Trusted additions of the step:
- `file_id` and `app_int` injective (axioms, the codec contract);
- `newly_enabled_features` (`external_body`: a `HashSet` difference, specified);
- `Clone` of the action types (`r == *self`);
- the host views above.

**Step 3 is done on the fixed port (decided 2026-11-04).** The pin's D1, D2 and D3 obligations cannot be discharged, and
the gate needs a verifying branch. So the loop is proved on the port with the three fixes, which are DL4's, recorded in
`fixes.md`. The pin's failures are kept in two forms:
- verified counterexample lemmas: `lemma_d3` exists, and lemmas for D1 and D2 will follow;
- a negative-control script that verifies the unfixed variant and shows the failing obligations.

Two design points:
- **The store is a ghost `StoreView`.** It holds the entries' bytes and the writer's transaction id, and is passed by
  `&mut` to the calls that touch the store. Each call's contract lets the history grow by entries that are not this
  transaction's, except at the version this call puts. Verus 0.2026.10.18 rejects `Tracked(..)` patterns on async
  parameters, so the view is an ordinary struct of `Ghost` fields, zero-sized at run time.
- **D1's fix compares transaction ids, not bytes.** A retry rewrites `num_retries` in the bytes, and a stale listing
  can make the loop attempt a version twice, so equal bytes is the wrong test. `owner(bytes)` is the commitInfo's
  `txnId`. `CommitData::new` puts a fresh id there, which is the fix's host part.

**Step 3a landed, 2026-11-04 (`5861d6ec`): at most once and P2, with D1's and D2's fixes.** 131 verified, 0 errors.
- `into_future_body` ensures: `Ok(v)` means version v is the transaction's and no other is (`mine_at`); a conflict or
  exhausted-retries error means it is in no version (`absent`).
- Each put is preceded by `absent`, the spec's `phase = Prepared`.

**Negative control** (`scripts/deltars/negative_controls.py d1`). With D1's read-back removed (the pin's code), Verus
rejects one obligation: the loop invariant `absent(sv.h@, sv.me@)` at the end of the body. After `AlreadyExists` the loop
cannot show the transaction is not already in the history, and the next iteration's put would need it.

**D3's fix landed, 2026-11-04**: every Remove counts in the remove-vs-remove check, and `check_conflicts` ensures
`facts(check_in, true)`; 131 verified, 0 errors, no auto-chosen triggers. The read-vs-remove check is the pin's code
(user decision B, `fixes.md`): the spec's rule counts only Removes with `dataChange`, `facts` does the same in that
clause, and `commit_rel` carries the `dataChange` flags. Negative control `d3`: putting the filter back into the
remove-vs-remove check makes Verus reject that loop's invariant (`conflict_checker.rs:895`).
In the full crate, the changed modules (`--verify-module` for the checker, the store view, the loop, the committer
and the spec) give 96 verified, 0 errors. Step 3a had been checked stand-alone only; the full crate's default
mut-ref style also needs `deprecated_postcondition_mut_ref_style(false)` on the committer's `commit` and on
`commit_with_retries`, added with this change.

**Step 3b, the design (next).** The landing obligation: when the put at v lands (`Committed`, or D1's own-entry case),
every version k in (r0, v) passed the checks, where r0 is the read version. The loop checks in segments, each against
the snapshot it last updated to, so these are carried across iterations as ghost invariants:
- **Checked versions.** A ghost map from each version k in (r0, s] to its check's input `c_k`, with `facts(c_k, true)`
  and `c_k.w == decode(h[k])`. Here s is the current snapshot's version, and `get_actions` and `read_commit_entry`
  relate the decoded actions to the history.
- **Read coverage.** The spec's read set at r0 (`live(r0+1) ∩ pred`, or all of it) is covered by the current snapshot's
  read files. The checked versions removed none of those files, and the replay contract gives the snapshot's files as
  the history's live files at s. This is the incremental-check lemma.
- **Protocol.** The current snapshot's protocol is `proto_le` the one at r0: each passing protocol change was no
  stronger than the protocol in force, and `proto_le` is transitive.
- **Isolation level and metadata.** Unchanged, since a passing check excludes Metadata actions.

New host views: `decode(bytes)` (with `get_actions`), and the snapshot's files, protocol and table properties as
functions of the history's prefix (the replay contract). The checks' facts are `facts(c, true)` (D3's fix). Read
coverage needs care with decision B: a checked version may remove a read file without data change. The read set is
then covered up to content, which is P3's level, not the file-level coverage above. After 3b, step 3c is the composition lemma (LogRefines) and the D2/D3 negative
controls.

## 5. Steps

1. The store-history contract on the host functions (`shims/object_store.rs`, `logstore/mod.rs`,
   `kernel/snapshot.rs`) and the abstraction functions (§2).
2. Checker soundness: each of the six checks, then `check_conflicts`, against `conflict` of `model.rs`. Expected
   result on the unfixed port: everything verifies except the two removal checks (D3).
3. The loop: ghost transaction record, put obligation, landing obligation, report obligation. Expected result: D1
   and D2 fail.
4. The composition lemma in `src/protocol/Delta` (LogRefines), and the `LogProtocol` instance for Delta, so that the
   case uses the shared core like the others.
5. DL4: the three fixes, after which everything verifies.

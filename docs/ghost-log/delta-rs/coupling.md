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

**Step 3b landed, 2026-11-04: the landing obligation.** 167 verified, 0 errors, no auto-chosen triggers, stand-alone
and in the full crate (all 35 delta-rs modules). `into_future_body` now also ensures `landed_ok`: when it returns
`Ok(v)`, `model::no_conflict` holds for the spec log of versions 0..v-1 and the spec transaction `abs_txn`. The pieces:
- **The history as a spec log** (`coupling/history.rs`). Each version's bytes decode to actions (`decode`, which
  `get_actions` returns). `abs_commit` builds the spec commit and satisfies the checker's `commit_rel`
  (`lemma_abs_commit_rel`); `abs_log` maps it over the history.
- **The record of the checks** (`coupling/landing.rs`). `check_ok_at(K, h, s, k)` holds when version k passed a
  check against the snapshot after versions 0..=s: the checker's `facts`, with the snapshot's protocol no stronger
  than the one at r0. `K` holds the loop's fixed inputs (`txn_in_of`). `checked(K, h, k)` holds when some s works.
  - Loop invariant: every version in r0+1..=snapshot is `checked`, and the snapshot replays the history's prefix
    (`snap_h`).
  - Every point where the history grows re-establishes the invariant with `lemma_grow`.
- **The spec transaction, fixed at the landing version** (the spec's sets are finite):
  - its predicate is the files of versions below v that DataFusion's predicate matches, or the files OPTIMIZE names
    as read, plus the transaction's own removes;
  - its supported protocols are those of versions below v no stronger than the one at r0.
- **`lemma_landing`.** For each version k, `txn_rel` holds (`lemma_txn_rel_at`), and `lemma_checker_sound` gives
  `!conflict`. An empty version, the only one for which the checker downgrades to snapshot isolation (`ensures` of
  `can_downgrade_to_snapshot_isolation`), conflicts with nothing.
- **Read coverage under decision B.** A check at k reads the files live at s, not at r0. A read file that a version
  in r0+1..=s removed without dataChange is not among them, and version k cannot remove it again:
  - the rely says that every version removes only live files and adds only new ones;
  - `lemma_removed_once` in `src/protocol/Delta/live.rs` turns this into "no second Remove of the file".

  `txn_rel`'s coverage clause is weakened to match. It now covers only the files the winning commit removes with
  dataChange and the transaction does not remove itself; the remove-vs-remove fact covers the rest.
- **Creators.** A creator read no table: its r0 is -1, and its obligation is `no_conflict` over every version before
  its own. The fixed port lands a creator only at version 0.

Trusted additions of the step (host contracts, gate class 2):
- **The rely on other writers' versions** (`env_ok`): P5b, new Adds, one Add per file. `grows_except` carries it.
  Step 3c discharges it, since each verified writer guarantees it for its own version.
- **Decode and replay:**
  - `get_actions` returns `decode(bytes)`;
  - the snapshot calls expose the history prefix they replay (`snap_h`, `crs_h`, ...);
  - the replay's files are the spec log's live files, each an Add of a version (`axiom_table_files`);
  - the protocol and table properties are those of the last Protocol and Metadata actions.
- **DataFusion:**
  - the matching files include every file the predicate matches (`axiom_matching_files`);
  - a parsed predicate is a function of its string (`parse_expr`). It also depends on the schema, but no passing
    check lets Metadata through, so the schema is fixed.
- **The preparation** (`PreparedCommit::prepared`):
  - the read snapshot replays versions 0..=r0 of the store;
  - the transaction removes files live at r0;
  - the files OPTIMIZE names as read are live at r0.
- **std:** `Option::as_deref` is a function of its argument (`spec_as_deref`).

Negative controls (`scripts/deltars/negative_controls.py`). Each fails at exactly one obligation:

| Control | What it undoes | Verus rejects |
|---|---|---|
| `d1` | D1's read-back | `absent` at the end of the loop body |
| `d2` | D2's fix: the pin continues into the loop with a snapshot at the latest version | the loop-entry invariant that every version after r0 = -1 up to the snapshot is checked; versions 0..latest never were |
| `d3` | D3's fix | the remove-vs-remove loop invariant |
| `nocheck` | the conflict check (vacuity): every version is accepted unchecked | the assertion that the version is `checked` |

**Next: step 3c.** The composition lemma (LogRefines): a history whose every version is some writer's landed commit
(`landed_ok`, `mine_at`) is a run of the spec. It discharges `env_ok`:
- each writer's version removes only live files, from `prepared` and the remove-vs-remove checks;
- it adds only new files, from the host's fresh paths.

Then the `LogProtocol` instance for Delta.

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

# delta-rs: fixes in the verified port

The verified port (`src/ports/deltars`) carries three fixes. Each is marked `[fix Dn]` in the code. The proof depends
on each one, which the negative controls show: `scripts/deltars/negative_controls.py` undoes a fix in a scratch copy,
and Verus then rejects the obligation named in the table.

| Fix | Code | What it does | Without it, Verus rejects |
|---|---|---|---|
| **D1** | `kernel/transaction/mod.rs`: the loop's `AlreadyExists` arm and the creator's | Reads the version back and compares its commitInfo `txnId` with this transaction's (`own_entry`). If they match, the commit landed and is reported as committed at that version | The loop invariant `absent(sv.h, sv.me)`: after `AlreadyExists` the transaction may already be in the history, so the next put could commit it twice |
| **D2** | the creator's branch | After losing version 0 (and checking it is not this transaction's own), reports `MetadataChanged`. Spark's rule against the creating commit, which carries Metadata, always fails | The loop-entry invariant of step 3b: every version after the read version (-1 for a creator) up to the snapshot passed a check. The pin enters the loop with a snapshot at the latest version, and versions 0..latest were never checked |
| **D3** | `conflict_checker.rs`: the remove-vs-remove check | Every Remove of the winning commit counts, `dataChange` or not, as in Spark's checker and upstream's PR #4943. The read-vs-remove check keeps delta-rs's filter (#3982; decision below) | The remove-vs-remove loop invariant that states every Remove counts. `check_conflicts` then establishes only `facts(c, false)`, from which `lemma_d3` derives a spec conflict |

**Host parts.** D1 needs each transaction's commitInfo to carry a fresh `txnId`, written by `CommitData::new`. The port
states it as the host contract `owner(bytes)`, and `own_entry` parses it. Both are host code (JSON), outside the
verified files.

**Upstream-style patches (DL4, 2026-11-04).** `reports/upstream-drafts/delta-rs/` has one patch per fix against
the pin, written in delta-rs's style (not posted). They were tested on the patched tree `206dee95`:
- The witnesses run as regression tests (`run.sh FIXED=1`): 8 passed on the fix, 8 failed on the pin. In witness
  mode the pin still shows all 8 bugs.
- delta-rs's own library tests: 548 passed and 32 failed both on the fix and on the pin. The failures are the same
  set: test-data paths relative to the workspace, which `cargo test -p` runs outside.

D1's patch also covers the `TmpCommit` payload kind, which the verified port does not include.

**Relation to upstream.**
- D1 and D2: no upstream report found.
- D3: upstream's fix PR #4943 removes the `dataChange` filter from the delete/delete check only, and keeps it in the
  delete/read check (#3982). Its argument: a Remove with `dataChange = false` leaves the rows a transaction read
  unchanged.

**Decision (user, 2026-11-04, option B): the read-vs-remove check keeps the filter.** Two options were on the table:
- **A.** Count every Remove in both checks. This refines Spark's file-level rules. Its cost is in delta-rs: delta-rs
  treats a transaction with no read predicate as having read every file, so a blind append would conflict with every
  concurrent OPTIMIZE, as before #3982 (2025-12). Conservative, never wrong.
- **B (chosen).** Keep the filter in the read-vs-remove check, as upstream does, and widen the spec's rule to Removes
  with `dataChange = true` (`model.rs`, `conflict`). The port's read-vs-remove check is then the pin's code verbatim.
  Serializability (P3) holds at the level of row content, not files (`spec.md` §4).

Why B is sound: a Remove without data change belongs to a commit that rewrites rows into new files (OPTIMIZE). That
commit is not a blind append, so its new files go through the added-files check. A transaction whose predicate
selected rows of the removed file also selects the new file holding them, so it still conflicts there, unless it read
by no predicate at all. Such a transaction (a full overwrite, a DELETE without a predicate) removes every file it
replaces, and D3's fix catches it in the remove-vs-remove check. W7 and W8 are this case.

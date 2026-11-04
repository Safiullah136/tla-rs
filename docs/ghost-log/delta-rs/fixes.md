# delta-rs: fixes in the verified port

The verified port (`src/ports/deltars`) carries three fixes. Each is marked `[fix Dn]` in the code. The proof depends
on each one, which the negative controls show: `scripts/deltars/negative_controls.py` undoes a fix in a scratch copy,
and Verus then rejects the obligation named in the table.

| Fix | Code | What it does | Without it, Verus rejects |
|---|---|---|---|
| **D1** | `kernel/transaction/mod.rs`: the loop's `AlreadyExists` arm and the creator's | Reads the version back and compares its commitInfo `txnId` with this transaction's (`own_entry`). If they match, the commit landed and is reported as committed at that version | The loop invariant `absent(sv.h, sv.me)`: after `AlreadyExists` the transaction may already be in the history, so the next put could commit it twice |
| **D2** | the creator's branch | After losing version 0 (and checking it is not this transaction's own), reports `MetadataChanged`. Spark's rule against the creating commit, which carries Metadata, always fails | (step 3b's landing obligation: a creator's commit at v > 0 has no check against versions 0..v) |
| **D3** | `conflict_checker.rs`: both removal checks | Every Remove counts, `dataChange` or not, as in Spark's checker | The two checks' loop invariants that state every Remove counts. `check_conflicts` then establishes only `facts(c, false)`, from which `lemma_d3` derives a spec conflict |

**Host parts.** D1 needs each transaction's commitInfo to carry a fresh `txnId`, written by `CommitData::new`. The port
states it as the host contract `owner(bytes)`, and `own_entry` parses it. Both are host code (JSON), outside the
verified files.

**Relation to upstream.**
- D1 and D2: no upstream report found.
- D3: upstream's fix PR #4943 removes the `dataChange` filter from the delete/delete check only, and keeps it in the
  delete/read check (#3982). Its argument: a Remove with `dataChange = false` leaves the rows a transaction read
  unchanged.

**Open decision (user): the delete/read check.** The spec's rules are Spark's, at file granularity. A read file that a
concurrent OPTIMIZE removes is a conflict, so the port refines the spec only without the filter in both checks, which
is what the port does now.

The cost is in delta-rs, not in Spark. delta-rs treats a transaction with no read predicate as having read every file,
so without the filter a blind append also conflicts with a concurrent OPTIMIZE. That is delta-rs's behaviour before
#3982 (2025-12): conservative, never wrong.

The alternative is to keep the filter, as upstream does, and widen the spec's delete/read rule to Removes with
`dataChange = true`. Serializability (P3) then holds at the level of row content, not files, and needs an abstract
content model in which a no-data-change commit preserves content.

# delta-rs: performance of the verified commit path (DL5)

Does running the verified code cost anything? The question is about the commit path the port verifies: the conflict
checker, the commit loop and the committer.

## 1. Builds compared

| Build | What | Source |
|---|---|---|
| pin | delta-rs at the pin `460c9040` | `scripts/bench/delta-rs/witness/run.sh`'s export |
| fix | the pin with the three upstream-style fixes (`reports/upstream-drafts/delta-rs/patches`), `206dee95` | the same |
| fork | `fix` with its commit path replaced by the verified port's executable code | `scripts/bench/delta-rs/fork/make_fork.py` |

The fork and `fix` contain the same fixes. Fork against `fix` therefore isolates what verification costs, and `fix`
against the pin what the fixes cost. All builds use rustc 1.96.0, the release profile and the `datafusion` feature.
That is the build the Python package ships, and the one the port verifies: the port keeps the non-`datafusion`
branches verbatim but does not verify them (DT0).

## 2. The fork

`make_fork.py PAPER_TABLE CLONE 206dee95 OUT`. `PAPER_TABLE` is the paper's line classifier, extracted with
`git show ff4e3529:scripts/locality/paper_table.py` from `paper-numbers`, with the delta-rs entry of
`docs/ghost-log/paper/numbers/delta-rs.md` §2 added. The steps:

1. **Erase the verification lines** (`erase.py`). The classifier marks every verification line of a port file:
   contracts, invariants, proof blocks, ghost lets, spec and proof items, verification attributes. These lines are
   dropped, and the remaining Verus syntax is rewritten (named results, loop labels, the `verus!` wrapper). The
   executable lines are kept as they are.
2. **Replace the files:**
   - `kernel/transaction/conflict_checker.rs` and `logstore/committer.rs` become the erased port files, with the
     original files' unit tests appended;
   - in `kernel/transaction/mod.rs`, the commit loop (`IntoFuture for PreparedCommit`) becomes the port's
     `into_future_body` and its nested `commit_with_retries`, behind a one-line `IntoFuture` glue.
3. **Map the port's stand-ins back** (`unshim`):
   - module paths, and the external crates the shims stood for;
   - the concrete types the port used for `dyn` ones (T4: `&dyn LogStore`, `Arc<dyn Committer>`,
     `Arc<dyn ObjectStore>`, `dyn TableReference`, the `#[async_trait]` committer), by the originals the port records;
   - the error newtype (DT1), the `datafusion` cfg (DT0), the store view `sv` (dropped);
   - `own_entry` gets a body: it compares the commitInfo `txnId`s, through patch 0001's `commit_txn_id`.
4. **Adapters**, where a port shim returns a `Vec` and delta-rs an iterator (`files_matching_predicate`,
   `file_adds`, `predicate_matches`): the fork collects the iterator. The verified code works on the collected
   files, as its contracts state. One unit test passes an array where the port takes a `&Vec`; it is adapted too.

**The fork is the verified code.** What runs is the port's executable lines, with the port's shapes:
- loops in place of iterator chains (T3);
- the read files collected into a `Vec` on every check (T4);
- `winning_txns` computed and not used: the original line is kept verbatim, while the app-id check loops over the
  actions.

**Validation.**
- delta-rs's library tests with `datafusion`: 1,253 passed and 122 failed on the fork, and the same on `fix`, the
  same set of tests.
  - 120 of the failures read test data by paths relative to the workspace root, which `cargo test -p` does not run
    from.
  - The other 2, `test_compaction_remove_does_not_conflict_with_real_delete` and
    `test_concurrent_compaction_double_delete_still_conflicts`, are #4568's tests of the behaviour D3 fixes. They
    fail on `fix` too: patch 0003 must change them, as #4943 does.
- The witnesses as regression tests (`commit_witness.rs`, `DELTA_WITNESS_FIXED`): 8 of 8 pass on the fork.

## 3. Benchmarks

`scripts/bench/delta-rs/perf/commit_bench.rs`, an integration test built in each tree (`build_bench.sh`). It is run
by `run_matrix.sh`, which interleaves the three builds per configuration and repetition.

The scenario:
- W writers append to one table concurrently, C commits each, F files per commit, after a preload of P files.
- Each writer commits from the snapshot its previous commit returned. A writer that falls behind retries: it reads
  every version it missed and runs the conflict checker against each.
- An append has no read predicate, so its read set is every live file of its snapshot. P scales the checker's work
  per winning commit.

| Config | Store | W | C | F | P |
|---|---|---:|---:|---:|---:|
| M1 | in-memory | 1 | 200 | 1 | 0 |
| M2 | in-memory | 8 | 50 | 1 | 0 |
| M3 | in-memory | 8 | 50 | 1 | 1,000 |
| M4 | in-memory | 8 | 20 | 1 | 10,000 |
| M5 | in-memory | 8 | 50 | 100 | 0 |
| L1 | local file system (RAM disk) | 1 | 200 | 1 | 0 |
| L2 | local file system (RAM disk) | 8 | 50 | 1 | 0 |

## 4. Results

TODO.

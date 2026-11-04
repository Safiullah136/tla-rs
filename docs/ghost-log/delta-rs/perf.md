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
    fail on `fix` too. Patch 0003 now changes them, as #4943 does (`reports/upstream-drafts/delta-rs/README.md`);
    the fork keeps `206dee95`'s versions.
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
| M2 | in-memory | 8 | 30 | 1 | 0 |
| M3 | in-memory | 8 | 30 | 1 | 1,000 |
| M4 | in-memory | 8 | 10 | 1 | 10,000 |
| M5 | in-memory | 8 | 30 | 100 | 0 |
| L1 | local file system (RAM disk) | 1 | 200 | 1 | 0 |
| L2 | local file system (RAM disk) | 8 | 30 | 1 | 0 |

Which commits retry, and how often, depends on the schedule. The lag mode (`BENCH_LAG=K`, `run_lag.sh`) fixes the
work instead. C times: other writers commit K versions (untimed), then one writer commits from the snapshot taken
before them. That commit reads the K versions and runs the checker against each, then lands on its first attempt
(asserted). The timed commit's latency is recorded.

| Config | Store | K | C | F | P |
|---|---|---:|---:|---:|---:|
| D1 | in-memory | 10 | 100 | 1 | 0 |
| D2 | in-memory | 10 | 50 | 1 | 1,000 |
| D3 | in-memory | 10 | 20 | 1 | 10,000 |
| D4 | local file system (RAM disk) | 10 | 50 | 1 | 1,000 |

**The checker alone** (`checker_bench.rs`). A commit spends most of its time outside the verified code: in the
snapshot's replay, the JSON codec and the post-commit work. A micro-benchmark times the verified checker by itself:
`ConflictChecker::new(..).check_conflicts()`, with the snapshot, the transaction and the winning commit built
outside the timed region.
- It is inserted into the checker's unit-test module of each build (`add_checker_bench.py`), so it uses only the
  original's API.
- It is built as the library's tests, release, with `datafusion` (`build_checker_bench.sh`), and run by
  `run_checker.sh`, interleaved as above.
- It runs over a table of P live files, P = 1,000 and 10,000, with k = P/10:

| Scenario | The transaction | The winning commit | Verdict |
|---|---|---|---|
| K1 | an append (no read predicate: it read every live file) | an append of one file | none |
| K2 | read the first half of the files, deletes one of them | a DELETE of k files of the second half (`dataChange`) | none |
| K3 | a DELETE of k files | an OPTIMIZE: removes k other files, adds one (no `dataChange`) | none |

Each run times every scenario for 2 seconds and reports the median time of one check.

## 4. Results on the build machine (preliminary)

Superseded by the AWS runs (§5), which repeat these on a dedicated machine. 2026-11-04, on the build machine
(128 cores, shared with other users; the local file system is `/dev/shm`). Five repetitions of each
configuration and build, interleaved. The figures are medians over the repetitions (`summarize.py`). Raw output:
`evidence/perf-{lag,matrix,checker}-2026-11-04.txt`.

**Lag (deterministic): the timed commit's mean latency, ms.**

| Config | pin | fix | fork | fix / pin | fork / fix |
|---|---:|---:|---:|---:|---:|
| D1 (P 0) | 244.6 | 245.8 | 247.6 | 1.005 | 1.008 |
| D2 (P 1,000) | 187.6 | 188.5 | 185.9 | 1.005 | 0.987 |
| D3 (P 10,000) | 426.9 | 426.8 | 425.3 | 1.000 | 0.996 |
| D4 (P 1,000, local) | 238.8 | 237.9 | 238.3 | 0.996 | 1.002 |

Within a configuration, the middle three repetitions of one build lie within 2% of each other (D2's fix: 7%). Two
outliers: in D2, one repetition of pin and one of fix at twice the median.

**Contention: wall time per attempt (a commit or a retry), ms; retries, median.**

| Config | pin | fix | fork | fix / pin | fork / fix | Retries (pin / fix / fork) |
|---|---:|---:|---:|---:|---:|---|
| M1 | 18.94 | 19.30 | 19.93 | 1.019 | 1.033 | 0 / 0 / 0 |
| M2 | 7.50 | 7.67 | 7.23 | 1.023 | 0.943 | 1,056 / 1,016 / 1,171 |
| M3 | 12.83 | 13.24 | 12.91 | 1.032 | 0.975 | 471 / 465 / 470 |
| M4 | 25.59 | 26.47 | 26.18 | 1.034 | 0.989 | 56 / 53 / 56 |
| M5 | 28.58 | 28.67 | 28.59 | 1.003 | 0.997 | 203 / 201 / 203 |
| L1 | 31.52 | 31.62 | 31.81 | 1.003 | 1.006 | 0 / 0 / 0 |
| L2 | 7.37 | 7.60 | 7.78 | 1.031 | 1.024 | 1,175 / 1,128 / 1,097 |

Here the repetitions spread more. The middle three of one build lie within 5% of each other, except in M3. Outliers:
in M1, one repetition of pin and one of fix at 0.74 and 0.81 of the median; in M3, two of fix at 2.0 and 2.4 times
the median, and one of fork at 4.2 times. Per attempt mixes commits and retries, and a retry is cheaper than a commit,
so a run with more retries has a lower figure (M2's fork).

**The checker alone: the median time of one check, µs.**

| Scenario | P | pin | fix | fork | fix / pin | fork / fix |
|---|---:|---:|---:|---:|---:|---:|
| K1 (append vs append) | 1,000 | 1,219 | 1,221 | 1,302 | 1.001 | 1.066 |
| K1 | 10,000 | 12,325 | 12,350 | 12,969 | 1.002 | 1.050 |
| K2 (read vs remove) | 1,000 | 146 | 145 | 161 | 0.993 | 1.114 |
| K2 | 10,000 | 1,527 | 1,492 | 1,625 | 0.977 | 1.089 |
| K3 (remove vs remove) | 1,000 | 1,295 | 1,295 | 1,315 | 1.001 | 1.015 |
| K3 | 10,000 | 12,999 | 13,153 | 13,185 | 1.012 | 1.002 |

The repetitions of one build lie within 1.5% of each other; every verdict is "no conflict", as intended.

The verified checker is 5–11% slower in K1 and K2 and on par in K3. Both differences come from the port's rewrites
of iterator code (T3, T4), not from anything verification adds at run time. The erased code has no checks of its own.
- **The read set is materialized.** The original streams the read files into the set of read paths, one `Add` at a
  time. The port's `read_files` returns a `Vec` (T4: Verus has no `impl Iterator` returns), so every `Add` of the
  read set is alive at once before its path is copied into the set: P of them, several MB at P = 10,000. K1 and K3
  read every live file, K2 half of them.
- **The remove-vs-remove check borrows.** The original clones every action of the transaction (`.iter().cloned()`)
  to pick its Removes, builds two sets and their intersection. The port's loop (T3) borrows the actions and builds
  one set. In K3, whose transaction has k Removes, this saves about what the read set costs.

**What it costs.** End to end, nothing measurable:
- In the lag configurations, fork / fix is 0.987–1.008, within the repetitions' spread. D3 does the most checking:
  ten checks at P = 10,000, about 130 ms of a 427 ms commit. A 5–11% slower checker would add 1.5–3% there; the
  measurement gives 0.996.
- Under contention, fork / fix is 0.943–1.033, within a spread that is larger there.

The fixes cost nothing measurable either (fix / pin 0.996–1.005 in the lag configurations). Under contention, fix / pin
is 1.02–1.03 in M2–M4 and L2, where commits lose races. That is consistent with D1's fix: a writer that gets
`AlreadyExists` reads the version back and compares transaction ids. The difference is within the spread, though,
and it is not claimed.

## 5. On AWS

The build machine is shared, and the other cases are measured on dedicated AWS machines. §5 repeats §3's
measurements on one, and adds two:
- **S3.** The same commit benchmark against a real S3 bucket, the store delta-rs is mostly deployed on. It goes through
  delta-rs's own S3 support: `commit_bench.rs` built as a test of `crates/aws` (`build_bench_s3.sh`), which registers
  `deltalake-aws`'s handlers. Create-only puts are S3 conditional writes (`If-None-Match`), through object_store.
- **delta-rs's own benchmarks** (`crates/benchmarks`, Divan): `write` (1M and 10M rows, unpartitioned or 32
  partitions, the high-level write and the `RecordBatchWriter`, large or small batches: 16 cases) and `merge` (the
  Delta Spark merge cases on TPC-DS `web_returns`, scale factor 1, generated with DuckDB). Each times one operation:
  writing the data, then one commit. One writer, so the conflict checker does not run; they show the verified
  path's share in an ordinary operation. Built with cargo's `bench` profile (`build_upstream.sh`), as upstream runs
  them. `vacuum` and `tpcds` are left out: the commit path is not on them.

**Setup** (`aws.sh`): one c6id.4xlarge (16 vCPUs, Ubuntu 24.04) in us-east-1; its NVMe disk (ext4) is the local
file system; an S3 bucket in the same region. The binaries are built on the build machine (glibc 2.39, as Ubuntu
24.04's) and copied (`package_aws.sh`, with their SHA-256 sums). `run_aws.sh` runs, in order:

| Step | Script | Configurations | Repetitions |
|---|---|---|---|
| Checker alone | `run_checker.sh` | K1–K3, P = 1,000 and 10,000 | 5 |
| Lag | `run_lag.sh` | D1–D4 (D4 on the NVMe disk) | 5 |
| Contention | `run_matrix.sh` | M1–M5, L1–L2 (L on the NVMe disk) | 5 |
| S3, contention | `run_matrix.sh` | S1: 1 writer, 50 commits; S2: 8 writers, 15 commits each (F 1, P 0) | 5 |
| S3, lag | `run_lag.sh` | S3: K 10, C 10, F 1, P 1,000 | 5 |
| Upstream | `run_upstream.sh` | `write` (20 samples per case), `merge` (15 samples per case: 17 cases) | 3 |

Every step interleaves the three builds per repetition, in a rotating order.

RESULTS_AWS

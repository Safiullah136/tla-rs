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

2026-11-04, 16:43–17:44 UTC; the instance was then terminated and its security group deleted. Raw output and
summaries: `evidence/aws-2026-11-04/`.

Two deviations from the plan:
- **No S3.** The AWS account's IAM user (`ReFlex-exp`) has no S3 permissions: `CreateBucket` and `ListAllMyBuckets` are
  denied. The S3 steps ran against no bucket and failed at once (`s3-*.txt`, every line `FAILED`): the package
  carried a `run_aws.sh` from before the S3 steps became optional. Its other commands are the same as the committed
  script's.
- `ssm:GetParameter` is denied too, so `aws.sh` looks the Ubuntu image up with `describe-images`.

**The checker alone: the median time of one check, µs.**

| Scenario | P | pin | fix | fork | fix / pin | fork / fix |
|---|---:|---:|---:|---:|---:|---:|
| K1 (append vs append) | 1,000 | 1,081 | 1,088 | 1,174 | 1.007 | 1.079 |
| K1 | 10,000 | 11,732 | 10,902 | 13,193 | 0.929 | 1.210 |
| K2 (read vs remove) | 1,000 | 113 | 112 | 148 | 0.989 | 1.317 |
| K2 | 10,000 | 1,296 | 1,254 | 1,629 | 0.968 | 1.298 |
| K3 (remove vs remove) | 1,000 | 1,133 | 1,148 | 1,194 | 1.013 | 1.041 |
| K3 | 10,000 | 12,269 | 11,565 | 13,258 | 0.943 | 1.146 |

The middle three repetitions of one build lie within 4.5% of each other. Pin and fix run the same code in K1 and K2,
yet differ by up to 7% at P = 10,000: that is the floor for differences between builds there. On this machine the
fork's checker is slower than on the build machine (§4), by 8–32%. The cause is the same (§4): the read set
materialized as a `Vec` of `Add`s (T4), each path then cloned into the set.

**Lag: the timed commit's mean latency, ms.**

| Config | pin | fix | fork | fix / pin | fork / fix |
|---|---:|---:|---:|---:|---:|
| D1 (P 0) | 149.4 | 151.2 | 151.4 | 1.011 | 1.002 |
| D2 (P 1,000) | 104.6 | 110.8 | 109.8 | 1.060 | 0.991 |
| D3 (P 10,000) | 350.0 | 351.5 | 362.8 | 1.004 | 1.032 |
| D4 (P 1,000, NVMe) | 115.0 | 115.2 | 119.4 | 1.002 | 1.036 |

The middle three repetitions lie within 2% of each other in D3, and within up to 10% in D1, D2 and D4.

**Contention: wall time per attempt, ms; retries, median.**

| Config | pin | fix | fork | fix / pin | fork / fix | Retries (pin / fix / fork) |
|---|---:|---:|---:|---:|---:|---|
| M1 | 12.03 | 11.96 | 11.94 | 0.994 | 0.998 | 0 / 0 / 0 |
| M2 | 3.23 | 3.29 | 3.27 | 1.018 | 0.994 | 1,095 / 1,095 / 1,088 |
| M3 (P 1,000) | 6.04 | 6.08 | 6.24 | 1.007 | 1.026 | 401 / 412 / 404 |
| M4 (P 10,000) | 19.25 | 19.53 | 20.50 | 1.014 | 1.050 | 56 / 52 / 52 |
| M5 (F 100) | 22.74 | 22.03 | 22.90 | 0.969 | 1.040 | 140 / 148 / 144 |
| L1 (NVMe) | 11.90 | 11.77 | 11.82 | 0.989 | 1.005 | 0 / 0 / 0 |
| L2 (NVMe) | 3.29 | 3.61 | 3.32 | 1.097 | 0.920 | 1,121 / 993 / 1,133 |

The middle three repetitions lie within 2% of each other in M3–M5, within 5% elsewhere. L2's fix had fewer retries
than the others, and so a higher figure per attempt.

**delta-rs's own benchmarks: Divan's median, ms** (`summary-upstream.txt` has every case).

| Bench | Cases | fix / pin (geometric mean) | fork / fix (geometric mean) | fork / fix (range) |
|---|---:|---:|---:|---:|
| `merge` | 17 | 1.002 | 0.993 | 0.977–1.021 |
| `write` | 16 | 1.010 | 0.980 | 0.927–1.037 |

Pin and fix differ, in the write path, only by the commit's transaction id (D1's fix). Their cases still spread by
0.95–1.07, which is the noise of `write`.

**What it costs, on a dedicated machine** (before P1; §6 has the fork with P1, which supersedes this).
- **An ordinary operation: nothing.** In delta-rs's own write and merge benchmarks, the fork is as fast as the
  original (geometric means 0.980 and 0.993). There is one writer, the checker does not run, and the verified loop
  and committer are a small part of an operation that writes Parquet.
- **A commit without many files to check: nothing.** D1, D2, M1, M2, L1 and L2 are within their spread.
- **A commit that checks a read set of thousands of files: 3–5%.** D3 is at 1.032, M4 at 1.050, and M5 at 1.040 (its
  table grows to 24,000 files). These are the configurations where the checker's 8–32% matters: at P = 10,000 a
  check is about 11–13 ms, ten of them in D3's commit of 350 ms.

**The cause, and a fix that was tried.** The cost is the port's T4 rewrite, not verification itself. `read_files`
returns a `Vec`, because Verus has no `impl Iterator` returns. The read-vs-remove check then clones every path from
it. An experiment on the build machine (`evidence/perf-checker-move-experiment-2026-11-04.txt`) changed only that loop:
it pops the `Add`s and moves each path into the set. Three repetitions, interleaved:

| Scenario | P | fork / fix | fork with the move / fix |
|---|---:|---:|---:|
| K1 | 1,000 / 10,000 | 1.066 / 1.047 | 1.029 / 1.030 |
| K2 | 1,000 / 10,000 | 1.124 / 1.082 | 1.002 / 1.016 |
| K3 | 1,000 / 10,000 | 1.022 / 0.990 | 0.985 / 0.983 |

The move recovers most of the cost. What remains in K1 (about 3%) is the materialization of the snapshot's files.
The change is not in the port: it would need the loop's proof redone (a `pop` loop) and a T-ledger entry.

## 6. P1, and the S3 question

**P1** (`port-audit.md` §2, commit `2b28ad46`): the read-vs-remove loop drains the read files with `pop` and moves
each path into the set, where it cloned them. The proof was redone (274 verified, 0 errors stand-alone; the negative
controls fail as before; gate green on `2b28ad46`, rolling 8,912 verified, 0 errors, no trigger notes).

**Rerun on AWS** with the P1 fork. Same machine type and CPU (Xeon Platinum 8375C), 2026-11-04 18:00–19:06 UTC;
terminated after. The pin and fix checker binaries are the ones of §5 (same SHA-256), the commit benchmark is rebuilt
for all three (it gained `BENCH_COUNT` and the throttled store). Raw output: `evidence/aws-2026-11-04-p1/`.

| Measurement | fork / fix before P1 (§5) | fork / fix with P1 |
|---|---|---|
| Checker, K1 (P 1,000 / 10,000) | 1.079 / 1.210 | 1.067 / 1.142 |
| Checker, K2 | 1.317 / 1.298 | 1.144 / 1.166 |
| Checker, K3 | 1.041 / 1.146 | 1.030 / 1.107 |
| Lag, D1 / D2 / D3 / D4 | 1.002 / 0.991 / 1.032 / 1.036 | 0.984 / 0.955 / 0.997 / 0.993 |
| Contention, M1–M3, L1–L2 | 0.920–1.026 | 0.991–1.008 |
| Contention, M4 / M5 | 1.050 / 1.040 | 1.028 / 1.025 |

With P1, verification costs nothing measurable end to end:
- the lag configurations are at or below 1.0, D3 included;
- M4 and M5 are within their spread: the middle three repetitions of M4 spread by 3–8%, and both are at 0.99–1.005
  against pin.

The checker alone is still 3–17% slower. What remains is that the read files are all held at once (T4's `Vec`).
Streaming them would need a verified iterator over the snapshot's files, a larger change than P1, and it is not
done. On the build machine this remainder was 0–3% (§4, the experiment).

**Does S3 change the answer?** It was not measured: the account has no S3 permissions (§5). Two measurements stand
in for it.
- **The same requests.** With `BENCH_COUNT`, the in-memory store counts the requests each build makes (on the build
  machine; the counts are deterministic).
  - A lagged commit: pin, fix and fork make the same requests (D-mode, P = 0, 1,000 and 10,000: per 5 timed
    commits, 160 GETs, 5 PUTs, 20 LISTs).
  - Under contention (M2): each attempt makes one PUT in every build, and fix and fork make the same requests per
    attempt (about 4.05 GETs and 2.29 LISTs). Pin makes about 3.25 GETs: one fewer per lost race, which is D1's
    read-back.
  - So S3's round trips cost fix and fork alike, and can only shrink the ratio.
- **S3-like latency** (`throttled`): the in-memory store behind object_store's `ThrottledStore`, waiting before each
  call: GET 15 ms, PUT 30 ms, LIST 25 ms (typical same-region S3 latencies, assumed).

| Config | What | pin | fix | fork | fix / pin | fork / fix |
|---|---|---:|---:|---:|---:|---:|
| T2 | lag 10, P 1,000: mean latency, ms | 423.7 | 423.9 | 423.1 | 1.000 | 0.998 |
| T3 | lag 10, P 10,000: mean latency, ms | 706.4 | 708.5 | 702.8 | 1.003 | 0.992 |
| TM | 8 writers × 15 commits: wall time of the run, s | 16.93 | 18.51 | 18.51 | 1.094 | 1.000 |

  The repetitions spread by about 1%. In TM, fix and fork make 420 retries in every repetition and pin 755–809.
- So on an S3-like store verification costs nothing (fork / fix 0.992–1.000), and real S3 would add nothing about
  verification. What S3 latency does show is the cost of the fixes under contention. In TM the run takes 9% longer
  with them, and the distribution of commit latency changes: median 148 ms against pin's 977 ms, p99 11.6 s against
  2.3 s. D1's read-back costs one GET per lost race and changes how the writers interleave. It concerns the fixes
  (`reports/upstream-drafts/delta-rs`), not verification. A variant that reuses the read of the winning commit,
  which the conflict check makes anyway, would avoid the extra GET; it is not explored.

# Timely: performance of the verified progress core against the original

The question: does running timely on the verified port cost performance? The port changes no logic
(`port-audit.md` §2), but its rewrites (iterator chains as index loops, the shim containers, `SmallVec` as an
inline-or-heap enum, T10/T34) and its contracts' shape can cost time. The ghost code is erased by the compiler.
This file is the plan, the method and the results of the measurement made on 2026-11-02, after the D5 runs of
2026-10-08/09 (`port-audit.md` §6.4), which were taken on a shared machine.

## 1. The two builds

- **Original:** timely at the pin of `third_party/timely.lock` (`9efd0107`, v0.31.0 + 6).
- **Fork:** the same tree with its `progress` and `order` modules replaced by the port
  (`scripts/bench/timely/fork/make_fork.sh`, `port-audit.md` §6.4): every progress-tracking path of every
  operator runs the verified code (the tracker, the subgraph's scheduling step, the change batches, the
  antichains, the progress channel). Everything else is timely's own: the worker, communication, scheduling and
  the operator library. The D6 copy of `dataflow/` (the counters and capabilities) is not part of the fork.
  Since R2 the instance uses the common ghost-log library (`protocol::ghost_log_*`); `make_fork.sh` mounts it
  (2026-11-02; the fork had stopped building).

Both are release builds of timely's examples with the same toolchain (`fork/env.sh`: rustc 1.98.1) and the same
profile. The port is measured at `timely-iomatch` `c4b62388` (R9 and R10 add ghost code only, and one
`clone_of`).

**Same behaviour first (2026-11-02, this machine):** timely's test suite (`cargo test -p timely --tests`, debug,
as timely's CI runs it) passes on both, the same 32 tests: 11 unit tests, 3 `barrier`, 1 `gh_523`, 12
`shape_scaling` (six through a `region`, up to 100,000 inputs), 5 `stamps`. `fork/examples.sh`: 54 of 54 runs
of 16 examples with 1, 2 and 4 workers give the same output (timings removed) and the same exit status (the
three latency examples by status only).

## 2. Workloads: three groups, each answering one question

| Group | Question | Benchmarks | Varied |
|---|---|---|---|
| 1. Data-bound | Does an ordinary timely program run as fast on the verified core? Its time is in the data path, which the port does not touch | `exchange 1000000 200`, `pagerank 50000 500000`, `bfs 10000000 100000000`, `hashjoin 100000 4000000 10000`, `unionfind 1000000 10000000 100000` (D5's arguments, `bfs` ×10 and `hashjoin` ×4 so that 16 workers do not run for only 50 ms) | workers 1, 2, 4, 8, 16 |
| 2. Progress-bound | What does the verified core cost where it is all there is? The upper bound, and how it grows with workers and with the dataflow's size | `barrier 1000000` (a loop that only tracks progress); `event_driven D L` (D dataflows, each a chain of L operators inside a `region`, a nested scope; one round advances one dataflow) | `barrier`: workers 1–16. `event_driven`: D ∈ {1, 100, 1000} × L ∈ {1, 10, 100}, workers 1 and 4, and D=100, L=10 with a record per round |
| 3. Latency | Is the latency, the tail especially, higher under load, and is the highest sustainable rate lower? | `openloop RATE 5`: records at an offered rate into a dataflow that drops them; the latency of a record is the time until the probe's frontier passes it, i.e. progress tracking end to end | offered rate 1M, 4M, 16M, 64M, 128M, 256M, 512M, 1G records/s × workers 1, 4, 16 |

A fourth group (several processes over TCP, several machines) is planned, not run.

## 3. What is measured

Per run (`scripts/bench/timely/perf/run_bench.py`): the wall time; the CPU time (user + system) and the peak RSS
of the child (`wait4`); the load average before the run. Per example: `event_driven`'s rounds per second over a
window (from its own "round R complete" lines, every 1,000 rounds, after 2 s of an 8 s run) and the time to
build its D dataflows; `openloop`'s latency distribution, which worker 0 prints (p50, p99, p99.9). An `openloop`
run that does not finish within 3 × its duration + 10 s is recorded as overloaded.

## 4. Method

The two builds of one configuration run back to back, in alternating order from one repetition to the next;
every run is pinned with `taskset` to CPUs 0–15 (one hardware thread per physical core). Repetitions: 10 for
groups 1 and `barrier`, 5 for `event_driven` and `openloop`. `scripts/bench/timely/perf/summarize.py` puts every
measure as a time (wall time, time per round, latency) and gives per configuration the median of each build and
the slowdown fork / original, paired by repetition, with a bootstrap 95% interval of the median slowdown. Above 1
the fork is slower; a difference counts only when its interval excludes 1.

Code layout moves wall times with no change in the work done (D5: `exchange` with one worker 0.74 s against
1.04 s, with the same instruction count, and 0.85 against 0.97 s when both builds align loops to 64 bytes).
Both builds are compiled the default way, as a user would; a difference that matters is checked against
instruction counts before it is read as the port's.

Machine: one AWS c7i.8xlarge (Intel Xeon Platinum 8488C, 16 cores, 32 threads, one NUMA node, Ubuntu 24.04),
us-east-2a, on demand, nothing else running (2026-11-02). The binaries are built here (glibc 2.39) and run there
unchanged.

## 5. Running it

1. `make_fork.sh OUT/fork`; a copy of `third_party/timely` as `OUT/orig/timely`; in both,
   `source fork/env.sh; cargo build --release --examples`.
2. `perf/package.sh OUT/orig/timely OUT/fork/timely tperf.tgz`: the 16 binaries, the scripts, the two commits.
3. On the machine: unpack, `./machine.sh > machine.txt`, then
   `scripts/run_bench.py --orig orig --fork fork --out runs.csv --cpus 0-15 --groups 1,2,3` and
   `scripts/summarize.py runs.csv --md results.md --curves curves.csv`.
4. Instruction counts and profile (§6.1, §6.2), on the machine with `kernel.perf_event_paranoid=1`:
   `taskset -c 0-15 perf stat -x, -e instructions:u,cycles:u BUILD/EXAMPLE ARGS -w W`, 3 repetitions per build; and
   `taskset -c 0 perf record -e instructions:u BUILD/barrier 1000000 -w 1`, then
   `perf report --no-children --sort symbol`.

## 6. Results (AWS, 2026-11-02)

The builds: the original at the pin and the fork of `timely-iomatch` `c4b62388`, packaged at `timely-perf`
`b3f6aee8`. One c7i.8xlarge in us-east-2a (§4), 20:50 to 22:05 UTC, 1,040 runs, nothing else on the machine (the
load average before a run, up to 15.9, is the previous run's 16 workers). Data, the full per-configuration tables
(`results.md`), the latency curves (`curves.csv`), the instruction counts and the profiles:
`perf-results/2026-11-02/`. Every entry below is fork / original, the median of the paired ratios, with the bootstrap
95% interval; "equal" means the interval contains 1.

### 6.1 Group 1: data-bound programs

| example | 1 worker | 2 | 4 | 8 | 16 |
|---|---|---|---|---|---|
| `exchange` | 0.81 [0.80, 0.82] | 0.87 | 0.93 | 0.94 | 0.95 [0.94, 0.98] |
| `pagerank` | 1.01 (equal) | 1.00 (equal) | 1.00 (equal) | 1.025 [1.017, 1.034] | 1.02 (equal) |
| `bfs` | 0.975 [0.972, 0.983] | 0.99 (equal) | 0.99 [0.987, 0.994] | 1.01 (equal) | 1.00 (equal) |
| `hashjoin` | 1.00 (equal) | 0.97 (equal) | 0.982 [0.963, 0.999] | 1.00 (equal) | 1.02 (equal) |
| `unionfind` | 0.96 [0.95, 0.99] | 0.97 | 0.98 | 0.98 | 1.00 (equal) |

A ratio given without an interval excludes 1. Wall times of the original: 0.27 s (`hashjoin`, 16 workers) to 4.6 s
(`hashjoin`, 1 worker). CPU time follows the wall time (the same ratios within 0.01); peak RSS is equal (0.994 to
1.004).

Instruction counts (`perf stat`, user space, 3 repetitions, `insn.csv`): `exchange` with 1 worker runs the same
instructions in both builds (0.997) in 0.81 of the cycles, the code-layout effect D5 saw on the same example; with
16 workers 1.034 of the instructions in 0.95 of the cycles. `pagerank` with 8 workers (the one slower cell, 2.5%):
1.006 of the instructions, 1.008 of the cycles. `bfs` and `unionfind` with 1 worker: 1.000 and 1.002 of the
instructions. So the faster cells are layout, not less work, and the work is the same within 1% except for
`exchange` at 16 workers.

### 6.2 Group 2: progress tracking alone

`barrier 1000000`, wall time: 1.24 [1.238, 1.243] with 1 worker, 1.17 with 2, 1.12 with 4, 1.11 with 8, 1.07
[1.057, 1.072] with 16 (original: 0.89 s to 14.8 s). The fork executes 1.196 of the original's instructions with 1
worker and 1.093 with 16, in 1.244 and 1.126 of the cycles: the gap is work, not layout.

`event_driven D L`, time per round:

| dataflows × length | 1 worker | 4 workers |
|---|---|---|
| 1 × 1, 1 × 10, 1 × 100 | 1.20 to 1.21 | 1.12 to 1.14 |
| 100 × 1, 100 × 10, 100 × 100 | 1.16 to 1.19 | 1.08 to 1.10 |
| 1000 × 1, 1000 × 10, 1000 × 100 | 1.09 to 1.25 | 1.08 to 1.10 |
| 100 × 10, a record per round | 1.04 [1.02, 1.08] | 1.20 [1.09, 1.32] |

Every cell's interval excludes 1. A round takes 1.3 µs (one dataflow, 1 worker) to 11 µs (1,000 dataflows of
length 100, 4 workers) in the original. The time to build the dataflows is within 6% (0.94 to 1.06 where the
build takes over 1 ms).

Where the extra instructions go (`barrier`, 1 worker, `perf record` on `instructions:u`, top 30 symbols,
`barrier-profile-*.txt`): the largest difference is the `SmallVec` shim (T10/T34): its `push`, `retain_ext` and
`extend` take 2.2 G instructions of the fork's 13.5 G, against 0.2 G for the `smallvec` crate's `extend` in the
original's 11.3 G (the crate's `push` is inlined into its callers there); `realloc` (0.25 G) and the shim's
`sort_unstable_dedup` (0.2 G) appear only in the fork. The tracker's own functions (`propagate_all`, the heap, the
`ChangeBatch` compaction, the antichains) are within ±1.2 G of the original and not uniformly higher, so inlining
moved work between them. This locates the gap; it does not prove its cause (the check would be the fork with the
`smallvec` crate in place of the shim).

### 6.3 Group 3: latency under offered load

`openloop`, p50 / p99 (fork / original) at the offered rates where neither build is overloaded:

| workers | p50 original | p50 | p99 original | p99 | rates |
|---:|---:|---|---:|---|---|
| 1 | 4.1 to 7.7 µs | 1.12 to 1.20 | 8.7 to 17 µs | 1.17 to 1.24 | 1M to 128M records/s |
| 4 | 13 to 20 µs | 1.26 to 1.54 | 24 to 32 µs | 1.21 to 1.39 | 1M to 256M |
| 16 | 35 to 49 µs | 1.45 to 1.59 | 51 to 70 µs | 1.47 to 1.63 | 1M to 1G |

Every interval excludes 1 except at 16 workers and 256M, where one original run took 3.4 ms (p50 1.45, interval
[0.02, 1.55]). p99.9 follows p99. The highest sustainable rate is the same for both: with 1 worker both are
overloaded from 256M records/s (5 of 5 runs from 512M; at 256M 3 of 5 original runs and 1 of 5 fork runs), with 4
workers both reach 1G but jump to about 300 µs from 512M (there the fork is not slower: 0.84 [0.68, 0.90] and 1.00),
with 16 workers neither saturates up to 1G.

### 6.4 Reading

A timely program whose time is in its data (group 1) runs as fast on the verified core: no cell is more than 2.5%
slower, with the same instructions within 1% (3.4% for `exchange` with 16 workers), and faster where code layout
favours the fork. Where progress tracking is all there is (group 2), the fork is 7 to 24% slower, more with one
worker than with 16, and the gap is extra instructions, most visibly in the `SmallVec` shim. Latency, which is
progress tracking end to end (group 3), is 1.12 to 1.24 times the original's with 1 worker and grows with the
workers, to 1.45 to 1.63 with 16, which the instruction counts of group 2 (1.09 with 16 workers) do not account for
alone; the highest sustainable rate is unchanged. §6.5 attributes the gap.

### 6.5 Where the gap comes from (2026-11-02, this machine)

Three variants of the fork, each undoing one port cost (`scripts/bench/timely/perf/diag/make_variants.py`; not the
port, they change verified code): **ms** hands `propagate_pointstamps`'s emptied `maybe_shutdown` buffer back after
its loop; **sv** puts the `smallvec` crate behind the shim `SmallVec`'s interface (`diag/smallvec_crate.rs`); **sv2**
does both. All three give the original's output on `barrier`, `pagerank` and `bfs` with 1 and 4 workers.

Instructions of `barrier 20000 -w 1` (callgrind, `perf-results/2026-11-02/diag/`):

| build | instructions | over the original |
|---|---:|---:|
| original | 226.2 M | |
| fork | 270.5 M | +19.6% |
| ms | 257.2 M | +13.7% |
| sv | 241.5 M | +6.7% |
| sv2 | 227.9 M | +0.7% |

The two costs add up (fork − ms = 13.3 M, sv − sv2 = 13.6 M; fork − sv = 29.0 M, ms − sv2 = 29.3 M) and leave 0.7%:
- **The `maybe_shutdown` buffer, about a third.** The original drains the vector with `drain(..)`, which keeps its
  capacity; the port (D2, T3/T6) swaps it with a fresh `Vec::new()` and walks the taken one with an index loop, so
  the buffer is freed at the end of every call and the next call's first pushes allocate and grow it again: one
  `malloc`, one `realloc` and one `free` per scheduling of the scope (20,000 of each in this run; 10 M instructions in
  `malloc.c` against 0.1 M in the original). Handing the emptied buffer back keeps the port's loop as it is.
- **The `SmallVec` shim, about two thirds** (P-2's inline enum, `port-audit.md` §6.4). Per function, against the
  crate (`diag/shim-functions.txt`): `push` 10.9 M (the match and the representation swap for the inline cases),
  `retain_ext` 10.7 M (`retain_nonzero` on one- or two-element batches rebuilds the enum), `extend` 4.1 M (one
  `push` per element, no reservation), `maintain_bounds` 4.2 M (not inlined: a call into `len`'s match), and the
  representation dispatch inlined into `propagate_pointstamps` 5.8 M. D5 measured the same total (270 M against
  226 M) and put half of it on the dispatch in `len` and `as_slice`; this attribution replaces that estimate.

Latency (`diag/latency.py`, `openloop 16000000 3`, 3 repetitions, CPUs 40-55 with both hyperthreads idle; this
machine is an AMD EPYC 7702P shared with other work, so the numbers are indicative only, `diag/latency-local.csv`).
p50 as a ratio to the original: 1 worker fork 1.04, sv2 1.00; 4 workers fork 0.95, sv2 0.66; 16 workers fork 1.41,
ms 1.29, sv 0.91, sv2 0.91. The 16-worker gap goes with the shim; the 1- and 4-worker gaps of §6.3 do not show on this
machine (and p99 at 16 workers is 7 to 8 ms in every build here: interference). Open: confirming on the AWS machine,
and a fix of each cost that keeps the proofs.

### 6.6 The fixes (2026-11-02)

Both costs are fixed in the port with the proofs unchanged (`shims` and `subgraph` re-verified at the default
rlimit: 97 items, 0 errors, no trigger notes):
- **`maybe_shutdown`:** the emptied buffer is swapped back after the loop (`port-audit.md`, T3 row).
- **`SmallVec` shim:** `push` inlines the heap, empty and one-element cases at the caller and moves the spill of two
  inline elements to the heap (the allocation) out of line, into a verified `spill`; `retain_ext` (behind the trusted
  `retain*`) asks the predicate by reference and rebuilds an inline representation only when an element goes; the
  iterators' `next` carry `#[inline]` (`port-audit.md`, shims row).

Instructions of `barrier 20000 -w 1` (callgrind): original 226.2 M; fork before 270.5 M (+19.6%); the buffer fixed
257.2 M (+13.7%); both fixes 243.2 M (+7.5%); for reference, the crate in place of the shim (sv2) 227.9 M (+0.7%).
So the buffer's cost is gone and about half of the shim's: what is left is the representation's dispatch on every
access, spread over the callers (`propagate_pointstamps` +4.8 M against sv2, `maintain_bounds` +4.2 M, no longer
inlined into `update`, `recv` +2.9 M, `propagate_all` +2.5 M). Tried and dropped: `#[inline(always)]` on `len`,
`is_empty`, `as_slice` and `deref` (no change), `#[inline]` on `maintain_bounds` (244.6 M), an explicit `u8` tag on
the enum (251.0 M). On the fixed fork timely's test suite passes (the same 32 tests), `fork/examples.sh`
gives 54 of 54, and the audit surface is unchanged (`audit_surface_check.sh`: timely 468 items, as indexed).

### 6.7 The fixed fork on AWS (2026-11-02/03)

The fork of `d1942189` (§6.6) against the original, on a fresh c7i.8xlarge (us-east-2a), groups 1 to 3 as in §6.1
to §6.3, then three follow-ups. Both builds by the same command (`cargo build --release --examples -p timely`; a
rebuild in fresh target directories gives the same binaries byte for byte). The first attempt stopped in its first
`event_driven` run: under `nohup ... &` the children inherit SIGINT ignored, and `event_driven` is stopped by SIGINT
at the end of its window; `run_bench.py` now restores SIGINT in the child, and the remaining configurations ran with
`--examples`. Data: `perf-results/2026-11-02/fixed/` (`results.md`, `insn.csv`; the follow-ups in `ctl/`,
`exchange-layout/`, `sv/`; the drivers in `drivers/`).

Fork / original, against the first run (§6.1 to §6.3):

| | first run | fixed fork |
|---|---|---|
| `barrier`, 1 to 16 workers | 1.066 to 1.239 | 1.045 to 1.085 |
| `barrier` instructions, 1 / 16 workers | 1.196 / 1.093 | 1.075 / 0.983 |
| `event_driven` per round, 1 worker | 1.04 to 1.25 | 1.03 to 1.11 |
| `event_driven` per round, 4 workers | | 0.96 to 1.04 |
| `openloop` p50 and p99, 1 worker | 1.12 to 1.24 | 1.05 to 1.16 |
| `openloop` p50 and p99, 4 workers | | 1.15 to 1.31 |
| `openloop` p50 and p99, 16 workers | 1.45 to 1.63 | 1.45 to 1.72 |
| group 1 wall time | 0.81 to 1.025 | 0.98 to 1.45 (below) |

**Group 1 is code placement, both times.** Wall time: hashjoin and unionfind 0.98 to 1.04, pagerank 1.016 to 1.045,
bfs 1.02 to 1.05, exchange 1.14 to 1.45; instructions: bfs 1.0000 (59.03 G both), exchange 0.997, pagerank (8
workers) 1.026. Three checks:
- *Control* (`ctl/`): the original against itself, the two packages' builds of the same source at the pin (package
  1 built workspace-wide, package 2 with `-p timely`), group 1 with `perf stat`: exchange 0.82 to 0.94 with
  instructions within 1%, the other four within 2%.
- *The hot loop* (`exchange-layout/`): 90% of exchange's instructions are 24 instructions of the example's input
  loop (the example's and timely's code, not the port's). Its machine code is the same in all four builds but for
  stack offsets (8 bytes, original against fork); under callgrind the four run the same instructions, cache misses
  and branch mispredictions (within 0.3%). What differs is where the loop sits: the two fast builds (package 2's
  original, package 1's fork; 0.43 s on this machine) start it at a multiple of 64 bytes, the two slow ones (0.61 s)
  do not.
- *Counters* (c7i.8xlarge): the cycles follow the front end's empty slots (`idq_bubbles.core`: 1.3 to 1.5 G in the
  fast builds, 3.0 G in package 1's original, 4.9 G in the fixed fork); instructions, uops from the decoded-uop
  cache and blocked store forwards are equal. Built both with `-C llvm-args=-align-loops=64`, the two take 1.10 G
  and 1.09 G cycles (on the AMD machine here 0.50 s and 0.54 s).

So a data-bound program's wall time moves with code placement, by up to 45% for exchange and in either direction
(the first run's 0.81 was the same effect); the measure there is the instruction count, by which the fork does the
same work (pagerank's +2.6% at 8 workers is its progress tracking).

**The remaining gap is the shim.** A diagnostic build, the fixed fork with the smallvec crate behind the shim's
interface (`perf/diag/make_variants.py`'s `sv` on the fixed fork; not the port), against the original (`sv/`):
`barrier` 1.001 (1 worker) and 1.028 (16), `openloop` at 16 workers p50 0.94 to 1.28 and p99 1.00 to 1.23, most
intervals containing 1, where the fixed fork has 1.45 to 1.72. Profile of `openloop 16000000 5 -w 16` (`perf
record`, `sv/prof-*`): all three builds spend most samples spinning on the channels; the shim's `SmallVec<[((Location,
u64), i64); 2]>::extend` takes 3.8% of the fork's samples, the progress broadcast's receive
(`changes.extend(recv_changes.drain())`, element by element through the shim's `drain` and `push`), `malloc` 1.6%.

Decided (2026-11-03): optimize the shim further in the port (§6.8), not trust the crate.

### 6.8 The broadcast's clones (2026-11-03): the final fork

**Cause.** Counted with an allocation counter (`perf/diag/mcount.c`, preloaded), `openloop 1000000 3 -w 16` here: the
fixed fork 7.8 to 19.8 M `malloc`s, the original 1.9 to 4.4 M, the crate variant 0.7 to 4.3 M. The progress
broadcast (communication's `Broadcaster`) clones every message once per further worker, 15 clones at 16 workers. A
batch that once held three or more updates stays spilled after compaction, usually with two left; the crate's
`clone` builds from the slice and is inline again, the shim's cloned the `Vec`: an allocation in the sending worker
and a free in each receiving one. Workers at different times (`openloop` advances each to its own nanosecond)
compact to such batches; `barrier`'s workers share their times, which is why `barrier` at 4 workers (callgrind:
same `malloc` count in all three builds) did not show it.

**Fix** (`4cc015a9`, ledger shims row): the shim's `clone` of a spilled vector of at most two elements gives the
inline representation, verified like the inline arms. The fork then allocates as often as the original (here 1.1 to
2.2 M; AWS, `openloop 16000000 5 -w 16`: 12.2 M against 11.8 M, the crate variant 11.6 M, `quick/mcount.txt`).
Gate on `4cc015a9`: six jobs green, rolling 7,222 verified, 0 errors, no trigger notes, mako 413, audit surface
unchanged (`gate.txt`); timely's tests 32 of 32, `fork/examples.sh` 54 of 54.

**Results** (c7i.8xlarge, us-east-2a, 2026-11-03; `perf-results/2026-11-03/`; the fork of `4cc015a9`, the original
as in §6.7). Fork / original:

| | first run (§6.1-§6.3) | after §6.6 (§6.7) | final |
|---|---|---|---|
| `openloop` p50 and p99, 1 worker | 1.12 to 1.24 | 1.05 to 1.16 | 1.05 to 1.16 |
| `openloop` p50 and p99, 4 workers | | 1.15 to 1.31 | 0.94 to 1.09, none significant |
| `openloop` p50 and p99, 16 workers | 1.45 to 1.63 | 1.45 to 1.72 | 1.00 to 1.12 |
| `barrier`, 1 to 16 workers | 1.066 to 1.239 | 1.045 to 1.085 | 1.035 to 1.098 |
| `barrier` instructions, 1 / 16 workers | 1.196 / 1.093 | 1.075 / 0.983 | 1.078 / 0.984 |
| `event_driven` per round, 1 worker | 1.04 to 1.25 | 1.03 to 1.11 | 1.03 to 1.11 |
| `event_driven` per round, 4 workers | | 0.96 to 1.04 | 0.98 to 1.03 |
| group 1 wall time (code placement, §6.7) | 0.81 to 1.025 | 0.98 to 1.45 | 0.96 to 1.47 |
| group 1 instructions | 0.997 to 1.006 | 0.997 to 1.026 | 0.997 to 1.017 |

The quick check before the run (`quick/`, the same instance): `openloop` at 16 workers, fork p50 1.00 to 1.06 and
p99 1.04 to 1.08, the crate variant 1.00 to 1.12 and 1.00 to 1.12. At 4 and 16 workers the fork is now where the
crate puts it. What is left is the shim's dispatch at one worker: `barrier` and `event_driven` 3 to 11%,
`openloop` 5 to 16% (§6.6: +7.5% instructions on `barrier`, spread over the callers); group 1 runs the same
instructions (exchange 0.997, bfs 1.000, pagerank 1.017 at 8 workers), its wall time moves with code placement.

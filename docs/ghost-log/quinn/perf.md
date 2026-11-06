# quinn-proto: fidelity and performance of the fork (Q6)

The fork is quinn at the pin with quinn-proto's stream core replaced by the verified port
(`scripts/bench/quinn/fork/make_fork.sh`, `roadmap.md` Q6). This file records how it was built, what was run on it,
and how it compares with the original.

## 1. The fork and its tests

`make_fork.sh` copies quinn at the pin and makes these changes:
- **The core.** It replaces the seven core files with the port's, plus the coupling (`streams/couple.rs`). The spec and
  the ghost-log library go in as `qspec`, so that the ghost fields' types exist. Imports of ghost items are guarded
  for a plain `cargo build`. vstd is the release the port verifies with (0.0.0-2026-10-18-0147, Verus 1018).
- **Undoing the port's own transformations.** The real `bytes` and `rustc_hash` crates replace the shims, and the
  `tracing` imports come back (QT1 reversed). For the five core error types, the port's written-out `Display` and
  `Error` impls (QT2) replace `thiserror`'s derives.
- **Outside the core, one change.** The CRYPTO stream's two assembler calls in `connection/mod.rs` pass the
  zero-sized ghost arguments that the assembler gained in Q3.
- **quinn's unit tests.** The core files' test modules are not carried by the port (NT4). They are appended from the
  original, with ghost arguments and `Replace` (QT3) adapted at the tests' call sites only.

**Tests (2026-11-06, rustc 1.99.1).** The fork and the original run the same tests, with the same results:

| Crate | Unit tests | Ignored | Doc tests |
|---|---|---|---|
| quinn-proto | 349 pass, the same list as the original | 0 | 3 pass |
| quinn | 36 pass | 3 | 1 pass |

The witnesses W1–W9 also run on the fork (`fork/witnesses.sh`, `evidence/q6-fork-witnesses.txt`):
- W1–W5, W8 and W9 pass: these findings are fixed, on the pin or in the port.
- W6 and W7 fail as on the original:
  - Q6 is contract-exposed and not fixed;
  - Q7 is a premise.

## 2. Performance plan (written before the runs)

**What can differ.** Ghost code is erased: ghost fields and parameters are zero-sized, and `Ghost::assume_new()` is a
no-op. The port's executable changes are the transformations of `port-audit.md`:
- T3 (let chains as nested `if`s, and `set_params`' key snapshot, once per connection);
- QT3 (`Replace`'s `next` and `Drop` as explicit calls: the same calls);
- QT4 and T9-call (trusted forwards: the same bodies);
- QT5 (`Dir::iter`);
- QT6 (the assembler's `VecDeque` loops by index or by `pop_front`).

The fixes F-Q4, F-Q5, F-Q8 and F-Q9 add one comparison each, or reorder two. QT6 is the only one that touches a per-packet path: the
assembler's reads and its defragmentation. **Expectation:** equal within run-to-run noise on every configuration;
if anything shows, it is the unordered read path (QT6).

**Runs** (`scripts/bench/quinn/perf/run_local.sh`). Release builds of the pin and of the fork, both with the same
toolchain and the same dependency versions. This machine has 128 cores. Each run is pinned to four cores (64–67) and
loopback UDP. There are five rounds, with the order of the two builds alternating.
- **G1, quinn's own benchmarks** (`quinn/benches/bench.rs`, crypto on): large and small data, on 1 and on 10 or 100
  streams. The small-data ones are latency-bound and noisy (±100% within one run); they are reported for completeness.
- **G2, `bulk`** (in one process, crypto on, AES-128):

  | Run | Workload | Parameters |
  |---|---|---|
  | b1 | one stream | 2 GiB download |
  | b2 | one stream, unordered reads | 2 GiB download |
  | b3 | 100 streams, 10 concurrent | 20 MiB each |
  | b4 | 10,000 small streams, 100 concurrent | 1 KiB each way |
  | b5 | upload | 2 GiB |

- **G3, `quinn-perf`** (server and client processes, `--no-protection`, 15 s each), which leaves the stream layer a
  larger share of the time:

  | Run | Workload | Parameters |
  |---|---|---|
  | p1 | download | 100 MiB requests |
  | p2 | 64 concurrent small requests | 1 KiB each way |
  | p3 | upload | 100 MiB requests |

**Measures.** Medians over the rounds, and the ratio of the fork to the original:
- throughput, for b1–b3, b5, p1 and p3;
- elapsed time, for b4;
- requests per second, for p2;
- ns per iteration, for G1.

If the noise on this shared machine hides a difference of a few percent, the next step is dedicated machines. That
is a decision for the user, with cost.

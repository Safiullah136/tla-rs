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
  | b4 | 100,000 small streams, 100 concurrent | 1 KiB each way |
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

## 3. Results (2026-11-06, local, AMD EPYC 7702P, 4 pinned cores, loopback)

**Wall time (G1–G3).** Five rounds alternating (`out/perf/local-1`, `summarize.py`). Ratio is fork/original, median
over rounds; "spread" is max − min over rounds, as a percentage of the median.

| Run | Measure | Original | Fork | Ratio | Spread orig | Spread fork |
|---|---|---:|---:|---:|---:|---:|
| b1, 1 stream, 2 GiB down | MiB/s | 640.9 | 621.3 | 0.969 | 1% | 2% |
| b2, the same, unordered reads | MiB/s | 644.0 | 624.7 | 0.970 | 2% | 2% |
| b3, 100 streams × 20 MiB | MiB/s | 607.2 | 601.1 | 0.990 | 3% | 5% |
| b4, 100,000 streams × 1 KiB each way | s | 0.6305 | 0.6298 | 0.999 (time) | 1% | 1% |
| b5, 1 stream, 2 GiB up | MiB/s | 643.9 | 633.8 | 0.984 | 2% | 2% |
| p1, no crypto, 100 MiB requests down | Mb/s | 6,527 | 6,452 | 0.988 | 6% | 2% |
| p2, no crypto, 64 × 1 KiB requests | req/s | 174,800 | 173,900 | 0.995 | 1% | 1% |
| p3, no crypto, 100 MiB requests up | Mb/s | 6,635 | 6,660 | 1.004 | 4% | 1% |
| G1 large data, 1 stream | ns/iter | 3.881 M | 3.888 M | 1.002 (time) | 3% | 4% |
| G1 large data, 10 streams | ns/iter | 23.61 M | 23.56 M | 0.998 (time) | 46% | 45% |
| G1 small data, 1 stream | ns/iter | 18.44 M | 18.45 M | 1.000 (time) | 0% | 43% |
| G1 small data, 100 streams | ns/iter | 12.77 M | 12.87 M | 1.008 (time) | 61% | 1% |

Most rows are equal within noise. Two stand out:
- **Many streams and requests are equal.** That covers stream setup and teardown, MAX_STREAMS, and the request path:
  b4, p2 and G1.
- **Single-stream bulk transfer with crypto is 2–3% slower** (b1, b2, b5), with spreads of 1–2%.

**Instruction counts (G4, callgrind, three rounds).** The fork executes 0.1–0.4% more instructions than the original:

| Run | Ratio |
|---|---:|
| c1, 256 MiB down | 1.0043 |
| c2, the same, unordered | 1.0011 |
| c3, 20,000 small streams | 1.0017 |

Per function, the difference concentrates in two places:
- **`write_control_frames`, about 42 instructions per call.** Its control flow is that of T3 and of verus!'s for-loop
  desugaring (`VerusForLoopWrapper`, zero-sized ghost fields). Its machine code is 10.9 KB against 12.8 KB.
- **`Recv::ingest`, about 6 per frame.** This is the F-Q4 check.

Everything else is within the run-to-run variation of ACK and timer activity.

**Where the single-stream gap comes from.** A control build is the original with the fork's vstd dependency and spec
module linked in, but the original core (`origq`). Eight rounds, rotating (`out/perf/control-1`):

| Run | Original + vstd/spec | Fork |
|---|---:|---:|
| b1 | 0.989 | 0.968 |
| b2 | 0.993 | 0.979 |
| b5 | 0.988 | 0.977 |

So linking the dependency alone costs about 1%. Hardware counters are not available on this machine
(`perf_event_paranoid` = 4). Instead, callgrind's cache and branch simulation compared one 256 MiB download per build
(`out/perf/cgsim-1`):

| | Instructions | Simulated L1i misses | Branch mispredictions |
|---|---|---|---|
| Original | baseline | baseline | baseline |
| Original + vstd/spec | +1.7%, ACK timing | +7.0% | +1.7% |
| Fork | +0.2% | +9.5% | −1.0% |

The fork does the same work, but its code is laid out differently, and the instruction-cache misses grow with that
layout even when no core code changes. This is the layout effect seen in the smoltcp and Timely cases, not a cost of
the verified code.

**Conclusion.** On every workload with many streams or requests, the fork performs as the original does, within
noise. With crypto on, single-stream bulk throughput is 2–3% lower on this machine. Of that:
- about 1% comes from linking the verification dependency alone;
- the rest comes with an instruction count within 0.4% and a 9.5% rise in simulated instruction-cache misses.

Dedicated machines would narrow the noise but would not change this attribution. Running them is the user's decision.

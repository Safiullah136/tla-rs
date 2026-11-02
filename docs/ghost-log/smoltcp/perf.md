# smoltcp: performance of the verified port against the original

> Started 2026-11-02 (branch `smoltcp-perf`, from the merge of `smoltcp-contracts` into `main`, `7711b6da`, now `main`).
> **Status: measured (2026-11-02); results in §5.** No end-to-end figure is worse in the fork; the socket alone is
> 0-0.7% faster, except `process` with 4 KiB buffers (2-4% slower per call, not reaching throughput). The
> question: does verification cost performance? The verified build is the port with every fix (`fixes.md`: N11's two batches) inside
> smoltcp at the pin; the baseline is the original at the pin (`87b463f5`, `third_party/smoltcp.lock`), unchanged.
> The two differ in the port's rewrites (port-audit §4, §5), its ghost code (erased by the compiler) and the eleven
> fixes. N6 (port-audit §6.1, 2026-10-09) measured an earlier port on a shared machine, 5 runs, throughput only:
> equal within 2%. This study redoes it on a dedicated machine, with repetitions and intervals, at the current port.
> Experiments chosen by the user (2026-11-02): S1, S2, S3 below; no many-connection latency study, no Cortex-M build.

## 1. The two builds

- **original**: a copy of `third_party/smoltcp` at the pin, unmodified.
- **verified** (the fork): `fork/make_fork.sh` (port-audit §6.2): the port replaces `socket/tcp.rs`, the congestion
  controllers and `storage/{assembler,ring_buffer}.rs`; the port's shims are mapped back to smoltcp's own modules;
  the ghost code is erased by `verus!` in a plain build.

Both: the same benchmark sources added identically, the same toolchain (`fork/env.sh`), upstream's release
profile, the port's feature set plus what each example needs. The congestion controller is set explicitly in
every run (NT3 makes Cubic the fork's default whatever the features).

The port covers the TCP socket, congestion control, the assembler and the ring buffer. The interface, the wire
codec and the devices are the same code in both builds, so an end-to-end figure dilutes a difference in the
socket; S1 removes them to give the worst case.

## 2. Experiments

The programs are built by `perf/build.sh` (six binaries: the three below, for each build) and run by
`perf/run_grid.py --exp S1|S2|S3`; `perf/summarize.py` gives the tables.

- **S1, the socket alone** (`perf/s1.rs`: N6's body, `bench_common.rs`, made configurable; with `env_orig.rs` it is
  a child module of `socket::tcp` in both builds). Two sockets driven directly through `accepts`, `process` and
  `dispatch`, each emitted segment copied to the other; no interface, no device, the clock fixed (no timer fires).
  - Bulk: the IP MTU 576, 1500 or 9000 (MSS 536, 1460, 8960) x socket buffers 4 KiB, 64 KiB or 1 MiB (1 MiB uses
    window scaling) x the application's `send_slice` size 64 B, 1460 B or 64 KiB; 1 GiB per run (256 MiB with
    64-byte writes). Measured: MB/s, ns per `process` and per `dispatch` call.
  - Request/response, Nagle off: 64 B, 1 KiB, 16 KiB messages, MTU 1500, 64 KiB buffers. Measured: ns per round
    trip.
  - Same work: every run reports the segments emitted and a checksum of the stream read; `summarize.py` checks
    that the two builds agree.
  - Instruction counts per segment (callgrind, deterministic) separate extra work from code layout.
- **S2, upstream's `loopback_benchmark`** (made configurable by `perf/patch_examples.py`): two sockets in one
  process over a loopback device, through the whole stack (interface, Ethernet, IP, checksums). Socket buffers
  4 KiB, 64 KiB or 1 MiB x congestion control none, Reno or Cubic. Measured over 8 s after 2 s of warm-up: Gb/s,
  CPU ns per byte (the thread's CPU time, `/proc/thread-self/schedstat`). Frame loss (upstream's `--drop-chance`,
  whole percents only) is left out: at 1% the loopback run stalls on the retransmission timer (smoke test: 0.0007
  against 0.0022 Gb/s), which measures the timer, not the code.
- **S3, upstream's `benchmark`** (the figure in smoltcp's README; patched likewise): smoltcp against the Linux TCP
  stack over a TAP device, `reader` (smoltcp sends) and `writer` (smoltcp receives). The TAP's MTU 1500 or 9000 x
  socket buffers 16 KiB, 64 KiB or 1 MiB; and with 1 MiB buffers at MTU 1500, the path through `tc netem` on the
  TAP: delay 1 ms, loss 0.1%, loss 1%. netem acts on what Linux sends to smoltcp: the data in `writer` mode, the
  acknowledgements in `reader` mode. Measured over 8 s after 2 s of warm-up (the client thread times the window):
  Gb/s, CPU ns per byte of the thread that runs smoltcp.

Every program sets the congestion controller on every socket (`CC`, Cubic unless S2 varies it), so the two
builds run the same one.

## 3. Method

As openraft's (`openraft/perf.md` §4): every configuration at least 10 times, the two builds back to back in
alternating order, pinned with `taskset`; per configuration the median of each build and the fork / original
ratio paired by repetition, with a bootstrap 95% interval of the median ratio. A difference counts only when its
interval excludes 1. Timed figures on one dedicated AWS machine; instruction counts here (deterministic).

**Machine** (2026-11-02): one AWS c7i.8xlarge in us-east-2a (us-east-1's vCPU quota was taken by openraft's W4;
the same instance type and CPU as openraft's W1-W3): Intel Xeon Platinum 8488C, 16 cores, 32 threads, Ubuntu
24.04, kernel 7.0.0-1014-aws, nothing else running. The binaries are built here (`build.sh` at `81107ddb`, glibc
2.39) and copied. S1 and S2 are pinned to CPU 2; S3's two threads (smoltcp, and Linux's side through `std::net`)
to CPUs 2 and 3, two physical cores. The TAP as upstream's README sets it: `tap0`, Linux at 192.168.69.100/24,
smoltcp at 192.168.69.1. 10 repetitions per configuration; the grids run one after the other, S1, S2, S3.

**Run** (2026-11-02, 20:47-22:28 UTC): S1 10 min, S2 30 min, S3 61 min; 1,140 runs, none failed. The raw rows are
`perf-data/s{1,2,3}.csv` (one row per run: build, repetition, configuration, the program's fields, the load), the
machine `perf-data/machine.txt`. The instance was terminated afterwards. The instruction counts (`icount.sh`) were
taken on this repository's host with the same binaries: callgrind is deterministic (two runs agree to 0.1
instruction per segment).

Pilot on that machine (3 s windows, not a result): `reader` 5.1 / 5.0 Gb/s (original / fork), `writer` 7.6 /
7.7 Gb/s, with 64 KiB buffers (upstream's README: 3.7 and 7.9 Gb/s on a laptop); MTU 9000 and netem work.

## 4. Fidelity before measuring

The fork changed since N6 (N10's shared library, A18, the fixes). Before measuring: the fork builds; smoltcp's
own tests on the fork (the tests a fix changes on purpose are listed, as in the upstream patches); in every
benchmark run both builds move the same bytes.

**The fork builds again** (2026-11-02, `7711b6da`). It had stopped building after N10. Two changes to the fork's
scripts, none to the port:
- `fork_layout.py` mounts the ghost-log library the port and the spec name (`protocol::ghost_log_*`, which
  imports only itself), as openraft's fork does;
- the import of N10's wire record (`WireSeg`, `wire_of`, named only in specifications and defined in the port's
  own `Context` stub) is guarded like `wrap32`'s.

**smoltcp's tests on the fork**, under the port's feature set: 435 passed, 0 failed, as on the original. This
needs the eight test edits the fixes call for, made exactly as the upstream patches make them
(`upstream-patches/`; `fork_layout.py`'s `fixed_tests`):
- TCP-13's seven fixtures set the new SND.MAX field (`remote_max_seq`) wherever they set SND.NXT
  (`remote_last_seq`) directly: these are all seven sites in the test module that set it (`tcp13.patch`);
- TCP-10's `test_syn_received_close` expects the socket to stay in SYN-RECEIVED with the close pending
  (`tcp10.patch`).

Without the edits 57 tests fail, nearly all because a fixture that leaves SND.MAX at zero makes every
acknowledgement look like one for data never sent (TCP-13's check), which draws a challenge ACK. No other patch
touches a test.

## 5. Results

Every configuration, with medians and intervals: `perf-data/summary.md` (`summarize.py` over `perf-data/s{1,2,3}.csv`).
Ratios are fork / original, with the bootstrap 95% interval; `**` marks an interval that excludes 1 in the fork's
favour, `*` in the original's; an unmarked ratio is no difference.

![Every configuration of S1-S3: the fork's performance relative to the original, with 95% intervals](perf-data/perf-ratios.png)

*Figure* (`perf/plot.py`; also `perf-data/perf-ratios.pdf`).
- **What is plotted:** each configuration's median ratio with its 95% interval.
- **Orientation:** above 1 the fork is faster. Throughput is fork / original; a time (per segment, per round trip)
  is original / fork.
- **Encoding:** a filled mark means the interval excludes 1. Orange marks 4 KiB socket buffers.
- **Order within a group:**
  - S1: by buffer size, then IP MTU (576, 1500, 9000), then write size (64 B, 1,460 B, 64 KiB);
  - S2: by buffer size, then congestion control (none, Reno, Cubic);
  - S3: by MTU, then buffer size (16 KiB, 65,535 B, 1 MiB), then the netem paths (delay 1 ms, loss 0.1%, loss 1%).
- **Not plotted:** S2's and S3's CPU per byte (§5.2, §5.3).

**In short, verification costs nothing measurable.**
- **End to end:** S2 and S3 are equal in every configuration. S2 is within 1.5%, and its three marked ratios favour
  the fork. S3 has no throughput interval that excludes 1, with medians between 0.981 and 1.022.
- **The socket alone (S1):**
  - the fork moves 0-0.7% more bytes per second, and its round trips are 1-3% shorter;
  - `dispatch` is 1-6% cheaper per call everywhere;
  - `process` is up to 2% cheaper, except with 4 KiB buffers, where it is 2-4% dearer per call. That cost does not
    reach throughput.

### 5.1 S1, the socket alone

Bulk transfer with 1,460-byte application writes. The 64 B and 64 KiB writes give the same picture
(`summary.md`).

| IP MTU | buffers | MB/s orig | MB/s fork | MB/s ratio | `process` ns/seg ratio | `dispatch` ns/seg ratio |
|---:|---:|---:|---:|---|---|---|
| 576 | 4 KiB | 738.7 | 742.1 | **1.005 [1.004, 1.006]** | 1.001 [0.992, 1.011] | **0.949 [0.946, 0.956]** |
| 576 | 64 KiB | 775.7 | 780.7 | **1.006 [1.005, 1.008]** | **0.980 [0.975, 0.984]** | **0.947 [0.942, 0.954]** |
| 576 | 1 MiB | 758.9 | 763.7 | **1.006 [1.005, 1.010]** | **0.984 [0.979, 0.988]** | **0.946 [0.943, 0.949]** |
| 1500 | 4 KiB | 882.2 | 884.1 | **1.002 [1.002, 1.003]** | *1.020 [1.017, 1.021]* | **0.949 [0.946, 0.952]** |
| 1500 | 64 KiB | 942.0 | 945.0 | **1.003 [1.001, 1.005]** | **0.991 [0.988, 0.997]** | **0.944 [0.937, 0.950]** |
| 1500 | 1 MiB | 892.0 | 895.0 | **1.003 [1.002, 1.005]** | **0.987 [0.982, 0.992]** | **0.948 [0.945, 0.955]** |
| 9000 | 4 KiB | 980.6 | 980.6 | 1.000 [0.998, 1.001] | *1.043 [1.036, 1.046]* | **0.954 [0.952, 0.970]** |
| 9000 | 64 KiB | 1050 | 1051 | 1.001 [1.000, 1.001] | 1.005 [0.992, 1.010] | **0.962 [0.955, 0.969]** |
| 9000 | 1 MiB | 976.2 | 975.8 | 1.000 [0.999, 1.002] | **0.994 [0.988, 0.997]** | **0.983 [0.973, 1.000]** |

Over all 27 bulk configurations:
- **throughput:** the fork is faster in 17, by 0.2-0.7% (every configuration at MTU 576 and 1500 but one, at 1500
  with 4 KiB buffers and 64-byte writes); there is no difference in 10, including all nine at MTU 9000; the fork is
  slower in none;
- **`dispatch`:** the fork is faster in all 27, by 1-6%;
- **`process`:**
  - the fork is faster in 13, by up to 2%, and there is no difference in 7;
  - it is slower in 7. Six of these have 4 KiB buffers: three at MTU 1500 (1.8-2.0%), two at MTU 9000 (3.8-4.3%)
    and one at MTU 576 with 64-byte writes (0.6%). The seventh is at MTU 9000 with 64 KiB buffers and 64 KiB writes
    (0.5%).

Request/response, Nagle off, MTU 1500, 64 KiB buffers:

| message | ns per round trip orig | fork | ratio |
|---:|---:|---:|---|
| 64 B | 797.6 | 787.1 | **0.986 [0.982, 0.987]** |
| 1 KiB | 847 | 839 | **0.990 [0.988, 0.991]** |
| 16 KiB | 7264 | 7072 | **0.974 [0.972, 0.978]** |

**Same work.** In each of S1's 600 runs, the two builds emitted the same number of segments and read a stream with
the same checksum.

**Instructions per segment** (`icount.sh`, `perf-data/s1-icount.csv`). `process` and `dispatch` are inclusive:

| configuration | program orig | program fork | `process` orig -> fork | `dispatch` orig -> fork |
|---|---:|---:|---|---|
| bulk, MTU 576, 4 KiB, 64 B writes | 5,591.6 | 5,596.9 (+0.09%) | 733.1 -> 771.4 | 1,667.1 -> 1,581.4 |
| bulk, MTU 1500, 4 KiB, 1,460 B writes | 7,946.2 | 7,949.1 (+0.04%) | 765.7 -> 805.9 | 2,236.9 -> 2,133.1 |
| bulk, MTU 9000, 4 KiB, 1,460 B writes | 14,268.7 | 14,266.7 (-0.01%) | 829.0 -> 871.5 | 2,610.8 -> 2,480.3 |
| bulk, MTU 1500, 64 KiB, 1,460 B writes | 11,551.9 | 11,558.7 (+0.06%) | 839.7 -> 876.9 | 2,270.4 -> 2,194.9 |
| bulk, MTU 9000, 1 MiB, 64 KiB writes | 83,802.4 | 83,809.4 (+0.01%) | 9,394.9 -> 9,432.1 | 28,051.7 -> 27,976.9 |
| rr, 64 B | 2,172.9 | 2,167.6 (-0.24%) | 694.7 -> 736.3 | 1,896.0 -> 1,762.0 |
| rr, 16 KiB | 4,728.2 | 4,733.6 (+0.11%) | 832.1 -> 869.6 | 2,231.5 -> 2,151.0 |

**Attribution.**
- **The fork does the same work.** The program's instructions per segment are within 0.25% in every
  configuration.
- **Per function, the attribution moves.** callgrind gives `process` 37-43 more instructions per segment and
  `dispatch` 75-134 fewer. The two builds inline differently, so this moves work between functions rather than
  adding it.
- **`process`: NT7's `Result` tags.** Among `process`'s own lines (line-level annotation, MTU 1500 with 4 KiB
  buffers), the new ones that cost anything are NT7's. The helpers return `Ok(..)`, and the caller matches on it:
  about 30 instructions per segment. port-audit §2's NT7 row anticipated this cost ("a `Result` tag per helper
  otherwise").
- **`dispatch`: as N6 found.** Its gain matches N6 (port-audit §6.1), which attributes most of it to NT2: the
  congestion controller is dispatched by `match` instead of through `&mut dyn Controller`.
- **Time does not follow the count, so this is code layout.** `process` gains about 40 instructions per segment in
  every configuration (4-6% wherever the copy into the buffer is small), but its time ranges from 2% faster to 4%
  slower, depending on the buffer size. N6 saw the same
  thing: `process` at MTU 9000 was 3-8% slower with the same instructions. The 4 KiB cost is recorded, not fixed:
  - it does not reach throughput, which is equal or better at 4 KiB;
  - removing it would mean undoing NT7, which Verus's body check needs.

### 5.2 S2, `loopback_benchmark`

| buffers | CC | Gb/s orig | Gb/s fork | Gb/s ratio | CPU ns/byte orig | fork | CPU ns/byte ratio |
|---:|---|---:|---:|---|---:|---:|---|
| 4 KiB | none | 9.872 | 9.897 | 1.003 [0.992, 1.017] | 0.8104 | 0.8083 | 0.997 [0.983, 1.008] |
| 4 KiB | Reno | 9.693 | 9.844 | **1.009 [1.005, 1.019]** | 0.8254 | 0.8127 | **0.991 [0.981, 0.995]** |
| 4 KiB | Cubic | 9.728 | 9.774 | 1.008 [0.992, 1.014] | 0.8224 | 0.8184 | 0.992 [0.986, 1.008] |
| 64 KiB | none | 21.75 | 22.14 | **1.015 [1.004, 1.023]** | 0.3678 | 0.3614 | **0.985 [0.977, 0.996]** |
| 64 KiB | Reno | 21.07 | 21.18 | **1.004 [1.001, 1.012]** | 0.3797 | 0.3777 | **0.996 [0.989, 0.999]** |
| 64 KiB | Cubic | 21.08 | 21.24 | 1.008 [0.998, 1.012] | 0.3795 | 0.3766 | 0.992 [0.988, 1.002] |
| 1 MiB | none | 19.49 | 19.62 | 1.009 [0.996, 1.015] | 0.4104 | 0.4078 | 0.991 [0.986, 1.004] |
| 1 MiB | Reno | 24.00 | 23.84 | 0.994 [0.988, 1.005] | 0.3333 | 0.3355 | 1.006 [0.995, 1.012] |
| 1 MiB | Cubic | 23.80 | 24.02 | 1.001 [0.994, 1.013] | 0.3362 | 0.3330 | 0.999 [0.987, 1.006] |

The whole stack runs here: the interface, Ethernet, IP and checksums are the same code in both builds. Six
configurations show no difference. Three favour the fork by 0.4-1.5%, with CPU time per byte lower by the same
amount. CPU per byte adds nothing here: the thread is busy for the whole window (CPU time / window is 1.000 in
every run), so it is the reciprocal of throughput.

### 5.3 S3, `benchmark` against Linux over TAP

| mode | MTU | buffers | path | Gb/s orig | Gb/s fork | Gb/s ratio | CPU ns/byte ratio |
|---|---:|---:|---|---:|---:|---|---|
| reader | 1500 | 16 KiB | - | 4.484 | 4.461 | 0.997 [0.981, 1.004] | 1.003 [0.996, 1.020] |
| reader | 1500 | 65,535 B | - | 4.951 | 4.971 | 1.006 [0.987, 1.013] | 0.994 [0.988, 1.013] |
| reader | 1500 | 1 MiB | - | 5.199 | 5.137 | 0.989 [0.948, 1.024] | 1.012 [0.977, 1.055] |
| reader | 9000 | 16 KiB | - | 4.429 | 4.394 | 0.994 [0.981, 1.017] | 1.006 [0.984, 1.020] |
| reader | 9000 | 65,535 B | - | 5.074 | 4.918 | 0.981 [0.968, 1.007] | 1.019 [0.993, 1.033] |
| reader | 9000 | 1 MiB | - | 5.089 | 5.087 | 0.997 [0.974, 1.018] | 1.003 [0.982, 1.027] |
| reader | 1500 | 1 MiB | delay 1 ms | 5.458 | 5.479 | 1.022 [0.996, 1.057] | 0.993 [0.966, 1.002] |
| reader | 1500 | 1 MiB | loss 0.1% | 5.154 | 5.129 | 0.990 [0.978, 1.013] | 1.010 [0.987, 1.023] |
| reader | 1500 | 1 MiB | loss 1% | 5.203 | 5.187 | 0.992 [0.981, 1.010] | 1.008 [0.990, 1.019] |
| writer | 1500 | 16 KiB | - | 5.959 | 5.949 | 0.998 [0.995, 1.004] | 1.000 [0.994, 1.008] |
| writer | 1500 | 65,535 B | - | 7.666 | 7.665 | 0.999 [0.989, 1.011] | 1.002 [0.990, 1.009] |
| writer | 1500 | 1 MiB | - | 10.69 | 10.71 | 0.995 [0.984, 1.019] | 1.005 [0.981, 1.017] |
| writer | 9000 | 16 KiB | - | 5.845 | 5.841 | 1.000 [0.994, 1.004] | 1.003 [0.996, 1.007] |
| writer | 9000 | 65,535 B | - | 7.584 | 7.612 | 1.007 [0.993, 1.013] | **0.996 [0.992, 1.000]** |
| writer | 9000 | 1 MiB | - | 10.48 | 10.43 | 0.989 [0.983, 1.002] | 1.011 [0.998, 1.018] |
| writer | 1500 | 1 MiB | delay 1 ms | 4.547 | 4.562 | 1.002 [0.995, 1.007] | 0.997 [0.986, 1.010] |
| writer | 1500 | 1 MiB | loss 0.1% | 10.99 | 10.93 | 0.994 [0.986, 1.008] | 0.995 [0.988, 1.010] |
| writer | 1500 | 1 MiB | loss 1% | 8.743 | 8.654 | 0.990 [0.973, 1.007] | 1.008 [0.995, 1.010] |

No throughput interval excludes 1, and only one CPU interval does (in the fork's favour). CPU per byte says something
of its own only in `writer` mode, where the smoltcp thread is busy for 43-100% of the window; in `reader` mode it is
busy for 85-100%, and mostly all of it. This experiment is the
noisiest: the reader-mode intervals reach 2-5% on either side, so S3 rules out differences larger than that, not
smaller ones. S1 and S2 bound the smaller ones. netem moves the absolute figures the same way for both builds:
- in `reader` mode it drops Linux's acknowledgements, so loss hardly matters;
- in `writer` mode a 1 ms delay on the data limits the transfer to about 4.5 Gb/s.

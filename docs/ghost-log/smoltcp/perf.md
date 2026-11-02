# smoltcp: performance of the verified port against the original

> Started 2026-11-02 (branch `smoltcp-perf`, from the merge of `smoltcp-contracts` into `main`, `7711b6da`).
> **Status: plan; nothing measured yet.** The question: does
> verification cost performance? The verified build is the port with every fix (`fixes.md`: N11's two batches) inside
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

- **S1, the socket alone** (`perf/bench_common.rs`, N6's body): two sockets driven directly through `accepts`,
  `process` and `dispatch`, each emitted segment copied to the other; no interface, no device, clock fixed.
  Varied: MSS (536, 1460, 8960), socket buffers (4 KiB, 64 KiB, 1 MiB; 1 MiB uses window scaling), the
  application's write size (64 B, 1460 B, 64 KiB); bulk transfer, and request/response of 64 B, 1 KiB, 16 KiB.
  Measured: throughput, ns per `process` and per `dispatch` call, ns per round trip; segments emitted and a
  checksum of the stream read (same work on both sides). Instruction counts per segment (callgrind) separate
  extra work from code layout.
- **S2, upstream's `loopback_benchmark`**: two sockets in one process over a loopback device, through the whole
  stack (interface, Ethernet, IP, checksums). Varied: socket buffers (4 KiB, 64 KiB, 1 MiB), congestion control
  (none, Reno, Cubic), frame loss through upstream's own `--drop-chance` (0, 1%). Measured: Gb/s, CPU time per
  byte.
- **S3, upstream's `benchmark`** (the figure in smoltcp's README): smoltcp against the Linux TCP stack over a TAP
  device, `reader` (smoltcp sends) and `writer` (smoltcp receives). Varied: direction, socket buffers (16 KiB,
  64 KiB, 1 MiB), the TAP's MTU (1500, 9000), and the path: none; `tc netem` delay 1 ms; loss 0.1% and 1%
  (netem on the TAP for the kernel's segments, `--drop-chance` for smoltcp's). Measured: Gb/s, CPU time of the
  smoltcp process per byte.

## 3. Method

As openraft's (`openraft/perf.md` §4): every configuration at least 10 times, the two builds back to back in
alternating order, pinned with `taskset`; per configuration the median of each build and the fork / original
ratio paired by repetition, with a bootstrap 95% interval of the median ratio. A difference counts only when its
interval excludes 1. Timed figures on one dedicated AWS machine; instruction counts here (deterministic).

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

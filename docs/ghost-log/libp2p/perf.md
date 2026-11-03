# libp2p-kad: performance of the verified port against the original

> Started 2026-11-02 (branch `kad-perf`, from `kad-iomatch` `8ed67667`, the paper's kad version). Two questions:
> does verification cost performance, and what does the KAD-10 fix buy? The verified build is the port
> (`src/ports/kad`) mounted in rust-libp2p as its kad crate; the baseline is rust-libp2p at the pin
> (`4c083786`, libp2p-kad 0.49.0, `third_party/libp2p-kad.lock`). The earlier measurements (port-audit §6, K5 and
> P-K2; fixes.md) used a shared machine and one network workload; this study adds a grid on a dedicated machine.
>
> Status (2026-11-03): K1 and the KAD-10 grid (steady state) done; K2 and the cold-start KAD-10 grid with the final
> builds running. K3 (public IPFS) and K4 (multi-machine) not started.

## 1. The builds

All are built by `scripts/bench/libp2p-kad/perfx/build.sh` (the harness `perfx/main.rs` as a binary against one
rust-libp2p tree), with the same toolchain (Verus's rustc 1.98.1, `fork/env.sh`), the same lock file
(`integration/Cargo.lock`) and the release profile:
- **upstream**: the pinned tree, unchanged;
- **upstream-kad10**: upstream with KAD-10's fix (`perf/stall/kg38fix.diff`, the patch of O-K1);
- **upstream-k10k17**: upstream-kad10 with KAD-17's fix as well (`perfx/kad17fix.diff`). It is the baseline whose
  protocol behaviour matches the fork's in these workloads (§5.3): of the port's fixes, only these two change what a
  lookup does when every node is a correct server;
- **fork**: the pinned tree whose kad crate is the verified port (`fork/make_fork.sh`; the ghost code is erased by
  the compiler), at `kad-perf` with P-K3 (§6.1);
- **fork-prepk3**: the fork before P-K3 (K1 only).

Change for this study: the fork had stopped building after the ghost-log library moved into `protocol::ghost_log_*`
(13 unresolved imports). `fork_layout.py` now mounts the library under `kspec` (kad has a `protocol` module of its
own) and `fork_ghost_imports.py` guards an import by the module that defines it (`f4bb3dce`).

## 2. Workloads (`perfx/main.rs`)

- **K1, the code alone** (`MODE=micro`, one thread, no network): `add_addresses` (N peers into the routing table);
  `queries` (Q lookups started over a table of N peers, then `Behaviour::poll` until idle: the query engine's
  bookkeeping, every iterator at its parallelism limit); `store` (N records put, got and removed in `MemoryStore`,
  N/10 keys with 5 providers each).
- **The KAD-10 grid** (`MODE=net`): NODES swarms in one process over libp2p's memory transport (plaintext, yamux),
  each in a tokio task of its own on the multi-threaded runtime; TOPO ring (each node knows its two neighbours) or
  random (each knows 5 others); then 600 lookups (`get_closest_peers` of a random key) issued from the nodes in
  turn, CONCURRENCY at a time; disjoint paths on or off, ALPHA 3. 30 and 100 nodes.
- **K2, the network grid**: random topology, 30, 100 and 300 nodes, concurrency 1, 8 and 64, lookups or
  put-then-get (`put_record` with quorum 1, then `get_record` of the key from the node half the network away),
  disjoint paths on or off; 300 operations.

Steady state: `WARMUP_MS=3000` before the first operation. Every node runs kad's automatic bootstrap 500 ms after
its routing table first changes; without the warm-up that burst of queries lands in the measured window (§6.2). The
cold-start variant (`kad10-cold`) has no warm-up: the operations start while the nodes know only their topology
neighbours.

## 3. What is measured

- **Time**: K1, the workload's wall time; network, the total time of the operations (the throughput's inverse).
- **Latency** of each operation, pooled over the repetitions: mean, p50, p99, max; **stalls**, operations over 1 s
  (KAD-10's stall waits for the 10 s request timeout); **hung**, operations with no outcome after 90 s
  (`OP_TIMEOUT_MS`, past kad's 60 s query timeout, §6.3).
- **Requests per operation** (kad's `QueryStats`), and the **routing-table size** each node starts from (the
  mean over the nodes when the operations start).
- **CPU time** of the process over the operations (`/proc/self/stat`).

## 4. Method

One c7i.8xlarge (32 vCPU, Sapphire Rapids 8488C, Ubuntu 24.04, kernel 7.0.0-1014-aws; `machine.txt`), nothing else
running. `perfx/run_kad.py` runs every configuration of a plan with every build back to back, the builds' order
rotated from one repetition to the next, 10 repetitions. `perfx/summarize_kad.py` reports per configuration each
build's median and its ratio to a reference build, paired by repetition, with a bootstrap 95% interval of the median
ratio. A ratio whose interval is very wide (an upper bound of 5 or 15) comes from a repetition with a stall.

## 5. Results (`perf-results/2026-11-02/`)

### 5.1 K1: the code alone

Median wall time (ms) and the ratio to upstream [95% interval] ([k1.md](perf-results/2026-11-02/k1.md)):

| Workload | upstream | fork | fork before P-K3 | upstream-kad10 |
|---|---:|---|---|---|
| add_addresses N=5,000 | 2.80 | 1.023 [0.996, 1.052] | 1.006 | 1.003 |
| add_addresses N=20,000 | 10.06 | 1.013 [0.999, 1.021] | 1.014 | 1.010 |
| add_addresses N=100,000 | 47.86 | 1.000 [0.980, 1.021] | 1.004 | 0.999 |
| queries N=100 Q=500 | 30.60 | 0.910 [0.883, 0.950] | 0.918 | 1.006 |
| queries N=100 Q=500 disjoint | 45.58 | 0.960 [0.945, 0.978] | 0.985 | 1.006 |
| queries N=100 Q=2,000 | 210.06 | 0.961 [0.946, 0.977] | 1.017 | 0.987 |
| queries N=100 Q=2,000 disjoint | 641.74 | 1.061 [1.048, 1.078] | **1.296** | 1.002 |
| queries N=1,000 Q=500 | 36.18 | 0.930 [0.917, 0.946] | 0.958 | 0.990 |
| queries N=1,000 Q=500 disjoint | 52.56 | 0.947 [0.942, 0.957] | 0.988 | 1.002 |
| queries N=1,000 Q=2,000 | 235.37 | 0.967 [0.962, 0.979] | 1.016 | 0.988 |
| queries N=1,000 Q=2,000 disjoint | 669.28 | 1.053 [1.041, 1.075] | **1.289** | 0.989 |
| store N=10,000 | 9.28 | 0.968 [0.943, 1.019] | 0.979 | 1.016 |
| store N=100,000 | 96.67 | 0.984 [0.954, 1.007] | 0.992 | 0.993 |

The fork is within ±5% of upstream on the routing table and the store and 3–9% faster on most query
configurations. The exception was the disjoint query engine at 2,000 queries, 1.30× before P-K3 (§6.1) and 1.05–1.06×
after it. What remains there is not in the instructions: `ClosestPeersIter::next`, 71% of the samples in both,
compiles to the same loop (perf annotate) and the instruction counts are equal; the workload is bound by cache misses
on 6,000 iterators' trees, where data placement moves the time by a few percent.

### 5.2 KAD-10

*Cold start* (no warm-up; the grid of the first run, fork before P-K3, which does not change a lookup's behaviour;
[superseded/kad10-cold-prepk3.md](perf-results/2026-11-02/superseded/kad10-cold-prepk3.md); the run with the final
builds is pending). Per configuration, 10 runs of 600 lookups:

| Disjoint lookups | upstream: total (median) | stalls (of 6,000) | max | KAD-10 fixed (upstream-kad10 / fork): total | stalls |
|---|---:|---:|---:|---|---:|
| 30-node ring, sequential | 966 ms | 5 | 10.2 s | 930 / 942 ms | 0 |
| 30-node ring, 8 at a time | 10.5 s | 10 | 10.5 s | 0.23 / 0.24 s | 0 |
| 100-node ring, sequential | 12.0 s | 14 | 10.8 s | 1.73 / 1.81 s | 0 |
| 100-node ring, 8 at a time | 10.9 s | 55 (0.92%) | 11.3 s | 0.39 / 0.41 s | 0 |
| 100-node random, sequential | 12.4 s | 8 | 11.4 s | 1.74 / 1.81 s | 0 |
| 100-node random, 8 at a time | 10.9 s | 18 + 1 hung run | 11.0 s | 0.40 / 0.42 s | 0 |

Upstream's mean lookup latency is 10–102 ms against 1.5–5.3 ms with the fix; without disjoint paths the builds are
equal. One upstream run (100-node random, 8 at a time) never finished: a lookup had no outcome after 900 s (§6.3).

*Steady state* (warm-up 3 s, [kad10.md](perf-results/2026-11-02/kad10.md)): once the bootstrap has filled the
routing tables (17–19 entries at 30 nodes, 43–46 at 100), upstream stalls 0–3 times in 6,000 disjoint lookups. KAD-10
bites while the tables are sparse: a young network, or nodes that join.

### 5.3 Steady state: the verified code against the matching baseline

Ratio of the fork's total time to upstream-k10k17's, paired, [95% interval], with requests per lookup and table
size ([kad10-vs-matched.md](perf-results/2026-11-02/kad10-vs-matched.md)):

| Configuration | fork / upstream-k10k17 | requests/op (fork, base) | table (fork, base) | CPU ms (fork, base) |
|---|---|---|---|---|
| 30 ring, seq | 1.011 [1.006, 1.023] | 29.0, 29.0 | 16.7, 16.7 | 3460, 3400 |
| 30 ring, seq, disjoint | 1.017 [1.000, 1.030] | 29.0, 29.0 | 17.0, 17.0 | 3515, 3490 |
| 30 ring, 8 | 1.015 [1.004, 1.023] | 29.0, 29.0 | 16.6, 16.8 | 5435, 5360 |
| 30 ring, 8, disjoint | 1.016 [1.005, 1.028] | 29.0, 29.0 | 17.0, 16.9 | 5680, 5545 |
| 100 ring, seq | 1.012 [1.001, 1.032] | 56.2, 56.2 | 42.9, 43.0 | 6385, 6425 |
| 100 ring, seq, disjoint | 1.012 [0.999, 1.045] | 67.7, 68.1 | 43.7, 43.5 | 7710, 7640 |
| 100 ring, 8 | 1.009 [0.982, 1.029] | 55.8, 55.9 | 42.4, 43.0 | 9330, 9330 |
| 100 ring, 8, disjoint | 1.003 [0.988, 1.030] | 67.2, 67.9 | 43.8, 43.5 | 10620, 10610 |
| 100 random, seq | 1.003 [0.992, 1.025] | 57.0, 58.2 | 42.5, 42.7 | 6610, 6595 |
| 100 random, seq, disjoint | 1.021 [1.016, 1.035] | 66.5, 67.7 | 42.9, 43.2 | 7650, 7650 |
| 100 random, 8 | 1.004 [0.994, 1.019] | 57.1, 57.5 | 42.8, 42.5 | 9420, 9350 |
| 100 random, 8, disjoint | 1.010 [0.985, 1.046] | 67.6, 68.3 | 43.1, 43.1 | 10730, 10580 |

The fork is within 0–2% of the baseline that behaves as it does, with the same requests, tables and CPU. Against
plain upstream-kad10 it is 0–9% slower, most at 100 nodes with disjoint paths
([kad10.md](perf-results/2026-11-02/kad10.md)), and that difference is KAD-17's (§6.4): upstream-kad10 against
upstream-k10k17 shows it alone (upstream-kad10 at 0.92–0.98 of upstream-k10k17 at 100 nodes).

### 5.4 K2

Pending.

## 6. Findings of the study

### 6.1 P-K3: a key read at every step (fixed)

The disjoint query engine at 2,000 queries was 1.30× upstream on this machine (1.02× on the shared AMD EPYC box,
which is why port-audit §6's measurements missed it), and the gap grew with the number of queries. The instruction
counts were equal and the cycles and L1 misses 30% and 26% higher. perf annotate put the difference in
`ClosestPeersIter::next`: P-K2's walk copied each entry's key (`let k = *kr;`), so it read the tree node's key array,
where the original's `values_mut()` reads only the values. The key is now read only when the walk contacts the peer.
The module verifies, the fork passes upstream's suite, and the workload went to 1.05–1.06×; the other query
configurations moved too (0.96–1.02× → 0.91–0.97×). port-audit §6, [evidence/perf-pk3.txt](evidence/perf-pk3.txt).

### 6.2 The automatic bootstrap lands in the measured window

kad starts a bootstrap on every node 500 ms after its routing table first changes (`automatic_bootstrap_throttle`,
crate-private, on by default). Without a warm-up, 14–21 lookups starting about 505 ms into every run took
8–85 ms instead of 2 ms, in every build alike; the process's CPU time over the run tripled (shared box: 55 s vs 18 s). An upstream run with an
early stall hid the burst inside the stall, which made its p99 look better than the fixed builds'. The steady-state
grids wait 3 s first; the cold grid keeps the burst, as a young network has it.

### 6.3 A lookup that never ends

One upstream lookup (disjoint paths, 100 nodes, 8 at a time) had no outcome after 900 s. kad checks a query's
timeouts only when the swarm polls the behaviour. Our reading, not yet confirmed by a trace: nothing woke that node,
because the request the path waited on had been answered (KAD-10 dropped the answer), so no request timer was left,
and the harness turns the periodic bootstrap off. A path waiting for a dropped answer would then wait not 10 s but
until the node next does something. Only upstream hung (1 run of 60 disjoint upstream runs; none of the fixed
builds'). The harness now gives up on an operation after 90 s and counts it as hung.

### 6.4 KAD-17's cost: smaller routing tables

In the steady state the fork made 5–7% more requests per disjoint lookup than upstream-kad10 and its nodes started
from 6–7% smaller tables. A bisection over the port's history (forks generated from the port at each fix) put both on
KAD-17 (`93e5921d`): the port at KAD-10 has upstream-kad10's tables (49.0 vs 48.6 entries at 100 nodes, ring,
disjoint), the port just before KAD-17 too (49.4), the port after it 44.8. KAD-17 confirms the protocol only on a
stream the node opened, so that a client-mode peer, which opens streams but does not serve them, stays out of the
routing table. Upstream also confirmed it on an inbound stream, so a node learned every peer that queried it. In
these workloads every node is a server, and the fix costs only learning. The fix's commit names the cost:
without identify, a server that only opens streams is not inserted. With identify (which real deployments run),
advertised protocols confirm it. `kad17fix.diff` puts the same change on upstream, and §5.3 compares against it.

## 7. Reproduce

```bash
source scripts/bench/libp2p-kad/fork/env.sh
scripts/bench/libp2p-kad/fork/make_fork.sh OUT          # the fork tree
# upstream patches: patch -p1 -d TREE/protocols/kad < scripts/bench/libp2p-kad/perf/stall/kg38fix.diff (then kad17fix.diff)
scripts/bench/libp2p-kad/perfx/build.sh TREE BIN        # one binary per tree (PERFX_TARGET: one target dir per tree)
python3 scripts/bench/libp2p-kad/perfx/run_kad.py --plan k1|kad10|kad10-cold|k2 --bins name=BIN,... --out PREFIX
python3 scripts/bench/libp2p-kad/perfx/summarize_kad.py PREFIX [--ref upstream-k10k17] [--md OUT.md] [--plot DIR]
```

`perf-results/2026-11-02/superseded/` keeps the runs that §6 corrected: the first K1 (three builds), the first
cold and warm KAD-10 grids (fork before P-K3), the 3-build warm grid after it, and the query sweep of §6.1.

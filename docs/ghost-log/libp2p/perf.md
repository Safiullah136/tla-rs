# libp2p-kad: performance of the verified port against the original

> Started 2026-11-02 (branch `kad-perf`, from `kad-iomatch` `8ed67667`, the paper's kad version). Two questions:
> does verification cost performance, and what does the KAD-10 fix buy? The verified build is the port
> (`src/ports/kad`) mounted in rust-libp2p as its kad crate; the baseline is rust-libp2p at the pin
> (`4c083786`, libp2p-kad 0.49.0, `third_party/libp2p-kad.lock`). The earlier measurements (port-audit §6, K5 and
> P-K2; fixes.md) used a shared machine and one network workload; this study adds a grid on a dedicated machine.
>
> Status (2026-11-03): K1, the KAD-10 grids (cold start and steady state) and K2 done (§7 sums up). K3a (the public
> IPFS DHT) and K3b (several machines with WAN latency) are planned in §9 and not run yet (the user, 2026-11-03).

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

*Cold start* (no warm-up, the four final builds; [kad10cold.md](perf-results/2026-11-02/kad10cold.md)). Per
configuration, 10 runs of 600 disjoint lookups; total time is the median run's:

| Disjoint lookups | upstream: total | stalls / hung (of 6,000) | mean latency | max | fork: total | mean latency | upstream-kad10 / upstream-k10k17: total |
|---|---:|---:|---:|---:|---:|---:|---|
| 30-node ring, sequential | 956 ms | 5 / 0 | 10.0 ms | 10.5 s | 937 ms | 1.5 ms | 938 / 947 ms |
| 30-node ring, 8 at a time | 234 ms | 8 / 0 | 16.7 ms | 10.5 s | 235 ms | 3.0 ms | 232 / 234 ms |
| 100-node ring, sequential | 11.9 s | 14 / 0 | 26.2 ms | 10.8 s | 1.80 s | 2.8 ms | 1.73 / 1.74 s |
| 100-node ring, 8 at a time | 10.9 s | 59 / 0 | 109.5 ms | 19.4 s | 0.40 s | 5.1 ms | 0.39 / 0.40 s |
| 100-node random, sequential | 12.5 s | 10 / 0 | 20.4 ms | 11.3 s | 1.80 s | 2.8 ms | 1.76 / 1.75 s |
| 100-node random, 8 at a time | 10.9 s | 21 / 4 | 45.2 ms | hung | 0.42 s | 5.3 ms | 0.41 / 0.42 s |

No fixed build stalled or hung (0 of 24,000 lookups each). Most upstream runs at 100 nodes contain at least one
10 s stall, so the run takes 7–27 times as long; a stall that hits two lookups back to back costs 20 s. In the
100-node random network with 8 lookups at a time, 3 of upstream's 10 runs had lookups that never finished (4 in
all, given up after 90 s; §6.3). Without disjoint paths the four builds are equal. The first cold run
([superseded/kad10-cold-prepk3.md](perf-results/2026-11-02/superseded/kad10-cold-prepk3.md), fork before P-K3)
agrees: 5–55 stalls per configuration and one run that never finished.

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

### 5.4 K2: network size, concurrency, operation

Random topology (each node knows 5 others), 300 operations a run, 10 runs; ratios to upstream-k10k17 (paired
median [95% interval]) of the total time, and of the CPU time; requests per operation, fork and baseline
([k2.md](perf-results/2026-11-02/k2.md)). A put-then-get counts as one operation.

| Nodes | Concurrency | Operation | Disjoint | baseline total ms | fork: time | fork: CPU | upstream: time | upstream: CPU | requests/op |
|---:|---:|---|---|---:|---|---:|---|---:|---|
| 30 | 1 | lookup | no | 440 | 1.006 [0.983, 1.029] | 1.024 | 0.989 [0.976, 1.013] | 1.015 | 29.0, 29.0 |
| 30 | 1 | lookup | yes | 422 | 1.006 [0.997, 1.013] | 1.003 | 1.004 [0.985, 1.020] | 1.012 | 29.0, 29.0 |
| 30 | 1 | putget | no | 588 | 1.013 [1.004, 1.022] | 1.011 | 0.994 [0.986, 1.012] | 1.015 | 51.2, 51.1 |
| 30 | 1 | putget | yes | 582 | 1.004 [0.995, 1.013] | 1.015 | 1.008 [0.996, 1.016] | 1.009 | 51.2, 51.2 |
| 30 | 8 | lookup | no | 114 | 1.007 [0.988, 1.028] | 1.028 | 0.985 [0.976, 0.993] | 0.998 | 29.0, 29.0 |
| 30 | 8 | lookup | yes | 110 | 1.003 [0.994, 1.024] | 1.031 | 0.991 [0.978, 1.016] | 1.007 | 29.0, 29.0 |
| 30 | 8 | putget | no | 132 | 1.002 [0.986, 1.014] | 1.009 | 0.977 [0.969, 1.003] | 1.015 | 50.9, 50.9 |
| 30 | 8 | putget | yes | 128 | 1.004 [0.986, 1.020] | 1.007 | 0.987 [0.977, 0.999] | 1.012 | 50.8, 50.9 |
| 30 | 64 | lookup | no | 93 | 1.014 [1.000, 1.023] | 1.009 | 0.996 [0.982, 1.020] | 0.993 | 29.0, 29.0 |
| 30 | 64 | lookup | yes | 94 | 1.020 [1.012, 1.035] | 1.012 | 0.999 [0.986, 1.012] | 0.998 | 29.0, 29.0 |
| 30 | 64 | putget | no | 111 | 1.008 [0.996, 1.014] | 1.006 | 0.993 [0.978, 1.004] | 0.999 | 51.1, 51.1 |
| 30 | 64 | putget | yes | 112 | 1.016 [1.008, 1.026] | 1.012 | 0.996 [0.992, 1.013] | 0.997 | 51.2, 51.3 |
| 100 | 1 | lookup | no | 588 | 1.029 [0.993, 1.044] | 1.008 | 0.975 [0.947, 1.007] | 0.965 | 57.9, 57.6 |
| 100 | 1 | lookup | yes | 603 | 1.041 [1.026, 1.054] | 1.005 | 0.972 [0.959, 0.990] | 0.941 | 66.8, 66.1 |
| 100 | 1 | putget | no | 704 | 1.004 [0.990, 1.017] | 0.996 | 0.989 [0.967, 1.009] | 1.003 | 79.9, 80.4 |
| 100 | 1 | putget | yes | 729 | 1.009 [0.992, 1.031] | 1.004 | 0.976 [0.950, 1.006] | 0.951 | 89.6, 89.4 |
| 100 | 8 | lookup | no | 156 | 0.980 [0.959, 1.033] | 0.979 | 0.971 [0.939, 0.986] | 0.972 | 57.0, 58.8 |
| 100 | 8 | lookup | yes | 174 | 1.003 [0.969, 1.018] | 0.994 | 0.952 [0.923, 0.979] | 0.940 | 66.6, 67.5 |
| 100 | 8 | putget | no | 181 | 0.991 [0.963, 1.034] | 0.990 | 0.952 [0.930, 1.000] | 0.955 | 80.3, 80.1 |
| 100 | 8 | putget | yes | 199 | 1.025 [1.014, 1.053] | 1.023 | 0.948 [0.940, 0.987] | 0.944 | 90.5, 89.2 |
| 100 | 64 | lookup | no | 165 | 1.008 [0.957, 1.034] | 1.006 | 0.983 [0.959, 1.004] | 0.978 | 63.9, 64.7 |
| 100 | 64 | lookup | yes | 189 | 1.010 [0.992, 1.015] | 1.004 | 0.933 [0.883, 0.965] | 0.926 | 74.4, 75.0 |
| 100 | 64 | putget | no | 187 | 1.024 [0.993, 1.044] | 1.020 | 0.983 [0.953, 1.018] | 0.987 | 87.7, 86.5 |
| 100 | 64 | putget | yes | 212 | 1.014 [1.007, 1.051] | 1.007 | 0.921 [0.911, 0.954] | 0.923 | 98.3, 97.1 |

At 30 and 100 nodes the fork is at 0.98–1.04 of the baseline that behaves as it does, with the same requests;
plain upstream is at 0.92–1.01, faster at 100 nodes by KAD-17's cost (§6.4) and slower in its stalls (warm
tables: 0–2 per configuration).

At 300 nodes a 3 s warm-up is too short: the bootstrap is still running when the operations start, and the
measured window takes its queries (300-node disjoint lookups, 8 at a time: 550–630 ms after 3 s, 190–200 ms after
10 s, for both builds). Over the whole process the two builds then execute the same instructions (about 3.0 × 10^11
each, `k2-300-stat.txt`), but the fork's bootstrap overlaps the window more, which put it at 0.91–1.15 of the
baseline. The 300-node part was rerun with a 10 s warm-up (`k2-300`, 8 runs per configuration,
[k2-300.md](perf-results/2026-11-02/k2-300.md)); the 3 s rows stay in `k2.csv`:

| Nodes | Concurrency | Operation | Disjoint | baseline total ms | fork: time | fork: CPU | upstream: time | upstream: CPU | requests/op |
|---:|---:|---|---|---:|---|---:|---|---:|---|
| 300 | 1 | lookup | no | 672 | 1.023 [0.991, 1.060] | 0.992 | 0.984 [0.960, 1.004] | 0.980 | 60.3, 60.9 |
| 300 | 1 | lookup | yes | 702 | 1.033 [1.005, 1.046] | 1.002 | 0.958 [0.944, 0.978] | 0.928 | 71.7, 71.8 |
| 300 | 1 | putget | no | 793 | 1.020 [0.980, 1.057] | 1.006 | 0.985 [0.957, 0.997] | 0.989 | 84.3, 83.1 |
| 300 | 1 | putget | yes | 825 | 1.015 [0.989, 1.041] | 0.990 | 0.984 [0.967, 1.007] | 0.940 | 95.7, 96.6 |
| 300 | 8 | lookup | no | 162 | 0.998 [0.983, 1.012] | 1.006 | 0.965 [0.940, 1.006] | 0.974 | 59.2, 59.8 |
| 300 | 8 | lookup | yes | 189 | 1.018 [0.997, 1.044] | 1.017 | 0.944 [0.919, 0.957] | 0.946 | 72.0, 72.3 |
| 300 | 8 | putget | no | 188 | 1.009 [0.971, 1.064] | 1.008 | 0.984 [0.954, 1.019] | 0.982 | 83.5, 82.9 |
| 300 | 8 | putget | yes | 222 | 1.013 [0.991, 1.043] | 1.013 | 0.956 [0.928, 0.977] | 0.952 | 97.6, 97.0 |
| 300 | 64 | lookup | no | 161 | 1.014 [1.002, 1.028] | 1.017 | 0.963 [0.936, 1.003] | 0.965 | 60.7, 60.1 |
| 300 | 64 | lookup | yes | 190 | 1.005 [0.991, 1.021] | 1.004 | 0.926 [0.908, 0.944] | 0.925 | 73.8, 74.2 |
| 300 | 64 | putget | no | 192 | 0.992 [0.973, 1.036] | 0.993 | 0.965 [0.957, 1.015] | 0.963 | 84.6, 85.1 |
| 300 | 64 | putget | yes | 219 | 1.004 [0.987, 1.031] | 1.005 | 0.939 [0.914, 0.952] | 0.941 | 99.2, 98.3 |

At 300 nodes the fork is at 0.99–1.03 of the baseline (CPU 0.99–1.02) with the same requests and tables (72–75
entries); upstream is at 0.93–0.98, KAD-17's cost again (tables of 74–78). No build stalled.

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
grids wait 3 s first (10 s at 300 nodes, where the bootstrap takes longer, §5.4); the cold grid keeps the burst,
as a young network has it.

### 6.3 A lookup that never ends

In the first cold run one upstream lookup (disjoint paths, 100-node random network, 8 at a time) had no outcome
after 900 s; in the final cold run 4 lookups in 3 of upstream's 10 runs of that configuration had none after 90 s. kad checks a query's
timeouts only when the swarm polls the behaviour. Our reading, not yet confirmed by a trace: nothing woke that node,
because the request the path waited on had been answered (KAD-10 dropped the answer), so no request timer was left,
and the harness turns the periodic bootstrap off. A path waiting for a dropped answer would then wait not 10 s but
until the node next does something. Only upstream hung, never a build with KAD-10's fix (0 of 24,000 cold disjoint
lookups each). The harness gives up on an operation after 90 s and counts it as hung.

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

## 7. Summary

- **Verification costs nothing measurable.** Against the upstream build that behaves as it does (KAD-10's and
  KAD-17's fixes as patches), the fork is at 1.00–1.02 in the steady-state KAD-10 grid and 0.98–1.04 across K2's
  36 configurations (30 to 300 nodes, 1 to 64 operations at a time, lookups and put-then-get), with the same
  requests per operation, routing tables and CPU time. The code alone (K1) is within ±5% of upstream, 3–9% faster
  on most query configurations, and 1.05× on the disjoint query engine at 2,000 queries (cache misses, same
  instructions).
- **The study found and fixed one overhead of the port** (P-K3, 1.30× → 1.05×), visible only on one CPU family.
- **KAD-10's fix removes stalls and hangs.** At cold start, upstream's disjoint lookups stall 5–59 times per 6,000
  for 10 s each (and 4 never finished), so runs take 7–27× as long at 100 nodes; with the fix, none in 24,000 per
  build. Once tables are full, upstream stalls 0–3 times per 6,000.
- **KAD-17's fix has a cost in an all-server network**: 6–7% smaller routing tables, 5–7% more requests per disjoint
  lookup, 1–8% more time at 100–300 nodes; it keeps client-mode peers out of the table.

## 8. Reproduce

```bash
source scripts/bench/libp2p-kad/fork/env.sh
scripts/bench/libp2p-kad/fork/make_fork.sh OUT          # the fork tree
# upstream patches: patch -p1 -d TREE/protocols/kad < scripts/bench/libp2p-kad/perf/stall/kg38fix.diff (then kad17fix.diff)
scripts/bench/libp2p-kad/perfx/build.sh TREE BIN        # one binary per tree (PERFX_TARGET: one target dir per tree)
python3 scripts/bench/libp2p-kad/perfx/run_kad.py --plan k1|kad10|kad10-cold|k2 --bins name=BIN,... --out PREFIX
python3 scripts/bench/libp2p-kad/perfx/summarize_kad.py PREFIX [--ref upstream-k10k17] [--md OUT.md] [--plot DIR]
```

AWS: one c7i.8xlarge, 2026-11-02 22:24 to 2026-11-03 02:45 UTC, terminated. `perf-results/2026-11-02/superseded/` keeps
the runs that §6 corrected: the first K1 (three builds), the first
cold and warm KAD-10 grids (fork before P-K3), the 3-build warm grid after it, and the query sweep of §6.1.

## 9. Planned, not run yet

The user stopped the study after K2 (2026-11-03): the two real-network experiments are recorded here to run later.
Both keep this study's method (§4: builds alternated per repetition, paired ratios with bootstrap intervals) and its
lessons: a behaviour-matched baseline (upstream-k10k17) next to plain upstream, cold start apart from steady state
(§6.2), and hung operations counted, not waited for (§6.3).

### 9.1 K3a: the public IPFS DHT

- **What it shows.** The verified kad crate against upstream's among real remote peers (mostly go-libp2p-kad-dht
  servers), the closest to a deployment. Expected: equal within the network's noise; it is an equivalence check,
  not a speed claim.
- **Tool.** `real/ipfs_kad.sh` (K8-1): rust-libp2p's `ipfs-kad` example built from a tree, one process per
  operation; it bootstraps from the IPFS bootnodes, then runs `get-peers` (a lookup of a random peer id) or
  `put-pk-record` (a record PUT, quorum 3). The example runs kad alone (no identify), in client mode, with a 5-minute
  query timeout and disjoint paths off. To add: a driver that alternates the builds within each repetition and
  writes CSV (build, repetition, operation, wall time, bootstrap time, outcome, peers found); printing the query's
  `QueryStats` (requests, successes, failures) from the example; a `--disjoint` switch, so that KAD-10 can be seen in
  the wild.
- **Builds.** upstream, upstream-k10k17, fork (upstream-kad10 optional).
- **Varied.** Operation (get-peers, put-pk-record); disjoint paths off and on; time of day (runs spread over a day,
  each slot alternating the builds).
- **Measured.** Per operation: wall time, bootstrap time apart, success (put: quorum reached), peers returned,
  requests, failures; stalls (> 10 s) and hung operations.
- **Size.** About 50 repetitions per build and operation and disjoint setting (≈ 600 runs at 10–60 s each, 4–8
  hours of machine time). Medians with bootstrap intervals; a Mann-Whitney test per pair, since the noise is not
  paired across builds.
- **Machine.** This machine or one small cloud instance with a public address (outbound TCP); no new AWS quota.
- **Development.** 2–3 hours (driver, `QueryStats` printing, the disjoint switch).

### 9.2 K3b: several machines with WAN latency

- **What it shows.** K2's comparison over real TCP with noise and yamux, between processes on separate machines,
  with wide-area delays, cold start and churn: where KAD-10's stall would hit a deployment (a young network, nodes
  that join).
- **Setup.** 4 machines (c6i.4xlarge or c7i.4xlarge, one placement group), 75 node processes each (300 nodes), plus a
  driver. Each machine is one "region": `tc netem` on its interface adds 20–150 ms RTT toward the others (a matrix
  from public inter-region latencies), none inside the machine. One node binary per build (TCP + noise + yamux +
  identify + kad, a control port for operations), built like `perfx`; a driver like openraft's W4 (`run_w4.py`:
  ssh, a fresh network per run, builds alternated).
- **Builds.** upstream, upstream-k10k17, fork (upstream-kad10 for the KAD-10 rows).
- **Varied.** Operation (lookup, put-then-get); concurrency 1, 8, 64; disjoint paths off and on; cold start (a fresh
  network, the operations start at once), steady state (after the bootstrap settles; at 300 nodes ≥ 10 s), churn
  (10% of nodes leave and new ones join during the run).
- **Measured.** As K2 (total time, latency percentiles, stalls, hung, requests per operation, routing-table size,
  CPU per node), plus bytes sent per operation.
- **Size and cost.** About 3 hours of runs on 4 machines (≈ $2.7/h, $8–10), within the 64-vCPU quota.
- **Development.** 1–1.5 days (node binary, driver, netem setup).

### 9.3 The gate

P-K3 changed the verified port (`src/ports/kad/query/peers/closest.rs`). The full gate ran on the pushed `kad-perf`
at `0ad75f4c` (2026-11-04, `scripts/ci_local.sh --report format test lint rolling drift mako`, rolling Verus
0.2026.10.18): all six jobs green, 7,224 verified, 0 errors, no trigger notes; the statuses are on the commit. The
branch sits on `kad-iomatch` (`8ed67667`), which is not merged into main either.


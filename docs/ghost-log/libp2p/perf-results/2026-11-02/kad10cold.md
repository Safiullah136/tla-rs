
### conf 0: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 922 | - | 6000/6000 | 0 | 0 | 0.00% | 1.5 | 1.4 | 3.6 | 8 | 28.0 | 2.0 | 4370 | 10 |
| fork | 934 | 1.020 [1.007, 1.031] | 6000/6000 | 0 | 0 | 0.00% | 1.5 | 1.4 | 3.5 | 7 | 27.9 | 2.0 | 4440 | 10 |
| upstream-k10k17 | 921 | 1.007 [0.992, 1.021] | 6000/6000 | 0 | 0 | 0.00% | 1.5 | 1.4 | 3.7 | 7 | 27.9 | 2.0 | 4345 | 10 |
| upstream-kad10 | 923 | 1.007 [0.991, 1.021] | 6000/6000 | 0 | 0 | 0.00% | 1.5 | 1.4 | 3.8 | 7 | 28.0 | 2.0 | 4385 | 10 |

### conf 1: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 956 | - | 6000/6000 | 0 | 5 | 0.08% | 10.0 | 1.4 | 3.3 | 10533 | 28.1 | 2.0 | 4525 | 10 |
| fork | 937 | 0.973 [0.083, 1.016] | 6000/6000 | 0 | 0 | 0.00% | 1.5 | 1.4 | 3.4 | 6 | 28.0 | 2.0 | 4470 | 10 |
| upstream-k10k17 | 947 | 0.963 [0.084, 1.020] | 6000/6000 | 0 | 0 | 0.00% | 1.5 | 1.4 | 3.4 | 6 | 27.9 | 2.0 | 4445 | 10 |
| upstream-kad10 | 938 | 0.955 [0.083, 1.008] | 6000/6000 | 0 | 0 | 0.00% | 1.5 | 1.4 | 3.5 | 7 | 27.9 | 2.0 | 4445 | 10 |

### conf 2: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 231 | - | 6000/6000 | 0 | 0 | 0.00% | 2.9 | 2.8 | 5.2 | 7 | 28.5 | 2.0 | 5010 | 10 |
| fork | 235 | 1.018 [0.996, 1.031] | 6000/6000 | 0 | 0 | 0.00% | 3.0 | 2.9 | 5.2 | 7 | 28.3 | 2.0 | 5070 | 10 |
| upstream-k10k17 | 235 | 1.009 [0.993, 1.028] | 6000/6000 | 0 | 0 | 0.00% | 2.9 | 2.8 | 5.1 | 7 | 28.5 | 2.0 | 5030 | 10 |
| upstream-kad10 | 232 | 1.008 [0.977, 1.013] | 6000/6000 | 0 | 0 | 0.00% | 2.9 | 2.8 | 5.3 | 7 | 28.3 | 2.0 | 4935 | 10 |

### conf 3: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 234 | - | 6000/6000 | 0 | 8 | 0.13% | 16.7 | 2.7 | 5.4 | 10480 | 27.7 | 2.0 | 4980 | 10 |
| fork | 235 | 0.999 [0.022, 1.032] | 6000/6000 | 0 | 0 | 0.00% | 3.0 | 2.9 | 5.4 | 8 | 27.8 | 2.0 | 4960 | 10 |
| upstream-k10k17 | 234 | 0.999 [0.022, 1.018] | 6000/6000 | 0 | 0 | 0.00% | 2.9 | 2.8 | 5.3 | 7 | 27.7 | 2.0 | 4870 | 10 |
| upstream-kad10 | 232 | 0.988 [0.022, 1.004] | 6000/6000 | 0 | 0 | 0.00% | 2.9 | 2.8 | 5.4 | 7 | 27.7 | 2.0 | 4860 | 10 |

### conf 4: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1618 | - | 6000/6000 | 0 | 0 | 0.00% | 2.5 | 1.9 | 18.1 | 54 | 61.0 | 2.0 | 18485 | 10 |
| fork | 1596 | 0.995 [0.946, 1.069] | 6000/6000 | 0 | 0 | 0.00% | 2.5 | 2.0 | 16.8 | 40 | 59.3 | 2.0 | 18285 | 10 |
| upstream-k10k17 | 1563 | 0.976 [0.953, 1.021] | 6000/6000 | 0 | 0 | 0.00% | 2.5 | 1.9 | 16.2 | 48 | 59.8 | 2.0 | 18270 | 10 |
| upstream-kad10 | 1569 | 0.979 [0.953, 1.029] | 6000/6000 | 0 | 0 | 0.00% | 2.5 | 1.9 | 16.5 | 49 | 60.4 | 2.0 | 18210 | 10 |

### conf 5: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 11929 | - | 6000/6000 | 0 | 14 | 0.23% | 26.2 | 1.9 | 3.6 | 10803 | 61.5 | 2.0 | 30185 | 10 |
| fork | 1804 | 0.149 [0.083, 0.155] | 6000/6000 | 0 | 0 | 0.00% | 2.8 | 2.1 | 25.8 | 63 | 73.2 | 2.0 | 22785 | 10 |
| upstream-k10k17 | 1744 | 0.146 [0.080, 0.149] | 6000/6000 | 0 | 0 | 0.00% | 2.7 | 2.0 | 24.4 | 67 | 72.6 | 2.0 | 22145 | 10 |
| upstream-kad10 | 1727 | 0.144 [0.080, 0.148] | 6000/6000 | 0 | 0 | 0.00% | 2.7 | 2.0 | 22.9 | 50 | 72.5 | 2.0 | 21790 | 10 |

### conf 6: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 351 | - | 6000/6000 | 0 | 0 | 0.00% | 4.4 | 4.2 | 8.3 | 11 | 61.3 | 2.0 | 10560 | 10 |
| fork | 356 | 1.019 [0.987, 1.049] | 6000/6000 | 0 | 0 | 0.00% | 4.5 | 4.3 | 8.4 | 12 | 61.4 | 2.0 | 10595 | 10 |
| upstream-k10k17 | 358 | 1.018 [0.982, 1.050] | 6000/6000 | 0 | 0 | 0.00% | 4.5 | 4.3 | 8.4 | 11 | 62.8 | 2.0 | 10735 | 10 |
| upstream-kad10 | 347 | 1.000 [0.968, 1.016] | 6000/6000 | 0 | 0 | 0.00% | 4.4 | 4.2 | 8.4 | 11 | 61.7 | 2.0 | 10460 | 10 |

### conf 7: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 10904 | - | 6000/6000 | 0 | 59 | 0.98% | 109.5 | 3.1 | 96.4 | 19443 | 72.1 | 2.0 | 24360 | 10 |
| fork | 401 | 0.037 [0.028, 0.037] | 6000/6000 | 0 | 0 | 0.00% | 5.1 | 4.9 | 10.2 | 15 | 71.7 | 2.0 | 11930 | 10 |
| upstream-k10k17 | 397 | 0.036 [0.027, 0.037] | 6000/6000 | 0 | 0 | 0.00% | 5.0 | 4.8 | 10.2 | 16 | 71.6 | 2.0 | 11840 | 10 |
| upstream-kad10 | 394 | 0.036 [0.028, 0.036] | 6000/6000 | 0 | 0 | 0.00% | 5.0 | 4.8 | 10.5 | 15 | 71.5 | 2.0 | 11735 | 10 |

### conf 8: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1548 | - | 6000/6000 | 0 | 0 | 0.00% | 2.4 | 1.9 | 18.0 | 53 | 58.6 | 5.0 | 17960 | 10 |
| fork | 1568 | 1.011 [0.998, 1.027] | 6000/6000 | 0 | 0 | 0.00% | 2.5 | 1.9 | 15.0 | 37 | 57.9 | 5.0 | 18100 | 10 |
| upstream-k10k17 | 1538 | 0.986 [0.976, 1.003] | 6000/6000 | 0 | 0 | 0.00% | 2.4 | 1.9 | 16.9 | 37 | 58.4 | 5.0 | 17895 | 10 |
| upstream-kad10 | 1530 | 0.993 [0.978, 0.998] | 6000/6000 | 0 | 0 | 0.00% | 2.4 | 1.9 | 15.9 | 56 | 58.3 | 5.0 | 17680 | 10 |

### conf 9: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 12467 | - | 6000/6000 | 0 | 10 | 0.17% | 20.4 | 1.8 | 3.8 | 11347 | 57.7 | 5.0 | 32765 | 10 |
| fork | 1801 | 0.145 [0.143, 0.148] | 6000/6000 | 0 | 0 | 0.00% | 2.8 | 2.2 | 20.4 | 84 | 76.6 | 5.0 | 23375 | 10 |
| upstream-k10k17 | 1748 | 0.140 [0.139, 0.143] | 6000/6000 | 0 | 0 | 0.00% | 2.7 | 2.1 | 19.2 | 55 | 77.0 | 5.0 | 23000 | 10 |
| upstream-kad10 | 1756 | 0.141 [0.141, 0.143] | 6000/6000 | 0 | 0 | 0.00% | 2.7 | 2.1 | 21.0 | 66 | 76.7 | 5.0 | 22595 | 10 |

### conf 10: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 322 | - | 6000/6000 | 0 | 0 | 0.00% | 4.0 | 3.9 | 7.4 | 10 | 57.8 | 5.0 | 9885 | 10 |
| fork | 333 | 1.031 [1.009, 1.064] | 6000/6000 | 0 | 0 | 0.00% | 4.2 | 4.0 | 7.9 | 11 | 58.2 | 5.0 | 10135 | 10 |
| upstream-k10k17 | 327 | 1.015 [1.004, 1.054] | 6000/6000 | 0 | 0 | 0.00% | 4.1 | 4.0 | 7.5 | 11 | 59.0 | 5.0 | 10005 | 10 |
| upstream-kad10 | 323 | 1.003 [0.991, 1.012] | 6000/6000 | 0 | 0 | 0.00% | 4.0 | 3.9 | 7.8 | 13 | 58.6 | 5.0 | 9850 | 10 |

### conf 11: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 10935 | - | 5996/6000 | 4 | 21 | 0.35% | 45.2 | 3.5 | 11.8 | 20899 | 77.5 | 5.0 | 26145 | 10 |
| fork | 422 | 0.039 [0.005, 0.536] | 6000/6000 | 0 | 0 | 0.00% | 5.3 | 5.1 | 10.6 | 14 | 78.5 | 5.0 | 12780 | 10 |
| upstream-k10k17 | 415 | 0.038 [0.005, 0.535] | 6000/6000 | 0 | 0 | 0.00% | 5.2 | 5.0 | 10.5 | 14 | 78.6 | 5.0 | 12595 | 10 |
| upstream-kad10 | 406 | 0.037 [0.005, 0.526] | 6000/6000 | 0 | 0 | 0.00% | 5.1 | 5.0 | 10.5 | 13 | 77.7 | 5.0 | 12380 | 10 |

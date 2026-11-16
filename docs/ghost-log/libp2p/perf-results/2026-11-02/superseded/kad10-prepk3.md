
### conf 0: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 889 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3415 | 10 |
| fork | 901 | 1.013 [1.000, 1.022] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3390 | 10 |
| upstream-kad10 | 885 | 0.993 [0.991, 1.006] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3415 | 10 |

### conf 1: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 878 | - | 6000/6000 | 0 | 2 | 0.03% | nan | nan | nan | nan | 29.0 | - | 3520 | 10 |
| fork | 869 | 0.990 [0.532, 1.003] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3540 | 10 |
| upstream-kad10 | 860 | 0.981 [0.523, 1.004] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3545 | 10 |

### conf 2: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 222 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5445 | 10 |
| fork | 229 | 1.036 [1.021, 1.050] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5525 | 10 |
| upstream-kad10 | 222 | 1.003 [0.996, 1.006] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5370 | 10 |

### conf 3: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 214 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5610 | 10 |
| fork | 220 | 1.035 [1.029, 1.044] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5770 | 10 |
| upstream-kad10 | 212 | 0.992 [0.980, 1.000] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5545 | 10 |

### conf 4: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1145 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 55.3 | - | 6275 | 10 |
| fork | 1189 | 1.040 [1.022, 1.072] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 56.3 | - | 6540 | 10 |
| upstream-kad10 | 1145 | 0.997 [0.988, 1.010] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 55.1 | - | 6330 | 10 |

### conf 5: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1192 | - | 6000/6000 | 0 | 1 | 0.02% | nan | nan | nan | nan | 62.9 | - | 7125 | 10 |
| fork | 1251 | 1.058 [1.029, 1.072] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 66.9 | - | 7670 | 10 |
| upstream-kad10 | 1179 | 0.986 [0.974, 1.007] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 63.2 | - | 7095 | 10 |

### conf 6: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 296 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 55.7 | - | 9085 | 10 |
| fork | 306 | 1.028 [1.010, 1.067] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 56.1 | - | 9420 | 10 |
| upstream-kad10 | 289 | 0.982 [0.963, 0.997] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 54.9 | - | 8895 | 10 |

### conf 7: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 321 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 63.6 | - | 9815 | 10 |
| fork | 358 | 1.097 [1.084, 1.126] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 67.8 | - | 10835 | 10 |
| upstream-kad10 | 319 | 0.983 [0.963, 1.026] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 63.7 | - | 9700 | 10 |

### conf 8: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1157 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 56.2 | - | 6325 | 10 |
| fork | 1200 | 1.032 [1.023, 1.061] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 57.4 | - | 6555 | 10 |
| upstream-kad10 | 1174 | 1.001 [0.988, 1.041] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 57.5 | - | 6570 | 10 |

### conf 9: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1203 | - | 6000/6000 | 0 | 1 | 0.02% | nan | nan | nan | nan | 63.4 | - | 7285 | 10 |
| fork | 1260 | 1.055 [1.012, 1.076] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 66.7 | - | 7740 | 10 |
| upstream-kad10 | 1180 | 0.989 [0.953, 1.005] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 63.5 | - | 7075 | 10 |

### conf 10: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 295 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 56.2 | - | 9105 | 10 |
| fork | 314 | 1.063 [1.040, 1.077] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 57.6 | - | 9680 | 10 |
| upstream-kad10 | 304 | 1.017 [0.978, 1.060] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 57.3 | - | 9390 | 10 |

### conf 11: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 325 | - | 6000/6000 | 0 | 2 | 0.03% | nan | nan | nan | nan | 64.0 | - | 9865 | 10 |
| fork | 356 | 1.085 [0.554, 1.121] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 67.3 | - | 10865 | 10 |
| upstream-kad10 | 327 | 1.014 [0.516, 1.032] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 64.8 | - | 9980 | 10 |

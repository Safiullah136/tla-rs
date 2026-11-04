
### conf 0: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 885 | - | 6000/6000 | 0 | 0 | 0.00% | 1.4 | 1.4 | 2.0 | 2 | 29.0 | 16.7 | 3400 | 10 |
| fork | 892 | 1.011 [1.006, 1.023] | 6000/6000 | 0 | 0 | 0.00% | 1.4 | 1.4 | 2.0 | 2 | 29.0 | 16.7 | 3460 | 10 |
| upstream | 886 | 1.003 [0.995, 1.017] | 6000/6000 | 0 | 0 | 0.00% | 1.4 | 1.4 | 2.0 | 2 | 29.0 | 18.3 | 3350 | 10 |
| upstream-kad10 | 890 | 1.010 [1.000, 1.017] | 6000/6000 | 0 | 0 | 0.00% | 1.4 | 1.4 | 2.0 | 2 | 29.0 | 18.2 | 3420 | 10 |

### conf 1: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 850 | - | 6000/6000 | 0 | 0 | 0.00% | 1.4 | 1.3 | 2.0 | 3 | 29.0 | 17.0 | 3490 | 10 |
| fork | 862 | 1.017 [1.000, 1.030] | 6000/6000 | 0 | 0 | 0.00% | 1.4 | 1.4 | 2.0 | 3 | 29.0 | 17.0 | 3515 | 10 |
| upstream | 862 | 1.011 [1.005, 1.032] | 6000/6000 | 0 | 0 | 0.00% | 1.4 | 1.3 | 2.0 | 2 | 29.0 | 19.2 | 3570 | 10 |
| upstream-kad10 | 864 | 1.018 [1.003, 1.032] | 6000/6000 | 0 | 0 | 0.00% | 1.4 | 1.3 | 2.0 | 2 | 29.0 | 19.2 | 3575 | 10 |

### conf 2: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 226 | - | 6000/6000 | 0 | 0 | 0.00% | 2.8 | 2.8 | 4.4 | 6 | 29.0 | 16.8 | 5360 | 10 |
| fork | 230 | 1.015 [1.004, 1.023] | 6000/6000 | 0 | 0 | 0.00% | 2.8 | 2.8 | 4.4 | 6 | 29.0 | 16.6 | 5435 | 10 |
| upstream | 222 | 0.988 [0.975, 0.991] | 6000/6000 | 0 | 0 | 0.00% | 2.7 | 2.7 | 4.3 | 6 | 29.0 | 18.3 | 5435 | 10 |
| upstream-kad10 | 221 | 0.979 [0.966, 0.989] | 6000/6000 | 0 | 0 | 0.00% | 2.7 | 2.7 | 4.3 | 5 | 29.0 | 18.5 | 5420 | 10 |

### conf 3: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 215 | - | 6000/6000 | 0 | 0 | 0.00% | 2.6 | 2.6 | 4.1 | 5 | 29.0 | 16.9 | 5545 | 10 |
| fork | 218 | 1.016 [1.005, 1.028] | 6000/6000 | 0 | 0 | 0.00% | 2.7 | 2.6 | 4.1 | 6 | 29.0 | 17.0 | 5680 | 10 |
| upstream | 212 | 0.986 [0.980, 1.002] | 6000/6000 | 0 | 0 | 0.00% | 2.6 | 2.5 | 4.1 | 6 | 29.0 | 19.2 | 5570 | 10 |
| upstream-kad10 | 212 | 0.984 [0.975, 1.005] | 6000/6000 | 0 | 0 | 0.00% | 2.6 | 2.5 | 4.0 | 6 | 29.0 | 19.3 | 5580 | 10 |

### conf 4: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 1168 | - | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.8 | 2.6 | 3 | 56.2 | 43.0 | 6425 | 10 |
| fork | 1182 | 1.012 [1.001, 1.032] | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.8 | 2.7 | 4 | 56.2 | 42.9 | 6385 | 10 |
| upstream | 1142 | 0.981 [0.961, 0.992] | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.7 | 2.4 | 3 | 55.5 | 45.1 | 6310 | 10 |
| upstream-kad10 | 1139 | 0.983 [0.966, 1.000] | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.7 | 2.5 | 3 | 55.8 | 44.8 | 6255 | 10 |

### conf 5: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 1222 | - | 6000/6000 | 0 | 0 | 0.00% | 1.9 | 1.9 | 2.7 | 4 | 68.1 | 43.5 | 7640 | 10 |
| fork | 1244 | 1.012 [0.999, 1.045] | 6000/6000 | 0 | 0 | 0.00% | 1.9 | 1.9 | 2.7 | 3 | 67.7 | 43.7 | 7710 | 10 |
| upstream | 1182 | 0.962 [0.945, 1.004] | 6000/6000 | 0 | 1 | 0.02% | 3.5 | 1.8 | 2.7 | 10002 | 64.0 | 46.3 | 7230 | 10 |
| upstream-kad10 | 1177 | 0.966 [0.943, 0.976] | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.8 | 2.6 | 3 | 63.2 | 46.5 | 7070 | 10 |

### conf 6: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 304 | - | 6000/6000 | 0 | 0 | 0.00% | 3.8 | 3.7 | 6.0 | 7 | 55.9 | 43.0 | 9330 | 10 |
| fork | 302 | 1.009 [0.982, 1.029] | 6000/6000 | 0 | 0 | 0.00% | 3.8 | 3.7 | 6.1 | 8 | 55.8 | 42.4 | 9330 | 10 |
| upstream | 292 | 0.953 [0.941, 0.998] | 6000/6000 | 0 | 0 | 0.00% | 3.7 | 3.6 | 5.8 | 8 | 54.9 | 44.7 | 9000 | 10 |
| upstream-kad10 | 290 | 0.961 [0.945, 0.991] | 6000/6000 | 0 | 0 | 0.00% | 3.6 | 3.6 | 5.7 | 7 | 55.0 | 44.7 | 8935 | 10 |

### conf 7: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 346 | - | 6000/6000 | 0 | 0 | 0.00% | 4.3 | 4.3 | 6.7 | 11 | 67.9 | 43.5 | 10610 | 10 |
| fork | 350 | 1.003 [0.988, 1.030] | 6000/6000 | 0 | 0 | 0.00% | 4.4 | 4.3 | 6.8 | 10 | 67.2 | 43.8 | 10620 | 10 |
| upstream | 327 | 0.942 [0.911, 14.494] | 6000/6000 | 0 | 3 | 0.05% | 9.0 | 3.9 | 6.4 | 10055 | 64.5 | 46.4 | 9945 | 10 |
| upstream-kad10 | 318 | 0.919 [0.906, 0.935] | 6000/6000 | 0 | 0 | 0.00% | 4.0 | 3.9 | 6.2 | 9 | 63.2 | 46.4 | 9710 | 10 |

### conf 8: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 1179 | - | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.8 | 2.7 | 4 | 58.2 | 42.7 | 6595 | 10 |
| fork | 1186 | 1.003 [0.992, 1.025] | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.8 | 2.8 | 4 | 57.0 | 42.5 | 6610 | 10 |
| upstream | 1158 | 0.986 [0.966, 0.996] | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.8 | 2.6 | 4 | 57.7 | 43.6 | 6565 | 10 |
| upstream-kad10 | 1160 | 0.982 [0.968, 1.007] | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.8 | 2.7 | 4 | 57.9 | 43.6 | 6485 | 10 |

### conf 9: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 1213 | - | 6000/6000 | 0 | 0 | 0.00% | 1.9 | 1.8 | 2.6 | 3 | 67.7 | 43.2 | 7650 | 10 |
| fork | 1248 | 1.021 [1.016, 1.035] | 6000/6000 | 0 | 0 | 0.00% | 1.9 | 1.9 | 2.8 | 3 | 66.5 | 42.9 | 7650 | 10 |
| upstream | 1172 | 0.968 [0.957, 5.031] | 6000/6000 | 0 | 2 | 0.03% | 5.1 | 1.8 | 2.8 | 10002 | 61.0 | 46.0 | 7050 | 10 |
| upstream-kad10 | 1180 | 0.971 [0.951, 0.979] | 6000/6000 | 0 | 0 | 0.00% | 1.8 | 1.8 | 2.5 | 3 | 63.0 | 45.9 | 7035 | 10 |

### conf 10: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 303 | - | 6000/6000 | 0 | 0 | 0.00% | 3.8 | 3.7 | 6.3 | 9 | 57.5 | 42.5 | 9350 | 10 |
| fork | 305 | 1.004 [0.994, 1.019] | 6000/6000 | 0 | 0 | 0.00% | 3.8 | 3.7 | 6.3 | 8 | 57.1 | 42.8 | 9420 | 10 |
| upstream | 297 | 0.976 [0.952, 1.023] | 6000/6000 | 0 | 0 | 0.00% | 3.7 | 3.6 | 6.1 | 8 | 56.7 | 43.7 | 9175 | 10 |
| upstream-kad10 | 294 | 0.978 [0.954, 0.998] | 6000/6000 | 0 | 0 | 0.00% | 3.7 | 3.6 | 6.1 | 8 | 57.1 | 44.2 | 9070 | 10 |

### conf 11: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream-k10k17 [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-k10k17 | 346 | - | 6000/6000 | 0 | 0 | 0.00% | 4.3 | 4.3 | 6.8 | 9 | 68.3 | 43.1 | 10580 | 10 |
| fork | 350 | 1.010 [0.985, 1.046] | 6000/6000 | 0 | 0 | 0.00% | 4.4 | 4.3 | 6.8 | 10 | 67.6 | 43.1 | 10730 | 10 |
| upstream | 321 | 0.928 [0.897, 0.941] | 6000/6000 | 0 | 0 | 0.00% | 4.0 | 3.9 | 6.3 | 9 | 63.6 | 45.8 | 9840 | 10 |
| upstream-kad10 | 326 | 0.928 [0.900, 0.960] | 6000/6000 | 0 | 0 | 0.00% | 4.0 | 3.9 | 6.4 | 8 | 64.2 | 45.6 | 9975 | 10 |

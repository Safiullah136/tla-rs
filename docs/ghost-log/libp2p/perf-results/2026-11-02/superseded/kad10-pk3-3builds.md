
### conf 0: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 886 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3385 | 10 |
| fork | 901 | 1.016 [1.005, 1.033] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3490 | 10 |
| upstream-kad10 | 884 | 0.993 [0.981, 1.028] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3330 | 10 |

### conf 1: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 870 | - | 6000/6000 | 0 | 1 | 0.02% | nan | nan | nan | nan | 29.0 | - | 3555 | 10 |
| fork | 864 | 0.999 [0.977, 1.009] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3475 | 10 |
| upstream-kad10 | 859 | 0.992 [0.983, 1.009] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 3505 | 10 |

### conf 2: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 222 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5405 | 10 |
| fork | 231 | 1.039 [1.033, 1.053] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5470 | 10 |
| upstream-kad10 | 223 | 1.005 [0.994, 1.024] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5445 | 10 |

### conf 3: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 213 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5585 | 10 |
| fork | 220 | 1.031 [1.020, 1.041] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5690 | 10 |
| upstream-kad10 | 215 | 1.005 [0.991, 1.011] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 29.0 | - | 5620 | 10 |

### conf 4: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1157 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 55.4 | - | 6345 | 10 |
| fork | 1199 | 1.043 [1.026, 1.061] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 56.3 | - | 6540 | 10 |
| upstream-kad10 | 1144 | 0.991 [0.974, 1.003] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 54.8 | - | 6165 | 10 |

### conf 5: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1172 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 62.4 | - | 6935 | 10 |
| fork | 1250 | 1.066 [1.053, 1.079] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 66.5 | - | 7610 | 10 |
| upstream-kad10 | 1167 | 0.994 [0.982, 1.006] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 62.0 | - | 6880 | 10 |

### conf 6: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 291 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 54.9 | - | 8985 | 10 |
| fork | 306 | 1.050 [1.023, 1.077] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 55.9 | - | 9410 | 10 |
| upstream-kad10 | 292 | 0.997 [0.984, 1.034] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 55.4 | - | 8940 | 10 |

### conf 7: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 326 | - | 6000/6000 | 0 | 1 | 0.02% | nan | nan | nan | nan | 63.9 | - | 9925 | 10 |
| fork | 357 | 1.092 [1.075, 1.101] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 68.6 | - | 10905 | 10 |
| upstream-kad10 | 317 | 0.963 [0.950, 1.017] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 63.6 | - | 9675 | 10 |

### conf 8: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1163 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 58.5 | - | 6475 | 10 |
| fork | 1214 | 1.038 [1.005, 1.054] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 58.3 | - | 6745 | 10 |
| upstream-kad10 | 1164 | 0.991 [0.955, 1.020] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 57.6 | - | 6455 | 10 |

### conf 9: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1185 | - | 6000/6000 | 0 | 1 | 0.02% | nan | nan | nan | nan | 62.4 | - | 6995 | 10 |
| fork | 1247 | 1.055 [1.048, 1.070] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 66.7 | - | 7795 | 10 |
| upstream-kad10 | 1180 | 0.997 [0.986, 1.007] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 63.4 | - | 7165 | 10 |

### conf 10: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 304 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 57.8 | - | 9365 | 10 |
| fork | 309 | 1.032 [0.974, 1.051] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 56.8 | - | 9460 | 10 |
| upstream-kad10 | 301 | 0.994 [0.942, 1.010] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 56.9 | - | 9265 | 10 |

### conf 11: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3 WARMUP_MS=3000

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 322 | - | 6000/6000 | 0 | 1 | 0.02% | nan | nan | nan | nan | 63.8 | - | 9845 | 10 |
| fork | 354 | 1.095 [1.073, 1.108] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 67.6 | - | 10770 | 10 |
| upstream-kad10 | 325 | 0.998 [0.966, 1.033] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 64.3 | - | 9935 | 10 |

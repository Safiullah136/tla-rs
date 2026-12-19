
### conf 0: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 921 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 27.9 | - | 4325 | 10 |
| fork | 941 | 1.021 [1.013, 1.039] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 28.0 | - | 4510 | 10 |
| upstream-kad10 | 923 | 1.002 [0.987, 1.026] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 27.9 | - | 4390 | 10 |

### conf 1: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 966 | - | 6000/6000 | 0 | 5 | 0.08% | nan | nan | nan | nan | 28.1 | - | 4520 | 10 |
| fork | 942 | 0.972 [0.085, 1.006] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 27.9 | - | 4540 | 10 |
| upstream-kad10 | 930 | 0.976 [0.084, 0.987] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 27.9 | - | 4415 | 10 |

### conf 2: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 231 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 28.2 | - | 4935 | 10 |
| fork | 236 | 1.028 [1.006, 1.034] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 28.4 | - | 5180 | 10 |
| upstream-kad10 | 230 | 0.999 [0.986, 1.019] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 28.3 | - | 4975 | 10 |

### conf 3: MODE=net TOPO=ring NODES=30 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 10536 | - | 6000/6000 | 0 | 10 | 0.17% | nan | nan | nan | nan | 27.6 | - | 5910 | 10 |
| fork | 238 | 0.023 [0.023, 1.001] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 27.9 | - | 5025 | 10 |
| upstream-kad10 | 231 | 0.022 [0.022, 0.980] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 27.8 | - | 4885 | 10 |

### conf 4: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1561 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 60.5 | - | 18135 | 10 |
| fork | 1578 | 1.004 [0.973, 1.037] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 59.1 | - | 18145 | 10 |
| upstream-kad10 | 1558 | 0.996 [0.966, 1.016] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 60.0 | - | 17845 | 10 |

### conf 5: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 11987 | - | 6000/6000 | 0 | 14 | 0.23% | nan | nan | nan | nan | 61.0 | - | 31370 | 10 |
| fork | 1813 | 0.152 [0.083, 0.154] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 72.9 | - | 23390 | 10 |
| upstream-kad10 | 1730 | 0.145 [0.079, 0.147] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 73.0 | - | 21830 | 10 |

### conf 6: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 354 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 62.0 | - | 10640 | 10 |
| fork | 361 | 1.028 [0.997, 1.039] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 61.8 | - | 10780 | 10 |
| upstream-kad10 | 352 | 0.997 [0.973, 1.029] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 62.3 | - | 10580 | 10 |

### conf 7: MODE=net TOPO=ring NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 10923 | - | 6000/6000 | 0 | 55 | 0.92% | nan | nan | nan | nan | 72.6 | - | 25655 | 10 |
| fork | 406 | 0.037 [0.036, 0.038] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 72.1 | - | 12045 | 10 |
| upstream-kad10 | 392 | 0.036 [0.035, 0.036] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 71.5 | - | 11720 | 10 |

### conf 8: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 1551 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 58.5 | - | 17870 | 10 |
| fork | 1564 | 1.019 [0.995, 1.040] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 58.1 | - | 17950 | 10 |
| upstream-kad10 | 1539 | 1.000 [0.975, 1.025] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 58.4 | - | 17740 | 10 |

### conf 9: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=1 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 12417 | - | 6000/6000 | 0 | 8 | 0.13% | nan | nan | nan | nan | 60.3 | - | 32105 | 10 |
| fork | 1808 | 0.147 [0.145, 0.584] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 76.8 | - | 23545 | 10 |
| upstream-kad10 | 1740 | 0.143 [0.138, 0.577] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 76.5 | - | 22490 | 10 |

### conf 10: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=0 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 326 | - | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 59.0 | - | 9995 | 10 |
| fork | 341 | 1.047 [1.018, 1.069] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 59.6 | - | 10330 | 10 |
| upstream-kad10 | 325 | 0.998 [0.973, 1.018] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 58.5 | - | 9915 | 10 |

### conf 11: MODE=net TOPO=random DEGREE=5 NODES=100 OPS=600 CONCURRENCY=8 DISJOINT=1 ALPHA=3

| build | median total ms | ratio to upstream [95%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream | 10945 | - | 5400/5400 | 0 | 18 | 0.33% | nan | nan | nan | nan | 78.1 | - | 26820 | 9 |
| fork | 421 | 0.038 [0.038, 0.039] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 77.7 | - | 12735 | 10 |
| upstream-kad10 | 404 | 0.037 [0.037, 0.038] | 6000/6000 | 0 | 0 | 0.00% | nan | nan | nan | nan | 77.4 | - | 12300 | 10 |

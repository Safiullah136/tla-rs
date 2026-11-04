
### conf 0: MODE=micro WORKLOAD=add_addresses N=5000

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 2.79 | - | 0 | 10 |
| fork | 2.83 | 1.025 [1.004, 1.055] | 0 | 10 |
| upstream-kad10 | 2.85 | 1.012 [0.997, 1.035] | 0 | 10 |

### conf 1: MODE=micro WORKLOAD=add_addresses N=20000

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 10.04 | - | 10 | 10 |
| fork | 10.12 | 1.009 [0.999, 1.022] | 10 | 10 |
| upstream-kad10 | 10.06 | 1.009 [0.994, 1.016] | 10 | 10 |

### conf 2: MODE=micro WORKLOAD=add_addresses N=100000

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 46.81 | - | 50 | 10 |
| fork | 47.39 | 1.007 [1.005, 1.014] | 50 | 10 |
| upstream-kad10 | 47.31 | 1.008 [1.005, 1.030] | 50 | 10 |

### conf 3: MODE=micro WORKLOAD=queries N=100 Q=500 DISJOINT=0

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 30.17 | - | 20 | 10 |
| fork | 27.99 | 0.931 [0.896, 0.954] | 20 | 10 |
| upstream-kad10 | 30.15 | 0.995 [0.972, 1.020] | 20 | 10 |

### conf 4: MODE=micro WORKLOAD=queries N=100 Q=500 DISJOINT=1

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 45.86 | - | 40 | 10 |
| fork | 45.04 | 0.979 [0.963, 0.990] | 40 | 10 |
| upstream-kad10 | 46.11 | 0.998 [0.981, 1.015] | 40 | 10 |

### conf 5: MODE=micro WORKLOAD=queries N=100 Q=2000 DISJOINT=0

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 210.40 | - | 210 | 10 |
| fork | 213.53 | 1.010 [0.997, 1.025] | 210 | 10 |
| upstream-kad10 | 209.65 | 1.002 [0.985, 1.010] | 200 | 10 |

### conf 6: MODE=micro WORKLOAD=queries N=100 Q=2000 DISJOINT=1

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 639.11 | - | 630 | 10 |
| fork | 829.60 | 1.301 [1.288, 1.309] | 830 | 10 |
| upstream-kad10 | 638.19 | 0.998 [0.985, 1.001] | 630 | 10 |

### conf 7: MODE=micro WORKLOAD=queries N=1000 Q=500 DISJOINT=0

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 36.57 | - | 30 | 10 |
| fork | 35.20 | 0.955 [0.935, 0.975] | 30 | 10 |
| upstream-kad10 | 36.74 | 0.998 [0.978, 1.030] | 30 | 10 |

### conf 8: MODE=micro WORKLOAD=queries N=1000 Q=500 DISJOINT=1

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 52.19 | - | 50 | 10 |
| fork | 51.70 | 0.990 [0.962, 1.002] | 50 | 10 |
| upstream-kad10 | 52.89 | 1.006 [0.993, 1.021] | 50 | 10 |

### conf 9: MODE=micro WORKLOAD=queries N=1000 Q=2000 DISJOINT=0

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 234.60 | - | 230 | 10 |
| fork | 239.20 | 1.013 [1.002, 1.020] | 230 | 10 |
| upstream-kad10 | 232.93 | 0.998 [0.985, 1.007] | 230 | 10 |

### conf 10: MODE=micro WORKLOAD=queries N=1000 Q=2000 DISJOINT=1

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 666.70 | - | 660 | 10 |
| fork | 847.52 | 1.270 [1.245, 1.285] | 845 | 10 |
| upstream-kad10 | 661.39 | 0.992 [0.968, 0.999] | 660 | 10 |

### conf 11: MODE=micro WORKLOAD=store N=10000

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 8.84 | - | 0 | 10 |
| fork | 8.79 | 0.997 [0.968, 1.043] | 0 | 10 |
| upstream-kad10 | 9.17 | 1.030 [0.968, 1.079] | 0 | 10 |

### conf 12: MODE=micro WORKLOAD=store N=100000

| build | median ms | ratio to upstream [95%] | CPU ms | reps |
|---|---:|---|---:|---:|
| upstream | 96.79 | - | 100 | 10 |
| fork | 93.25 | 0.963 [0.957, 0.976] | 95 | 10 |
| upstream-kad10 | 96.10 | 0.997 [0.982, 1.021] | 100 | 10 |

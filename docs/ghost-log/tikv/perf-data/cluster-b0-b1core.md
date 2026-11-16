
### SB, transactions/s (higher is better)

| configuration | b0 | b1core | b1core / b0 [95% CI] | reps |
|---|---:|---:|---|---:|
| oltp_point_select threads=16 | 1.689e+04 | 1.65e+04 | 1.008 [0.941, 1.033] | 3 |
| oltp_point_select threads=64 | 1.292e+05 | 1.283e+05 | 0.994 [0.993, 1.002] | 3 |
| oltp_point_select threads=256 | 2.5e+05 | 2.595e+05 | 1.038 [0.928, 1.077] | 3 |
| oltp_read_write threads=16 | 799.9 | 799.1 | 0.999 [0.874, 1.099] | 3 |
| oltp_read_write threads=64 | 3449 | 3441 | 0.998 [0.900, 1.081] | 3 |
| oltp_read_write threads=256 | 5044 | 5074 | 1.021 [0.977, 1.023] | 3 |
| oltp_update_index threads=16 | 7454 | 7564 | 1.002 [0.996, 1.028] | 3 |
| oltp_update_index threads=64 | 1.989e+04 | 2.038e+04 | **1.029 [1.010, 1.039]** | 3 |
| oltp_update_index threads=256 | 3.548e+04 | 3.57e+04 | 1.030 [0.978, 1.111] | 3 |

Pooled, b1core / b0: oltp_point_select 1.002 [0.941, 1.038] (n=9); all SB configurations 1.008 [0.996, 1.029] (n=27); oltp_read_write 0.999 [0.900, 1.081] (n=9); oltp_update_index 1.028 [0.996, 1.039] (n=9).

### SB, p99 ms (lower is better)

| configuration | b0 | b1core | b1core / b0 [95% CI] | reps |
|---|---:|---:|---|---:|
| oltp_point_select threads=16 | 1.7 | 1.7 | 1.000 [0.950, 1.018] | 3 |
| oltp_point_select threads=64 | 0.87 | 0.89 | 1.000 [0.918, 1.060] | 3 |
| oltp_point_select threads=256 | 3.68 | 3.55 | 0.932 [0.913, 1.074] | 3 |
| oltp_read_write threads=16 | 23.95 | 23.95 | 1.000 [0.914, 1.114] | 3 |
| oltp_read_write threads=64 | 26.68 | 27.17 | 1.018 [0.965, 1.056] | 3 |
| oltp_read_write threads=256 | 92.42 | 89.16 | 0.965 [0.965, 1.000] | 3 |
| oltp_update_index threads=16 | 3.13 | 3.07 | 0.984 [0.962, 1.000] | 3 |
| oltp_update_index threads=64 | 5 | 5 | 1.018 [0.982, 1.018] | 3 |
| oltp_update_index threads=256 | 14.73 | 14.46 | 0.947 [0.913, 1.094] | 3 |

Pooled, b1core / b0: oltp_point_select 1.000 [0.918, 1.060] (n=9); all SB configurations 1.000 [0.965, 1.018] (n=27); oltp_read_write 1.000 [0.965, 1.056] (n=9); oltp_update_index 0.984 [0.947, 1.018] (n=9).

### SB, ignored errors (lower is better)

| configuration | b0 | b1core | reps |
|---|---:|---:|---:|
| oltp_point_select threads=16 | 0 | 0 | 3 |
| oltp_point_select threads=64 | 0 | 0 | 3 |
| oltp_point_select threads=256 | 0 | 0 | 3 |
| oltp_read_write threads=16 | 0 | 0 | 3 |
| oltp_read_write threads=64 | 0 | 0 | 3 |
| oltp_read_write threads=256 | 0 | 0 | 3 |
| oltp_update_index threads=16 | 0 | 0 | 3 |
| oltp_update_index threads=64 | 0 | 0 | 3 |
| oltp_update_index threads=256 | 0 | 0 | 3 |

### YCSB, ops/s (higher is better)

| configuration | b0 | b1core | b1core / b0 [95% CI] | reps |
|---|---:|---:|---|---:|
| workloada threads=16 | 8850 | 8370 | 0.946 [0.889, 1.042] | 3 |
| workloada threads=64 | 3.598e+04 | 3.581e+04 | 0.997 [0.925, 1.034] | 3 |
| workloada threads=256 | 8.871e+04 | 8.656e+04 | 1.004 [0.926, 1.021] | 3 |
| workloadb threads=16 | 1.353e+04 | 1.294e+04 | *0.956 [0.908, 0.971]* | 3 |
| workloadb threads=64 | 5.875e+04 | 5.692e+04 | *0.992 [0.968, 0.997]* | 3 |
| workloadb threads=256 | 1.848e+05 | 1.836e+05 | 1.001 [0.976, 1.014] | 3 |
| workloadc threads=16 | 1.452e+04 | 1.326e+04 | 0.989 [0.862, 1.022] | 3 |
| workloadc threads=64 | 6.4e+04 | 6.129e+04 | 0.979 [0.934, 1.020] | 3 |
| workloadc threads=256 | 2.145e+05 | 2.017e+05 | 0.966 [0.928, 1.013] | 3 |
| workloadf threads=16 | 9724 | 9188 | 1.008 [0.895, 1.034] | 3 |
| workloadf threads=64 | 4.1e+04 | 4.042e+04 | 0.991 [0.968, 1.015] | 3 |
| workloadf threads=256 | 1.144e+05 | 1.135e+05 | *0.992 [0.959, 0.996]* | 3 |

Pooled, b1core / b0: workloada 0.997 [0.925, 1.034] (n=9); all YCSB configurations *0.990 [0.968, 0.999]* (n=36); workloadb 0.976 [0.956, 1.001] (n=9); workloadc 0.979 [0.928, 1.020] (n=9); workloadf 0.992 [0.959, 1.015] (n=9).

### YCSB, p99 us (lower is better)

| configuration | b0 | b1core | b1core / b0 [95% CI] | reps |
|---|---:|---:|---|---:|
| workloada threads=16 | 3589 | 3765 | 1.051 [0.961, 1.096] | 3 |
| workloada threads=64 | 4219 | 4331 | *1.015 [1.007, 1.027]* | 3 |
| workloada threads=256 | 8783 | 9191 | *1.041 [1.029, 1.046]* | 3 |
| workloadb threads=16 | 2995 | 3115 | *1.040 [1.019, 1.077]* | 3 |
| workloadb threads=64 | 2985 | 3125 | *1.017 [1.006, 1.047]* | 3 |
| workloadb threads=256 | 5707 | 5803 | 0.995 [0.959, 1.025] | 3 |
| workloadc threads=16 | 1929 | 2073 | 0.991 [0.983, 1.166] | 3 |
| workloadc threads=64 | 2203 | 2387 | 0.997 [0.989, 1.130] | 3 |
| workloadc threads=256 | 4991 | 5523 | 1.030 [0.982, 1.107] | 3 |
| workloadf threads=16 | 3519 | 3735 | 0.995 [0.990, 1.130] | 3 |
| workloadf threads=64 | 3795 | 3901 | 1.010 [0.987, 1.073] | 3 |
| workloadf threads=256 | 7991 | 8207 | 1.004 [0.998, 1.063] | 3 |

Pooled, b1core / b0: workloada *1.029 [1.007, 1.051]* (n=9); all YCSB configurations *1.018 [1.003, 1.040]* (n=36); workloadb 1.019 [0.995, 1.047] (n=9); workloadc 0.997 [0.983, 1.130] (n=9); workloadf 1.004 [0.990, 1.073] (n=9).

### YCSB, failed ops (lower is better)

| configuration | b0 | b1core | reps |
|---|---:|---:|---:|
| workloada threads=16 | 16 | 16 | 3 |
| workloada threads=64 | 69 | 70 | 3 |
| workloada threads=256 | 298 | 294 | 3 |
| workloadb threads=16 | 16 | 16 | 3 |
| workloadb threads=64 | 64 | 64 | 3 |
| workloadb threads=256 | 253 | 256 | 3 |
| workloadc threads=16 | 16 | 16 | 3 |
| workloadc threads=64 | 64 | 62 | 3 |
| workloadc threads=256 | 244 | 255 | 3 |
| workloadf threads=16 | 16 | 16 | 3 |
| workloadf threads=64 | 65 | 65 | 3 |
| workloadf threads=256 | 278 | 284 | 3 |

Medians over the repetitions; ratios are build / b0 paired by repetition; ** marks a difference in the build's favour, * in b0's (the interval excludes 1); unmarked: no difference. go-ycsb's failed operations include about one per thread cancelled when the run is stopped (SIGINT at 60 s).

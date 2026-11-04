
### SB, transactions/s (higher is better)

| configuration | b0 | b1 | b3 | b1 / b0 [95% CI] | b3 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| oltp_point_select threads=16 | 1.715e+04 | 1.683e+04 | 1.688e+04 | 0.985 [0.981, 1.009] | 0.990 [0.984, 1.012] | 3 |
| oltp_point_select threads=64 | 1.3e+05 | 1.286e+05 | 1.299e+05 | 0.989 [0.984, 1.052] | 0.993 [0.991, 1.130] | 3 |
| oltp_point_select threads=256 | 2.564e+05 | 2.524e+05 | 2.52e+05 | 0.988 [0.978, 1.036] | 1.007 [0.983, 1.125] | 3 |
| oltp_read_write threads=16 | 801.1 | 835 | 750.5 | 1.033 [0.923, 1.081] | 0.972 [0.917, 1.008] | 3 |
| oltp_read_write threads=64 | 3417 | 3533 | 3244 | 1.015 [0.924, 1.034] | 0.926 [0.913, 1.098] | 3 |
| oltp_read_write threads=256 | 4844 | 5002 | 5006 | 1.033 [0.972, 1.217] | 1.051 [0.972, 1.290] | 3 |
| oltp_update_index threads=16 | 7486 | 7542 | 7598 | 1.006 [0.991, 1.042] | **1.016 [1.014, 1.036]** | 3 |
| oltp_update_index threads=64 | 1.975e+04 | 1.989e+04 | 1.957e+04 | 1.038 [0.982, 1.057] | 1.025 [0.927, 1.049] | 3 |
| oltp_update_index threads=256 | 3.552e+04 | 3.658e+04 | 3.501e+04 | 1.049 [0.991, 1.149] | 0.985 [0.933, 1.214] | 3 |

Pooled, b1 / b0: oltp_point_select 0.988 [0.981, 1.036] (n=9); all SB configurations 1.009 [0.988, 1.036] (n=27); oltp_read_write 1.033 [0.924, 1.081] (n=9); oltp_update_index 1.038 [0.991, 1.057] (n=9).

Pooled, b3 / b0: oltp_point_select 0.993 [0.984, 1.125] (n=9); all SB configurations 1.007 [0.984, 1.025] (n=27); oltp_read_write 0.972 [0.917, 1.098] (n=9); oltp_update_index 1.016 [0.933, 1.049] (n=9).

### SB, p99 ms (lower is better)

| configuration | b0 | b1 | b3 | b1 / b0 [95% CI] | b3 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| oltp_point_select threads=16 | 1.67 | 1.67 | 1.67 | 1.000 [0.982, 1.018] | 1.000 [0.982, 1.018] | 3 |
| oltp_point_select threads=64 | 0.83 | 0.84 | 0.83 | 1.012 [0.880, 1.025] | 1.000 [0.769, 1.000] | 3 |
| oltp_point_select threads=256 | 3.55 | 3.55 | 3.62 | 1.035 [1.000, 1.037] | 0.980 [0.913, 1.020] | 3 |
| oltp_read_write threads=16 | 24.38 | 23.1 | 25.74 | 0.947 [0.914, 1.075] | 1.018 [0.982, 1.056] | 3 |
| oltp_read_write threads=64 | 26.2 | 25.74 | 26.68 | 0.982 [0.965, 1.000] | 1.037 [0.866, 1.056] | 3 |
| oltp_read_write threads=256 | 92.42 | 90.78 | 92.42 | 0.982 [0.820, 1.018] | 1.000 [0.820, 1.037] | 3 |
| oltp_update_index threads=16 | 3.13 | 3.13 | 3.07 | 1.000 [0.948, 1.019] | **0.981 [0.948, 0.981]** | 3 |
| oltp_update_index threads=64 | 4.82 | 4.65 | 4.82 | 0.965 [0.851, 1.036] | 0.983 [0.791, 1.094] | 3 |
| oltp_update_index threads=256 | 14.46 | 13.95 | 14.46 | 0.965 [0.914, 1.036] | 1.000 [0.820, 1.114] | 3 |

Pooled, b1 / b0: oltp_point_select 1.012 [0.982, 1.035] (n=9); all SB configurations 1.000 [0.965, 1.018] (n=27); oltp_read_write 0.982 [0.914, 1.018] (n=9); oltp_update_index 0.965 [0.914, 1.036] (n=9).

Pooled, b3 / b0: oltp_point_select 1.000 [0.913, 1.018] (n=9); all SB configurations 1.000 [0.981, 1.018] (n=27); oltp_read_write 1.018 [0.866, 1.056] (n=9); oltp_update_index 0.981 [0.820, 1.094] (n=9).

### SB, ignored errors (lower is better)

| configuration | b0 | b1 | b3 | reps |
|---|---:|---:|---:|---:|
| oltp_point_select threads=16 | 0 | 0 | 0 | 3 |
| oltp_point_select threads=64 | 0 | 0 | 0 | 3 |
| oltp_point_select threads=256 | 0 | 0 | 0 | 3 |
| oltp_read_write threads=16 | 0 | 0 | 0 | 3 |
| oltp_read_write threads=64 | 0 | 0 | 0 | 3 |
| oltp_read_write threads=256 | 0 | 0 | 0 | 3 |
| oltp_update_index threads=16 | 0 | 0 | 0 | 3 |
| oltp_update_index threads=64 | 0 | 0 | 0 | 3 |
| oltp_update_index threads=256 | 0 | 0 | 0 | 3 |

### SB, TiKV CPU us per operation (lower is better)

| configuration | b0 | b1 | b3 | b1 / b0 [95% CI] | b3 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| oltp_point_select threads=16 | 242.2 | 276.7 | 267.9 | 1.143 [0.803, 1.151] | 1.106 [0.738, 1.221] | 3 |
| oltp_point_select threads=64 | 110.4 | 113 | 110 | 1.024 [0.972, 1.042] | 0.997 [0.957, 1.074] | 3 |
| oltp_point_select threads=256 | 78.25 | 73.11 | 79.51 | 0.936 [0.846, 1.088] | *1.012 [1.012, 1.018]* | 3 |
| oltp_read_write threads=16 | 1.433e+04 | 1.023e+04 | 1.565e+04 | 0.714 [0.637, 1.399] | *1.092 [1.013, 1.266]* | 3 |
| oltp_read_write threads=64 | 9421 | 8874 | 1.081e+04 | 0.942 [0.895, 1.324] | *1.148 [1.139, 1.157]* | 3 |
| oltp_read_write threads=256 | 8269 | 8302 | 8131 | 1.038 [0.980, 1.048] | 0.973 [0.960, 1.044] | 3 |
| oltp_update_index threads=16 | 2693 | 2759 | 2627 | *1.043 [1.024, 1.088]* | 0.975 [0.952, 1.137] | 3 |
| oltp_update_index threads=64 | 1543 | 1611 | 1630 | *1.044 [1.029, 1.109]* | *1.097 [1.041, 1.122]* | 3 |
| oltp_update_index threads=256 | 1058 | 1071 | 1132 | 1.013 [0.986, 1.129] | *1.070 [1.062, 1.081]* | 3 |

Pooled, b1 / b0: oltp_point_select 1.024 [0.846, 1.143] (n=9); all SB configurations 1.029 [0.980, 1.048] (n=27); oltp_read_write 0.980 [0.714, 1.324] (n=9); oltp_update_index *1.043 [1.013, 1.109]* (n=9).

Pooled, b3 / b0: oltp_point_select 1.012 [0.957, 1.106] (n=9); all SB configurations *1.062 [1.012, 1.097]* (n=27); oltp_read_write 1.092 [0.973, 1.157] (n=9); oltp_update_index 1.070 [0.975, 1.122] (n=9).

### YCSB, ops/s (higher is better)

| configuration | b0 | b1 | b3 | b1 / b0 [95% CI] | b3 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| workloada threads=16 | 9094 | 8929 | 8626 | 1.013 [0.978, 1.015] | *0.962 [0.944, 0.981]* | 3 |
| workloada threads=64 | 3.594e+04 | 3.527e+04 | 3.583e+04 | 0.981 [0.980, 1.044] | 0.997 [0.975, 1.044] | 3 |
| workloada threads=256 | 9.568e+04 | 8.428e+04 | 8.384e+04 | *0.902 [0.881, 0.954]* | *0.973 [0.876, 0.990]* | 3 |
| workloadb threads=16 | 1.418e+04 | 1.417e+04 | 1.379e+04 | 0.999 [0.930, 1.075] | *0.973 [0.918, 0.982]* | 3 |
| workloadb threads=64 | 5.814e+04 | 5.743e+04 | 6.04e+04 | *0.988 [0.984, 0.992]* | 1.040 [0.967, 1.048] | 3 |
| workloadb threads=256 | 1.912e+05 | 1.864e+05 | 1.847e+05 | 0.992 [0.975, 1.068] | 0.997 [0.966, 1.052] | 3 |
| workloadc threads=16 | 1.479e+04 | 1.46e+04 | 1.473e+04 | 1.014 [0.965, 1.034] | 1.007 [0.996, 1.032] | 3 |
| workloadc threads=64 | 6.317e+04 | 6.378e+04 | 6.329e+04 | 1.001 [0.998, 1.073] | **1.024 [1.001, 1.041]** | 3 |
| workloadc threads=256 | 2.109e+05 | 2.137e+05 | 2.14e+05 | **1.025 [1.013, 1.027]** | **1.015 [1.004, 1.043]** | 3 |
| workloadf threads=16 | 1e+04 | 1.006e+04 | 1.026e+04 | **1.012 [1.003, 1.013]** | **1.023 [1.001, 1.066]** | 3 |
| workloadf threads=64 | 4.106e+04 | 4.131e+04 | 4.115e+04 | **1.007 [1.005, 1.009]** | 0.997 [0.996, 1.006] | 3 |
| workloadf threads=256 | 1.137e+05 | 1.134e+05 | 1.136e+05 | 0.999 [0.997, 1.074] | 0.999 [0.996, 1.059] | 3 |

Pooled, b1 / b0: workloada 0.980 [0.902, 1.015] (n=9); all YCSB configurations 1.002 [0.992, 1.013] (n=36); workloadb 0.992 [0.975, 1.068] (n=9); workloadc 1.014 [0.998, 1.034] (n=9); workloadf 1.007 [0.999, 1.013] (n=9).

Pooled, b3 / b0: workloada *0.975 [0.944, 0.997]* (n=9); all YCSB configurations 0.998 [0.993, 1.009] (n=36); workloadb 0.982 [0.966, 1.048] (n=9); workloadc **1.015 [1.001, 1.041]** (n=9); workloadf 1.001 [0.996, 1.059] (n=9).

### YCSB, p99 us (lower is better)

| configuration | b0 | b1 | b3 | b1 / b0 [95% CI] | b3 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| workloada threads=16 | 3435 | 3423 | 3543 | 0.973 [0.971, 1.015] | *1.015 [1.003, 1.050]* | 3 |
| workloada threads=64 | 3887 | 3973 | 3985 | 1.019 [0.954, 1.022] | 1.015 [0.944, 1.035] | 3 |
| workloada threads=256 | 8171 | 9535 | 9247 | *1.116 [1.048, 1.167]* | *1.046 [1.015, 1.150]* | 3 |
| workloadb threads=16 | 2873 | 2861 | 2929 | 0.996 [0.931, 1.050] | *1.019 [1.018, 1.073]* | 3 |
| workloadb threads=64 | 2923 | 2949 | 2893 | *1.006 [1.003, 1.010]* | 0.987 [0.964, 1.031] | 3 |
| workloadb threads=256 | 5203 | 5423 | 5491 | *1.022 [1.002, 1.046]* | 1.055 [0.984, 1.080] | 3 |
| workloadc threads=16 | 1808 | 1812 | 1811 | 0.989 [0.975, 1.020] | 0.986 [0.973, 1.005] | 3 |
| workloadc threads=64 | 2139 | 2129 | 2107 | 0.997 [0.993, 1.001] | **0.992 [0.984, 0.999]** | 3 |
| workloadc threads=256 | 5043 | 4835 | 4799 | 0.994 [0.925, 1.040] | 0.987 [0.944, 1.033] | 3 |
| workloadf threads=16 | 3433 | 3377 | 3383 | **0.988 [0.984, 0.996]** | **0.992 [0.952, 0.998]** | 3 |
| workloadf threads=64 | 3715 | 3687 | 3711 | **0.990 [0.989, 0.998]** | 1.005 [0.979, 1.007] | 3 |
| workloadf threads=256 | 7875 | 7735 | 7915 | 0.988 [0.982, 1.015] | 0.998 [0.984, 1.009] | 3 |

Pooled, b1 / b0: workloada 1.019 [0.971, 1.116] (n=9); all YCSB configurations 0.998 [0.990, 1.010] (n=36); workloadb 1.006 [0.996, 1.046] (n=9); workloadc 0.994 [0.975, 1.020] (n=9); workloadf **0.989 [0.984, 0.998]** (n=9).

Pooled, b3 / b0: workloada *1.015 [1.003, 1.050]* (n=9); all YCSB configurations 1.004 [0.992, 1.015] (n=36); workloadb 1.019 [0.984, 1.073] (n=9); workloadc 0.987 [0.973, 1.005] (n=9); workloadf 0.998 [0.979, 1.007] (n=9).

### YCSB, failed ops (lower is better)

| configuration | b0 | b1 | b3 | reps |
|---|---:|---:|---:|---:|
| workloada threads=16 | 16 | 16 | 16 | 3 |
| workloada threads=64 | 67 | 70 | 67 | 3 |
| workloada threads=256 | 284 | 290 | 282 | 3 |
| workloadb threads=16 | 16 | 16 | 16 | 3 |
| workloadb threads=64 | 64 | 64 | 64 | 3 |
| workloadb threads=256 | 258 | 252 | 254 | 3 |
| workloadc threads=16 | 16 | 16 | 16 | 3 |
| workloadc threads=64 | 64 | 64 | 63 | 3 |
| workloadc threads=256 | 248 | 253 | 240 | 3 |
| workloadf threads=16 | 16 | 16 | 16 | 3 |
| workloadf threads=64 | 65 | 65 | 67 | 3 |
| workloadf threads=256 | 273 | 287 | 273 | 3 |

### YCSB, TiKV CPU us per operation (lower is better)

| configuration | b0 | b1 | b3 | b1 / b0 [95% CI] | b3 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| workloada threads=16 | 694.4 | 730.1 | 704.3 | *1.052 [1.003, 1.243]* | *1.011 [1.010, 1.254]* | 3 |
| workloada threads=64 | 490.2 | 509.1 | 488.8 | 1.039 [0.959, 1.054] | 0.997 [0.990, 1.019] | 3 |
| workloada threads=256 | 344.9 | 355.7 | 334.8 | *1.032 [1.021, 1.037]* | 1.052 [0.960, 1.057] | 3 |
| workloadb threads=16 | 287.6 | 398.2 | 253.5 | 1.549 [0.750, 1.638] | 0.871 [0.784, 1.268] | 3 |
| workloadb threads=64 | 220.6 | 227 | 211.3 | *1.022 [1.011, 1.160]* | 1.002 [0.936, 1.142] | 3 |
| workloadb threads=256 | 166.1 | 174.7 | 164.7 | 1.036 [0.996, 1.200] | 0.990 [0.939, 1.128] | 3 |
| workloadc threads=16 | 227.2 | 271.3 | 231.5 | *1.207 [1.194, 1.885]* | 0.975 [0.885, 1.610] | 3 |
| workloadc threads=64 | 175.6 | 165.8 | 172.3 | 0.882 [0.863, 1.413] | 0.992 [0.973, 1.366] | 3 |
| workloadc threads=256 | 125.4 | 118.5 | 123.2 | 0.938 [0.917, 1.255] | 0.994 [0.983, 1.206] | 3 |
| workloadf threads=16 | 681.2 | 705 | 740.6 | 1.006 [0.981, 1.286] | *1.087 [1.031, 1.311]* | 3 |
| workloadf threads=64 | 445.8 | 445.6 | 453.7 | 0.995 [0.957, 1.097] | *1.020 [1.018, 1.072]* | 3 |
| workloadf threads=256 | 299.5 | 302.6 | 305.4 | 1.005 [0.991, 1.118] | *1.020 [1.000, 1.102]* | 3 |

Pooled, b1 / b0: workloada *1.037 [1.003, 1.054]* (n=9); all YCSB configurations *1.034 [1.005, 1.107]* (n=36); workloadb 1.036 [0.996, 1.549] (n=9); workloadc 1.194 [0.882, 1.413] (n=9); workloadf 1.005 [0.981, 1.118] (n=9).

Pooled, b3 / b0: workloada 1.011 [0.990, 1.057] (n=9); all YCSB configurations 1.014 [0.994, 1.052] (n=36); workloadb 0.990 [0.871, 1.142] (n=9); workloadc 0.992 [0.973, 1.366] (n=9); workloadf *1.031 [1.018, 1.102]* (n=9).

Medians over the repetitions; ratios are build / b0 paired by repetition; ** marks a difference in the build's favour, * in b0's (the interval excludes 1); unmarked: no difference. go-ycsb's failed operations include about one per thread cancelled when the run is stopped (SIGINT at 60 s).

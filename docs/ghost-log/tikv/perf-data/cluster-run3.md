
### SB, transactions/s (higher is better)

| configuration | b0 | b1core | b1 | b1core / b0 [95% CI] | b1 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| oltp_point_select threads=16 | 1.503e+04 | 1.517e+04 | 1.489e+04 | **1.016 [1.008, 1.020]** | 0.995 [0.972, 1.014] | 3 |
| oltp_point_select threads=64 | 1.095e+05 | 1.154e+05 | 1.102e+05 | 1.023 [0.985, 1.088] | 1.007 [0.937, 1.092] | 3 |
| oltp_point_select threads=256 | 2.561e+05 | 2.632e+05 | 2.559e+05 | 1.017 [0.984, 1.076] | 0.999 [0.974, 1.071] | 3 |
| oltp_read_write threads=16 | 737.3 | 717.6 | 655.5 | 0.997 [0.924, 1.015] | *0.915 [0.889, 0.927]* | 3 |
| oltp_read_write threads=64 | 3256 | 3221 | 3058 | 0.993 [0.931, 1.053] | *0.942 [0.907, 0.949]* | 3 |
| oltp_read_write threads=256 | 5143 | 4882 | 5025 | *0.991 [0.909, 0.997]* | *0.988 [0.977, 0.999]* | 3 |
| oltp_update_index threads=16 | 6617 | 6588 | 6555 | 0.991 [0.988, 1.024] | 0.984 [0.979, 1.001] | 3 |
| oltp_update_index threads=64 | 1.906e+04 | 1.893e+04 | 1.821e+04 | 0.987 [0.959, 1.023] | 0.953 [0.923, 1.006] | 3 |
| oltp_update_index threads=256 | 3.62e+04 | 3.574e+04 | 3.367e+04 | 0.987 [0.974, 1.001] | *0.938 [0.886, 0.958]* | 3 |

Pooled, b1core / b0: oltp_point_select 1.017 [0.985, 1.076] (n=9); all SB configurations 0.997 [0.987, 1.016] (n=27); oltp_read_write 0.993 [0.924, 1.015] (n=9); oltp_update_index 0.988 [0.974, 1.023] (n=9).

Pooled, b1 / b0: oltp_point_select 0.999 [0.972, 1.071] (n=9); all SB configurations *0.974 [0.942, 0.995]* (n=27); oltp_read_write *0.942 [0.907, 0.988]* (n=9); oltp_update_index 0.958 [0.923, 1.001] (n=9).

### SB, p99 ms (lower is better)

| configuration | b0 | b1core | b1 | b1core / b0 [95% CI] | b1 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| oltp_point_select threads=16 | 1.76 | 1.73 | 1.76 | **0.983 [0.983, 0.983]** | 1.000 [1.000, 1.017] | 3 |
| oltp_point_select threads=64 | 1.04 | 0.95 | 1.03 | 0.922 [0.819, 1.019] | 0.990 [0.819, 1.049] | 3 |
| oltp_point_select threads=256 | 3.55 | 3.25 | 3.62 | 0.948 [0.821, 1.056] | 1.020 [0.821, 1.073] | 3 |
| oltp_read_write threads=16 | 26.2 | 26.2 | 28.67 | 0.982 [0.982, 1.075] | *1.075 [1.056, 1.114]* | 3 |
| oltp_read_write threads=64 | 26.68 | 27.17 | 27.66 | 1.018 [0.914, 1.018] | 1.037 [0.931, 1.055] | 3 |
| oltp_read_write threads=256 | 89.16 | 87.56 | 87.56 | 1.000 [0.982, 1.094] | 0.982 [0.982, 1.018] | 3 |
| oltp_update_index threads=16 | 3.36 | 3.36 | 3.43 | 1.000 [0.980, 1.021] | 1.021 [1.000, 1.039] | 3 |
| oltp_update_index threads=64 | 4.91 | 4.91 | 5.18 | 1.019 [1.000, 1.094] | 1.074 [0.982, 1.075] | 3 |
| oltp_update_index threads=256 | 13.95 | 13.7 | 16.12 | 1.018 [0.930, 1.095] | 1.156 [1.000, 1.219] | 3 |

Pooled, b1core / b0: oltp_point_select 0.983 [0.821, 1.019] (n=9); all SB configurations 1.000 [0.982, 1.018] (n=27); oltp_read_write 1.000 [0.982, 1.075] (n=9); oltp_update_index 1.018 [0.980, 1.094] (n=9).

Pooled, b1 / b0: oltp_point_select 1.000 [0.821, 1.049] (n=9); all SB configurations 1.020 [1.000, 1.055] (n=27); oltp_read_write 1.037 [0.982, 1.075] (n=9); oltp_update_index 1.039 [1.000, 1.156] (n=9).

### SB, ignored errors (lower is better)

| configuration | b0 | b1core | b1 | reps |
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

| configuration | b0 | b1core | b1 | b1core / b0 [95% CI] | b1 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| oltp_point_select threads=16 | 262.6 | 288.1 | 324 | 1.081 [0.949, 1.099] | *1.234 [1.009, 1.464]* | 3 |
| oltp_point_select threads=64 | 116.7 | 118.1 | 122 | *1.023 [1.005, 1.351]* | 1.045 [1.000, 1.327] | 3 |
| oltp_point_select threads=256 | 80.94 | 80.65 | 82.7 | 1.055 [0.989, 1.110] | *1.035 [1.014, 1.193]* | 3 |
| oltp_read_write threads=16 | 1.415e+04 | 1.398e+04 | 1.665e+04 | 1.143 [0.912, 1.154] | *1.177 [1.112, 1.412]* | 3 |
| oltp_read_write threads=64 | 9195 | 9659 | 1.07e+04 | 1.044 [0.981, 1.185] | *1.164 [1.094, 1.174]* | 3 |
| oltp_read_write threads=256 | 7997 | 8596 | 8234 | *1.023 [1.002, 1.087]* | 1.017 [0.991, 1.032] | 3 |
| oltp_update_index threads=16 | 2831 | 2880 | 2816 | 1.027 [0.976, 1.115] | 1.019 [0.963, 1.090] | 3 |
| oltp_update_index threads=64 | 1619 | 1659 | 1728 | *1.025 [1.012, 1.028]* | *1.066 [1.033, 1.078]* | 3 |
| oltp_update_index threads=256 | 1064 | 1075 | 1179 | *1.011 [1.010, 1.066]* | *1.090 [1.086, 1.172]* | 3 |

Pooled, b1core / b0: oltp_point_select 1.055 [0.989, 1.110] (n=9); all SB configurations *1.027 [1.011, 1.081]* (n=27); oltp_read_write 1.044 [0.981, 1.154] (n=9); oltp_update_index *1.025 [1.010, 1.066]* (n=9).

Pooled, b1 / b0: oltp_point_select *1.045 [1.009, 1.327]* (n=9); all SB configurations *1.086 [1.033, 1.164]* (n=27); oltp_read_write *1.112 [1.017, 1.177]* (n=9); oltp_update_index *1.078 [1.019, 1.090]* (n=9).

### YCSB, ops/s (higher is better)

| configuration | b0 | b1core | b1 | b1core / b0 [95% CI] | b1 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| workloada threads=16 | 7962 | 7985 | 7950 | 1.003 [0.952, 1.089] | 0.999 [0.943, 1.138] | 3 |
| workloada threads=64 | 3.289e+04 | 3.352e+04 | 3.431e+04 | 0.990 [0.951, 1.019] | 1.043 [0.926, 1.053] | 3 |
| workloada threads=256 | 9.131e+04 | 8.589e+04 | 8.687e+04 | *0.973 [0.936, 0.974]* | 0.939 [0.917, 1.051] | 3 |
| workloadb threads=16 | 1.231e+04 | 1.222e+04 | 1.319e+04 | 1.007 [0.945, 1.054] | **1.076 [1.028, 1.137]** | 3 |
| workloadb threads=64 | 5.473e+04 | 5.432e+04 | 5.454e+04 | 0.989 [0.988, 1.078] | 0.996 [0.976, 1.064] | 3 |
| workloadb threads=256 | 1.814e+05 | 1.791e+05 | 1.773e+05 | 0.977 [0.973, 1.022] | 0.995 [0.959, 1.017] | 3 |
| workloadc threads=16 | 1.337e+04 | 1.329e+04 | 1.298e+04 | 0.994 [0.967, 1.041] | 0.971 [0.958, 1.004] | 3 |
| workloadc threads=64 | 5.92e+04 | 5.875e+04 | 5.839e+04 | 0.994 [0.960, 1.002] | 0.986 [0.927, 1.031] | 3 |
| workloadc threads=256 | 2.019e+05 | 2.003e+05 | 2e+05 | 0.989 [0.984, 1.033] | 0.991 [0.982, 1.013] | 3 |
| workloadf threads=16 | 8814 | 8736 | 9052 | 0.988 [0.938, 1.071] | 0.990 [0.972, 1.038] | 3 |
| workloadf threads=64 | 3.799e+04 | 3.849e+04 | 3.802e+04 | 1.034 [0.963, 1.051] | 1.001 [0.966, 1.096] | 3 |
| workloadf threads=256 | 1.085e+05 | 1.07e+05 | 1.078e+05 | 0.983 [0.967, 1.011] | *0.993 [0.955, 0.998]* | 3 |

Pooled, b1core / b0: workloada 0.974 [0.951, 1.019] (n=9); all YCSB configurations 0.989 [0.977, 1.005] (n=36); workloadb 0.989 [0.973, 1.054] (n=9); workloadc 0.994 [0.967, 1.033] (n=9); workloadf 0.988 [0.963, 1.051] (n=9).

Pooled, b1 / b0: workloada 0.999 [0.926, 1.053] (n=9); all YCSB configurations 0.996 [0.982, 1.013] (n=36); workloadb 1.017 [0.976, 1.076] (n=9); workloadc 0.986 [0.958, 1.013] (n=9); workloadf 0.993 [0.966, 1.038] (n=9).

### YCSB, p99 us (lower is better)

| configuration | b0 | b1core | b1 | b1core / b0 [95% CI] | b1 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| workloada threads=16 | 3869 | 3931 | 3899 | 1.016 [0.908, 1.069] | 1.008 [0.874, 1.061] | 3 |
| workloada threads=64 | 4379 | 4451 | 4175 | *1.016 [1.009, 1.034]* | 0.953 [0.921, 1.091] | 3 |
| workloada threads=256 | 8679 | 9431 | 8935 | *1.056 [1.034, 1.094]* | 1.029 [0.936, 1.118] | 3 |
| workloadb threads=16 | 3399 | 3417 | 3179 | 0.979 [0.969, 1.068] | **0.935 [0.896, 0.988]** | 3 |
| workloadb threads=64 | 3207 | 3277 | 3247 | 1.022 [0.942, 1.026] | 1.013 [0.938, 1.040] | 3 |
| workloadb threads=256 | 5743 | 5711 | 6003 | 1.032 [0.926, 1.048] | 1.032 [0.958, 1.085] | 3 |
| workloadc threads=16 | 2005 | 2061 | 2081 | 1.031 [0.930, 1.035] | *1.038 [1.004, 1.041]* | 3 |
| workloadc threads=64 | 2305 | 2373 | 2413 | 1.030 [0.916, 1.040] | 1.003 [0.996, 1.047] | 3 |
| workloadc threads=256 | 5323 | 5359 | 5339 | 1.009 [0.911, 1.010] | 1.001 [0.991, 1.005] | 3 |
| workloadf threads=16 | 3987 | 3967 | 3899 | 0.997 [0.929, 1.053] | 0.995 [0.978, 1.030] | 3 |
| workloadf threads=64 | 4119 | 4127 | 4087 | 1.002 [0.948, 1.025] | 0.992 [0.963, 1.038] | 3 |
| workloadf threads=256 | 8543 | 8631 | 8767 | 1.010 [0.977, 1.089] | 1.026 [0.999, 1.108] | 3 |

Pooled, b1core / b0: workloada *1.034 [1.009, 1.069]* (n=9); all YCSB configurations *1.016 [1.002, 1.031]* (n=36); workloadb 1.022 [0.942, 1.048] (n=9); workloadc 1.010 [0.916, 1.035] (n=9); workloadf 1.002 [0.948, 1.053] (n=9).

Pooled, b1 / b0: workloada 1.008 [0.921, 1.091] (n=9); all YCSB configurations 1.003 [0.992, 1.029] (n=36); workloadb 0.988 [0.935, 1.040] (n=9); workloadc 1.004 [0.996, 1.041] (n=9); workloadf 0.999 [0.978, 1.038] (n=9).

### YCSB, failed ops (lower is better)

| configuration | b0 | b1core | b1 | reps |
|---|---:|---:|---:|---:|
| workloada threads=16 | 16 | 16 | 16 | 3 |
| workloada threads=64 | 67 | 65 | 65 | 3 |
| workloada threads=256 | 291 | 293 | 288 | 3 |
| workloadb threads=16 | 16 | 16 | 16 | 3 |
| workloadb threads=64 | 63 | 64 | 64 | 3 |
| workloadb threads=256 | 255 | 258 | 255 | 3 |
| workloadc threads=16 | 16 | 16 | 16 | 3 |
| workloadc threads=64 | 63 | 64 | 63 | 3 |
| workloadc threads=256 | 253 | 254 | 254 | 3 |
| workloadf threads=16 | 16 | 16 | 16 | 3 |
| workloadf threads=64 | 65 | 65 | 66 | 3 |
| workloadf threads=256 | 280 | 274 | 279 | 3 |

### YCSB, TiKV CPU us per operation (lower is better)

| configuration | b0 | b1core | b1 | b1core / b0 [95% CI] | b1 / b0 [95% CI] | reps |
|---|---:|---:|---:|---|---|---:|
| workloada threads=16 | 780.2 | 743.5 | 752.3 | 0.977 [0.934, 1.268] | 0.961 [0.955, 1.289] | 3 |
| workloada threads=64 | 520.8 | 536.1 | 513.6 | 1.029 [0.898, 1.048] | 0.986 [0.905, 1.044] | 3 |
| workloada threads=256 | 361.7 | 369.2 | 356.6 | 1.051 [0.924, 1.081] | 1.024 [0.897, 1.044] | 3 |
| workloadb threads=16 | 357.1 | 310.5 | 291.7 | 0.952 [0.870, 1.266] | 0.798 [0.771, 1.043] | 3 |
| workloadb threads=64 | 247.4 | 241.6 | 223 | 0.941 [0.930, 1.060] | 0.872 [0.868, 1.020] | 3 |
| workloadb threads=256 | 175.2 | 175.6 | 170.6 | 0.990 [0.968, 1.044] | 0.974 [0.955, 1.019] | 3 |
| workloadc threads=16 | 233 | 219.8 | 233.6 | 0.943 [0.822, 1.943] | 0.968 [0.949, 1.573] | 3 |
| workloadc threads=64 | 195.3 | 186.5 | 166.8 | 0.955 [0.851, 1.493] | 0.868 [0.805, 1.282] | 3 |
| workloadc threads=256 | 129.9 | 128.3 | 129.8 | 1.026 [0.975, 1.117] | 1.007 [0.995, 1.130] | 3 |
| workloadf threads=16 | 756.2 | 784.7 | 777 | 1.012 [0.946, 1.589] | 1.028 [0.999, 1.729] | 3 |
| workloadf threads=64 | 466.5 | 470.1 | 494.7 | 1.008 [0.855, 1.009] | 1.064 [0.823, 1.064] | 3 |
| workloadf threads=256 | 314 | 319.9 | 319.1 | 1.020 [0.986, 1.038] | 1.019 [0.999, 1.036] | 3 |

Pooled, b1core / b0: workloada 1.029 [0.924, 1.081] (n=9); all YCSB configurations 0.999 [0.955, 1.032] (n=36); workloadb 0.968 [0.930, 1.060] (n=9); workloadc 0.975 [0.851, 1.493] (n=9); workloadf 1.009 [0.946, 1.038] (n=9).

Pooled, b1 / b0: workloada 0.986 [0.905, 1.044] (n=9); all YCSB configurations 0.999 [0.961, 1.024] (n=36); workloadb 0.955 [0.798, 1.020] (n=9); workloadc 0.995 [0.868, 1.282] (n=9); workloadf 1.028 [0.999, 1.064] (n=9).

Medians over the repetitions; ratios are build / b0 paired by repetition; ** marks a difference in the build's favour, * in b0's (the interval excludes 1); unmarked: no difference. go-ycsb's failed operations include about one per thread cancelled when the run is stopped (SIGINT at 60 s).

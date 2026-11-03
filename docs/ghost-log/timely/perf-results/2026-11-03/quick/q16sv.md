## Group 1: data-bound examples (wall time, s)

| example | args | workers | original | fork | fork / original [95%] | CPU fork / original | peak RSS fork / original |
|---|---|---:|---:|---:|---|---|---|

## Group 2: progress tracking

`barrier 1000000` (wall time, s):

| workers | original | fork | fork / original [95%] | CPU fork / original |
|---:|---:|---:|---|---|

`event_driven D L` (time per round, µs; build time of the D dataflows, ms):

| dataflows × length | workers | original µs/round | fork µs/round | fork / original [95%] | build original ms | build fork ms | build fork / original |
|---|---:|---:|---:|---|---:|---:|---|

## Group 3: latency under offered load (`openloop`, µs)

| workers | offered rate (records/s) | p50 original | p50 fork | p50 fork / original [95%] | p99 original | p99 fork | p99 fork / original [95%] | p99.9 fork / original [95%] | overloaded runs (orig / fork) |
|---:|---:|---:|---:|---|---:|---:|---|---|---|
| 16 | 1M | 34.8 | 36.9 | 1.059 [1.000, 1.176] | 51.2 | 53.2 | 1.038 [0.962, 1.160] | 1.067 [0.967, 1.172] | 0 / 0 |
| 16 | 4M | 36.9 | 36.9 | 1.000 [0.947, 1.059] | 53.2 | 55.3 | 1.000 [0.963, 1.038] | 1.000 [0.969, 1.069] | 0 / 0 |
| 16 | 16M | 34.8 | 38.9 | 1.118 [1.056, 1.222] **slower** | 53.2 | 57.3 | 1.120 [1.077, 1.192] **slower** | 1.103 [1.067, 1.133] | 0 / 0 |
| 16 | 64M | 36.9 | 36.9 | 1.000 [0.947, 1.706] | 53.2 | 55.3 | 1.038 [0.964, 1.440] | 1.000 [0.861, 1.379] | 0 / 0 |
| 16 | 128M | 36.9 | 38.9 | 1.056 [1.000, 1.100] | 55.3 | 57.3 | 1.000 [1.000, 1.074] | 1.000 [0.968, 1.062] | 0 / 0 |
| 16 | 256M | 38.9 | 43 | 1.111 [0.750, 1.400] | 59.4 | 61.4 | 1.000 [0.010, 1.280] | 1.032 [0.007, 1.250] | 0 / 0 |
| 16 | 512M | 47.1 | 47.1 | 1.000 [0.917, 1.190] | 65.5 | 65.5 | 1.000 [0.912, 1.097] | 1.000 [0.947, 1.111] | 0 / 0 |
| 16 | 1G | 47.1 | 47.1 | 1.000 [0.957, 1.045] | 65.5 | 65.5 | 1.000 [1.000, 1.000] | 1.000 [0.947, 1.167] | 0 / 0 |

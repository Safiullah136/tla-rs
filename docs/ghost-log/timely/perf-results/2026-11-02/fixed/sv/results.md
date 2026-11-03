## Group 1: data-bound examples (wall time, s)

| example | args | workers | original | fork | fork / original [95%] | CPU fork / original | peak RSS fork / original |
|---|---|---:|---:|---:|---|---|---|

## Group 2: progress tracking

`barrier 1000000` (wall time, s):

| workers | original | fork | fork / original [95%] | CPU fork / original |
|---:|---:|---:|---|---|
| 1 | 0.906 | 0.907 | 1.001 [0.999, 1.004] | 1.001 [0.999, 1.004] |
| 16 | 14.5 | 14.9 | 1.028 [1.023, 1.039] **slower** | 1.025 [1.022, 1.031] |

`event_driven D L` (time per round, µs; build time of the D dataflows, ms):

| dataflows × length | workers | original µs/round | fork µs/round | fork / original [95%] | build original ms | build fork ms | build fork / original |
|---|---:|---:|---:|---|---:|---:|---|

## Group 3: latency under offered load (`openloop`, µs)

| workers | offered rate (records/s) | p50 original | p50 fork | p50 fork / original [95%] | p99 original | p99 fork | p99 fork / original [95%] | p99.9 fork / original [95%] | overloaded runs (orig / fork) |
|---:|---:|---:|---:|---|---:|---:|---|---|---|
| 16 | 1M | 34.8 | 36.9 | 1.059 [0.944, 1.882] | 53.2 | 55.3 | 1.080 [1.000, 1.538] | 1.032 [0.952, 93.867] | 0 / 0 |
| 16 | 4M | 36.9 | 34.8 | 0.944 [0.944, 1.222] | 53.2 | 53.2 | 1.000 [0.926, 1.192] | 0.968 [0.281, 1.097] | 0 / 0 |
| 16 | 16M | 36.9 | 47.1 | 1.278 [0.900, 1.412] | 55.3 | 65.5 | 1.231 [0.014, 1.280] | 1.250 [0.009, 5.677] | 0 / 0 |
| 16 | 64M | 36.9 | 38.9 | 1.056 [1.056, 1.278] **slower** | 55.3 | 59.4 | 1.077 [1.037, 1.231] **slower** | 1.032 [0.143, 1.188] | 0 / 0 |
| 16 | 128M | 38.9 | 45.1 | 1.150 [0.947, 1.158] | 57.3 | 63.5 | 1.069 [0.931, 1.107] | 1.000 [0.087, 1.125] | 0 / 0 |
| 16 | 256M | 38.9 | 41 | 1.053 [0.950, 1.350] | 59.4 | 59.4 | 1.036 [0.966, 1.241] | 1.062 [1.062, 1.312] | 0 / 0 |
| 16 | 512M | 47.1 | 49.2 | 1.043 [0.958, 1.130] | 69.6 | 69.6 | 1.059 [1.000, 1.062] | 1.000 [0.018, 1.105] | 0 / 0 |
| 16 | 1G | 49.2 | 55.3 | 1.125 [1.000, 1.250] | 69.6 | 73.7 | 1.059 [1.000, 1.188] | 1.105 [0.955, 16.842] | 0 / 0 |

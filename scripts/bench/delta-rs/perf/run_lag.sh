#!/usr/bin/env bash
# [DL5] The deterministic configurations (BENCH_LAG, commit_bench.rs) on three builds, interleaved as run_matrix.sh.
# Usage: run_lag.sh OUT PIN_BIN FIX_BIN FORK_BIN [LOCAL_DIR]
set -euo pipefail
OUT="$1"; PIN="$2"; FIX="$3"; FORK="$4"; LOCAL="${5:-/dev/shm/zihao-bench-local}"
REPS="${REPS:-5}"
# name store lag commits files preload
CONFIGS=(
  "D1 memory 10 100 1 0"
  "D2 memory 10 50 1 1000"
  "D3 memory 10 20 1 10000"
  "D4 local:$LOCAL 10 50 1 1000"
)
# BENCH_CONFIGS (one configuration per line, the fields above) replaces the list
if [ -n "${BENCH_CONFIGS:-}" ]; then mapfile -t CONFIGS <<< "$BENCH_CONFIGS"; fi
names=(pin fix fork); bins=("$PIN" "$FIX" "$FORK")
mkdir -p "$LOCAL"
for cfg in "${CONFIGS[@]}"; do
  read -r name store lag c f p <<< "$cfg"
  for ((r = 0; r < REPS; r++)); do
    for ((k = 0; k < 3; k++)); do
      i=$(( (k + r) % 3 ))
      line=$(BENCH_STORE="$store" BENCH_LAG="$lag" BENCH_COMMITS="$c" BENCH_FILES="$f" BENCH_PRELOAD="$p" BENCH_REPS=1 \
        "${bins[$i]}" --nocapture --test-threads=1 2>/dev/null | grep -o 'LAG rep.*' || echo "LAG FAILED")
      echo "$name ${names[$i]} r$r $line" >> "$OUT"
    done
    rm -rf "$LOCAL"/*
  done
done

#!/usr/bin/env bash
# [DL5] Run the commit benchmark matrix (docs/ghost-log/delta-rs/perf.md) on three builds, interleaved: for each
# configuration and repetition, the three builds in a rotating order, one repetition each.
# Usage: run_matrix.sh OUT PIN_BIN FIX_BIN FORK_BIN [LOCAL_DIR]
set -euo pipefail
OUT="$1"; PIN="$2"; FIX="$3"; FORK="$4"; LOCAL="${5:-/dev/shm/zihao-bench-local}"
REPS="${REPS:-5}"
# name store writers commits files preload
CONFIGS=(
  "M1 memory 1 200 1 0"
  "M2 memory 8 30 1 0"
  "M3 memory 8 30 1 1000"
  "M4 memory 8 10 1 10000"
  "M5 memory 8 30 100 0"
  "L1 local:$LOCAL 1 200 1 0"
  "L2 local:$LOCAL 8 30 1 0"
)
# BENCH_CONFIGS (one configuration per line, the fields above) replaces the list
if [ -n "${BENCH_CONFIGS:-}" ]; then mapfile -t CONFIGS <<< "$BENCH_CONFIGS"; fi
names=(pin fix fork); bins=("$PIN" "$FIX" "$FORK")
mkdir -p "$LOCAL"
for cfg in "${CONFIGS[@]}"; do
  read -r name store w c f p <<< "$cfg"
  for ((r = 0; r < REPS; r++)); do
    for ((k = 0; k < 3; k++)); do
      i=$(( (k + r) % 3 ))
      line=$(BENCH_STORE="$store" BENCH_WRITERS="$w" BENCH_COMMITS="$c" BENCH_FILES="$f" BENCH_PRELOAD="$p" BENCH_REPS=1 \
        "${bins[$i]}" --nocapture --test-threads=1 2>/dev/null | grep -o 'BENCH .*' || echo "BENCH FAILED")
      echo "$name ${names[$i]} r$r $line" >> "$OUT"
    done
    rm -rf "$LOCAL"/*
  done
done

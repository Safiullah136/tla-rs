#!/usr/bin/env bash
# [DL5] delta-rs's own benchmarks (crates/benchmarks, Divan: `write`, `merge`) on three builds, interleaved per
# repetition as run_matrix.sh. Each run is Divan's (`--bench`); its table goes to OUT, each line prefixed with
# "<bench> <build> r<rep>".
# Usage: run_upstream.sh OUT PIN_DIR FIX_DIR FORK_DIR (each holds the `write` and `merge` binaries of
# build_upstream.sh). REPS (default 3), WRITE_SAMPLES (default 10), MERGE_SAMPLES (default Divan's), TPCDS_PARQUET_DIR
# (holds web_returns.parquet), TMPDIR (the tables' temporary directories).
set -euo pipefail
OUT="$1"; DIRS=("$2" "$3" "$4")
REPS="${REPS:-3}"
names=(pin fix fork)
for bench in write merge; do
  args=(--bench)
  if [ "$bench" = write ]; then args+=(--sample-count "${WRITE_SAMPLES:-10}"); fi
  if [ "$bench" = merge ] && [ -n "${MERGE_SAMPLES:-}" ]; then args+=(--sample-count "$MERGE_SAMPLES"); fi
  for ((r = 0; r < REPS; r++)); do
    for ((k = 0; k < 3; k++)); do
      i=$(( (k + r) % 3 ))
      { "${DIRS[$i]}/$bench" "${args[@]}" 2>&1 || echo "UPSTREAM FAILED"; } | sed "s/^/$bench ${names[$i]} r$r /" >> "$OUT"
    done
  done
done
echo exit 0 >> "$OUT"

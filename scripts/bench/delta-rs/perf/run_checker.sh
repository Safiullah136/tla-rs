#!/usr/bin/env bash
# [DL5] The conflict-checker micro-benchmark (checker_bench.rs) on three builds, interleaved per repetition as
# run_matrix.sh. Usage: run_checker.sh OUT PIN_BIN FIX_BIN FORK_BIN (the library test binaries of
# build_checker_bench.sh). REPS (default 5), BENCH_CHK_SECS (default 2).
set -euo pipefail
OUT="$1"; PIN="$2"; FIX="$3"; FORK="$4"
REPS="${REPS:-5}"
names=(pin fix fork); bins=("$PIN" "$FIX" "$FORK")
for ((r = 0; r < REPS; r++)); do
  for ((k = 0; k < 3; k++)); do
    i=$(( (k + r) % 3 ))
    out=$(BENCH_CHK_SECS="${BENCH_CHK_SECS:-2}" "${bins[$i]}" --ignored --exact \
      kernel::transaction::conflict_checker::tests::dl5_checker_bench --nocapture --test-threads=1 2>/dev/null |
      grep -o 'CHK .*' || echo "CHK FAILED")
    while IFS= read -r line; do
      s=$(sed -E 's/.*scenario=([A-Z0-9]+) p=([0-9]+).*/\1-\2/' <<< "$line")
      echo "$s ${names[$i]} r$r $line" >> "$OUT"
    done <<< "$out"
  done
done
echo exit 0 >> "$OUT"

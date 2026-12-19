#!/usr/bin/env bash
# [quinn upstream drafts] The issue tests on an upstream revision (default: main at the drafting date), without and
# with each draft's patch, plus quinn-proto's whole test suite with each patch. One tree per patch, in parallel; one
# log per tree under $LOGDIR. Uses ../witness/run.sh, which appends a test file to state.rs's `mod tests`.
#   run_all.sh [REV] [LOGDIR]
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; R="$HERE/../witness/run.sh"; FX="$HERE/../fixes"
REV="${1:-765abecf}"; LOG="${2:-$HERE/../out/upstream-issue}"; mkdir -p "$LOG"
t1="$HERE/01_final_size.rs"; t2="$HERE/02_repeated_reset.rs"; t3="$HERE/03_window_shrink_grow.rs"
(
  "$R" "$REV" "$t1" fin_below
  WITNESS_CARGO_FLAGS=--release "$R" "$REV" "$t1" fin_below
  "$R" "$REV" "$t1" received_data_counter
  WITNESS_CARGO_FLAGS=--release "$R" "$REV" "$t1" received_data_counter
  "$R" "$REV" "$t2" retransmitted_reset_stream
  "$R" "$REV" "$t3" shrink_then_grow
) > "$LOG/main.log" 2>&1 &
(
  export WITNESS_PATCH="$FX/q4-q5.patch"
  "$R" "$REV" "$t1" fin_below
  WITNESS_CARGO_FLAGS=--release "$R" "$REV" "$t1" fin_below
  "$R" "$REV" "$t1" received_data_counter
  WITNESS_CARGO_FLAGS=--release "$R" "$REV" "$t1" received_data_counter
  "$R" "$REV" - --all
) > "$LOG/q4-q5.log" 2>&1 &
(
  export WITNESS_PATCH="$FX/q8.patch"
  "$R" "$REV" "$t2" retransmitted_reset_stream
  "$R" "$REV" - --all
) > "$LOG/q8.log" 2>&1 &
(
  export WITNESS_PATCH="$FX/q9.patch"
  "$R" "$REV" "$t3" shrink_then_grow
  "$R" "$REV" - --all
) > "$LOG/q9.log" 2>&1 &
wait

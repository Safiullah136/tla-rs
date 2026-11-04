#!/usr/bin/env bash
# [DL5] Everything measured on the AWS instance (aws.sh), in order, from the unpacked package (package_aws.sh):
# bin/<build>/{commit_bench,commit_bench_s3,checker,write,merge}, scripts/, data/web_returns.parquet.
# Usage: run_aws.sh PKG OUTDIR LOCAL_DIR S3_ROOT   (S3_ROOT = <bucket>/<prefix>, the credentials in the environment;
# `-` skips the S3 steps). STEPS (default: all) limits the steps, e.g. STEPS="s3-matrix s3-lag".
set -uo pipefail
PKG="$1"; OUT="$2"; LOCAL="$3"; S3="$4"
S="$PKG/scripts"; B="$PKG/bin"
mkdir -p "$OUT" "$LOCAL"
b() { echo "$B/pin/$1" "$B/fix/$1" "$B/fork/$1"; }
log() { echo "$(date -u +%FT%TZ) $*" >> "$OUT/progress.log"; }
cd "$LOCAL"
on() { [ -z "${STEPS:-}" ] || [[ " $STEPS " == *" $1 "* ]]; }
log start
on checker && { log checker; REPS=5 "$S/run_checker.sh" "$OUT/checker.txt" $(b checker); }
on lag && { log lag; REPS=5 "$S/run_lag.sh" "$OUT/lag.txt" $(b commit_bench) "$LOCAL/tables"; echo exit $? >> "$OUT/lag.txt"; }
on matrix && { log matrix; REPS=5 "$S/run_matrix.sh" "$OUT/matrix.txt" $(b commit_bench) "$LOCAL/tables"; echo exit $? >> "$OUT/matrix.txt"; }
if [ "$S3" != - ] && on s3-matrix; then log s3-matrix
REPS=5 BENCH_CONFIGS=$'S1 s3://'"$S3"$' 1 50 1 0\nS2 s3://'"$S3"$' 8 15 1 0' \
  "$S/run_matrix.sh" "$OUT/s3-matrix.txt" $(b commit_bench_s3) "$LOCAL/tables"; echo exit $? >> "$OUT/s3-matrix.txt"; fi
if [ "$S3" != - ] && on s3-lag; then log s3-lag
REPS=5 BENCH_CONFIGS=$'S3 s3://'"$S3"$' 10 10 1 1000' \
  "$S/run_lag.sh" "$OUT/s3-lag.txt" $(b commit_bench_s3) "$LOCAL/tables"; echo exit $? >> "$OUT/s3-lag.txt"; fi
# the lag configurations of D2 and D3 on the in-memory store behind object_store's ThrottledStore: S3-like waits per
# call (GET 15 ms, PUT 30 ms, LIST 25 ms), a stand-in for S3 (perf.md §6)
on throttled && { log throttled
REPS=5 BENCH_CONFIGS=$'T2 throttled:15,30,25 10 20 1 1000\nT3 throttled:15,30,25 10 20 1 10000' \
  "$S/run_lag.sh" "$OUT/throttled.txt" $(b commit_bench) "$LOCAL/tables"; echo exit $? >> "$OUT/throttled.txt"
REPS=5 BENCH_CONFIGS=$'TM throttled:15,30,25 8 15 1 0' \
  "$S/run_matrix.sh" "$OUT/throttled-matrix.txt" $(b commit_bench) "$LOCAL/tables"; echo exit $? >> "$OUT/throttled-matrix.txt"; }
on upstream && { log upstream
mkdir -p "$LOCAL/tmp"; TMPDIR="$LOCAL/tmp" TPCDS_PARQUET_DIR="$PKG/data" REPS=3 WRITE_SAMPLES=20 MERGE_SAMPLES=15 "$S/run_upstream.sh" "$OUT/upstream.txt" "$B/pin" "$B/fix" "$B/fork"; }
log done

#!/usr/bin/env bash
# [DL5] Package the binaries, scripts and data for the AWS instance (run_aws.sh): PKG/bin/<build>/{commit_bench,
# commit_bench_s3, checker, write, merge}, PKG/scripts, PKG/data/web_returns.parquet, PKG/SHA256SUMS.
# The binaries are built here (glibc 2.39, as Ubuntu 24.04's): build_bench.sh, build_bench_s3.sh, build_checker_bench.sh,
# build_upstream.sh, in each tree.
# Usage: package_aws.sh PKG WEB_RETURNS_PARQUET PIN_TREE FIX_TREE FORK_TREE
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
PKG="$1"; DATA="$2"; shift 2
names=(pin fix fork)
mkdir -p "$PKG/scripts" "$PKG/data"
cp "$HERE"/run_*.sh "$PKG/scripts/"
cp "$DATA" "$PKG/data/web_returns.parquet"
for i in 0 1 2; do
  t="$1"; shift; d="$PKG/bin/${names[$i]}"; mkdir -p "$d"
  # the newest executable named <name>-<hash> in a deps directory
  newest() { find "$1" -maxdepth 1 -type f -executable -name "$2-*" ! -name '*.*' -printf '%T@ %p\n' | sort -n | tail -1 | cut -d' ' -f2; }
  cp "$(newest "$t/target/release/deps" commit_bench)" "$d/commit_bench"
  cp "$(newest "$t/target-s3/release/deps" commit_bench_s3)" "$d/commit_bench_s3"
  cp "$(newest "$t/target/release/deps" deltalake_core)" "$d/checker"
  cp "$(newest "$t/target-bench/release/deps" write)" "$d/write"
  cp "$(newest "$t/target-bench/release/deps" merge)" "$d/merge"
done
# the copies' debug sections are dropped (the bench profile keeps full debug info: 2.3 GB a binary); code and
# symbols are unchanged
find "$PKG/bin" -type f -exec strip --strip-debug {} +
(cd "$PKG" && find bin data -type f | sort | xargs sha256sum > SHA256SUMS)
du -sh "$PKG"

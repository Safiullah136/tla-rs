#!/usr/bin/env bash
# [DL5] Build the commit benchmark against S3 in a delta-rs tree: commit_bench.rs as a test of crates/aws
# (`commit_bench_s3`), with deltalake-aws's S3 handlers registered (the `BENCH_S3_REGISTER` line) and deltalake-core
# built with `datafusion`, as build_bench.sh. Its own target directory (the feature set differs). Prints the binary.
# Usage: build_bench_s3.sh TREE
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
TREE="$(cd "$1" && pwd)"
CARGO="${CARGO:-$HOME/.rustup/toolchains/1.96.0-x86_64-unknown-linux-gnu/bin/cargo}"
export PATH="$(dirname "$CARGO"):$PATH"
sed 's|^\(\s*\)// BENCH_S3_REGISTER$|\1deltalake_aws::register_handlers(None);|' "$HERE/commit_bench.rs" \
  > "$TREE/crates/aws/tests/commit_bench_s3.rs"
grep -q 'deltalake_aws::register_handlers(None);' "$TREE/crates/aws/tests/commit_bench_s3.rs"
cd "$TREE"
CARGO_TARGET_DIR="$TREE/target-s3" CARGO_PROFILE_RELEASE_DEBUG=0 "$CARGO" test --release -p deltalake-aws \
  --features deltalake-core/datafusion --test commit_bench_s3 --no-run --message-format=json 2>"$TREE/target-s3.log" |
  python3 -c 'import sys, json
for l in sys.stdin:
    try: m = json.loads(l)
    except Exception: continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"] == "commit_bench_s3": print(m["executable"])'

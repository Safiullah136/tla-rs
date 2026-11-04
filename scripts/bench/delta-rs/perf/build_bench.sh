#!/usr/bin/env bash
# [DL5] Build the commit benchmark (commit_bench.rs) in a delta-rs tree, release, with `datafusion` (the build the
# Python package ships, and the one the port verifies), and print the test binary's path.
# Usage: build_bench.sh TREE
#   CARGO  cargo binary (default: the 1.96.0 rustup toolchain; delta-rs pins 1.95.0)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
TREE="$(cd "$1" && pwd)"
CARGO="${CARGO:-$HOME/.rustup/toolchains/1.96.0-x86_64-unknown-linux-gnu/bin/cargo}"
export PATH="$(dirname "$CARGO"):$PATH"
cp "$HERE/commit_bench.rs" "$TREE/crates/core/tests/commit_bench.rs"
cd "$TREE"
CARGO_TARGET_DIR="$TREE/target" CARGO_PROFILE_RELEASE_DEBUG=0 "$CARGO" test --release -p deltalake-core \
  --features datafusion --test commit_bench --no-run --message-format=json 2>/dev/null |
  python3 -c 'import sys, json
for l in sys.stdin:
    try: m = json.loads(l)
    except Exception: continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"] == "commit_bench": print(m["executable"])'

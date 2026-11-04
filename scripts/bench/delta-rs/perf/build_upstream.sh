#!/usr/bin/env bash
# [DL5] Build delta-rs's own benchmarks (crates/benchmarks: `write` and `merge`, Divan) in a tree, with cargo's
# `bench` profile as upstream runs them, in their own target directory. Prints the two binaries.
# Usage: build_upstream.sh TREE
set -euo pipefail
TREE="$(cd "$1" && pwd)"
CARGO="${CARGO:-$HOME/.rustup/toolchains/1.96.0-x86_64-unknown-linux-gnu/bin/cargo}"
export PATH="$(dirname "$CARGO"):$PATH"
cd "$TREE"
CARGO_TARGET_DIR="$TREE/target-bench" "$CARGO" bench -p delta-benchmarks --bench write --bench merge --no-run \
  --message-format=json 2>"$TREE/target-bench.log" |
  python3 -c 'import sys, json
for l in sys.stdin:
    try: m = json.loads(l)
    except Exception: continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"] in ("write", "merge"): print(m["target"]["name"], m["executable"])'

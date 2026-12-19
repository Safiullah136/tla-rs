#!/usr/bin/env bash
# [DL5] Build delta-rs's library unit tests, with the checker micro-benchmark inserted (add_checker_bench.py), in a
# tree: release, `datafusion`, as build_bench.sh. Prints the test binary's path.
# Usage: build_checker_bench.sh TREE
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
TREE="$(cd "$1" && pwd)"
CARGO="${CARGO:-$HOME/.rustup/toolchains/1.96.0-x86_64-unknown-linux-gnu/bin/cargo}"
export PATH="$(dirname "$CARGO"):$PATH"
python3 "$HERE/add_checker_bench.py" "$TREE" >&2
cd "$TREE"
CARGO_TARGET_DIR="$TREE/target" CARGO_PROFILE_RELEASE_DEBUG=0 "$CARGO" test --release -p deltalake-core \
  --features datafusion --lib --no-run --message-format=json 2>/dev/null |
  python3 -c 'import sys, json
for l in sys.stdin:
    try: m = json.loads(l)
    except Exception: continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"] == "deltalake_core" and m["profile"]["test"]: print(m["executable"])'

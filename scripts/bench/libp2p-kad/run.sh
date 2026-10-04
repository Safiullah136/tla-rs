#!/usr/bin/env bash
# Runs only this small source-inclusion witness crate, never the libp2p workspace.
# Usage: bash scripts/bench/libp2p-kad/run.sh [--snapshot k alpha mode now timeout states]
# Generated files and Cargo's private lockfile stay below the ignored target/ directory.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
UPSTREAM="${LIBP2P_UPSTREAM:-$ROOT/third_party/rust-libp2p}"
OUT="$HERE/target/origbench"
python3 "$HERE/prepare.py" "$UPSTREAM" "$OUT"
CARGO_TARGET_DIR="$HERE/target/build" cargo run --quiet --manifest-path "$OUT/Cargo.toml" -- "$@"

#!/usr/bin/env bash
# Periodic-bootstrap-interval witness against an unmodified upstream tree, under a chosen futures-timer.
# Usage: bash scripts/bench/libp2p-kad/bootstrap_interval/run.sh [3.0.3|3.0.4]   (default 3.0.3, upstream's lock)
set -euo pipefail
FT="${1:-3.0.3}"
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../../.." && pwd)"
UPSTREAM="$(cd "${LIBP2P_UPSTREAM:-$ROOT/third_party/rust-libp2p}" && pwd)"
OUT="$HERE/../target/bootstrap_interval_$FT"
mkdir -p "$OUT/src"
cp "$HERE/main.rs" "$OUT/src/main.rs"
cat > "$OUT/Cargo.toml" <<TOML
[package]
name = "kad-bootstrap-interval-witness"
version = "0.0.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
libp2p-kad = { path = "$UPSTREAM/protocols/kad" }
libp2p-identity = { version = "0.3.0", features = ["rand"] }

[patch.crates-io]
libp2p-identity = { path = "$UPSTREAM/identity" }
TOML
[ -f "$OUT/Cargo.lock" ] || cp "$HERE/../integration/Cargo.lock" "$OUT/Cargo.lock"
(cd "$OUT" && cargo update --quiet -p futures-timer --precise "$FT")
CARGO_TARGET_DIR="$HERE/../target/build-bootstrap-interval-$FT" cargo run --quiet --manifest-path "$OUT/Cargo.toml" 2>&1 \
    | grep -E '^BOOTSTRAP_INTERVAL|panicked at|overflow'
grep -A1 'name = "futures-timer"' "$OUT/Cargo.lock" | tail -1

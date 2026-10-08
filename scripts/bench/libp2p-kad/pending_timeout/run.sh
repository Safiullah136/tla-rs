#!/usr/bin/env bash
# KAD-12 witness: two in-memory swarms against an unmodified upstream rust-libp2p tree, public API only.
# Usage: bash scripts/bench/libp2p-kad/pending_timeout/run.sh (LIBP2P_UPSTREAM=<tree> for another tree).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../../.." && pwd)"
UPSTREAM="$(cd "${LIBP2P_UPSTREAM:-$ROOT/third_party/rust-libp2p}" && pwd)"
OUT="$HERE/../target/pending_timeout${KAD_TARGET_SUFFIX:-}"
mkdir -p "$OUT/src"
cp "$HERE/main.rs" "$OUT/src/main.rs"
cat > "$OUT/Cargo.toml" <<TOML
[package]
name = "kad-pending-timeout-witness"
version = "0.0.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
libp2p-kad = { path = "$UPSTREAM/protocols/kad" }
libp2p-swarm = { path = "$UPSTREAM/swarm", features = ["macros", "tokio"] }
libp2p-swarm-test = { path = "$UPSTREAM/swarm-test" }
libp2p-identify = { path = "$UPSTREAM/protocols/identify" }
libp2p-identity = { version = "0.3.0", features = ["rand"] }
tokio = { version = "1.53", default-features = false, features = ["macros", "rt-multi-thread", "time"] }

[patch.crates-io]
libp2p-identity = { path = "$UPSTREAM/identity" }
TOML
[ -f "$OUT/Cargo.lock" ] || cp "$HERE/../integration/Cargo.lock" "$OUT/Cargo.lock"
CARGO_TARGET_DIR="$HERE/../target/build-pending-timeout${KAD_TARGET_SUFFIX:-}" cargo run --quiet --manifest-path "$OUT/Cargo.toml" 2>&1 \
    | grep -E '^PENDING_TIMEOUT|panicked at|overflow'

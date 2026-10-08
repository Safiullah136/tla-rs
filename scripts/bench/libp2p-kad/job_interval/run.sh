#!/usr/bin/env bash
# KAD-11 witness: builds a tiny binary against an unmodified upstream rust-libp2p tree and calls
# only the public libp2p-kad API. Usage: bash scripts/bench/libp2p-kad/job_interval/run.sh
# (LIBP2P_UPSTREAM=<tree> to point at another checkout or export). Generated files stay in target/.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../../.." && pwd)"
UPSTREAM="$(cd "${LIBP2P_UPSTREAM:-$ROOT/third_party/rust-libp2p}" && pwd)"
OUT="$HERE/../target/job_interval${KAD_TARGET_SUFFIX:-}"
mkdir -p "$OUT/src"
cp "$HERE/main.rs" "$OUT/src/main.rs"
cat > "$OUT/Cargo.toml" <<TOML
[package]
name = "kad-job-interval-witness"
version = "0.0.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
libp2p-kad = { path = "$UPSTREAM/protocols/kad" }
libp2p-swarm = { path = "$UPSTREAM/swarm" }
libp2p-identity = { version = "0.3.0", features = ["rand"] }
futures = "0.3"

[patch.crates-io]
libp2p-identity = { path = "$UPSTREAM/identity" }
TOML
[ -f "$OUT/Cargo.lock" ] || cp "$HERE/../integration/Cargo.lock" "$OUT/Cargo.lock"
CARGO_TARGET_DIR="$HERE/../target/build-job-interval${KAD_TARGET_SUFFIX:-}" cargo run --quiet --manifest-path "$OUT/Cargo.toml" 2>&1 \
    | grep -E '^JOB_INTERVAL|panicked at|^assertion|^overflow'

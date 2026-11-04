#!/usr/bin/env bash
# [perf] Build the kad harness (perfx/main.rs) against a rust-libp2p tree; the binary goes to OUT.
#   build.sh TREE OUT     (TREE: upstream, upstream with a patch, or the fork of make_fork.sh)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
TREE="$(cd "$1" && pwd)"; OUT="$2"
W="$(mktemp -d)"
mkdir -p "$W/src"
cp "$HERE/main.rs" "$W/src/main.rs"
cat > "$W/Cargo.toml" <<TOML
[package]
name = "kad-perfx"
version = "0.0.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
libp2p-kad = { path = "$TREE/protocols/kad" }
libp2p-swarm = { path = "$TREE/swarm", features = ["macros", "tokio"] }
libp2p-swarm-test = { path = "$TREE/swarm-test" }
libp2p-identity = { version = "0.3.0", features = ["rand"] }
tokio = { version = "1.53", default-features = false, features = ["macros", "rt-multi-thread", "time", "sync"] }
futures = "0.3"

[patch.crates-io]
libp2p-identity = { path = "$TREE/identity" }

[profile.release]
debug = 1
TOML
cp "$HERE/../integration/Cargo.lock" "$W/Cargo.lock"
CARGO_TARGET_DIR="${PERFX_TARGET:-$W/target}" cargo build --release --quiet --manifest-path "$W/Cargo.toml"
cp "${PERFX_TARGET:-$W/target}/release/kad-perfx" "$OUT"
rm -rf "$W"
echo "built $OUT against $TREE"

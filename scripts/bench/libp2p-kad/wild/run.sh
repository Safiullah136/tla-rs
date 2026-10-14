#!/usr/bin/env bash
# [K8-3] In-the-wild trigger counts: the instrumented copy of upstream (instrument.py, log-only) on the public IPFS DHT
# for SECS seconds. Usage: run.sh [SECS=600]
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"
source "$HERE/../fork/env.sh"
TREE="$HERE/../out/wild/rust-libp2p"
python3 "$HERE/instrument.py" "$ROOT/third_party/rust-libp2p" "$TREE" >/dev/null
OUT="$HERE/../target/wild"; mkdir -p "$OUT/src"
cp "$HERE/main.rs" "$OUT/src/main.rs"
cat > "$OUT/Cargo.toml" <<TOML
[package]
name = "kad-wild"
version = "0.0.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
libp2p = { path = "$TREE/libp2p", features = ["tokio", "dns", "kad", "noise", "tcp", "yamux", "rsa", "ed25519"] }
tokio = { version = "1.53", features = ["macros", "rt-multi-thread", "time"] }
futures = "0.3"
anyhow = "1.0"
bs58 = "0.5"

[patch.crates-io]
libp2p-identity = { path = "$TREE/identity" }
TOML
(cd "$OUT" && cargo build -q --release 2>&1 | grep -E "^error" -A9)
"$OUT/target/release/kad-wild" "${1:-600}"

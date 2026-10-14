#!/usr/bin/env bash
# [K8-2] Interoperability with go-libp2p-kad-dht (v0.42.2, go-libp2p v0.50.0; go/go.mod): N Go DHT servers and one
# rust-libp2p Kademlia node built against TREE's kad crate (upstream, or the fork whose kad crate is the verified port)
# exchange records, provider records and lookups on localhost. Usage: run.sh TREE TAG [RUNS]
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
source "$HERE/../fork/env.sh"
TREE="$(cd "$1" && pwd)"; TAG="$2"; RUNS="${3:-1}"
OUT="$HERE/../target/interop-$TAG"; mkdir -p "$OUT/src"
cp "$HERE/rust/main.rs" "$OUT/src/main.rs"
cat > "$OUT/Cargo.toml" <<TOML
[package]
name = "kad-interop"
version = "0.0.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
libp2p = { path = "$TREE/libp2p", features = ["tokio", "kad", "noise", "tcp", "yamux", "macros"] }
tokio = { version = "1.53", features = ["macros", "rt-multi-thread", "time", "fs"] }
futures = "0.3"
anyhow = "1.0"
sha2 = "0.10"

[patch.crates-io]
libp2p-identity = { path = "$TREE/identity" }
TOML
(cd "$OUT" && cargo build -q --release 2>&1 | grep -E "^error" -A7)
export GOPATH="${INTEROP_GOPATH:-$HERE/../out/gopath}" GOFLAGS=-modcacherw GOTOOLCHAIN=auto
(cd "$HERE/go" && go build -o "$OUT/go-interop" . )
for i in $(seq 1 "$RUNS"); do
  X="$OUT/xch-$i"; rm -rf "$X"; mkdir -p "$X"
  "$OUT/go-interop" -n 3 -dir "$X" -wait 240s > "$X/go.log" 2>&1 &
  GP=$!
  timeout 300 "$OUT/target/release/kad-interop" "$X" > "$X/rust.log" 2>&1; echo "rust rc=$?" >> "$X/rust.log"
  wait $GP
  grep -hE '^(GO|RUST)|rc=' "$X/go.log" "$X/rust.log" | sed "s/^/INTEROP $TAG ext=${INTEROP_EXTERNAL:-0} run=$i /"
done

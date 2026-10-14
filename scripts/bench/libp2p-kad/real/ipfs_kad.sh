#!/usr/bin/env bash
# [K8-1] rust-libp2p's ipfs-kad example against the public IPFS DHT (mostly go-libp2p-kad-dht nodes), built from a
# rust-libp2p tree (upstream, or the fork whose kad crate is the verified port). Each run: `get-peers` (a lookup of a
# random peer id) and `put-pk-record` (a record PUT with quorum 3). Usage: ipfs_kad.sh TREE TAG RUNS
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
source "$HERE/../fork/env.sh"
TREE="$(cd "$1" && pwd)"; TAG="$2"; RUNS="${3:-5}"
export CARGO_TARGET_DIR="$HERE/../target/real-$TAG"
(cd "$TREE" && cargo build -q --release -p ipfs-kad-example 2>&1 | grep -E "^error" -A5)
BIN="$CARGO_TARGET_DIR/release/ipfs-kad-example"
for i in $(seq 1 "$RUNS"); do
  for cmd in get-peers put-pk-record; do
    t0=$(date +%s.%N)
    out=$(timeout 400 "$BIN" "$cmd" 2>&1); rc=$?
    t1=$(date +%s.%N)
    peers=$(printf '%s\n' "$out" | grep -c 'PeerId(')
    last=$(printf '%s\n' "$out" | grep -E 'Successfully|Query finished|Error|error|panicked' | head -1 | cut -c1-120)
    printf 'REAL %s run=%s cmd=%s rc=%s secs=%.1f peers=%s :: %s\n' "$TAG" "$i" "$cmd" "$rc" "$(echo "$t1 - $t0" | bc)" "$peers" "$last"
  done
done

#!/usr/bin/env bash
# [K5] Generate the rust-libp2p fork whose kad crate is the verified port (docs/ghost-log/libp2p/roadmap.md K5):
# OUT/rust-libp2p is a copy of third_party/rust-libp2p whose protocols/kad/src is src/ports/kad (with the spec
# src/protocol/Kademlia), the shims mapped to the real crates (fork_shims.py), imports of ghost items guarded for a
# plain `cargo build` (fork_ghost_imports.py). Usage: make_fork.sh [OUT=../out/fork]
set -euo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$G/../../../.." && pwd)"; OUT="${1:-$G/../out/fork}"
rm -rf "$OUT"; mkdir -p "$OUT"
rsync -a --exclude .git --exclude target "$ROOT/third_party/rust-libp2p/" "$OUT/rust-libp2p/"
K="$OUT/rust-libp2p/protocols/kad"
python3 "$G/fork_layout.py" "$K" "$ROOT/src/ports/kad" "$ROOT/src/protocol/Kademlia"
python3 "$G/fork_ghost_imports.py" "$K/src"
# the shims: the real crates (fork/shims), but for `std_specs` (the port's std forwards) and `serde`
for f in "$G"/shims/*.rs; do cp "$f" "$K/src/shims/$(basename "$f")"; done
# the generated protobuf types: the original file (the seed dropped prost's derives; the codec is trusted, KG7)
cp "$ROOT/third_party/rust-libp2p/protocols/kad/src/generated/dht.pb.rs" "$K/src/generated/dht.pb.rs"
python3 "$G/fork_derives.py" "$ROOT/third_party/rust-libp2p/protocols/kad/src" "$K/src" behaviour.rs record/store.rs
# `#[verifier::loop_isolation(..)]` on a loop is Verus's only
grep -rl 'verifier::loop_isolation' "$K/src" | xargs -r sed -i '/#\[verifier::loop_isolation(false)\]/d'
# [perf, P-K2] so is `#[verifier::allow_complex_invariants]` on a loop
grep -rl 'verifier::allow_complex_invariants' "$K/src" | xargs -r sed -i '/#\[verifier::allow_complex_invariants\]/d'
grep -rl '^#\[verifier::external\]$' "$K/src" | xargs -r sed -i 's/^#\[verifier::external\]$/#[cfg_attr(verus_keep_ghost, verifier::external)]/'
echo "fork ready: $K"

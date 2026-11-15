#!/usr/bin/env bash
# [QD7-1] The port alone as a plain cargo crate (vstd as a dependency, ghost code erased): OUT/portcheck. Checks that
# the verified code compiles without Verus before it goes into the fork. As openraft's make_portcheck.sh.
#   make_portcheck.sh [OUT]   then: (cd OUT/portcheck && cargo build)
set -euo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$G/../../../.." && pwd)"; OUT="${1:-/dev/shm/zihao-qdrant/fork}/portcheck"
rm -rf "$OUT/src"; mkdir -p "$OUT/src/ports" "$OUT/src/protocol"
cp -r "$ROOT/src/ports/qdrant" "$OUT/src/ports/qdrant"
cp -r "$ROOT/src/protocol/Qdrant" "$OUT/src/protocol/Qdrant"
printf 'pub mod qdrant;\n' > "$OUT/src/ports/mod.rs"
printf '#[allow(non_snake_case)]\npub mod Qdrant;\n' > "$OUT/src/protocol/mod.rs"
cat > "$OUT/src/lib.rs" <<'RS'
#![allow(unused_imports, unused_attributes, unused_variables, unused_mut, dead_code, non_snake_case, unused_must_use, unexpected_cfgs)]
pub mod ports;
pub mod protocol;
RS
cat > "$OUT/Cargo.toml" <<'TOML'
[package]
name = "portcheck"
version = "0.1.0"
edition = "2021"
[dependencies]
vstd = { git = "https://github.com/verus-lang/verus.git", rev = "7d829946231d6413a398f6e4160cdfe951261dad" }
TOML
# [QD5b, QD5c] the host names the raft-rs port's `Entry`, `EntryType`, `RawNode` and `Storage`, which this crate does
# not carry; the host is not mounted in the fork, so the check leaves the host module out
sed -i '/^pub mod host;/d' "$OUT/src/ports/qdrant/mod.rs"; rm -rf "$OUT/src/ports/qdrant/host"
python3 "$G/fork_ghost_imports.py" "$OUT/src/ports/qdrant" "$OUT/src/protocol/Qdrant"
{ grep -rl '^\s*#\[verifier::external\]\s*$' "$OUT/src" || true; } | xargs -r sed -i -E 's/^(\s*)#\[verifier::external\]\s*$/\1#[cfg_attr(verus_keep_ghost, verifier::external)]/'
echo "portcheck: $OUT"

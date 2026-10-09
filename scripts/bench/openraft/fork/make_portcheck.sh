#!/usr/bin/env bash
# [O6 fork, step 1] The port alone as a plain cargo crate (vstd as a dependency, ghost code erased):
# OUT/portcheck. Checks that the verified code compiles without Verus before it goes into the fork.
set -euo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$G/../../../.." && pwd)"; OUT="${1:-$G/out}/portcheck"
rm -rf "$OUT/src"; mkdir -p "$OUT/src/ports" "$OUT/src/protocol" "$OUT/src/common/collections"
cp -r "$ROOT/src/ports/openraft" "$OUT/src/ports/openraft"; rm -f "$OUT/src/ports/openraft/compose_bridge.rs"
cp -r "$ROOT/src/protocol/RaftOR" "$OUT/src/protocol/RaftOR"
cp "$ROOT/src/common/collections/sets.rs" "$OUT/src/common/collections/sets.rs"
printf 'pub mod openraft;\n' > "$OUT/src/ports/mod.rs"
printf '#[allow(non_snake_case)]\npub mod RaftOR;\n' > "$OUT/src/protocol/mod.rs"
printf 'pub mod sets;\n' > "$OUT/src/common/collections/mod.rs"
printf 'pub mod collections;\n' > "$OUT/src/common/mod.rs"
cat > "$OUT/src/lib.rs" <<'RS'
#![allow(unused_imports, unused_attributes, unused_variables, unused_mut, dead_code, non_snake_case, unused_must_use, unexpected_cfgs)]
pub mod ports;
pub mod protocol;
pub mod common;
RS
cat > "$OUT/Cargo.toml" <<'TOML'
[package]
name = "portcheck"
version = "0.1.0"
edition = "2021"
[dependencies]
vstd = { git = "https://github.com/verus-lang/verus.git", rev = "3cf18325f0fd0c3040fbdec8c0f2255c0504c91a" }
TOML
python3 "$G/fork_ghost_imports.py" "$OUT/src/ports/openraft" "$OUT/src/protocol/RaftOR"
grep -rl '^\s*#\[verifier::external\]\s*$' "$OUT/src" | xargs -r sed -i -E 's/^(\s*)#\[verifier::external\]\s*$/\1#[cfg_attr(verus_keep_ghost, verifier::external)]/'
echo "portcheck: $OUT"

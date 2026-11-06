#!/usr/bin/env bash
# [Q6] Generate the quinn fork whose quinn-proto stream core is the verified port (docs/ghost-log/quinn/roadmap.md Q6):
# OUT/quinn is a copy of third_party/quinn (the pin) with the core files replaced (fork_layout.py), imports of ghost
# items guarded for a plain `cargo build` (fork_ghost_imports.py), and Verus-only loop attributes dropped.
# Usage: make_fork.sh [OUT=../out/fork]
set -euo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$G/../../../.." && pwd)"; OUT="${1:-$G/../out/fork}"
rm -rf "$OUT"; mkdir -p "$OUT"
rsync -a --exclude .git --exclude target "$ROOT/third_party/quinn/" "$OUT/quinn/"
python3 "$G/fork_layout.py" "$OUT/quinn" "$ROOT/src/ports/quinn" "$ROOT/src/protocol/Quic"
P="$OUT/quinn/quinn-proto/src"
python3 "$G/fork_ghost_imports.py" "$P" "$ROOT/src/ports/quinn" \
  $(cd "$P" && for f in connection/streams/{state,mod,recv,send,couple}.rs connection/{assembler,send_buffer}.rs range_set/btree_range_set.rs; do echo "$P/$f"; done) \
  $(find "$P/qspec" -name '*.rs')
# loop attributes are Verus's only
grep -rlE 'verifier::(loop_isolation|allow_complex_invariants)' "$P" | xargs -r sed -i -E '/#\[verifier::(loop_isolation\(false\)|allow_complex_invariants)\]/d'
grep -rl '^#\[verifier::external\]$' "$P" | xargs -r sed -i 's/^#\[verifier::external\]$/#[cfg_attr(verus_keep_ghost, verifier::external)]/'
echo "fork ready: $OUT/quinn"

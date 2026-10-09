#!/usr/bin/env bash
# [N6] Generate the smoltcp fork whose TCP socket and storage are the verified port (port-audit.md
# §6.2): OUT/smoltcp is a copy of third_party/smoltcp with the port in place of socket/tcp* and
# storage/{assembler,ring_buffer}.rs (fork_layout.py) and the original's unit tests carried over.
# Usage: make_fork.sh [OUT=out]
set -euo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$G/../../../.." && pwd)"; OUT="${1:-$G/out}"
rm -rf "$OUT/smoltcp"; mkdir -p "$OUT"
cp -r "$ROOT/third_party/smoltcp" "$OUT/smoltcp"; rm -rf "$OUT/smoltcp/target" "$OUT/smoltcp/.git"
python3 "$G/fork_layout.py" "$ROOT" "$OUT/smoltcp"
F="$OUT/smoltcp/src"
# imports of spec / proof items move under a `#[cfg(verus_only)]` guard (erased in a plain build)
python3 "$G/fork_ghost_imports.py" "$F/socket" "$F/storage" "$F/protocol"
echo "fork ready: $OUT/smoltcp"

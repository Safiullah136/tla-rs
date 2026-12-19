#!/usr/bin/env bash
# Contract-conformance tests for trusted bodies (roadmap A13 item 5): the real
# code against its `external_body` contract. Usage: run.sh
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus}"
OUT="$HERE/../out"; mkdir -p "$OUT"
( cd "$OUT" && "$VERUS" "$HERE/conformance.rs" --compile --no-verify -C opt-level=3 >/dev/null )
"$OUT/conformance"

#!/usr/bin/env bash
# The TiKV slice's regression harness (roadmap §5, acceptance point 3): the verified drivers on an in-memory engine
# over fixed scenarios; the trace must match the recorded one. Usage: run.sh [--record]
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus-1012}"
OUT="$HERE/out"; mkdir -p "$OUT"
( cd "$OUT" && "$VERUS" "$HERE/harness.rs" --compile --no-verify -C opt-level=1 >"$OUT/build.log" 2>&1 ) || { tail -40 "$OUT/build.log"; exit 1; }
"$OUT/harness" > "$OUT/trace.txt"
if [ "${1:-}" = "--record" ]; then cp "$OUT/trace.txt" "$HERE/expected.txt"; echo "recorded $(wc -l < "$HERE/expected.txt") lines"; exit 0; fi
if cmp -s "$OUT/trace.txt" "$HERE/expected.txt"; then echo "PASS ($(wc -l < "$OUT/trace.txt") lines identical)"; else echo FAIL; diff "$HERE/expected.txt" "$OUT/trace.txt" | head -20; exit 1; fi

#!/usr/bin/env bash
# Verify the scan and its ghost-log theorem, execute it, compare actual upstream,
# and require semantic mutants to fail. No --no-verify or trusted proof bodies.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
HERE="$ROOT/scripts/bench/libp2p-kad"
OUT="$HERE/out"
VERUS="${VERUS:-verus}"
mkdir -p "$OUT"
bash "$ROOT/scripts/fetch_libp2p_kad.sh"
"$VERUS" "$HERE/verify.rs" --compile -o "$OUT/scan" --triggers-mode silent
"$OUT/scan"
bash "$HERE/run.sh"
python3 "$HERE/differential.py" "$OUT/scan" "$HERE/target/build/debug/kad-upstream-witness"
python3 "$HERE/controls.py" "$VERUS"

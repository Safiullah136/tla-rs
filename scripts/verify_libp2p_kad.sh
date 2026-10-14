#!/usr/bin/env bash
# Verify executable ports and ghost-log composition, exercise whole source
# counterexamples/corrections, compare state traces, reject semantic mutants.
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
python3 "$HERE/integration/prepare.py"
cargo build --locked --quiet --manifest-path "$HERE/target/integration/Cargo.toml"
ORIGINAL="$HERE/target/integration/target/debug/kad-integration-witness"
"$ORIGINAL"
"$ORIGINAL" --routing
"$ORIGINAL" --records
python3 "$HERE/integration/prepare.py" --corrected
cargo build --locked --quiet --manifest-path "$HERE/target/integration-fixed/Cargo.toml"
CORRECTED="$HERE/target/integration-fixed/target/debug/kad-integration-witness"
"$CORRECTED"
"$CORRECTED" --routing
"$CORRECTED" --records
cargo test --locked --quiet --manifest-path "$HERE/target/integration-fixed/Cargo.toml" --lib
python3 "$HERE/lifecycle.py" "$OUT/scan" "$ORIGINAL" "$CORRECTED"
python3 "$HERE/controls.py" "$VERUS"

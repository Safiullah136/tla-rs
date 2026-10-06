#!/usr/bin/env bash
# Verify the independent model, decoded source port, coupling and history theorem.
# Native TiKV/codec fidelity is exercised separately by the comparison runner.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS="${VERUS:-verus}"
exec "$VERUS" --triggers-mode silent "$@" "$ROOT/scripts/bench/tikv-2pc/refinement.rs"

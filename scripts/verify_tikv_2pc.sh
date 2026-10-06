#!/usr/bin/env bash
# Verify the independent 2PC model, its unbounded proofs and reachable witnesses.
# This does not build/verify TiKV or a port. VERUS selects the installed verifier.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS="${VERUS:-verus}"
exec "$VERUS" --triggers-mode silent "$@" "$ROOT/scripts/bench/tikv-2pc/verify.rs"

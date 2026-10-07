#!/usr/bin/env bash
# Verify the independent RFC 9293 model, decoded smoltcp port, coupling and
# byte-stream history theorem. Native fidelity is exercised separately by the
# comparison runner under scripts/bench/smoltcp/.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS="${VERUS:-verus}"
exec "$VERUS" --triggers-mode silent -V spinoff-all "$@" "$ROOT/scripts/bench/smoltcp/refinement.rs"

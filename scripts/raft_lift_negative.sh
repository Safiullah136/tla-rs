#!/usr/bin/env bash
# Negative control for the raw-behavior lift (src/protocol/Raft/refinement_proof/lift.rs).
#
# Copies src/ to a temporary directory, injects into the distributed step relation
# (RaftServerStepWithNetwork) a clause that constrains the step through ghost state:
# committed entries must match the ghost commit log. This is the shape of the
# upstream tla-rs certificate stipulation (7b561ff4, removed in 099f5dea). The lift
# must then fail: a raw step no longer lifts to a proof-model step.
#
#   scripts/raft_lift_negative.sh [verus]      (default: ~/.local/verus-shim/verus)
# Exit 0 when the baseline verifies and the injected copy fails at the step assertion.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS="${1:-$HOME/.local/verus-shim/verus}"
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
run() { (cd "$1" && "$VERUS" --crate-type=dylib src/lib.rs \
    --verify-module protocol::Raft::refinement_proof::lift --triggers-mode silent 2>&1 || true); }

base="$(run "$ROOT")"
echo "$base" | grep -q 'verification results:: [0-9]* verified, 0 errors' \
  || { echo "baseline does not verify"; echo "$base" | grep -E 'verification results|^error'; exit 1; }
echo "baseline:  $(echo "$base" | grep -o 'verification results.*')"

cp -r "$ROOT/src" "$TMP/src"
python3 -I - "$TMP/src/protocol/Raft/refinement_proof/state_machine.rs" <<'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1]); s = p.read_text()
old = """            &&& ghost_step(ds, ds_, server_id, s, s_, c, sent_packets)
        }"""
new = """            &&& ghost_step(ds, ds_, server_id, s, s_, c, sent_packets)
            &&& (forall |k: int| #![trigger s_.log[k]] 0 <= k < s_.commit_index && k < s_.log.len() && k < ds_.commit_log.len()
                ==> s_.log[k] == ds_.commit_log[k])
        }"""
assert s.count(old) == 1, "injection point changed"
p.write_text(s.replace(old, new))
PY
neg="$(run "$TMP")"
echo "injected:  $(echo "$neg" | grep -o 'verification results.*')"
if echo "$neg" | grep -q ' 0 errors'; then echo "FAILED: the lift still verifies with a constraining step"; exit 1; fi
echo "$neg" | grep -A2 '^error: assertion failed' | grep -- '-->' | head -1
echo "ok: the lift rejects a step relation that constrains through ghost state"

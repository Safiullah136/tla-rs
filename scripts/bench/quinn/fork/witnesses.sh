#!/usr/bin/env bash
# [Q6] Run the witnesses W1-W9 (scripts/bench/quinn/witness) against the fork: each test appended to the fork's
# connection/streams/state.rs test module, as run.sh does for an unmodified revision; the file is restored after.
# Usage: witnesses.sh [FORK=../out/fork/quinn]
set -uo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; FORK="${1:-$G/../out/fork/quinn}"
source "$G/env.sh"
F="$FORK/quinn-proto/src/connection/streams/state.rs"; cp "$F" "$F.orig"
for t in "$G"/../witness/w*.rs; do
  name=$(basename "$t" .rs)
  python3 - "$F.orig" "$t" "$F" <<'PY'
import sys
s = open(sys.argv[1]).read().rstrip()
assert s.endswith("}")
open(sys.argv[3], "w").write(s[:-1] + "\n    // ---- witness (appended) ----\n" + open(sys.argv[2]).read() + "}\n")
PY
  echo "== fork $name"
  (cd "$FORK" && cargo test -q -p quinn-proto --lib "$name" -- --nocapture 2>&1) | grep -E "^W[0-9]|^test result|panicked|^thread" | head -12
done
mv "$F.orig" "$F"

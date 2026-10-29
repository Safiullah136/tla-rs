#!/usr/bin/env bash
# [O6] Generate openraft's unit tests next to the port, build them with Verus (--no-verify --test) through
# the driver crate, run them, and compare with expected.txt (the by-design differences, with reasons).
# Usage: scripts/openraft_tests/run.sh [OUT_DIR]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUT="${1:-${TMPDIR:-/tmp}/openraft_tests}"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus}"
EXP="$ROOT/scripts/openraft_tests/expected.txt"
mkdir -p "$OUT"
python3 "$ROOT/scripts/port_openraft_tests.py"
for s in anyhow pretty_assertions; do
  "$VERUS" "$ROOT/scripts/openraft_tests/stubs/$s.rs" --crate-type=lib --crate-name "$s" --no-verify --compile -o "$OUT/lib$s.rlib" > "$OUT/stub_$s.log" 2>&1
done
"$VERUS" "$ROOT/scripts/openraft_tests/main.rs" --no-verify --compile --test -o "$OUT/openraft_tests" \
  --extern anyhow="$OUT/libanyhow.rlib" --extern pretty_assertions="$OUT/libpretty_assertions.rlib" -L "$OUT" \
  > "$OUT/build.log" 2>&1 || { echo "build failed: $(grep -c '^error' "$OUT/build.log") errors ($OUT/build.log)"; exit 1; }
SKIPS=()
while read -r kind name; do [ "$kind" = skip ] && SKIPS+=(--skip "ports::openraft::$name"); done < <(grep -v '^#' "$EXP")
"$OUT/openraft_tests" "${SKIPS[@]}" > "$OUT/run.log" 2>&1 || true
grep -E '^test result' "$OUT/run.log" | tail -1
python3 - "$OUT/run.log" "$EXP" <<'PY'
import re, sys
run = open(sys.argv[1]).read()
res = {m.group(1): m.group(2) for m in re.finditer(r"^test ports::openraft::(\S+?)(?: - should panic)? \.\.\. (ok|FAILED|ignored)$", run, re.M)}
exp = {}
for l in open(sys.argv[2]):
    if l.strip() and not l.startswith("#"):
        k, n = l.split(); exp[n] = k
unexpected_fail = [n for n, r in res.items() if r == "FAILED" and exp.get(n) != "fail"]
stale = [n for n, k in exp.items() if k == "fail" and res.get(n) != "FAILED"]
ok = sum(1 for r in res.values() if r == "ok")
print(f"ran {len(res)}: {ok} ok, {sum(1 for r in res.values() if r == 'FAILED')} failed "
      f"({len([n for n, k in exp.items() if k == 'fail'])} expected by design), "
      f"{len([n for n, k in exp.items() if k == 'skip'])} skipped by design")
for n in unexpected_fail: print("UNEXPECTED FAIL:", n)
for n in stale: print("STALE EXPECTATION (did not fail):", n)
sys.exit(1 if unexpected_fail or stale else 0)
PY

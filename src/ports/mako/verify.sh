#!/usr/bin/env bash
# verify.sh [--verus PATH] [extra verus args...]
#
# Verifies the Mako Raft core (core/, a separate crate, not a module of
# tla-rs) against the Raft spec it was proved against: this repository's
# src/ at the manifest's base_commit with the manifest's patches applied
# (spec/SPEC_VERSION.toml). The spec crate is rebuilt from git history, then
# checked file by file against the manifest's sha256 table, exported once,
# and imported by the core's proof (core/src/coupling.rs).
#
# Needs the Verus release the manifest names (--verus, else VERUS_PATH, else
# `verus` on PATH) and its Rust toolchain. Exits non-zero on any verification error, or
# if a function in the core is trusted (#[verifier::external_body]) without
# being listed in trusted.txt.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(git -C "$HERE" rev-parse --show-toplevel)"
VERUS="${VERUS_PATH:-verus}"
if [ "${1:-}" = "--verus" ]; then VERUS="$2"; shift 2; fi
MANIFEST="$HERE/spec/SPEC_VERSION.toml"
OUT="${SPEC_EXPORT_DIR:-$HERE/target/spec-export}"

field() { sed -n "s/^$1 = \"\(.*\)\"$/\1/p" "$MANIFEST"; }
BASE="$(field base_commit)"
WANT_VERUS="$(field verus_version)"
echo "verify: spec = $BASE + $(ls "$HERE"/spec/patches/*.patch | wc -l) patches; Verus $WANT_VERUS wanted, $("$VERUS" --version 2>&1 | sed -n 's/^ *Version: //p' | head -1) found"

if [ ! -s "$OUT/glr.vir" ] || [ ! -s "$OUT/libglr.rlib" ]; then
  echo "verify: rebuilding the spec crate (about a minute, once)"
  rm -rf "$OUT" && mkdir -p "$OUT"
  # src/, plus every other file a patch touches (a patch's doc hunks), so the
  # patches apply as they are
  touched="$(sed -n 's|^+++ b/||p' "$HERE"/spec/patches/*.patch | grep -v '^src/' | sort -u)"
  git -C "$REPO" archive "$BASE" src $touched | tar -x -C "$OUT"
  # plain patch, not git apply: $OUT sits inside this repository's tree
  for p in "$HERE"/spec/patches/*.patch; do patch -s -p1 --batch -d "$OUT" < "$p"; done
  # the spec files must be exactly the ones the proof was checked against
  bad=0
  while IFS= read -r line; do
    path="$(echo "$line" | sed -n 's/^"\([^"]*\)" = "\([0-9a-f]*\)"$/\1/p')"
    want="$(echo "$line" | sed -n 's/^"\([^"]*\)" = "\([0-9a-f]*\)"$/\2/p')"
    [ -n "$path" ] || continue
    got="$(sha256sum "$OUT/$path" | cut -d' ' -f1)"
    if [ "$got" != "$want" ]; then echo "verify: $path differs from the manifest"; bad=1; fi
  done < <(sed -n '/^\[sha256\]/,$p' "$MANIFEST")
  [ $bad -eq 0 ] || { rm -rf "$OUT"; exit 2; }
  (cd "$OUT" && "$VERUS" --crate-type=lib --crate-name glr src/lib.rs --no-verify \
       --export glr.vir --compile -o libglr.rlib > export.log 2>&1) \
    || { echo "verify: spec export failed, see $OUT/export.log"; exit 2; }
fi

LOG="$OUT/verify-core.log"
t0=$SECONDS
rc=0
"$VERUS" --crate-type=lib "$HERE/core/src/lib.rs" --extern glr="$OUT/libglr.rlib" \
  --import glr="$OUT/glr.vir" "$@" > "$LOG" 2>&1 || rc=$?
summary="$(grep -E "verification results::" "$LOG" | tail -1 || true)"
echo "verify: ${summary:-no summary} ($((SECONDS - t0)) s, log $LOG)"
if [ $rc -ne 0 ] || [ -z "$summary" ] || ! echo "$summary" | grep -q ' 0 errors'; then
  grep -E "^error" "$LOG" | sort | uniq -c | sort -rn | head -20 || true
  echo "verify: FAILED"; exit 1
fi

# the trusted surface (A16): every external_body / uninterp / admit of core/src is in trusted.txt with
# its reason, and nothing stale is
(cd "$REPO" && python3 scripts/trusted_manifest_lint.py --port src/ports/mako/core/src --manifest src/ports/mako/trusted.txt) \
  || { echo "verify: FAILED (trusted.txt)"; exit 1; }

# the generated gate and state view are current with their schemas (A16)
(cd "$REPO" && python3 scripts/gate_gen.py src/ports/mako/core/src/surface/gate_schema.json --check \
            && python3 scripts/views_gen.py src/ports/mako/core/src/surface/view_schema.json --check) \
  || { echo "verify: FAILED (a generated file is stale: regenerate from its schema)"; exit 1; }

# the audit surface (A16): the index docs/ghost-log/mako/audit-surface.md may not be exceeded. A second
# Verus run without verification dumps the VIR (about 30 s); skip with AUDIT_SURFACE=0.
if [ "${AUDIT_SURFACE:-1}" != "0" ]; then
  VIR="$OUT/vir"; rm -rf "$VIR"; mkdir -p "$VIR"
  "$VERUS" --crate-type=lib "$HERE/core/src/lib.rs" --extern glr="$OUT/libglr.rlib" --import glr="$OUT/glr.vir" \
    --no-verify --log vir --log vir-option=no_type --log-dir "$VIR" > "$OUT/vir.log" 2>&1 || true
  [ -s "$VIR/crate.vir" ] || { echo "verify: FAILED (no VIR for the audit surface, see $OUT/vir.log)"; exit 1; }
  (cd "$REPO" && python3 scripts/locality/parse_vir.py "$VIR/crate.vir" "$VIR/funcs.json" > /dev/null \
     && python3 scripts/locality/audit_surface.py "$VIR/funcs.json" mako --check docs/ghost-log/mako/audit-surface.md) \
    || { echo "verify: FAILED (audit surface)"; exit 1; }
  rm -f "$VIR/crate.vir"
fi
echo "verify: ok"

#!/usr/bin/env bash
# Port-vs-original timely progress benchmark (port-audit §6). One shared body
# (bench_common.rs) is compiled twice: against the pinned timely checkout via
# cargo, and against src/ports/timely via `verus --compile --no-verify`.
#
#   scripts/bench/timely/run.sh [VERUS] [CARGO]
#   BENCH_ONLY=alloc|batch|antichain|tracker|subgraph scripts/bench/timely/run.sh
#
# A third build, "original+vecsmall", is the original timely with smallvec
# replaced by the port's Vec-backed SmallVec (origbench-vecsmall, smallvec-vec):
# it isolates the T10 substitution from everything else the port changed.
# Needs third_party/timely (scripts/fetch_timely.sh). All binaries are pinned
# to one core with taskset.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VERUS="${1:-${VERUS:-$HOME/.local/verus-shim/verus}}"
CARGO="${2:-${CARGO:-cargo}}"
OUT="$HERE/out"; mkdir -p "$OUT"
CORE="${BENCH_CORE:-8}"

echo "== building original (cargo release)"
( cd "$HERE/origbench" && "$CARGO" build --release --quiet )
echo "== building original+vecsmall (cargo release, smallvec patched)"
( cd "$HERE/origbench-vecsmall" && "$CARGO" build --release --quiet )
echo "== building port (verus --compile --no-verify -C opt-level=3)"
( cd "$OUT" && "$VERUS" "$HERE/vbench.rs" --compile --no-verify -C opt-level=3 >/dev/null )

echo "== original"; taskset -c "$CORE" "$HERE/origbench/target/release/origbench" | tee "$OUT/original.txt"
echo "== original+vecsmall"; taskset -c "$CORE" "$HERE/origbench-vecsmall/target/release/origbench-vecsmall" | tee "$OUT/original-vecsmall.txt"
echo "== port";     taskset -c "$CORE" "$OUT/vbench"                              | tee "$OUT/port.txt"
paste -d, <(cut -d, -f1,3 "$OUT/original.txt") <(cut -d, -f3 "$OUT/original-vecsmall.txt") <(cut -d, -f3 "$OUT/port.txt") | sed '1i benchmark,original ns/op,original+vecsmall ns/op,port ns/op' | column -s, -t | tee "$OUT/summary.txt"

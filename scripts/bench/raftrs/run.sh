#!/usr/bin/env bash
# Port-vs-original raft-rs benchmark (audit §7). One shared body
# (bench_common.rs) is compiled twice: against the pinned tikv/raft-rs checkout
# via cargo, and against src/ports/raftrs via `verus --compile --no-verify`.
#
#   scripts/bench/raftrs/run.sh [VERUS] [CARGO]      # defaults below
#   BENCH_ONLY=propose|cluster scripts/bench/raftrs/run.sh
#
# Needs third_party/raft-rs (scripts/fetch_raftrs.sh). Both binaries are pinned
# to one core with taskset; glibc heap trimming is disabled for both so that
# allocator top-of-heap thrash (see §7) does not dominate the payload-size sweep.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VERUS="${1:-${VERUS:-$HOME/.local/verus-shim/verus}}"
CARGO="${2:-${CARGO:-cargo}}"
OUT="$HERE/out"; mkdir -p "$OUT"
export GLIBC_TUNABLES=glibc.malloc.trim_threshold=4294967295:glibc.malloc.top_pad=67108864

echo "== building original (cargo release, default features = protobuf-codec)"
( cd "$HERE/origbench" && "$CARGO" build --release --quiet )
echo "== building port (verus --compile --no-verify -C opt-level=3)"
( cd "$OUT" && "$VERUS" "$HERE/vbench.rs" --compile --no-verify -C opt-level=3 >/dev/null )

echo "== original"; taskset -c 8 "$HERE/origbench/target/release/origbench" | tee "$OUT/original.txt"
echo "== port";     taskset -c 8 "$OUT/vbench"                              | tee "$OUT/port.txt"

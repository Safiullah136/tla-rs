#!/usr/bin/env bash
# [QD7-3] CSM micro-benchmark, the pin vs the fork (docs/ghost-log/qdrant/perf.md §2): csm_bench.rs appended to
# tests/ops/transfer.rs of both trees, built with `--profile perf` (release without LTO), run REPS times alternating
# the two builds; per operation the median of the runs' medians, and fork/orig.
#   run.sh [reps=5] [n=20000]   (after make_fork.py --out $D/tree-fork; the pin tree is created here)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"
REPS="${1:-5}"; export CSM_BENCH_N="${2:-20000}"
D=/dev/shm/zihao-qdrant; PIN="$(sed -n 's/^commit=//p' "$ROOT/third_party/qdrant.lock")"
[ -d "$D/tree-orig" ] || git -C "$ROOT/third_party/qdrant" worktree add -q --detach "$D/tree-orig" "$PIN"
F=lib/storage/src/content_manager/consensus_state_machine/tests/ops/transfer.rs
for t in orig fork; do
  git -C "$D/tree-$t" checkout -q -- "$F"; cat "$HERE/csm_bench.rs" >> "$D/tree-$t/$F"
  [ -d "$D/target-$t" ] || cp -r "$D/target-pin" "$D/target-$t"
done
source "$ROOT/scripts/bench/qdrant/env.sh"
for t in orig fork; do
  (cd "$D/tree-$t" && CARGO_TARGET_DIR="$D/target-$t" cargo test -q --profile perf -p storage --lib --no-run 2>&1 | tail -1)
done
bin() { ls -t "$D/target-$1"/perf/deps/storage-* | grep -v '\.d$' | head -1; }
OB="$(bin orig)"; FB="$(bin fork)"; echo "orig: $OB"; echo "fork: $FB"
OUT="$(mktemp -d)"
for r in $(seq "$REPS"); do
  "$OB" csm_bench --nocapture --test-threads 1 2>/dev/null | grep -o 'BENCH op=.*' > "$OUT/orig.$r"
  "$FB" csm_bench --nocapture --test-threads 1 2>/dev/null | grep -o 'BENCH op=.*' > "$OUT/fork.$r"
done
python3 - "$OUT" "$REPS" <<'PY'
import sys, re, statistics, glob
out, reps = sys.argv[1], int(sys.argv[2])
def load(t):
    d = {}
    for r in range(1, reps + 1):
        for line in open(f"{out}/{t}.{r}"):
            m = re.match(r"BENCH op=(\S+) median_ns=(\d+) p90_ns=(\d+)", line)
            d.setdefault(m.group(1), []).append(int(m.group(2)))
    return d
o, f = load("orig"), load("fork")
print(f"{'operation':28} {'orig ns':>9} {'fork ns':>9} {'fork/orig':>9}   runs (orig | fork)")
for k in o:
    om, fm = statistics.median(o[k]), statistics.median(f[k])
    print(f"{k:28} {om:9.0f} {fm:9.0f} {fm/om:9.2f}   {o[k]} | {f[k]}")
PY

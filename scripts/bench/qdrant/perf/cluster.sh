#!/usr/bin/env bash
# [QD7-4] Consensus operations on a local three-node cluster, the pin vs the fork (perf.md §4). Builds the `qdrant`
# binary of both trees with `--profile perf`, then REPS times alternating: start three nodes of one build (storage on
# the RAM disk), run cluster_ops.py N times through node 1, stop the nodes (by their recorded PIDs), next build.
#   cluster.sh [reps=3] [n=30]   (after perf/run.sh created both trees)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"
REPS="${1:-3}"; N="${2:-30}"; D=/dev/shm/zihao-qdrant; BASE=46300
source "$ROOT/scripts/bench/qdrant/env.sh"
for t in orig fork; do
  (cd "$D/tree-$t" && CARGO_TARGET_DIR="$D/target-$t" cargo build -q --profile perf --bin qdrant 2>&1 | tail -1)
done
OUT="$D/cluster-out"; mkdir -p "$OUT"
run_one() {
  local t=$1 r=$2 bin="$D/target-$1/perf/qdrant" dir="$D/cluster-$1" pids=()
  for p in $((BASE + 13)) $((BASE + 15)) $((BASE + 23)) $((BASE + 25)) $((BASE + 33)) $((BASE + 35)); do
    if ss -ltn | grep -q ":$p "; then echo "port $p busy before round $t.$r" >&2; exit 1; fi
  done
  rm -rf "$dir"; mkdir -p "$dir"
  for k in 1 2 3; do
    local http=$((BASE + 10 * k + 3)) grpc=$((BASE + 10 * k + 4)) p2p=$((BASE + 10 * k + 5))
    local args=(--uri "http://127.0.0.1:$p2p"); [ "$k" = 1 ] || args+=(--bootstrap "http://127.0.0.1:$((BASE + 15))")
    mkdir -p "$dir/n$k"
    # `exec` all the way down, so that the recorded PID is the node's own
    (cd "$dir/n$k" && exec env QDRANT__CLUSTER__ENABLED=true QDRANT__SERVICE__HTTP_PORT=$http \
      QDRANT__SERVICE__GRPC_PORT=$grpc QDRANT__CLUSTER__P2P__PORT=$p2p QDRANT__STORAGE__STORAGE_PATH="$dir/n$k/storage" \
      QDRANT__STORAGE__SNAPSHOTS_PATH="$dir/n$k/snapshots" QDRANT__TELEMETRY_DISABLED=true QDRANT__LOG_LEVEL=WARN \
      setsid "$bin" "${args[@]}" > "$dir/n$k/log" 2>&1) &
    echo $! > "$dir/n$k/pid"
    pids+=("$(cat "$dir/n$k/pid")")
    sleep 2
  done
  for _ in $(seq 120); do
    n=$(curl -s "http://127.0.0.1:$((BASE + 13))/cluster" | python3 -c 'import sys,json; print(len(json.load(sys.stdin)["result"]["peers"]))' 2>/dev/null || echo 0)
    [ "$n" = 3 ] && break; sleep 1
  done
  python3 "$HERE/cluster_ops.py" $((BASE + 13)) "$N" > "$OUT/$t.$r" || true
  for p in "${pids[@]}"; do kill "$p" 2>/dev/null || true; done
  for p in "${pids[@]}"; do
    for _ in $(seq 30); do kill -0 "$p" 2>/dev/null || break; sleep 1; done
    kill -KILL "$p" 2>/dev/null || true
  done
  sleep 2
}
for r in $(seq "$REPS"); do run_one orig "$r"; run_one fork "$r"; done
python3 - "$OUT" "$REPS" <<'PY'
import sys, statistics
out, reps = sys.argv[1], int(sys.argv[2])
def load(t):
    d = {}
    for r in range(1, reps + 1):
        for line in open(f"{out}/{t}.{r}"):
            _, k, med, p90, n = line.split()
            d.setdefault(k, []).append(float(med))
    return d
o, f = load("orig"), load("fork")
print(f"{'operation':24} {'orig ms':>8} {'fork ms':>8} {'fork/orig':>9}   runs (orig | fork)")
for k in o:
    om, fm = statistics.median(o[k]), statistics.median(f[k])
    print(f"{k:24} {om:8.2f} {fm:8.2f} {fm/om:9.2f}   {o[k]} | {f[k]}")
PY

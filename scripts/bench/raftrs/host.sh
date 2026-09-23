#!/usr/bin/env bash
# A6 host: N verified nodes as separate processes on localhost, a TCP transport between them,
# proposals from every node, then a check that every node applied the same log prefix.
# Usage: host.sh [n=5] [duration_s=20] [cfg=1]
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus}"
N="${1:-5}"; DUR="${2:-20}"; CFG="${3:-1}"; BASE_PORT="${BASE_PORT:-47100}"
OUT="$HERE/out/host_run"; mkdir -p "$OUT"; rm -f "$OUT"/node_*.log "$OUT"/node_*.err
( cd "$HERE/out" && "$VERUS" "$HERE/host.rs" --compile --no-verify -C opt-level=3 >/dev/null )
peers=""
for i in $(seq 1 "$N"); do peers="${peers:+$peers,}$i=127.0.0.1:$((BASE_PORT + i))"; done
pids=()
for i in $(seq 1 "$N"); do
  "$HERE/out/host" --id "$i" --peers "$peers" --cfg "$CFG" --tick-ms 50 --propose-ms 20 --duration "$DUR" \
    --out "$OUT/node_$i.log" 2> "$OUT/node_$i.err" &
  pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done
cat "$OUT"/node_*.err
# state-machine safety, observed: pairwise, the shorter applied log is a prefix of the longer
fail=0
for i in $(seq 1 "$N"); do for j in $(seq $((i + 1)) "$N"); do
  a="$OUT/node_$i.log"; b="$OUT/node_$j.log"
  la=$(wc -l < "$a"); lb=$(wc -l < "$b"); m=$(( la < lb ? la : lb ))
  if ! cmp -s <(head -n "$m" "$a") <(head -n "$m" "$b"); then echo "DIVERGE n$i n$j (common prefix $m)"; fail=1; fi
done; done
# and each log is dense from index 1
for i in $(seq 1 "$N"); do
  if ! awk -v n="$i" 'BEGIN{e=1} {if ($1 != e) {print "GAP n" n " at " e " got " $1; exit 1}; e++}' "$OUT/node_$i.log"; then fail=1; fi
done
echo "applied per node: $(for i in $(seq 1 "$N"); do printf 'n%s=%s ' "$i" "$(wc -l < "$OUT/node_$i.log")"; done)"
[ "$fail" -eq 0 ] && echo "PASS: all $N nodes agree on the applied prefix" || { echo "FAIL"; exit 1; }

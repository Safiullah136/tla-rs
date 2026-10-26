#!/usr/bin/env bash
# [D5] timely's own examples on the original and on the fork (make_fork.sh), with 1, 2 and 4
# workers. Per run: the exit status, and the output with durations and rates removed, as a sorted
# multiset of lines (several workers print in any order). Latency loops (loopdemo, openloop) print
# measured latencies, and event_driven runs until killed (exit 124 on both), so only their exit
# status is compared. Usage: examples.sh ORIG_TIMELY FORK_TIMELY
# (each the path of a timely workspace, e.g. out/fork/timely).
set -uo pipefail
ORIG="${1:?original timely workspace}"; FORK="${2:?fork timely workspace}"
OUT="$(cd "$(dirname "$0")" && pwd)/../out/examples"; mkdir -p "$OUT"
for side in "$ORIG" "$FORK"; do ( cd "$side/timely" && cargo build --release --examples -p timely --quiet 2>&1 | grep -E "^error" ); done
norm() { python3 -c '
import re,sys
out=[]
for l in sys.stdin:
    l=re.sub(r"\d+(\.\d+)?(ns|µs|us|ms|s)\b","<t>",l)
    l=re.sub(r"rate: [0-9.e+-]+","rate: <r>",l)
    out.append(l.rstrip("\n"))
print("\n".join(sorted(out)))'; }
RUNS="
hello|-w|w
simple|||1
distinct|-w|w
wordcount|-w|w
rc|-w|w
unordered_input|||1
threadless|||1
columnar|||1
barrier|10000 -w|w
bfs|1000 5000 -w|w
exchange|1000 10 -w|w
hashjoin|100 1000 100 -w|w
pagerank|1000 5000 -w|w
pingpong|1000 100 -w|w
unionfind|1000 5000 100 -w|w
event_driven|10 10 -w|lat
loopdemo|1000 2 -w|lat
openloop|1000 2 -w|lat
"
pass=0; fail=0
while IFS='|' read -r ex args kind; do
  [ -z "$ex" ] && continue
  ws="1 2 4"; [ "$kind" = 1 ] && ws="0"
  for w in $ws; do
    a="$args"; [ "$w" != 0 ] && a="$args $w"
    for side in orig fork; do
      dir="$ORIG"; [ $side = fork ] && dir="$FORK"
      timeout 120 "$dir/target/release/examples/$ex" $a > "$OUT/${ex}_w${w}_$side.txt" 2>&1; echo $? > "$OUT/${ex}_w${w}_$side.rc"
    done
    ro=$(cat "$OUT/${ex}_w${w}_orig.rc"); rf=$(cat "$OUT/${ex}_w${w}_fork.rc")
    if [ "$kind" = lat ]; then same="(latency: status only)"; ok=$([ "$ro" = "$rf" ] && echo y || echo n)
    else
      if cmp -s <(norm < "$OUT/${ex}_w${w}_orig.txt") <(norm < "$OUT/${ex}_w${w}_fork.txt"); then same="output equal"; ok=$([ "$ro" = "$rf" ] && echo y || echo n)
      else same="OUTPUT DIFFERS"; ok=n; fi
    fi
    lines=$(wc -l < "$OUT/${ex}_w${w}_orig.txt")
    if [ $ok = y ]; then pass=$((pass+1)); echo "PASS $ex w=$w exit $ro/$rf $same ($lines lines)"; else fail=$((fail+1)); echo "FAIL $ex w=$w exit $ro/$rf $same ($lines lines)"; fi
  done
done <<< "$RUNS"
echo "$pass passed, $fail failed"

#!/usr/bin/env bash
# full run of the fork with the clone fix (4cc015a9): groups 1-3, then instruction counts
cd ~/tperf
python3 scripts/run_bench.py --orig orig --fork fork --out runs.csv --cpus 0-15 --groups 1,2,3 > run.log 2>&1
for cfg in "barrier|1000000|1" "barrier|1000000|16" "exchange|1000000 200|1" "pagerank|50000 500000|8" "bfs|10000000 100000000|1"; do IFS="|" read ex a w <<< "$cfg"; for rep in 0 1 2; do for b in orig fork; do r=$(taskset -c 0-15 perf stat -x, -e instructions:u,cycles:u ./$b/$ex $a -w $w 2>&1 >/dev/null | grep -E "instructions|cycles" | cut -d, -f1 | paste -sd,); echo "$ex,$a,$w,$b,$rep,$r" >> insn.csv; done; done; done
echo ALLDONE > full-done.txt

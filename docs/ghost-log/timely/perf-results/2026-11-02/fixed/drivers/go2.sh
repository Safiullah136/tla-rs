#!/usr/bin/env bash
# completes the interrupted run: event_driven and openloop (groups 1 and barrier are in runs.csv), then the counts
cd ~/tperf
python3 scripts/run_bench.py --orig orig --fork fork --out runs.csv --cpus 0-15 --groups 2,3 --examples event_driven,openloop > run2.log 2>&1
sudo sysctl -q kernel.perf_event_paranoid=1
for cfg in "barrier|1000000|1" "barrier|1000000|16" "exchange|1000000 200|1" "pagerank|50000 500000|8"; do IFS="|" read ex a w <<< "$cfg"; for rep in 0 1 2; do for b in orig fork; do r=$(taskset -c 0-15 perf stat -x, -e instructions:u,cycles:u ./$b/$ex $a -w $w 2>&1 >/dev/null | grep -E "instructions|cycles" | cut -d, -f1 | paste -sd,); echo "$ex,$a,$w,$b,$rep,$r" >> insn.csv; done; done; done
echo ALLDONE > done.txt

#!/usr/bin/env bash
# layout control, after go2.sh: two builds of the same original source (package 1's, package 2's), group 1 with
# perf stat; then bfs w=1 instruction counts of the original and the fork
cd ~/tperf
until [ -f done.txt ]; do sleep 30; done
tar -xzf orig1.tgz
python3 scripts/run_bench.py --orig orig1 --fork orig --out ctl.csv --cpus 0-15 --groups 1 --perf > ctl.log 2>&1
for rep in 0 1 2; do for b in orig fork; do r=$(taskset -c 0-15 perf stat -x, -e instructions:u,cycles:u ./$b/bfs 10000000 100000000 -w 1 2>&1 >/dev/null | grep -E "instructions|cycles" | cut -d, -f1 | paste -sd,); echo "bfs,10000000 100000000,1,$b,$rep,$r" >> insn.csv; done; done
echo ALLDONE > done3.txt

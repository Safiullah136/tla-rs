#!/usr/bin/env bash
# quick check of the clone fix: openloop at 16 workers, fork (4cc015a9) and the crate variant against the original
cd ~/tperf
./machine.sh > machine.txt 2>&1
sudo sysctl -q kernel.perf_event_paranoid=1
python3 scripts/run_bench.py --orig orig --fork fork --out q16.csv --cpus 0-15 --groups 3 --examples openloop --workers 16 > q.log 2>&1
python3 scripts/run_bench.py --orig orig --fork o1sv --out q16sv.csv --cpus 0-15 --groups 3 --examples openloop --workers 16 >> q.log 2>&1
for rep in 0 1; do for b in orig fork o1sv; do echo "$b $rep $(LD_PRELOAD=$PWD/mcount.so taskset -c 0-15 ./$b/openloop 16000000 5 -w 16 2>&1 >/dev/null | grep MCOUNT)" >> mcount.txt; done; done
echo ALLDONE > done.txt

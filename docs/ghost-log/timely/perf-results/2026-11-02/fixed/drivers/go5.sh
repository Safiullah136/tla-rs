#!/usr/bin/env bash
# after go4.sh: the fixed fork with the smallvec crate behind the shim's interface (diagnostic o1sv) against the
# original: openloop at 16 workers, barrier at 1 and 16; then perf profiles of openloop 16 workers, by source file
cd ~/tperf
until [ -f done4.txt ]; do sleep 30; done
tar -xzf o1sv.tgz
python3 scripts/run_bench.py --orig orig --fork o1sv --out sv.csv --cpus 0-15 --groups 3 --examples openloop --workers 16 > sv.log 2>&1
python3 scripts/run_bench.py --orig orig --fork o1sv --out sv.csv --cpus 0-15 --groups 2 --examples barrier --workers 1,16 >> sv.log 2>&1
for b in orig fork o1sv; do
  taskset -c 0-15 perf record -F 999 -o perf-$b.data ./$b/openloop 16000000 5 -w 16 > /dev/null 2>&1
  perf report -i perf-$b.data --no-children --sort srcfile --stdio 2>/dev/null | grep -v "^#" | grep -v "^$" | head -40 > prof-$b-srcfile.txt
  perf report -i perf-$b.data --no-children --sort sym --stdio 2>/dev/null | grep -v "^#" | grep -v "^$" | head -40 > prof-$b-sym.txt
done
echo ALLDONE > done5.txt

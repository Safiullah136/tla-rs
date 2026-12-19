#!/usr/bin/env bash
# exchange w=1 layout modes: hardware counters for the six builds, after go3.sh
cd ~/tperf
until [ -f done3.txt ]; do sleep 30; done
tar -xzf xbin.tgz
EV=cycles:u,instructions:u,ld_blocks.store_forward:u,ld_blocks_partial.address_alias:u,machine_clears.memory_ordering:u,idq.dsb_uops:u,idq.mite_uops:u,idq.ms_uops:u,frontend_retired.dsb_miss:u,br_misp_retired.all_branches:u,lsd.uops:u
for rep in 0 1 2; do for b in orig/exchange fork/exchange orig1/exchange xbin/fork1-exchange xbin/orig-al-exchange xbin/fork-al-exchange; do
  echo "## $b rep=$rep" >> counters.txt
  taskset -c 2 perf stat -x, -e $EV ./$b 1000000 200 -w 1 2>> counters.txt >/dev/null
done; done
for b in orig/exchange fork/exchange orig1/exchange xbin/fork1-exchange; do echo "## $b topdown" >> topdown.txt; taskset -c 2 perf stat -M TopdownL1,TopdownL2 ./$b 1000000 200 -w 1 2>> topdown.txt >/dev/null; done
echo ALLDONE > done4.txt

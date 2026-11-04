#!/usr/bin/env bash
# exchange w=1 layout modes, hardware counters (valid event names on this machine), after go5.sh
cd ~/tperf
until [ -f done5.txt ]; do sleep 20; done
A=cycles:u,instructions:u,topdown.slots:u,topdown.backend_bound_slots:u,topdown.bad_spec_slots:u,topdown.memory_bound_slots:u,idq_bubbles.core:u
B=cycles:u,ld_blocks.store_forward:u,ld_blocks.address_alias:u,machine_clears.memory_ordering:u,idq.dsb_uops:u,idq.mite_uops:u,lsd.uops:u,frontend_retired.dsb_miss:u
C=cycles:u,resource_stalls.sb:u,exe_activity.bound_on_stores:u,cycle_activity.stalls_total:u,dsb2mite_switches.penalty_cycles:u,int_misc.clear_resteer_cycles:u,uops_issued.any:u
for rep in 0 1; do for g in A B C; do for b in orig/exchange fork/exchange orig1/exchange xbin/fork1-exchange xbin/orig-al-exchange xbin/fork-al-exchange; do
  echo "## $b $g rep=$rep" >> counters2.txt
  taskset -c 2 perf stat -x, -e ${!g} ./$b 1000000 200 -w 1 2>> counters2.txt >/dev/null
done; done; done
echo ALLDONE > done6.txt

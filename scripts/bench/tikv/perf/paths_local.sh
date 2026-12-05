#!/usr/bin/env bash
S=/dev/shm/zh-path; O=$S/out; Y=$S/go-ycsb/bin/go-ycsb; W=$S/go-ycsb/workloads
snap() {  # name
  for p in 23180 23181 23182; do curl -s 127.0.0.1:$p/metrics; done | grep -v '^#' | grep -E '^tikv_grpc_msg_duration_seconds_count|^tikv_scheduler_stage_total|^tikv_storage_command_total|^tikv_scheduler_commands_pri_total|^tikv_pessimistic_lock_memory|^tikv_in_memory_pessimistic|^tikv_region_count|^tikv_raftstore_region_count' > $O/$1.tikv
  curl -s 127.0.0.1:13080/metrics | grep -E '^tidb_tikvclient_(async_commit|one_pc)|^tidb_tikvclient_txn_cmd_duration_seconds_count' > $O/$1.tidb
}
YP="-p tikv.pd=127.0.0.1:5379 -p tikv.type=txn -p recordcount=200000 -p operationcount=1000000000 -p threadcount=64"
snap 00-start
$Y load tikv -P $W/workloada -p tikv.pd=127.0.0.1:5379 -p tikv.type=txn -p recordcount=200000 -p threadcount=64 > $O/ycsb-load.txt 2>&1; echo "load $?"
snap 01-ycsb-load
i=2
for w in workloada workloadb workloadc workloadf; do
  timeout -s INT 20 $Y run tikv -P $W/$w $YP > $O/ycsb-$w.txt 2>&1; echo "$w $?"
  snap 0$i-ycsb-$w; i=$((i+1))
done
mysql -h 127.0.0.1 -P 7000 -u root -e "create database if not exists sbtest"
SB="--mysql-host=127.0.0.1 --mysql-port=7000 --mysql-user=root --mysql-db=sbtest --tables=16 --table-size=100000 --threads=64 --report-interval=0 --percentile=99 --mysql-ignore-errors=all"
sysbench oltp_read_write $SB prepare > $O/sb-prepare.txt 2>&1; echo "prepare $?"
snap 06-sb-prepare
i=7
for w in oltp_point_select oltp_read_write oltp_update_index; do
  sysbench $w $SB --time=20 run > $O/sb-$w.txt 2>&1; echo "$w $?"
  snap 0$i-sb-$w; i=$((i+1))
done
echo DONE

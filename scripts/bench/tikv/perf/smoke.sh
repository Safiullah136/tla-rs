#!/usr/bin/env bash
# [TiKV perf] Smoke test of one build on one machine (docs/ghost-log/tikv/perf.md §2): a tiup playground at v8.5.8
# (1 PD, 1 TiKV = the build's tikv-server, 1 TiDB), then a short go-ycsb load + run against TiKV's transactional API
# (client-go, optimistic) and short sysbench runs through TiDB (pessimistic, TiDB's default). Stops the playground by
# its PID.
#   smoke.sh TIKV_SERVER TAG [OUT_DIR]
set -u
BIN="$1"; TAG="$2"; OUT="${3:-$HOME/smoke}/$TAG"; mkdir -p "$OUT"
export PATH=$HOME/.tiup/bin:$PATH
YCSB=$HOME/go-ycsb/bin/go-ycsb; W=$HOME/go-ycsb/workloads
"$BIN" --version | head -3 > "$OUT/version.txt"

tiup playground v8.5.8 --tag "smoke-$TAG" --kv.binpath "$BIN" --db 1 --pd 1 --kv 1 --tiflash 0 --without-monitor \
  --host 127.0.0.1 > "$OUT/playground.log" 2>&1 < /dev/null &
PG=$!
echo "$PG" > "$OUT/playground.pid"
for i in $(seq 1 120); do
  grep -q "TiDB Playground Cluster is started" "$OUT/playground.log" && break
  if ! kill -0 "$PG" 2>/dev/null; then echo "playground exited"; tail -20 "$OUT/playground.log"; exit 1; fi
  sleep 2
done
grep -q "TiDB Playground Cluster is started" "$OUT/playground.log" || { echo "playground did not start"; kill "$PG"; exit 1; }
echo "[$TAG] playground up"

# go-ycsb, TiKV transactional API
Y="-p tikv.pd=127.0.0.1:2379 -p tikv.type=txn -p recordcount=100000 -p operationcount=100000 -p threadcount=32"
$YCSB load tikv -P $W/workloada $Y > "$OUT/ycsb-load.txt" 2>&1; echo "[$TAG] ycsb load exit $?"
for w in workloada workloadb workloadc workloadf; do
  $YCSB run tikv -P $W/$w $Y > "$OUT/ycsb-$w.txt" 2>&1; echo "[$TAG] ycsb $w exit $? $(grep -E '^(READ|UPDATE|READ_MODIFY_WRITE|TOTAL)  ' "$OUT/ycsb-$w.txt" | tr -s ' ' | cut -d' ' -f1-8 | tr '\n' ';')"
done

# sysbench through TiDB
mysql -h 127.0.0.1 -P 4000 -u root -e "create database if not exists sbtest" > "$OUT/mysql.txt" 2>&1
S="--mysql-host=127.0.0.1 --mysql-port=4000 --mysql-user=root --mysql-db=sbtest --tables=4 --table-size=10000 --threads=16 --time=20 --report-interval=0"
sysbench oltp_read_write $S prepare > "$OUT/sb-prepare.txt" 2>&1; echo "[$TAG] sysbench prepare exit $?"
for t in oltp_read_write oltp_update_index; do
  sysbench $t $S run > "$OUT/sb-$t.txt" 2>&1; echo "[$TAG] sysbench $t exit $? $(grep -E 'transactions:|queries:|errors:' "$OUT/sb-$t.txt" | tr -s ' ' | tr '\n' ';')"
done

kill "$PG"; wait "$PG" 2>/dev/null
grep -iE "panic|fatal" "$OUT/playground.log" | head -5
ls ~/.tiup/data/smoke-$TAG/tikv-0/tikv.log > /dev/null 2>&1 && grep -cE "\[FATAL\]|panicked" ~/.tiup/data/smoke-$TAG/tikv-0/tikv.log | sed "s/^/[$TAG] tikv FATAL\/panic lines: /"
echo "[$TAG] done"

#!/usr/bin/env bash
# P-3 end to end through TiDB (defaults: pessimistic mode, fair locking, async commit, 1PC).
# Session B locks row 1 and holds it; session A first writes row 2, then — as its LAST locking statement, so that no later
# statement fetches a newer for_update_ts — touches row 1: its lock request waits for B; B commits at C2; A is woken (fair
# locking resumes the request in force-lock mode: LockedWithConflict at C2) and A commits (one region: 1PC; async commit
# otherwise). Then A's commit timestamp is compared with C2 through TiDB's MVCC API.
# Usage: e2e.sh update|sfu [host] [port] [status-port]
#   update: A's last statement is `UPDATE t SET v = v + 1 WHERE id = 1` (its read is stale: TiDB should retry it)
#   sfu:    A's last statement is `SELECT v FROM t WHERE id = 1 FOR UPDATE` (the value comes back with the lock)
set -euo pipefail
MODE=${1:?update|sfu}; H=${2:-127.0.0.1}; P=${3:-4000}; SP=${4:-10080}
q() { mysql -h "$H" -P "$P" -u root -N -B -e "$1"; }
q "CREATE DATABASE IF NOT EXISTS p3; DROP TABLE IF EXISTS p3.t; CREATE TABLE p3.t (id INT PRIMARY KEY, v INT);
   INSERT INTO p3.t VALUES (1, 0), (2, 0);"
echo "== settings (fair locking, async commit, 1PC, txn mode)"
q "SELECT @@global.tidb_pessimistic_txn_fair_locking, @@global.tidb_enable_async_commit, @@global.tidb_enable_1pc, @@global.tidb_txn_mode"

case $MODE in
  update) LAST="UPDATE p3.t SET v = v + 1 WHERE id = 1;" ;;
  sfu)    LAST="SELECT v FROM p3.t WHERE id = 1 FOR UPDATE;" ;;
  *) echo "mode: update | sfu"; exit 2 ;;
esac

# B: lock row 1, hold it 3 s, commit (its commit timestamp is C2)
( mysql -h "$H" -P "$P" -u root -N -B -e "BEGIN PESSIMISTIC; UPDATE p3.t SET v = v + 10 WHERE id = 1; SELECT 'B holds row 1', SLEEP(3); COMMIT;" ) &
sleep 1
# A: row 2 first, then row 1 last (waits for B, woken by B's commit), commit
mysql -h "$H" -P "$P" -u root -N -B -e "BEGIN PESSIMISTIC; UPDATE p3.t SET v = v + 1 WHERE id = 2; $LAST SELECT 'A start_ts', @@tidb_current_ts; COMMIT;"
wait

echo "== final rows"
q "SELECT id, v FROM p3.t ORDER BY id"
for id in 1 2; do
  echo "== MVCC of row $id (each write's start_ts and commit_ts)"
  curl -s "http://$H:$SP/mvcc/key/p3/t/$id"; echo
done
echo "Read: A's start_ts above; B's commit on row 1 is C2. P-3 is shown when A's commit_ts (row 2, and row 1's Put or"
echo "Lock record) is at or below C2 although A's last statement saw B's write."

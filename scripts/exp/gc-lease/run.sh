#!/usr/bin/env bash
# [GC-1 §5 item 1] Does a TiDB instance that stops reporting its min start ts (its etcd session lapses while it is
# alive) let a live transaction fall below the GC safe point and then commit over a collected version?
#
# The scenario (docs/ghost-log/tikv/gc.md §5): A begins an optimistic transaction and reads k; B deletes k and
# commits; A is frozen (SIGSTOP) for longer than its etcd session TTL, so its /tidb/server/minstartts entry
# expires and the GC worker on B computes a safe point above A's start_ts; TiKV's legacy GC (compaction filter
# disabled) collects the Delete and everything older, leaving k with no version; A is resumed and commits an
# insert of k (an optimistic INSERT is checked only at prewrite, so A's start_ts is its only conflict guard).
# Correct behaviour: A's commit fails with a write conflict (B's delete is newer than A's start).
# The bug: the commit succeeds and k is resurrected with A's value.
#
# Run 2026-10-27 on v8.5.8: the bug (README.md, results/2026-10-27-v8.5.8/).
# Needs: `tiup` and `mysql` on PATH, ~2 GB free, ~30 minutes (GC's minimum life time and run interval are 10 min).
# Usage: scripts/exp/gc-lease/run.sh [v8.5.8]
set -u
VER="${1:-v8.5.8}"
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${OUT:-$HERE/out}"; mkdir -p "$OUT"
LOG="$OUT/run.log"; : > "$LOG"
say() { echo "[$(date +%H:%M:%S)] $*" | tee -a "$LOG"; }
sqlB() { mysql -h127.0.0.1 -P"$PORT_B" -uroot --batch --skip-column-names -e "$1" 2>&1; }

cat > "$OUT/tikv.toml" <<'EOF'
[gc]
# the legacy per-key `gc` action instead of the write-CF compaction filter: collection happens within one
# GC-manager round of the safe point's arrival, not at the next RocksDB compaction
enable-compaction-filter = false
ratio-threshold = 0.1
EOF

say "starting a playground: 1 PD, 1 TiKV (compaction filter off), 2 TiDB ($VER)"
tiup playground "$VER" --tag gclease --db 2 --kv 1 --pd 1 --tiflash 0 --without-monitor \
  --kv.config "$OUT/tikv.toml" > "$OUT/playground.log" 2>&1 &
PG=$!
for i in $(seq 1 60); do
  if mysql -h127.0.0.1 -P4000 -uroot -e 'select 1' >/dev/null 2>&1 && mysql -h127.0.0.1 -P4001 -uroot -e 'select 1' >/dev/null 2>&1; then break; fi
  sleep 5
done
mysql -h127.0.0.1 -P4001 -uroot -e 'select 1' >/dev/null 2>&1 || { say "playground did not come up (see $OUT/playground.log)"; kill $PG; exit 2; }

# the GC leader: the instance named in mysql.tidb's tikv_gc_leader_desc; A is the other one
PORT_B=4000
mysql -h127.0.0.1 -P4000 -uroot -e "SET GLOBAL tidb_gc_life_time='10m'; SET GLOBAL tidb_gc_run_interval='10m'; SET GLOBAL tidb_gc_enable=1;"
sleep 20
LEADER="$(sqlB "SELECT variable_value FROM mysql.tidb WHERE variable_name='tikv_gc_leader_desc'")"
say "gc leader: $LEADER"
# the leader desc carries no port, only "pid:<n>": match it against the pid listening on 4000
LEADER_PID="$(echo "$LEADER" | grep -o 'pid:[0-9]*' | cut -d: -f2)"
PID_4000="$(ss -lptn 'sport = :4000' 2>/dev/null | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)"
PID_4001="$(ss -lptn 'sport = :4001' 2>/dev/null | grep -o 'pid=[0-9]*' | head -1 | cut -d= -f2)"
if [ "$LEADER_PID" = "$PID_4001" ]; then PORT_B=4001; PORT_A=4000; PID_A="$PID_4000"; else PORT_B=4000; PORT_A=4001; PID_A="$PID_4001"; fi
say "A = tidb on port $PORT_A (pid $PID_A), B = tidb on port $PORT_B (gc leader)"

sqlB "CREATE DATABASE IF NOT EXISTS gcx; USE gcx; DROP TABLE IF EXISTS t; CREATE TABLE t (k INT PRIMARY KEY, v INT); INSERT INTO t VALUES (1, 100);"

# A's session: a long-lived mysql client fed through a FIFO
FIFO="$OUT/a.fifo"; rm -f "$FIFO"; mkfifo "$FIFO"
AOUT="$OUT/a.out"; : > "$AOUT"
# -n: flush after every query (stdout is a file, otherwise fully buffered until exit)
mysql -h127.0.0.1 -P"$PORT_A" -uroot --batch --skip-column-names -n -vvv gcx < "$FIFO" > "$AOUT" 2>&1 &
exec 3> "$FIFO"
a() { echo "$1" >&3; sleep 2; }
a "BEGIN OPTIMISTIC;"
a "SELECT v FROM t WHERE k = 1;"
a "SELECT @@tidb_current_ts AS start_ts;"
sleep 2
START_TS="$(grep -A2 'start_ts' "$AOUT" | grep -o '[0-9]\{15,\}' | head -1)"
# fallback: B's view of A's open transaction (the status port of the playground's TiDB on 4000 is 10080, on 4001 10081)
[ -n "$START_TS" ] || START_TS="$(sqlB "SELECT TxnStart FROM information_schema.cluster_processlist WHERE DB='gcx' AND INSTANCE LIKE '%:1008$((PORT_A-4000))'" | grep -o '([0-9]*)' | tr -d '()')"
say "A: BEGIN at start_ts=$START_TS, read k=1 -> $(grep -B1 -A3 'SELECT v FROM t' "$AOUT" | tail -1)"

say "B: DELETE k=1 (autocommit)"
sqlB "USE gcx; DELETE FROM t WHERE k = 1;"
say "B sees: $(sqlB "SELECT COUNT(*) FROM gcx.t")"

say "A keeps its transaction open; the safe point must stay below A's start_ts while A reports (first GC round ~10 min)"
sleep 660
SP="$(sqlB "SELECT variable_value FROM mysql.tidb WHERE variable_name='tikv_gc_safe_point'")"
say "safe point after the first round: '$SP' (a time; A's start_ts $START_TS = $(sqlB "SELECT TIDB_PARSE_TSO($START_TS)"))"
# the safe point is stored as "20060102-15:04:05.000 -0700" in the server's zone, TIDB_PARSE_TSO answers in the session's (the same)
sp_passed() { sqlB "SELECT STR_TO_DATE(SUBSTRING_INDEX('$1',' ',1),'%Y%m%d-%H:%i:%s.%f') > TIDB_PARSE_TSO($START_TS)"; }

say "freezing A (SIGSTOP $PID_A): its etcd session lapses, its min start ts entry expires"
kill -STOP "$PID_A"
# wait for a GC round whose safe point passes A's start_ts
START_T="$(sqlB "SELECT TIDB_PARSE_TSO($START_TS)")"
for i in $(seq 1 40); do
  sleep 30
  SP="$(sqlB "SELECT variable_value FROM mysql.tidb WHERE variable_name='tikv_gc_safe_point'")"
  if [ "$(sp_passed "$SP")" = "1" ]; then say "safe point '$SP' passed A's start ($START_T)"; break; fi
  [ "$i" = "40" ] && say "the safe point never passed A's start_ts within 20 min (A still protected?): '$SP'"
done
# TiDB tells PD the safe point 100 s after its round (gcSafePointCacheInterval), TiKV polls PD every 10 s
say "waiting 150 s for TiKV's GC manager to collect k's versions (legacy gc)"
sleep 150

say "resuming A (SIGCONT) and letting it reconnect"
kill -CONT "$PID_A"
sleep 45
# the read path (a snapshot read at start_ts) is expected to be refused by the client's CheckVisibility; it is the
# control. The write: an optimistic INSERT is not checked in place (tidb_constraint_check_in_place = OFF), so it
# reaches TiKV only at prewrite, where the only check is for a write newer than start_ts.
a "SELECT v FROM t WHERE k = 1;"
a "INSERT INTO t VALUES (1, 101);"
a "COMMIT;"
sleep 5
say "A's commit transcript:"; tail -20 "$AOUT" | tee -a "$LOG"
say "B sees after A's commit: $(sqlB "SELECT * FROM gcx.t")"
say "verdict: $( [ "$(sqlB "SELECT COUNT(*) FROM gcx.t")" = "0" ] && echo 'k stayed deleted: no resurrection (A was refused)' || echo 'k RESURRECTED by A: the live transaction committed below the safe point')"
a "EXIT;"
exec 3>&-
kill $PG 2>/dev/null; tiup clean gclease >/dev/null 2>&1 || true
say "done; transcript in $LOG, A's session in $AOUT"

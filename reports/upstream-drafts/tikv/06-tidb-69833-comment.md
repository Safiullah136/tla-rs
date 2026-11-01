<!-- A comment on pingcap/tidb#69833, not a new issue. -->

**A second route to this gap: default settings, within minutes, through an etcd session lapse.**

The route in this issue needs `tidb_gc_max_wait_time` lowered, and `tidb_txn_assertion_level = OFF` for an
`UPDATE`. The route below needs neither. A transaction stops being protected as soon as its TiDB instance's
etcd session lapses while the instance stays alive. Then one GC round is enough. We reproduced it on v8.5.8:
a committed `DELETE` was undone by the later commit of an older transaction that was still running.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying TiKV's
transaction layer against an abstract Percolator model with [Verus](https://github.com/verus-lang/verus). In
that model, a prewrite at or below the GC safe point must be refused. TiKV's prewrite does not check this, so
the proof leaves it as an assumption on the clients: every transaction that can still prewrite has
`start_ts > safe_point`. We modelled TiDB's min-start-ts reporting and the GC worker's safe-point computation
in Verus. The assumption could be proved only while the instance holds its etcd session. Without the session,
the instance's `/tidb/server/minstartts/<id>` entry expires with the lease, and the clamp no longer sees its
transactions. The script below reproduces the lapse on v8.5.8.

**LLM disclosure:** LLM tools helped us write the proof annotations, the script and this text. The finding
comes from the verification.

**Mechanism.** Each instance writes its minimum open `start_ts` to `/tidb/server/minstartts/<id>` every 30 s,
under its etcd session lease (TTL 90 s). The GC leader clamps the safe point below the global minimum. An
instance that is alive but has not renewed its lease for 90 s drops out of that minimum, while its
transactions continue. Causes include a partition from PD/etcd only, a stop-the-world pause, or an etcd outage
longer than 90 s. Nothing on the write path consults the safe point afterwards:
- **client-go's prewrite and commit.** `CheckVisibility` runs on reads only. `MaxTxnTimeUse` (24 h) is
  checked after prewrite.
- **TiKV's prewrite.** It checks only for a write newer than `start_ts`, and GC has just removed that write.
- **The schema validator.** It restarts at the current schema version after the lapse, so without DDL the
  commit passes.
- **The GC round's resolve-locks phase.** It has nothing to roll back, because an optimistic transaction holds
  no lock before its prewrite.

**Setup.** `tiup playground v8.5.8 --db 2 --kv 1 --pd 1`. We changed one thing in TiKV:
`gc.enable-compaction-filter = false`. With the legacy `gc` action, versions are collected within one
GC-manager poll of the new safe point rather than at the next compaction; this changes *when* they go, not
*whether*. TiDB uses defaults. The script sets `tidb_gc_life_time = 10m` and `tidb_gc_run_interval = 10m`
explicitly, which are also the defaults. The cluster is freshly bootstrapped, and `tidb_gc_max_wait_time` and
`tidb_txn_assertion_level` are untouched. The table is `gcx.t (k INT PRIMARY KEY, v INT)` with the row
`(1, 100)`. B is the TiDB instance that holds the GC leadership, and A is the other one.

**Steps.**
1. A: `BEGIN OPTIMISTIC; SELECT v FROM t WHERE k = 1;` returns 100, at start_ts `S`.
2. B: `DELETE FROM t WHERE k = 1;` (autocommit), at commit_ts `c > S`.
3. Wait one GC round. A is still reporting, so the safe point stays below `S`.
4. `kill -STOP <A's pid>`. A's etcd session lapses after 90 s, and its `minstartts` entry expires.
5. Wait for the next GC round. Its safe point is above `S` and above `c`. TiKV's GC removes `k`'s `Delete`
   and the older `Put`, so `k` has no version left.
6. `kill -CONT <A's pid>`. A: `INSERT INTO t VALUES (1, 101); COMMIT;`
7. B: `SELECT * FROM t;`

We used an `INSERT` because, with the default lazy constraint check, an optimistic `INSERT` reaches TiKV only
at prewrite. Its existence assertion holds once GC has removed the key's versions. An `UPDATE` would first
read `k` at `S`, and that read is checked by `CheckVisibility`.

**Expected.** A's `COMMIT` fails with a write conflict, because B's `Delete` at `c > S` is newer than A's
start, and `t` stays empty.
**Observed.** A's `COMMIT` returns `Query OK`, and B reads `(1, 101)`.

**Trace** (2026-10-27, UTC, v8.5.8):

| time | actor | event |
|---|---|---|
| 02:28:40 | A | `BEGIN OPTIMISTIC`; read `k = 1` → 100; `S` = 470042049432780803 |
| 02:28:48 | B | `DELETE FROM t WHERE k = 1` commits |
| 02:38:09 | B | GC round 1, `safePoint` = 02:28:09 (below `S`) |
| 02:39:49 | — | `kill -STOP` A |
| ~02:41:20 | etcd | A's session expires, and its `minstartts` entry with it |
| 02:48:09 | B | GC round 2, `safePoint` = 02:38:09, above `S`, with A's transaction still open |
| 02:49:52 | — | `kill -CONT` A. A logs `etcd-cli put kv failed [key=/tidb/server/minstartts/…] [value=470042049432780803] [error="etcdserver: requested lease not found"]` |
| 02:49:54 | TiKV | `auto gc starts [safe_point=470042198448537600]` … `auto gc finishes`: `k`'s `Delete` and the older `Put` are collected |
| 02:50:39 | A | `INSERT INTO t VALUES (1, 101)` → OK; `COMMIT` → `Query OK, 0 rows affected` |
| 02:50:48 | B | `SELECT * FROM gcx.t` → `1 101` |

The transaction was 21 minutes old. The 24 h limit and `tidb_gc_max_wait_time` played no part. With the
default `tidb_gc_run_interval`, the exposure starts one GC round after the lapse, within 10–20 minutes.

**On the fixes.** A server-side check at prewrite against TiKV's safe point closes this route too. That is
the shape of tikv/tikv#20228 and of the "enforce the safe point at TiKV" suggestion above. A client-side
`CheckVisibility` before prewrite (tikv/client-go#2145) narrows the window but races the round. Aborting the
open transactions of an instance whose etcd session lapsed would close this route only, not the
`tidb_gc_max_wait_time` route.

**Not established.** We have not tried the variant in which the lapsed transaction had already prewritten,
and its primary's rollback record, written by the round's resolver, is then collected. We used `SIGSTOP` as a
stand-in for a pause or a partition. We have not measured how likely a 90 s lapse is while the instance keeps
its TiKV connections.

<details><summary>The script (needs tiup and mysql on PATH; about 25 minutes)</summary>

```bash
#!/usr/bin/env bash
# Does a TiDB instance that stops reporting its min start ts (its etcd session lapses while it is alive) let a
# live transaction fall below the GC safe point and then commit over a collected version?
# Correct behaviour: A's commit fails with a write conflict (B's delete is newer than A's start).
# The bug: the commit succeeds and k is resurrected with A's value.
# Usage: run.sh [v8.5.8]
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
# the write: an optimistic INSERT is not checked in place (tidb_constraint_check_in_place = OFF), so it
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
```

</details>

The `SELECT` that A runs after resuming returned 100 from client-go's per-snapshot cache, because the same
key was read at step 1. So it does not test the read path.

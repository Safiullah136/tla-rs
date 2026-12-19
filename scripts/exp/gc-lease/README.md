# gc-lease: a live transaction below the GC safe point

The experiment of docs/ghost-log/tikv/gc.md §5 item 1. Written 2026-10-27, **run the same day on v8.5.8: the bug**
— the row is resurrected. The record is gc.md §9; the transcript (`run.log`, A's session `a.out`) and the log
excerpts (TiKV's GC manager, the GC leader's worker, A's resume) are in `results/2026-10-27-v8.5.8/`.

**Question.** TiDB's GC safe point is clamped by the minimum start timestamp the TiDB instances report to etcd
every 30 s under their session lease. An instance that stops reporting while it is alive — a network partition
from etcd/PD, or a stop-the-world pause longer than the session TTL (90 s) — no longer protects its running
transactions. Nothing on the write path checks the safe point (gc.md §3.4). So can such a transaction, resumed
after a GC round, commit over a collected version?

**Setup.** `tiup playground`: one PD, one TiKV with the write-CF compaction filter off (`gc.enable-compaction-filter
= false`, so the legacy `gc` action collects within a GC-manager round of the safe point's arrival), two TiDB
instances; `tidb_gc_life_time` and `tidb_gc_run_interval` at their minimum, 10 min. B is whichever instance holds
the GC leadership (`mysql.tidb`'s `tikv_gc_leader_desc`, matched by pid — the description carries no port); A is
the other.

**Steps.** A: `BEGIN OPTIMISTIC`, read `k = 1` (start_ts `S`). B: `DELETE k = 1` (committed at `c > S`). Wait a
round. `SIGSTOP` A: its etcd session lapses, its entry expires; the next round's safe point passes `S`; TiKV
collects B's `Delete` and the older `Put`, leaving `k` with no version. `SIGCONT` A; A: `INSERT (1, 101)`,
`COMMIT`. The write is an `INSERT`, not an `UPDATE`: an optimistic insert is not checked in place
(`tidb_constraint_check_in_place = OFF`), so it reaches TiKV only at prewrite, where the only guard is "no write
newer than `S`" — the guard GC has just emptied. An `UPDATE` would first read `k` at `S`, and that read is the
client's business (`CheckVisibility`), not the write path's.

**Readings.** Correct: A's commit is refused (`WriteConflict`: B's `Delete` is newer than `S`), `k` stays deleted.
The bug: A's commit succeeds and `k` reappears with A's value. The verdict line is the last but one of `run.log`.

**Result, 2026-10-27, v8.5.8.** The bug. A began at 02:28:40, was frozen at 02:39:49; the 02:48:09 round set the
safe point to 02:38:09 with A's transaction open (A's min-start-ts entry had expired: on resume A logs `etcd-cli put
kv failed … /tidb/server/minstartts/… requested lease not found`); TiKV's GC manager ran with that safe point at
02:49:54; A's `INSERT` + `COMMIT` succeeded at 02:50:39; B then reads `(1, 101)`. Caveats: the resumed `SELECT` in
A's transcript answered 100 from client-go's per-snapshot cache (the same key had been read before), so it is not
a read-path control; item 1(b) of gc.md §5 (the partial commit over a collected rollback) was not tried.

**Timing.** TiDB sends the safe point to PD 100 s after its round (`gcSafePointCacheInterval`), TiKV polls PD every
10 s; the wait after the round is 150 s (the first run's 90 s was short and succeeded only because A's resume
took another 45 s). Whole run ≈ 25 min after the components are cached (≈ 570 MB downloaded once).

**Running it.** `tiup` and `mysql` on `PATH`, ports 2379/4000/4001/20160 free, ≈ 2 GB of disk:
`OUT=<dir> scripts/exp/gc-lease/run.sh v8.5.8`. The script stops the playground and cleans its data at the end;
copy what you need from `<dir>` and from `$TIUP_HOME/data/gclease/*/` before that if you want the full logs.

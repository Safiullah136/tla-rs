# gc-lease: a live transaction below the GC safe point

The experiment of docs/ghost-log/tikv/gc.md §5 item 1, written 2026-10-27 and **not yet run** (the machine the
proof runs on has no docker group membership, no sudo and no TiUP; `run.sh` needs `tiup` and `mysql` on PATH).

**Question.** TiDB's GC safe point is clamped by the minimum start timestamp the TiDB instances report to etcd
every 30 s under their session lease. An instance that stops reporting while it is alive — a network partition
from etcd/PD, or a stop-the-world pause longer than the session TTL — no longer protects its running
transactions. Nothing on the write path checks the safe point (gc.md §3.4). So can such a transaction, resumed
after a GC round, commit over a collected version?

**Setup.** `tiup playground`: one PD, one TiKV with the write-CF compaction filter off (`gc.enable-compaction-filter
= false`, so the legacy `gc` action collects within a GC-manager round of the safe point's arrival), two TiDB
instances; `tidb_gc_life_time` and `tidb_gc_run_interval` at their minimum, 10 min. B is whichever instance holds
the GC leadership (`mysql.tidb`'s `tikv_gc_leader_desc`); A is the other.

**Steps.** A: `BEGIN OPTIMISTIC`, read `k = 1` (start_ts `S`). B: `DELETE k = 1` (committed at `c > S`). Wait a
round: the safe point stays below `S` (A reports it). `SIGSTOP` A: its etcd session lapses, its entry expires;
the next rounds' safe point passes `S`; TiKV collects B's `Delete` and the older `Put`, leaving `k` with no
version. `SIGCONT` A; A: `UPDATE k`, `COMMIT`.

**Readings.** Correct: A's commit is refused (TiKV's prewrite finds B's newer version — `WriteConflict` — or a
GC-too-early error), `k` stays deleted. The bug: A's commit succeeds and `k` reappears with A's value (the
`Delete` was collected, so A's prewrite found nothing newer than its start). The transcript is `out/run.log`,
A's session `out/a.out`. If the safe point never passes `S` while A is frozen, the session TTL is longer than
the 20-minute wait, or something else protects A (the log says which value the safe point stuck at).

**What it decides.** A resurrection here is a symptom of pingcap/tidb#69833's contract gap reached by a different
route (a lapsed report rather than `tidb_gc_max_wait_time`), worth reporting as such; a refusal narrows the gap
to the 24-hour age limit already on record.

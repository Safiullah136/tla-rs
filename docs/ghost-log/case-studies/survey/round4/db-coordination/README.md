# Coordination protocols inside Rust databases and storage systems (survey, 2026-09-29)

Slice: coordination protocols in Rust DB/storage systems not covered by rounds 1-3. Criteria are the
fixed ones at the top of `docs/ghost-log/case-studies/slate.md` (1-9 required, 10-11 preferred).

Method: `git clone --depth 1` (sparse for tikv, risingwave, neon, qdrant, libsql, readyset, databend)
into `<scratchpad>/cat2/repos/`; test modules stripped with `<scratchpad>/cat2/tools/notest_db.py`
(brace-matched `#[cfg(test)]` items, `tests.rs`, `/tests/` dirs); `cloc` code lines; shape counts with
`<scratchpad>/cat2/tools/shape.sh` (`grep -oE` for `async fn`, `\.await`, `tokio::`, `\bunsafe\b`,
`Atomic[A-Za-z0-9]*`, `Ordering::(SeqCst|Relaxed|Acquire|Release|AcqRel)`, `\b(Mutex|RwLock)\b`,
`thread::spawn|spawn\(`, `Arc<`). Stars/push/activity from `gh api`; issue counts from
`gh api -X GET search/issues -f q=...`. Line citations are to the original (unstripped) files.

## Summary

| candidate | stars / downloads | core LOC | shape (async fn / .await / unsafe / Atomic / Mutex+RwLock) | safety property | spec source | bug signal | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | verdict |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| **oxidecomputer/crucible** Upstairs (+ Downstairs) | 262★, not on crates.io; in every Oxide rack; 18 commits / 3 mo | Upstairs sync core ≈6.4K (`downstairs.rs` 2,677, `upstairs.rs` 1,534, `DownstairsClient` 1,469, active_jobs 356, deferred 203, mend 127); Downstairs protocol ≈3.5K | Upstairs core 5 / 6 / 0 / 8 / 1 (all async = `select`/`run` loop; atomics = test-only generation setter + delay knob; the Mutex hit is a comment). Downstairs 27 / 48 / 4 (storage) / 0 / 2 | one active writer per generation; flush-acked data never rolled back by reconciliation / live repair; replicas agree after repair; no illegal client-state transition | authors' published design RFD 60 / RFD 177 (prose); RFD 444 = refactor to sync core; no formal model | #1146 replicas diverged after live repair; #1555 fast-ack of an unbackable write; #816; #1765 customer disk corruption (open); #1980 production illegal-transition panic (open, 2026-09-28) | ✓/△ | ✓ | △ | △ | △ | ✓ | ✓ | ✓ | ✓ | **Recommended** |
| **tikv resolved-ts / safe-ts** | 16,889★; every TiDB stale read / TiCDC / PITR | `resolved_ts` 3,256 (resolver 484, endpoint 1,262, advance 621, cmd 319); core ≈2K | 4 / 15 / 0 / 3 / 9, 46 `Arc<`; property depends on ConcurrencyManager (`max_ts` + lock table), `RegionReadProgress` (Mutex + AtomicU64), `TxnStatusCache`, all cross-thread | no commit with `commit_ts ≤` a published resolved ts; follower reads at `ts ≤ safe_ts` only after the paired apply index | authors' TLA+ `pingcap/tla-plus/ResolvedTS` (240 lines, 2019, TLC with 2 keys, `nextTS<106`; single resolver only; `HandleMsg` omits rollback) | 99 `type/bug` resolved-ts issues, mostly liveness; safety: #9526 (critical), #13353, #11187 (open), #10570 | △ | ✓ | △ | ✓ | ✓ | ✓ | △ | ✓ | ✓ | **Optional** |
| risingwave barrier / checkpoint | 9,352★; 452 commits / 3 mo | meta barrier 18,159 + compute task 3,708; sync `checkpoint/` alone 6,308 | meta 74 / 202 / 0 / 11 / 4; compute task 19 / 47 / 0 / 9 / 0; `checkpoint/` 0 async; actors are spawned tasks | epoch committed only after all actors collected + synced ("no early commit"); monotone epochs | published ABS / Chandy-Lamport; no RW model; extensions (partial graphs, independent jobs) | 313 `type/bug barrier` issues; #26492, #25848 (open), #27111 (open), #14858 | △ | ✓ | △ | ✗ | ✓ | △ | △ | ✓ | ✓ | No |
| neon attachment generations | 23,155★; 1 commit / 3 mo (frozen) | controller `service.rs` 7,776 + reconciler 947 + tenant_shard 1,480 + deletion queue 1,168 | service.rs 106 / 270 / 1 / 1 / 2; deletion queue 21 / 53 / 0 / 3 / 4 | no deletion of objects referenced by a newer generation | RFC 025 (957 lines prose) | 45 `t/bug generation`; #10283 upload/delete race | ✗ | ✓ | △ | ✗ | ✗ | △ | △ | ✓ | ✓ | No |
| qdrant shard transfer / replica set | 34,882★ | 5,200 | 100 / 286 / 0 / 6 / 39 | no points lost during transfer | none | 36 `bug "shard transfer"`, cancellation-safety class (#9665, #9745, #10848) | ✗ | △ | ✗ | △ | ✓ | ✓ | △ | ✓ | ✓ | No |
| databend meta / txn commit | 9,452★ | meta API 10,702 | 194 / 412 / 0 / 6 / 11 | table-version CAS | none (meta is openraft) | not measured | ✗ | △ | ✗ | ✗ | ✓ | – | – | ✓ | ✗ (Raft) | No |
| readyset replicators | 5,283★ | 9,025 | 101 / 291 / 0 / 0 / 4 | cache equals upstream at a position | upstream DB replication protocols | not measured | ✗ | △ | ✗ | ✗ | ✓ | – | – | ✓ | △ | No |
| libsql sqld replication | 17,248★; 10 commits / 3 mo | 5,120 | 79 / 147 / 14 / 0 / 18 | replicas apply a prefix of primary frames | none | not measured | ✗ | ✓ | ✗ | △ | △ | – | – | ✓ | △ | No |
| surrealdb | 33,084★ | – | – | – | – | – | – | – | – | – | – | – | – | – | – | No (no own protocol: distributed = TiKV backend) |
| tikv cdc / backup-stream / gc_worker | (tikv) | 4,979 / 8,494 / 3,470 | cdc 11/37/0/41/3; backup-stream 119/220/4/34/30; gc 0/1/7/19/15 | – | – | 114 / 139 / 14 bug issues | ✗ | | | | | | | | | No (shape) |

Notes: one note per serious candidate: `crucible.md`, `tikv-resolved-ts.md`, `risingwave-barrier.md`,
`neon-generations.md`; the rest in `quick-rejects.md`.

## Ranking

1. **oxidecomputer/crucible (Upstairs first).** The only candidate in this slice whose protocol core
   is a synchronous `apply(action)` state machine (`upstairs/src/upstairs.rs:544`), refactored to be
   that on purpose (RFD 444). It has a crisp multi-part safety property, a published design (RFD 177) to
   anchor an abstract spec, field bugs of exactly the right kind (replica divergence after live repair
   #1146, bogus ack #1555, customer corruption #1765, a production illegal-transition panic #1980 filed
   the day before this survey), a Linux test harness for evaluation, and no prior verification. It pairs
   with trust-quorum (both Oxide) for criterion 11.
   *Biggest risk:* size and state richness. The Upstairs sync core is ≈6.4K lines (raft-rs-sized) with
   a job-dependency table, fast-ack, barriers and extent-by-extent live repair; the Downstairs adds ≈3.5K
   and awaits storage inside its handler. Weak popularity numbers (262★, no crates.io) must be argued
   through Oxide's deployments.
2. **TiKV resolved-ts.** Best story fit (raft-rs → Percolator → stale reads), authors' TLA+ exists, and
   the Resolver itself is small and sequential.
   *Biggest risk:* criterion 1. Correctness hinges on cross-thread hand-offs (ConcurrencyManager `max_ts`
   before `global_min_lock`, `RegionReadProgress` Mutex/atomics, `TxnStatusCache`); trusting them hides
   exactly where #9526-class bugs live, and what stays verifiable has mostly liveness bugs.
3. **RisingWave barrier.** Active, crisp "no early commit" property, sync meta `CheckpointControl`.
   *Biggest risk:* size (6.3K sync core that is not self-contained; 22K in all) and the fact that the
   property spans concurrent actors, Hummock and sink coordinators; the spec would have to follow the
   code's partial-graph / independent-job extensions.

## What could not be determined
- Crucible: deployment scale (number of racks / disks) is not public; RFD 60/177 were read only through
  keyword extraction of the published HTML, not end to end; the root cause of #1765 is open, so it is not
  known whether it is a protocol bug; whether Oxide has internal (non-public) models or proofs.
- TiKV resolved-ts: the safety/liveness split of the 99 `type/bug` issues was judged from titles of the
  first ~60 results, not all; whether `RTSpecWithPessimistic` was ever model-checked (the committed
  `MC.cfg` checks `RTSpec`).
- RisingWave: the executor-side barrier alignment (`src/stream/src/executor/`) and Hummock commit path
  were not checked out or measured; no crates.io/user numbers collected.
- Databend, Readyset, libsql: bug signal not measured (dropped on shape first).
- GitHub search API was shared with other agents and rate-limited once; some queries were run later,
  none were skipped silently.

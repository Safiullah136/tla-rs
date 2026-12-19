# apache/iggy — `core/consensus` (from-scratch Viewstamped Replication), strict re-check

**Verdict: the highest *historical* bug rate of any candidate (two committed-data-loss fixes in
the last two months), but it now fails the shape and size criteria when measured strictly: the
decision core is synchronous, yet VSR-relevant logic (WAL truncation on view adoption,
durability gates, commit walk, repair, state transfer) lives in an async host layer with
interleaving tasks, and the whole replication surface is well above 8K lines. It is also a
moving target (≈90 consensus-path commits in 2026). No new bug was confirmed in this pass.**

## 1. Identity

| | |
|---|---|
| Repo | https://github.com/apache/iggy (ASF top-level project) |
| Pinned commit | `3a00b5ba1ebcca9ccfaab532b406c9591a862dcb` (2026-09-29) |
| Stars | 4,967 (`gh api repos/apache/iggy`) |
| `consensus` crate | `version = "0.1.0"`, `publish = false` (core/consensus/Cargo.toml) |
| Consensus-path history | `gh api repos/apache/iggy/commits?path=core/consensus` → 101 commits (1 page of 100 + 1), 91 in 2026, 29 with "fix" in the subject |
| Users | iggy itself (317K downloads of the `iggy` SDK crate, 8 reverse deps) — the clustering is the new server ("server-ng promoted", #3856, 2026-08-11) |

Recent correctness fixes in this code (PR bodies via `gh pr view`):
- #3824 (2026-08-10) "stop view change discarding committed ops": "A committed,
  client-acknowledged op survived a primary crash only if the round-robin new primary happened to
  hold it" — DVC carried scalars only; the new primary truncated committed ops.
- #4073 (2026-09-08) "keep a replica off a hole in its committed prefix": a replica "could be
  promoted to primary while missing operations the cluster had already committed".
- #3978 (2026-08-27) repaired prepares rewound the WAL parent; nodes "unable to restart".
- #4109 (2026-09-11) "count an unservable header as a nack"; #3918 WAL suffix above the
  state-transfer floor; #3934/#3945 client-table dedup fence and retry replies.

## 2. Code shape, measured strictly

`measure_nr.sh` (strip `#[cfg(test)] mod` blocks and test files, then `cloc`):

| crate | non-test code | async fn | .await | RefCell/Cell-ish | notes |
|---|---|---|---|---|---|
| core/consensus/src | **8,400** (16 files; 12,304 incl. inline tests) | 17 | 18 | 25 `RefCell`/`Rc` hits, dozens of `Cell<…>` fields | `unsafe` 0, atomics 0, `panic!` 18, `expect(` 49, `assert*` 298 |
| core/shard/src | 9,928 | 78 | 278 | 55 | hosts on_start_view_change / on_do_view_change / on_start_view / repair / state transfer |
| core/metadata/src | 9,946 | 42 | 124 | 17 | on_replicate / on_ack for the metadata plane; `Arc` 102, atomics 18 |
| core/partitions/src | 16,943 | 207 | 507 | 85 | partition plane; `unsafe` 87, atomics 82 |
| core/journal/src | 4,756 | 126 | 387 | 9 | WAL |
| core/simulator/src | 9,271 (18,540 incl. tests) | | | | deterministic simulation harness |

Shape of the decision core: `VsrConsensus` handlers take `&self` and mutate `Cell`/`RefCell`
fields (impls.rs:1081-1219: `view: Cell<u32>`, `pipeline: RefCell<P>`, …), returning
`Vec<VsrAction>` (e.g. `handle_start_view_change`, impls.rs:2879; `handle_do_view_change`,
:3036; `handle_start_view`, :3349; `handle_commit`, :3521; `handle_prepare_ok`, :3928).
Single-threaded (`Cell` is `!Sync`; compio thread-per-core), so criterion 1's "no shared memory"
holds, but the host executes the actions in `async` handlers (shard/src/lib.rs:4478-4815) that
await journal writes and superblock persistence between the decision and the send, and the
contract in shard/src/host.rs:34-39 is "A handler that has to await spawns its own task" — so
other handlers can run at every `.await`. The authors' own comments rely on this ordering
(shard/src/lib.rs:4680-4686: a commit walk "landing inside the install's superblock await instead trips
`set_commit_floor`'s anti-rewind assert"). Porting would need the host's truncation/persist/
commit-walk steps as spec-relevant actions, not just the 8.4K decision core.

**Criterion 1: partial fail. Criterion 4: fail** (8.4K decision core alone; ≥ 20K with the host
logic that decides what is durable).

## 3. Spec situation

None in-repo (no TLA+/Quint). The design is TigerBeetle-style VSR (nack quorums, canonical
headers by highest `log_view`, dvc_merge.rs:1-26, flexible quorums impls.rs:1727-1760). There is
VSR literature and TigerBeetle's own work, but no spec for this implementation's feature set
(two planes, per-partition consensus, client table, state transfer). Route A, large.

## 4. Bug-hunting pass (reading only; nothing confirmed)

| # | Where | What | Verdict |
|---|---|---|---|
| I1 | impls.rs:1727-1760 | Quorums: `quorum_replication = ceil(n/2)` (capped), `quorum_view_change = n - qr + 1`, nack quorum sized so nack + replication > n; `max_faulty = (n-1)/2` SVCs from others before sending DVC. Replication and view-change quorums intersect for all n. | OK |
| I2 | dvc_merge.rs:111-121 | `merge_commit_max` takes three lower bounds (sender commit, head's stamped commit, head − pipeline ceiling). The third is sound only if no primary ever prepares beyond `commit_max + ceiling` — must hold for every node's configured depth (comment at :43-48 says depths are pinned below `DVC_HEADERS_MAX`). | proof obligation, not checked |
| I3 | impls.rs:3933-3938 vs metadata.rs:1404-1430 | `handle_prepare_ok` `assert!(header.replica < self.replica_count)`; the metadata `on_ack` path checks primary/normal status and pipeline membership but not the replica id, and the authors note elsewhere (impls.rs:3565-3566 in `handle_commit`: "the replica handshake proves cluster membership only, so nothing binds `header.replica` to the sender"). A cluster member sending a PrepareOk with an out-of-range id for a live pipeline entry panics the primary. Out of the crash-fault model. | suspicious (panic reachable from network input; hardening) |
| I4 | impls.rs:2879-2960 | `handle_start_view_change` does not ignore an SVC for the *current* view while in normal status (only `Recovering` is filtered); it records the vote and may send a DVC and start the DVC timeout. The DVC timeout handler is gated on `Status::ViewChange` (:2697-2700), so likely harmless. | suspicious (liveness noise) |
| I5 | impls.rs:4109-4131 | Authors' own TODO: a partition prepare's `checksum` covers its header only, so two prepares at one op with equal headers but different batch bytes are indistinguishable; the DVC merge may count a divergent replica as holding a servable copy and repair ingest skips body verification. | suspicious (self-reported soundness gap in the partition plane) |
| I6 | metadata.rs:3831-3852 | Backup acks only if the journal slot holds a prepare with the same checksum ("Containment, not occupancy"), and only after the superblock (view, log_view) is durable. | OK |
| I7 | impls.rs:3349-3520 | `handle_start_view`: primary check, old-view check, incarnation guard while recovering, equal-view below-commit skip; adoption drops the head without truncating the WAL, and correctness depends on the host sweeping relics (`reconcile_*_view_divergence`) before the next prepare. | proof obligation across the async boundary |

## 5. Scores

| criterion | score | note |
|---|---|---|
| 1 shape | 2/5 | sync decision core, but `&self` + `Cell`, and protocol steps split across awaits in the host |
| 2 own code | 5/5 | from-scratch (TigerBeetle-inspired) |
| 3 young, used | 5/5 | 10 months, 0.1.0, ASF TLP, clustering just became the server |
| 4 size | 1/5 | 8.4K decision core; ≥ 20K including the host logic |
| 5 property | 5/5 | VSR safety (no committed op lost / no divergent commit), exactly-once client table |
| bug likelihood | 5/5 | two committed-data-loss fixes in Aug–Sep 2026; TODO-acknowledged gaps remain |

Effort: very high, and the target moves weekly. Better as a "find" target with a model of the
metadata plane only, or revisit after the clustering release stabilises.

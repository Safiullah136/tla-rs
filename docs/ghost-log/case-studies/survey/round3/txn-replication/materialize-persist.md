# Materialize persist (+ txn-wal)

Surveyed 2026-09-29. Clone: `repos/materialize` (sparse: `src/persist-client`, `src/persist`,
`src/persist-types`, `src/txn-wal`, `src/persist-cli/src/maelstrom`, `doc/developer`), HEAD
2026-09-29. Test modules stripped with `tools/notest.py`.

## Identity
- https://github.com/MaterializeInc/materialize: 6,376 stars, last push 2026-09-29, **100+ commits
  since 2026-06-29** (capped query). Very active. Commercial product (Materialize Cloud / self-managed).
- **License: Business Source License 1.1** (`LICENSE`: "Materialize is licensed under the Business
  Source License"; Additional Use Grant limited to a single installation; each version converts to
  Apache-2.0 after the change date). Not OSI-licensed. We need to check whether a research port can be
  published.
- Not on crates.io (`mz-persist-client` does not exist). **GitHub issues are disabled**
  (`has_issues=false`), so the bug signal below comes from PR titles.

## Core protocol code (non-test code lines)
| file | code | async fn / .await | role |
|---|---|---|---|
| `persist-client/src/internal/state.rs` | 2,129 | 2 / 3 | `State`, `StateCollections` transitions: `compare_and_append`, `register_leased_reader`, `register_critical_reader`, `downgrade_since`, `compare_and_downgrade_since`, `expire_*`, `become_tombstone`, `maybe_gc`, rollups. The transition block (l. 1400–2330) is **642 code lines**, all sync, each returning `ControlFlow<Break, _>` |
| `internal/trace.rs` | 1,613 | 0 / 0 | `Spine` (batch sequence with fueled merges), sync |
| `internal/state_diff.rs` | 1,122 | 0 / 0 | incremental state diffs (`apply_diff` must equal full state) |
| `internal/apply.rs` | 547 | 6 / 9 | `Applier`: fetch state, clone-apply work_fn, **CompareAndSet** on `Consensus`, retry |
| `internal/machine.rs` | 972 | 25 / 34 | retry loops, Indeterminate-CaS handling with idempotency tokens |
| `internal/state_versions.rs` | 960 | 16 / 43 | Consensus/Blob reads and writes of versions and rollups |
| `internal/gc.rs`, `compact.rs` | 492, 884 | 4/17, 5/18 | GC and compaction (background) |
| `write.rs`, `read.rs`, `critical.rs` | 816, 1,008, 196 | 14/32, 28/43, 5/7 | handles |
| `txn-wal/src/*` | 3,471 | 50 / 114 | atomic multi-shard writes on top of persist |

Shape of the persist files above (11,170 code lines incl. `persist/src/location.rs` 431; `grep -rEo` on the non-test copy):
`async fn` 123, `.await` 223, `unsafe` 0, `Atomic` 0, atomic `Ordering::` 2, `Mutex/RwLock` 0 (the shared
in-process state cache lives elsewhere), `unwrap()` 0, `expect(` 56, `dyn ` 28. txn-wal: 3,471 lines, 50 `async fn`, 114 `.await`.

**Shape verdict:** the state machine is sync and pure (`StateCollections` methods and `Spine`). All
distributed interaction goes through **one linearizable CompareAndSet on an external Consensus**
(CockroachDB/Postgres). Each client's commit is "read version n, apply a pure function, CaS n→n+1".
That fits a ghost-log segment closed by a successful CaS well. The async wrapper (`apply.rs`,
`machine.rs`) is host-like but contains safety-relevant retry and **Indeterminate** handling
(`machine.rs:1069–1090`: idempotency token + `most_recent_write_upper`, so that an append whose CaS
result is unknown is not applied twice).

## Crisp safety property
**Definiteness plus exactly-once append.** A batch is appended only if its `lower` equals the shard
`upper` at the linearization point. The shard `upper` never regresses. Once `upper > t`, the contents
of the collection at time t never change (no two writers both succeed for the same interval, and a
retried append after an Indeterminate CaS is applied at most once). A leased or critical reader's
`since` hold means no batch needed at `as_of ≥ since` is compacted away or GC'd (critical readers are
fenced by `opaque`).
For txn-wal: **a committed multi-shard txn at ts becomes visible in all its data shards at ts or in
none**.

## Spec availability
- No TLA+/Quint/P model found (`gh api …/git/trees/main?recursive=1` has no `*.tla|*.qnt|*.als|*.p`).
- A **normative abstract state machine exists** in the design doc
  `doc/developer/design/20220330_persist.md` (1,146 lines): "Intuition for Safety" (l. 414) and
  "Allowed state transitions" (l. 516: AddReaderWriter, LogicallyDelete*/PhysicallyDelete*, Append,
  DowngradeReader, LogicallyDeleteBatch, CreateStateRollup, …). Route A would be moderate because the
  doc already lists the actions. Also `20230705_v2_txn_management.md` and
  `20260529_txn_wal_frontiers_deasync.md` for txn-wal.
- Prior testing: **Maelstrom (Jepsen's) harness** for persist and txn-wal:
  `src/persist-cli/src/maelstrom/{txn_list_append_single,txn_list_append_multi}.rs` (Elle list-append).
  Also "nemesis" tests.

## Bug signal (issues disabled, PRs used)
`gh pr list -R MaterializeInc/materialize --state merged --search 'persist in:title fix in:title'`
returns **129 merged PRs**. 55 match correctness keywords. About 12 are protocol-state bugs:
#12133 "persist: fix correctness bug in snapshot when as_of >= upper", #14745 "fix bug where we'd
incorrectly delete an initial rollup", #14789 "fix bug in gc that breaks later calls to gc", #15989 "fix
comparison on `since` for updating `opaque`", #19954 "fix bug where apply_diff wasn't updating some State
fields", #22603 "catalog: Fix persist epoch fencing", #23544 "persist-txn: fix bug resulting in phantom
latest_write", #25400 "persist-txn: fix 'register ts ... not less_equal forget ts' bug", #26969
"persist-txn: Fix since_ts invariant", #26930 "persist-txn: Fix registered_at idempotency", #33811
"[persist] Fix some bugs in incremental compaction" (2025-10). The core dates from 2022 (design doc
2022-03-30) and is still actively developed (inline writes 2024, schemas 2025, txn-wal deasync 2026).

## Effort and blockers
- Port: about 4–5K sync lines if `Spine` is included (state.rs transitions + trace.rs + state_diff). If
  `Spine` is kept abstract behind a spec ("sequence of batches with contiguous descriptions whose union
  is the collection"), about 1.5K.
- **Biggest blocker**: genericity over timely/differential traits (`T: Timestamp + Lattice + Codec64`,
  `Antichain<T>`, `PartialOrder`). Frontier (antichain) reasoning in Verus needs a spec'd lattice
  library before any protocol proof. `Spine`'s merge invariants are hard as well. Second: BSL licence.
  Third: the Indeterminate-CaS / idempotency logic lives in async `machine.rs`, and the txn-wal protocol
  is 50 `async fn` deep.
- Rough effort: larger than TiKV for a smaller, less recognisable property. The "single CaS register"
  composition is simpler than message passing, though: every node step is one CaS, so the composition
  theorem is almost trivial.

## Verdict: **Optional**
The transitions are pure, and all distribution goes through one linearizable CaS with a normative
state-machine doc and real fencing and idempotency bugs in history. That makes a clean ghost-log fit
and a good "object-store/consensus-CaS" representative. It is held back by antichain/lattice
genericity, a big `Spine`, the BSL licence, and no formal spec to plug in. It is a sibling of slatedb
(also Optional), with more users and more complexity.

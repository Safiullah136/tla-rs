# Qdrant CSM: the fork, Qdrant's tests, and performance (QD7)

The fork is Qdrant at the pin with the port's consensus state machine mounted in place of Qdrant's. It shows two
things. First, the verified code is the code Qdrant runs: Qdrant's own tests pass on it. Second, it costs nothing
measurable: within 2% per operation in process (§2, one operation at 7%), within 1% end to end (§3). Everything here runs on the build machine (128 cores); no cloud machines are used.

## 1. The fork (QD7-1, QD7-2)

- **The port alone** (`scripts/bench/qdrant/fork/make_portcheck.sh`). `src/ports/qdrant` and `src/protocol/Qdrant`
  build as a plain cargo crate, with vstd 7d82994 (the release that verified the port) as a dependency. Verus's
  `verus!` macro erases spec and proof bodies, and imports of ghost-only items are guarded (`fork_ghost_imports.py`).
- **The fork** (`scripts/bench/qdrant/fork/make_fork.py`). In `lib/storage/src/content_manager/consensus_state_machine/`:
  - `mod.rs`, `action.rs` and `state/{mod,apply,plan}.rs` are the port's files, with the imports re-anchored.
    Qdrant's `tests/` module stays and runs against them.
  - Back from upstream: `NodeContext::from_storage_config` (QT11, the host's) and `Action::collection` (not ported).
    The trusted bodies the port replaced with stand-ins (QT6) are upstream's: `NodeContext::collection_config`,
    `NodeContext::shard_distribution` and `CollectionConfigDiff::apply`. The single-call stand-ins (`json_is_null`,
    `add_vector_to_config`, `remove_vector_from_config`, `defaults_shard_number`) call the real functions.
  - `port/` holds the port's own modules that the plain build still compiles, because Verus keeps datatypes and
    signatures: the coupling, the replay test, the support functions and the model. Two re-export modules give
    Qdrant's real types the names the port imports.
  - QT3 is reverted: the fork reaches `ShardKeyMapping`'s map through its `Deref`, as upstream does, because the
    type cannot be named outside its crate.
  - vstd is added to `lib/storage/Cargo.toml`. The build uses Qdrant's toolchain, 1.98.1.
- **Qdrant's tests on the fork** (2026-11-09): `cargo test -p storage --lib consensus_state_machine` passes all
  122 tests, the authors' property tests included (`replay_after_crash_converges`, `planning_is_read_only`,
  `rejection_changes_nothing`, `planning_is_deterministic`). The whole storage library, 224 tests, passes too.
- **A port error the tests found.** The first run failed one test, `create_shard_key_default_initial_state`: two
  version constants (QT13) had been written from memory, not copied. `CREATE_CUSTOM_SHARDS_IN_INITIALIZING_STATE` is
  `1.14.2-dev`, not 1.15.0, and `ABORT_TRANSFERS_ON_SHARD_DROP_FIX_FROM_VERSION` is `1.16.3-dev`, not 1.16.0.
  Both are now Qdrant's text (`port-audit.md`, QD7). The proofs did not depend on the values, which are opaque to
  them, so they verify unchanged (183 verified).

## 2. CSM micro-benchmark (QD7-3)

`scripts/bench/qdrant/perf/csm_bench.rs` times `plan` plus `apply_actions` per consensus operation, in process, on
one state: 18 peers, a collection of 64 shards with three Active replicas each, and eight more collections like it.
Each sample plans and applies on a fresh clone of the machine; the clone is not timed. `perf/run.sh` builds both
trees with `--profile perf` (release without LTO), runs each five times alternating, and reports the median of the
runs' medians (20,000 samples per run).

**Results** (2026-11-09, `evidence/qd7-perf.txt`):

| Operation | Pin (ns) | Fork (ns) | Fork / pin |
|---|---:|---:|---:|
| `CreateCollection`, 16 shards x 3 replicas | 3,740 | 3,700 | 0.99 |
| `DeleteCollection` | 1,140 | 1,130 | 0.99 |
| `SetShardReplicaState` (to `Partial`) | 30,401 | 30,292 | 1.00 |
| `UpdateCollection`, one replica removal | 30,642 | 30,891 | 1.01 |
| transfer `Start` | 660 | 710 | 1.08 |
| transfer `Finish` | 510 | 500 | 0.98 |
| transfer `Abort` | 580 | 580 | 1.00 |
| `SetShardReplicaState` (to `Dead`, aborting a transfer) | 30,952 | 31,191 | 1.01 |

Seven of the eight operations are within 2%. A start is 50 ns slower (7%), and the two builds' runs overlap
(650–690 ns against 680–790 ns). The cause is not yet identified. The operations near 30 µs spend their time in
the plan's clone of the cluster state (`planned = self.clone()`), which the port keeps as Qdrant has it. A consensus
operation takes milliseconds end to end (§3), so differences of this size do not show there.

## 3. Consensus operations on a local three-node cluster (QD7-4)

`perf/cluster.sh` builds the `qdrant` binary of both trees (`--profile perf`). It starts three nodes of one build on
this machine, with storage on the RAM disk, so that the disk does not hide CPU differences. `perf/cluster_ops.py`
then times consensus operations through node 1's REST API, 30 of each, each call returning once its operation is
applied there: create a collection (6 shards, replication factor 2), update its optimizer configuration, create
an alias, replicate a shard (the start, and until the transfer is done), drop the replica, and delete the
collection. The nodes are stopped by their recorded PIDs, and the other build runs next; three rounds.

**Results** (2026-11-09, `evidence/qd7-perf.txt`; ms, the median of three rounds' medians):

| Operation | Pin | Fork | Fork / pin |
|---|---:|---:|---:|
| create a collection (6 shards, replication 2) | 275.24 | 274.36 | 1.00 |
| update its optimizer configuration | 37.51 | 37.17 | 0.99 |
| create an alias | 149.07 | 148.96 | 1.00 |
| replicate a shard: the start | 37.40 | 37.73 | 1.01 |
| replicate a shard: until done | 235.20 | 235.25 | 1.00 |
| drop the replica | 41.16 | 41.50 | 1.01 |
| delete the collection | 52.41 | 52.29 | 1.00 |

Every operation is within 1%, and the rounds overlap. The CSM's microseconds (§2) vanish in the operations'
milliseconds, which are spent on consensus rounds and on building and dropping the shards.

## 4. What is not measured, and why

The CSM is on the consensus path only. Points are written and searched through the collections' data path, which the
fork does not change, so a vector benchmark (`vector-db-benchmark`) would compare identical code. Resharding and
shard keys are outside the first slice, so their operations are not measured either.

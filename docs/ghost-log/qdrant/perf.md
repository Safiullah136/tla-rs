# Qdrant CSM: the fork, Qdrant's tests, and performance (QD7)

The fork is Qdrant at the pin with the port's consensus state machine mounted in place of Qdrant's. It shows two
things. First, the verified code is the code Qdrant runs: Qdrant's own tests pass on it. Second, it costs nothing
measurable. Everything here runs on the build machine (128 cores); no cloud machines are used.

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

Results: pending (`evidence/qd7-perf.txt` once run).

## 3. What is not measured, and why

The CSM is on the consensus path only. Points are written and searched through the collections' data path, which the
fork does not change, so a vector benchmark (`vector-db-benchmark`) would compare identical code. An end-to-end
measurement of consensus operations on a three-node cluster is QD7-4, next.

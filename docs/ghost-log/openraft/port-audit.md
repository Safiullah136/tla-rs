# The openraft port: discipline, transformations, ledger

> The port ledger of the O line (`roadmap.md` §4). Started 2026-10-05 with O1a (the protocol tier and
> its boundary compile in-crate). Every number here is produced by a script and can be re-derived:
> `scripts/port_seed_openraft.py` (the seed and its per-file rewrite counts), `scripts/port_diff_openraft.sh`
> (the diff-1 table), the module list `scripts/port_openraft_modules.txt`, and the pinned sources in
> `third_party/openraft.lock` (fetched by `scripts/fetch_openraft.sh`).

## 1. Discipline

The same rules as the raft-rs and Timely ports (`../raftrs/port-audit.md` §1, `../timely/port-audit.md`
§1): a port, not a rewrite. The original's module layout, call graph, statement order and names are kept;
the only edits are the registered transformation categories of §2, each counted per file; features the
proof does not cover are gated by configuration (`roadmap.md` §3), not by deleting code.

**One difference from the earlier ports.** The openraft port is *generated*: `scripts/port_seed_openraft.py
--force` rebuilds every seeded file from the pinned originals, applying all transformations (import
re-anchoring, attribute drops, the hand-written derive expansions of `scripts/port_openraft_expansions.py`,
the let-chain split, the one removal). There are no hand edits inside seeded files; the diff-1 ledger is
therefore the diff between the pinned original and the regenerated file, and anyone can reproduce it. Hand-
written files are the port's own files only (§4).

## 2. Transformation categories

The shared categories T1–T9 (`../raftrs/port-audit.md` §2) apply. Used so far:

| Category | Meaning here | Count at O1a |
|---|---|---|
| T1 | external crate replaced by a shim with the same surface | `tracing` (macros compiled out), `maplit` (two macros), `rand` (`Rng`/`RngExt`, one `random_range`), `futures_util` (`Stream` and two marker constructors), `futures_channel` (one oneshot), `anyerror` (`AnyError`), `peel_off` (the trait, verbatim), chrono (in `display_ext/display_instant.rs`, `Debug` rendering of the time) |
| T3 | equivalent rewrite forced by the toolchain | `if .. && let ..` chains (edition 2024) split into nested `if`s: 16 conjuncts in 9 files, none with an `else` |
| T9 | one-off removal of unreachable code | quorum-set's `impl QuorumSet for QuorumTree` + `collect_tree_ids` + two `use` lines (41 lines): openraft never builds a `QuorumTree`, and the `tree` module needs sha2 |
| T9-import | import re-anchoring (`crate::` → `crate::ports::openraft::`, external crates → `shims::`) | 1,071 + 269 + 14 (`$crate` in validit) + 7 (`quorum_set::`) |

New categories of this port:

| Category | Meaning | Count at O1a |
|---|---|---|
| **TO1** | **slice**: a port-own file carrying verbatim copies of the items the tier reaches from an original file that is otherwise host code; each item cites its original line range | `errors/mod.rs` (11 items + 1), `config/mod.rs` (`Config`: 8 fields, 3 accessors), `core/raft_msg/mod.rs` (1 alias), `raft/stream_append.rs` (1 alias), `raft/responder/mod.rs` → later seeded whole, `metrics/mod.rs` (1 struct), `impls/mod.rs` (1 re-export), `base/mod.rs` (`OptionalFeatures`, `OptionalSerde`'s non-serde arm) |
| **TO2** | **proc-macro attribute dropped**, with the expansion the tier needs written by hand and appended to the file | 252 attribute lines (`#[since]` 63 sites, `#[tracing::instrument]` 43, `#[add_async_trait]`, `#[error(..)]`, `#[display(..)]`, `#[variant_name]`, inline `#[from]`), 22 derives (`thiserror::Error`, `derive_more::{Display,From,TryInto}`, `VariantName`), 49 `use openraft_macros::..` lines, 6 `#[macro_export]` (validit); 325 lines of expansions appended to 18 files (`Display`/`Error`/`From` impls whose format strings are the dropped attributes', cited by line) plus the expansions written directly in the `errors/mod.rs` slice |

Not yet used: T4 (monomorphization; O2), TO3 (the handler borrow rewrite, if O2 needs it).

## 3. Sources and the module list

| Origin | Pinned at | Seeded into | Files |
|---|---|---|---|
| openraft `openraft/src` | `49488dd5` | `src/ports/openraft/<same path>` | 137 (82 tier + 55 boundary) |
| quorum-set 0.2.0 (`progress/`, `quorum/`) | crates.io, sha256 in the lock | `quorum_set/` | 11 |
| openraft-rt `rt/src` (the runtime traits) | same checkout | `shims/openraft_rt/` | 9 |
| validit 0.2.6 | crates.io, sha256 | `shims/validit/` | 5 |
| display-more 0.2.6 | crates.io, sha256 | `shims/display_more/` | 6 |

The tier is the verified region to be (`roadmap.md` §0): `engine/`, `raft_state/`, `vote/`, `progress/`,
`membership/`, `proposer/`, `log_id/`, `entry/`, `quorum/`, `log_id_range.rs`, `change_members.rs`,
`node.rs`, `utime.rs`, plus `quorum_set/`. The boundary files are the types the tier names (messages,
errors, storage traits, the type config, responders); they compile, are not protocol logic, and stay
outside `verus!` as external code unless O2 finds a reason to bring one in.

## 4. The port's own files (no original)

| File | Content | Class |
|---|---|---|
| `mod.rs` | mirror of `openraft/src/lib.rs`: `func_name!` (verbatim), module tree, root re-exports, `AppData*` (verbatim) | T9-import |
| `shims/mod.rs` | the T1 shims of §2 and the roots of the three seeded crates | T1 |
| `shims/{openraft_rt,validit,display_more}/mod.rs` | the three crate roots, minus features not carried (`single-threaded`, `bench`, `display_unix_epoch`) | T1 |
| `quorum_set/mod.rs` | quorum-set's `lib.rs` minus `tree` | T9 |
| `errors/mod.rs`, `config/mod.rs`, `core/raft_msg/mod.rs`, `raft/stream_append.rs`, `metrics/mod.rs`, `impls/mod.rs` | slices | TO1 |
| `base/mod.rs`, `core/mod.rs`, `core/sm/mod.rs`, `display_ext/mod.rs`, `raft/mod.rs`, `raft/message/mod.rs`, `raft/linearizable_read/mod.rs`, `replication/mod.rs`, `storage/mod.rs`, `storage/v2/mod.rs`, `batch/mod.rs` | declarations and re-exports of the seeded boundary files (the originals declare host modules too) | T9-import |
| `display_ext/display_instant.rs` | the original with chrono's four `format` calls replaced by `Debug` of the `SystemTime` (marked `// T1`) | T1 |

## 5. diff-1 ledger at O1a (2026-10-05)

`scripts/port_diff_openraft.sh`, verbatim = original lines kept unchanged (the port header is excluded;
appended expansions count as added lines):

| Group | Files | Original lines | Port lines | Added | Removed | Verbatim |
|---|---|---|---|---|---|---|
| openraft tier | 82 | 13,689 | 13,561 | 938 | 1066 | 92.2% |
| openraft boundary | 55 | 5,230 | 5,381 | 734 | 583 | 88.9% |
| quorum-set | 11 | 1,198 | 1,157 | 15 | 56 | 95.3% |
| openraft-rt | 9 | 793 | 787 | 21 | 27 | 96.6% |
| validit | 5 | 691 | 687 | 35 | 39 | 94.4% |
| display-more | 6 | 954 | 954 | 5 | 5 | 99.5% |
| **TOTAL** | **168** | **22,555** | **22,527** | **1748** | **1776** | **92.1%** |

(The per-group rows are filled from the saved table in the next revision of this file; the total is the
tool's.) Size of the port, code lines (non-blank, non-comment): 15,435 in 192 files, of which the tier
is about 8.5K (`engine` 3,895, `raft_state` 1,207, `vote` 1,180, `membership` 731, `quorum_set` 712,
`proposer` 550, `progress` 537, `log_id` 441, `entry` 344, `utime`/`node`/`change_members`/
`log_id_range` 378), the boundary about 3.5K, and the shims about 1.7K.

## 6. What O1a leaves for O1b and O2

- **O1b, the `raft_core` lift (TO1).** The ≈380 lines of protocol decisions in `core/raft_core.rs`
  (follower commit adoption, `handle_tick_election`, read admission, membership-change admission,
  `does_vote_match`, the direct `engine.state` writes) and the read queue (`core/linearizable_read`,
  `raft/linearizable_read`, 457 lines) are not yet in the port. They need a port-own carrier for the
  `RaftCore` fields they touch; the lift is planned as the first step of O1b.
- **Compiles, not verified.** Everything is outside `verus!`; `verus --no-verify` builds the crate with
  0 errors. O2 brings the tier inside `verus!` (T4 monomorphization first).
- **Host surface not ported** (and not meant to be): `core/raft_core.rs` (the executor and runtime),
  `replication/` task bodies (K5), `storage/` implementations and `helper.rs`, `network/`, `metrics/`,
  `raft/raft_inner.rs` and the `Raft<C>` API, `tests-turmoil`, the examples and stores.

# The openraft port: discipline, transformations, ledger

> The port ledger of the O line (`roadmap.md` §4). Started 2026-10-05 with O1a (the protocol tier and
> its boundary compile in-crate) and O1b (the `raft_core` decisions lifted into a carrier), both the same day. Every number here is produced by a script and can be re-derived:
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
| T1 | external crate replaced by a shim with the same surface | `tracing` (macros compiled out), `maplit` (two macros), `rand` (`Rng`/`RngExt`, one `random_range`), `futures_util` (`Stream` and two marker constructors), `futures_channel` (one oneshot), `anyerror` (`AnyError`), `peel_off` (the trait, verbatim), chrono (in `display_ext/display_instant.rs`, `Debug` rendering of the time); metrics compiled out (`shims::metrics`: `RuntimeStats` with empty recorders, the `MetricsRecorder` trait reduced to the three methods called); the pending-read deadline notifier (records the deadline instead of spawning a timer task) |
| T3 | equivalent rewrite forced by the toolchain | `if .. && let ..` chains (edition 2024) split into nested `if`s: 18 conjuncts in 10 files, none with an `else` |
| T9 | one-off removal of unreachable code | quorum-set's `impl QuorumSet for QuorumTree` + `collect_tree_ids` + two `use` lines (41 lines): openraft never builds a `QuorumTree`, and the `tree` module needs sha2 |
| T9-import | import re-anchoring (`crate::` → `crate::ports::openraft::`, external crates → `shims::`) | 1,138 + 311 + 14 (`$crate` in validit) + 7 (`quorum_set::`) |
| **T4** | **monomorphization to the one type configuration** (O2, 2026-10-05): Verus rejects the generic associated types of `RaftTypeConfig` (`Responder<T>`, `Batch<T>`, the runtime's), so every seeded openraft file is monomorphized to the concrete config `C` of `type_config_impl.rs` (adv leader ids over u64, unit nodes, u64 payloads, `Vec` batches, the oneshot responder, the std host runtime of `shims/host_runtime.rs`). The seed script erases the parameter `C` and its bound from every generic list (declarations and uses alike: `Engine<C>` → `Engine`, `LogIdOf<C>` → `LogIdOf`), drops `where C: RaftTypeConfig`, qualifies `C::X` as `<C as RaftTypeConfig>::X`, turns `PhantomData<C>` into `PhantomData<()>`, treats `Self` as the config in the alias uses of `TypeConfigExt`, and imports the concrete type where a file names it. Per-file: the unit state machine's test gate dropped (it is the default `SM`, which rustc now checks at the declaration), `T: 'static` on `TypeConfigExt::mutex`, `as_slice` for the batch display in `Command`; the two host-only key-log-id scans (`LogIdList::get_key_log_ids`, `RaftLogReader::get_key_log_ids`, startup code of `storage/helper.rs`) removed under T9 since their generic `CLID` is tied to the config. The hand-written slices and shims that were generic over `C` were monomorphized once by the same function. | 1,360 lines in 155 files |

New categories of this port:

| Category | Meaning | Count at O1a |
|---|---|---|
| **TO1** | **slice**: a port-own file carrying verbatim copies of the items the tier reaches from an original file that is otherwise host code, each item citing its original line range; and the **lift** (§7): the protocol decisions of `core/raft_core.rs` extracted by item name into the carrier `core/protocol.rs` by the seed script | slices: `errors/mod.rs` (12 items), `config/mod.rs` (`Config`: 13 fields, 4 accessors), `core/raft_msg/mod.rs` (3 aliases), `raft/stream_append.rs` (1 alias), `raft/mod.rs` (`ReadPolicy`), `raft/linearizable_read/linearizer.rs` (the state half of `Linearizer`), `metrics/mod.rs` (1 struct), `impls/mod.rs` (1 re-export), `base/mod.rs` (`OptionalFeatures`, `OptionalSerde`'s non-serde arm); lift: 23 items, 742 original lines |
| **TO2** | **proc-macro attribute dropped**, with the expansion the tier needs written by hand and appended to the file | 278 attribute lines (`#[since]`, `#[tracing::instrument]`, `#[add_async_trait]`, `#[error(..)]`, `#[display(..)]`, `#[variant_name]`, inline `#[from]`), 24 derives (`thiserror::Error`, `derive_more::{Display,From,TryInto}`, `VariantName`), 54 `use openraft_macros::..` lines, 6 `#[macro_export]` (validit); 352 lines of expansions appended to 19 files (`Display`/`Error`/`From` impls whose format strings are the dropped attributes', cited by line) plus the expansions written directly in the `errors/mod.rs` and `raft/mod.rs` slices |

Not yet used: TO3 (the handler borrow rewrite, if O2 needs it; the probe of 2026-10-05 verified a handler holding `&'x mut` fields with by-value and `&mut self` receivers, so it may not).

## 3. Sources and the module list

| Origin | Pinned at | Seeded into | Files |
|---|---|---|---|
| openraft `openraft/src` | `49488dd5` | `src/ports/openraft/<same path>` | 155 (82 tier + 73 boundary), plus the lift of `core/raft_core.rs` into `core/protocol.rs` |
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
| `errors/mod.rs`, `config/mod.rs`, `core/raft_msg/mod.rs`, `raft/stream_append.rs`, `raft/mod.rs` (`ReadPolicy`), `raft/linearizable_read/linearizer.rs`, `metrics/mod.rs`, `impls/mod.rs` | slices | TO1 |
| `core/protocol.rs` | the lift (§7): generated by the seed script from `LIFTS`; its preamble (imports, the `CoreProtocol` carrier, the impl header) is the port's own text | TO1 |
| `core/linearizable_read/pending_read_deadline_notifier.rs` | the notifier reduced to recording the deadline (the original spawns a timer task) | T1 |
| `base/mod.rs`, `core/mod.rs`, `core/sm/mod.rs`, `display_ext/mod.rs`, `raft/message/mod.rs`, `replication/mod.rs`, `storage/mod.rs`, `storage/v2/mod.rs`, `batch/mod.rs` | declarations and re-exports of the seeded boundary files (the originals declare host modules too) | T9-import |
| `display_ext/display_instant.rs` | the original with chrono's four `format` calls replaced by `Debug` of the `SystemTime` (marked `// T1`) | T1 |
| `type_config_impl.rs` | [O2] the one type configuration `C` (`impl RaftTypeConfig for C`, the target of T4) | T4 |
| `shims/host_runtime.rs` | [O2] `HostRuntime`: std stand-ins for the runtime traits (`Never` futures, std channels and locks, a clock-seeded LCG); host plumbing the verified region never drives | T1 |

## 5. diff-1 ledger at O1b (2026-10-05)

`scripts/port_diff_openraft.sh`, verbatim = original lines kept unchanged (the port header is excluded;
appended expansions count as added lines):

| Group | Files | Original lines | Port lines | Added | Removed | Verbatim |
|---|---|---|---|---|---|---|
| openraft tier | 82 | 13,689 | 13,561 | 938 | 1066 | 92.2% |
| openraft boundary | 73 | 6,696 | 6,849 | 836 | 683 | 89.8% |
| quorum-set | 11 | 1,198 | 1,157 | 15 | 56 | 95.3% |
| openraft-rt | 9 | 793 | 787 | 21 | 27 | 96.6% |
| validit | 5 | 691 | 687 | 35 | 39 | 94.4% |
| display-more | 6 | 954 | 954 | 5 | 5 | 99.5% |
| **TOTAL** | **186** | **24,021** | **23,995** | **1850** | **1876** | **92.2%** |

(The per-group rows are filled from the saved table in the next revision of this file; the total is the
tool's.) **At O2/T4 (2026-10-05):** TOTAL 186 files, 24,021 original lines, 23,704 port lines, +2,889 / −3,206,
**86.7% verbatim** (the drop from 92.2% is T4's 1,360 lines). The lifted carrier `core/protocol.rs` is not in the table (no whole-file original); its 23 items are listed in §7 with
their line ranges. Size of the port: 212 `.rs` files, 186 seeded, 26 the port's own.

## 6. What O1 leaves for O2

- **Compiles, not verified.** Everything is outside `verus!`; `verus --no-verify` builds the crate with 0 errors.
  O2 brings the tier and the carrier inside `verus!`, starting with the forced T4 monomorphization (the GATs of
  `RaftTypeConfig`), and decides how the carrier's host-typed fields (`Arc<RuntimeConfig>` with atomics,
  `Option<Arc<dyn MetricsRecorder>>`, the oneshot senders of the responders) are viewed: as opaque host
  values under contract, or replaced under T4.
- **Host surface not ported** (and not meant to be): the rest of `core/raft_core.rs` (the event loop, the
  command executor `run_command`/`run_*`, I/O plumbing), `replication/` task bodies (K5), `storage/`
  implementations and `helper.rs`, `network/`, `metrics/`, `raft/raft_inner.rs` and the `Raft<C>` API,
  `tests-turmoil`, the examples and stores.

## 7. The lift (O1b): `core/raft_core.rs` → `core/protocol.rs`

`RaftCore` is the async runtime. The methods below take protocol decisions and are extracted verbatim by
item name (`scripts/port_openraft_expansions.py` `LIFTS`; the seed run prints the ranges). The carrier
`CoreProtocol<C, SM>` declares the nine `RaftCore` fields they touch (`id`, `config`, `runtime_config`,
`engine`, `client_responders`, `pending_reads`, `pending_read_deadline_notifier`, `runtime_stats`,
`metrics_recorder`), with the original names and types. Inside the lifted bodies, calls to other `self`
methods resolve to lifted methods only; nothing else of `RaftCore` is referenced.

| Item | Original lines | What it decides |
|---|---|---|
| `pub(crate) struct ApplyResult<C: RaftTypeConfig> {` | `148-152` | |
| `impl<C: RaftTypeConfig> Debug for ApplyResult<C> {` | `154-162` | |
| `impl<C: RaftTypeConfig> fmt::Display for ApplyResult<C> {` | `164-172` | |
| `fn apply_membership_to_payload<C>(` | `174-186` | |
| `ensure_preconditions_satisfied` | `363-372` | |
| `handle_get_linearizer` | `374-447` | |
| `change_membership` | `466-500` | |
| `append_membership` | `502-557` | |
| `ensure_leader_log_committed` | `559-590` | |
| `ensure_leader_handler` | `592-607` | |
| `ensure_writable_leader_handler` | `609-618` | |
| `write_entries` | `620-685` | |
| `send_heartbeat` | `687-721` | |
| `process_pending_reads` | `988-1016` | |
| `fail_pending_reads` | `1018-1023` | |
| `reschedule_pending_read_check` | `1025-1028` | |
| `handle_append_entries_request` | `1676-1690` | |
| `handle_notification` | `1936-2038` | |
| `handle_local_io` | `2066-2091` | |
| `handle_state_machine_result` | `2093-2134` | |
| `handle_tick` | `2040-2064` | |
| `handle_tick_election` | `2136-2217` | |
| `does_vote_match` | `2219-2258` | |

(The "what it decides" column is filled in O4, when each item is mapped to the spec actions it closes.) The
read queue the lifted read admission uses (`core/linearizable_read/`, `raft/linearizable_read/`) is seeded
whole, except the timer notifier (T1) and the `Linearizer` handle (TO1 slice, its await half is host).

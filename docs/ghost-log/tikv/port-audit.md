# TiKV transaction-layer port audit (diff-1 ledger)

> Started 2026-10-20 at T1a (`roadmap.md` §5); the slice's files added the same day (T-slice, §4.5). Subject: TiKV at `a1fdd6a` (v8.5.8), pinned in
> `third_party/tikv.lock`; `scripts/fetch_tikv.sh` fetches the reference copy, `scripts/port_seed_tikv.py` seeds the
> port from it, and `scripts/port_diff_tikv.sh` measures every entry of this ledger file by file. The port is
> `src/ports/tikv/`. It is a port of the **unmodified** upstream code (`work/tikv-2pc`'s core is a rewrite,
> `roadmap.md` §0: not reused).
>
> **Current figures (2026-11-01, `main` at the merge of the line, `9965a30a`).** The carried files keep 88.1 % of the
> transaction layer's production lines verbatim (`txn_types/`, `storage/`: 14,767 carried, 1,750 changed; 94.0 % with
> TiKV's in-file test modules) and 98.0 % of the dependencies carried as trusted code (`shims/`). The rule is the
> paper's (a carried line counts as verbatim when it appears unchanged and in order in the port;
> `scripts/port_fidelity_tikv.py`, branch `paper-numbers`). The dated figures below are `port_diff_tikv.sh`'s, a
> diff-based count that includes the test modules, at each step. The port on `main` also carries two
> deliberate logic changes, the verified fixes of T-4 and T-3 (`fixes.md`). They change 3 of the carried lines
> counted above (88.2 % before them), fall outside the no-logic-change rule of §1, and are recorded there, not in this ledger.

This document is the static chain of evidence for the claim "the port = the original". As for raft-rs, Timely and
kad, the two diffs are recorded in separate ledgers: **diff-1**, the port diff (original source → compilable
version, no ghost code; this document), and **diff-2**, the instrumentation diff (pure additions; from T-slice on).

## 1. Porting discipline

The rules are the other ports' (`../raftrs/port-audit.md` §1, `../libp2p/port-audit.md` §1): change the original
as little as possible; never change code logic, only rewrite constructs the toolchain rejects into supported ones;
record every change; analyze consistency with the original afterwards, including performance. Three rules are
specific to this port:

1. **The decision core only, as it is.** The port is `components/txn_types` and `src/storage/mvcc` (the write
   buffer `MvccTxn`, the readers), plus the storage interface they read through (`tikv_kv`'s `Snapshot`, `Cursor`,
   `Statistics`). `txn/commands` and `txn/actions` follow at T-slice and T1b. Nothing is excluded by editing: the
   branches outside the gate (pessimistic, async commit, 1PC, API V2, flashback) stay in the files and are excluded
   by the gate predicate (`roadmap.md` §2).
2. **Mechanisms are shims, not rewrites; the trusted codec is the real codec.** The crate links no external crates,
   so the crates the ported files name are supplied by `src/ports/tikv/shims/` with the smallest surface the ported
   sources touch, and every call site stays verbatim. Three of them are not stand-ins but the pinned sources
   themselves, seeded like the port: `tikv_util::codec` (the memcomparable key codec and the number codec, whose
   two contracts `roadmap.md` §0 names), tidb's `codec` (the varint decoder the `Write` parser uses) and
   `farmhash` (the hash of `Key::gen_hash`, the latch slot of T2). What `roadmap.md` calls "the codec, trusted"
   is thus the upstream code, trusted, not a model of it.
3. **The slice is a seed parameter, not an edit.** The transaction layer's hub, `txn/commands/mod.rs`, declares and
   dispatches all 23 commands. The slice ports two (`prewrite`, `commit`); the other 20 are **excluded by the
   seed**: for each name in `EXCLUDED_COMMANDS` it drops the module declaration, the re-export, the `Command`
   variant, the request conversion and the dispatch arms, each counted (§4.5). T1b widens the slice by shortening
   that list and re-seeding; no hand edit is involved at any stage, and the ported lines stay verbatim.
4. **The derive is expanded, not dropped.** TiKV's error types rest on `thiserror`: `?` converts through the
   `From` impls it generates, and the error messages the host returns to clients are its `Display` impls. A
   proc macro cannot be shimmed, so the seed *expands* the derive: it reads the `#[error(..)]`, `#[from]` and
   `#[source]` attributes, removes them, and appends to the file the `Display`, `std::error::Error` and `From` impls
   the derive would have produced, with the same format strings, the same sources and the same conversions
   (`expand_thiserror` in the seed script). kad dropped the derives because its protocol logic read none of them;
   here the conversions are on every path.

## 2. Allowed transformations (diff-1 categories, with measurements)

T1–T9 are raft-rs's categories and keep their numbers. The "applied at T1a" column is what the seed changed;
everything else waits for T-slice / T1b, when files enter `verus!` and the subset restrictions bite.

| Category | No. | Transformation | Measured (probe) | Applied at T1a | Performance argument |
|---|---|---|---|---|---|
| logging | T1 | slog's `error!` / `debug!` / … stay in the source; the shim macros expand to nothing | 3 sites | 0 lines changed (shim) | the original logs are off the decision path |
| combinators | T3 | iterator chains → explicit loops; closures inlined | 38 chain hits / 39 closures | 0 | equivalent |
| generics / traits | T4 | `MvccTxn`, the readers and the cursor stay generic over `Snapshot`; `Box<dyn Error>` in the error type | 22 generic sites, 2 `dyn` | 0 | — |
| unsafe removal | T5 | — | 0 in the decision core (`vec_transmute` in the `tikv_util::memory` shim, verbatim, is never reached) | 0 | — |
| sorting | T6 | sort / search with a specification | 2 sites | 0 | equivalent |
| collection types | T7 | `HashMap` / `HashSet` / `BTreeMap` | 8 sites | 0 | — |
| strings / formatting | T8 | `format!`, `Display` | 4 sites | 0 | not on the hot path |
| other | T9 | one-off rewrites | — | 0 | recorded item by item |
| T9-import | | import re-anchoring: `crate::` → `crate::ports::tikv::…`, the external crates → `crate::ports::tikv::shims::…`, `tikv_kv` → `storage::kv`; `extern crate` declarations dropped; edition-2015 `use` paths and `...` range patterns in `farmhash` rewritten; `std::intrinsics::{likely, unlikely}` → the shim's identity hints | — | 206 paths + 3 declarations + 28 edition rewrites + 2 hints (§4.1) | none |
| T9-derive | | the `thiserror::Error` derive expanded (rule 3): 7 derives, 44 `#[error(..)]` attributes, 13 `#[from]` / `#[source]`, 4 `use thiserror::Error` imports, replaced by 7 generated impl groups appended to the files | — | 68 attribute lines → 7 impl groups (§4.1) | none: the generated code is what the derive generated |
| T9-mod | | declarations of modules not ported dropped: `consistency_check`, `mvcc_read_tracker`, `scanner`, `stream_event`, codec's `byte`; three re-exports of their items dropped from `pub use` groups; `metrics` kept and provided as a no-op shim | — | 5 declarations + 3 re-exports (§4.1) | none |
| T9-cfg | | TiKV's `pub mod tests` of `mvcc/mod.rs` and `reader.rs`, and the `reader_tests` re-export (exported to other crates upstream) gated `#[cfg(test)]` | — | 3 lines (§4.1) | none |
| T9-subset | | `storage/kv/mod.rs`: the items of `tikv_kv/src/lib.rs` the ported code names, copied item by item (`Modify`, `WriteData`, `Snapshot`, `SnapshotExt`, `Iterator`, `ScanMode`, the error type, `SEEK_BOUND`, `ErrorCodeExt`); `stats.rs`: `Statistics` / `CfStatistics` / `StatsCollector` without the prometheus and protobuf conversions; `storage/mod.rs`: the module tree, the root re-exports, `Result`, `need_check_locks`; `storage/metrics.rs`: `CommandKind` verbatim + no-op counters; `txn/scheduler.rs` (two constants), `txn/sched_pool.rs` (`tls_can_enable`, a host parameter), `mvcc/reader/scanner.rs` (`has_data_in_range` verbatim), `lock_manager/lock_wait_context.rs` (the two callback types and the shared-state struct), `server/mod.rs` (one callback type) | — | 836 lines in all (§4.4) | none |
| T9-exclude | | the 20 commands outside the slice, dropped from the hub by the seed (rule 3): 20 module declarations, 20 re-exports, 20 `Command` variants, 13 request conversions, 80 dispatch arms; in `txn/mod.rs` the re-exports of 5 unported actions and of the scheduler / store; in `actions/mod.rs` 5 action modules | — | 163 + 7 + 5 (§4.5) | none: the excluded commands are never constructed |
| crate feature | | `#![feature(min_specialization)]` added to `src/lib.rs`: TiKV's `impl<T: Into<ErrorInner>> From<T> for Error { default fn from }` (three copies, verbatim) | — | 1 line | none |

**Pre-port probe (2026-10-20, `scripts/raftrs_compat_probe.py` on the ten decision-core files, test modules
excluded):** 3,897 code lines. Iterator chains 38, closures 39, generic sites 22, `dyn` 2, `unwrap` / `panic` /
`assert` 90, sort / search 2, `BTree*` 8 (counted with `HashMap`), `mem::` 4, `format!` / `String` 4, `unsafe` 0.
`lock.rs` (916 lines, 13 chains, 30 unwraps) and `reader.rs` (802 lines, 16 closures) carry most of it; `txn.rs`,
the write buffer the certificates will read, is 263 non-test lines with 17 `unwrap`s and 2 chains.

**T1a measurements (2026-10-20):** getting the port to compile needed T9-import, T9-derive, T9-mod, T9-cfg, the
T9-subset files and one crate feature. Every other category stays at zero lines changed.

## 3. What is ported, what is a shim, what is left out

### 3.1 File-level disposition

| upstream file | Lines (physical) | Disposition |
|---|---|---|
| `components/txn_types/src/{lib → mod, types, lock, write, timestamp}.rs` | 4,088 | ported (`src/ports/tikv/txn_types/`) |
| `src/storage/mvcc/{mod, txn}.rs`, `mvcc/reader/{mod, reader, point_getter}.rs` | 7,452 | ported (`src/ports/tikv/storage/mvcc/`); `mvcc/metrics.rs` is a no-op shim at its place |
| `components/tikv_kv/src/cursor.rs` | 1,281 | ported verbatim (`storage/kv/cursor.rs`) |
| `components/tikv_kv/src/{lib, stats}.rs` | 1,700 | the subset the port names, item by item (T9-subset): `storage/kv/{mod, stats}.rs` |
| `components/tikv_util/src/codec/{mod, bytes, number}.rs`, `keybuilder.rs` | 1,606 | carried verbatim as `shims/tikv_util/codec/`, `keybuilder.rs` (trusted codec) |
| `components/codec/src/{lib, buffer, number, error, convert}.rs` | 3,088 | carried verbatim as `shims/codec/` (`byte.rs`, 1,726 lines, not carried: unused) |
| `farmhash` 1.1.5 (crates.io), 9 files | 1,177 | carried verbatim as `shims/farmhash/` |
| `src/storage/mvcc/{consistency_check, mvcc_read_tracker}.rs`, `reader/scanner/` | — | not ported (admin scans, range scans: outside the gate); their declarations dropped (T9-mod) |
| `src/storage/txn/{mod, latch, txn_status_cache}.rs`, `commands/{mod, macros, prewrite, commit}.rs`, `actions/{mod, prewrite, commit, common, check_data_constraint}.rs` | 11,047 | ported (T-slice, §4.5); the hub with the 20 other commands excluded by the seed (rule 3) |
| `src/storage/{types, errors}.rs`, `lock_manager/mod.rs` | 1,356 | ported (the result types, the storage error, the `LockManager` interface with its mock) |
| `components/tikv_util/src/{deadline, lru}.rs`, `fxhash` 0.2.1 | 1,295 | carried verbatim as shims (the command deadline, the status cache's LRU and slot hash) |
| `src/storage/txn/{scheduler, sched_pool, flow_controller, store, task}.rs`, `lock_manager/{lock_wait_context, lock_waiting_queue}.rs` | — | the scheduler and the pessimistic lock-waiting machinery: hosts (T2) / outside the gate; `scheduler`, `sched_pool`, `lock_wait_context` as one- to three-item subsets |
| `src/storage/txn/commands/<the 20 others>.rs`, `actions/{acquire_pessimistic_lock, check_txn_status, cleanup, flashback_to_version, gc}.rs` | — | **excluded by the seed** (T1b re-seeds with a shorter list) |
| the other external crates | — | **shims** (§3.2) |

### 3.2 The shims

Two kinds, as in kad. A **faithful** shim computes what the crate computes. A **signature-level** shim has the
crate's types and method shapes for state the gate keeps empty or machinery the port never runs. In the fidelity
harness (`roadmap.md` §6) the port is compiled against the real crates instead.

| Shim | Stands for | Kind | Notes |
|---|---|---|---|
| `tikv_util::codec`, `keybuilder` | the key and number codecs | **verbatim** | 1,606 upstream lines; the two codec contracts of `roadmap.md` §0 are stated over this code |
| `codec` (tidb) | `prelude::NumberDecoder`, `Error` | **verbatim** | `byte` dropped |
| `farmhash` | `fingerprint64` | **verbatim** | the hash is observable (the latch slot) |
| `kvproto` | `kvrpcpb::{LockInfo, Mutation, Context, KeyError, the enums}`, `errorpb::Error`, `metapb::RegionEpoch`, `deadlock::WaitForEntry`, `import_sstpb::SstMeta` | faithful (plain structs with the generated accessors) | the wire encoding is not here: the port never serialises them |
| `engine_traits` | `CF_*`, `IterOptions`, `ReadOptions`, `IterMetricsCollector`, `MetricsExt` | faithful | option records the engine behind `Snapshot` reads |
| `raftstore::store` | `TxnExt`, `PeerPessimisticLocks` (`get`, `scan_locks`), `LocksStatus` | faithful | empty under the classic gate (the rely of `roadmap.md` §2); `RwLock` is std's with `parking_lot`'s shape |
| `concurrency_manager` | `ConcurrencyManager`, `KeyHandleGuard`, `InvalidMaxTsUpdate` | signature level | never used under the gate; T3 replaces it by the port |
| `tikv_util` (rest) | `Either`, `memory::{HeapSize, vec_transmute}`, `time::Instant`, `metrics::CRITICAL_ERROR`, the panic mark | faithful (`memory.rs` is the upstream impls for the types the port uses) | |
| `collections` | `HashMap`, `HashSet` | faithful | std's maps (upstream: hashbrown behind the same names); iteration order is not read |
| `bitflags`, `byteorder`, `static_assertions` | the macros / traits | faithful | |
| `error_code` | `ErrorCode`, `ErrorCodeExt`, the `storage::*`, `codec::*`, `raftstore::*` codes | faithful (strings) | reported, never branched on |
| `thiserror` | — | import target only | the derive is expanded (rule 3) |
| `log_wrappers` | `Value::{key, value}` | faithful (hex, redaction off) | display only |
| `slog`, `resource_metering`, `pd_client`, `macros` (`box_err!`, `fail_point!`, slog's) | logging, metering, a wrapped error, macros | no-op / faithful | `fail_point!` is a no-op as in a release TiKV |
| `engine_rocks`, `tidb_query_datatype` | — | empty | named only in `#[cfg(test)]` modules |
| `fxhash` | `hash` | **verbatim** | the status cache's slot hash |
| `crossbeam::utils::CachePadded`, `parking_lot::{Mutex, RwLock}` | the latch slots' padding and locks | faithful (padding dropped; std locks, poisoning taken over) | the latch is `Latches` verbatim over them (T2's object) |
| `tracker` | `RequestType` (verbatim), `TrackerToken` | faithful | the per-request timing slabs are not here |
| `protobuf::error::ProtobufError` | — | signature level | never constructed |
| `futures_executor::block_on` | a minimal executor | faithful | reached only by the async-commit path, which the concurrency-manager shim refuses (`unreachable!`: the gate's exclusion made explicit) |
| `storage/mvcc/metrics.rs` | the histograms and counters the readers observe | no-op | |

## 4. diff-1 ledger

### 4.1 Seed: import re-anchoring, the derive expansion, unported modules (2026-10-20)

`scripts/port_seed_tikv.py`, per file (the counts the script prints):

| upstream file | lines out | rewrites | detail |
|---|---|---|---|
| `txn_types/src/lib.rs` | 122 | 27 | `#[error]` expanded 8, `#[from]`/`#[source]` 3, error_code 7, extern crate 1, kvproto 2, derive dropped 2, derives expanded 2, thiserror import 1, tikv_util 1 |
| `txn_types/src/types.rs` | 917 | 8 | bitflags 1, byteorder 1, collections 1, farmhash 1, kvproto 1, log_wrappers 2, tikv_util 1 |
| `txn_types/src/lock.rs` | 2,186 | 26 | bitflags 1, byteorder 1, collections 1, crate-root 1, kvproto 1, log_wrappers 20, tikv_util 1 |
| `txn_types/src/write.rs` | 592 | 4 | codec crate 1, crate-root 1, log_wrappers 1, tikv_util 1 |
| `txn_types/src/timestamp.rs` | 259 | 11 | collections 1, crate-root 1, slog 6, tikv_util 3 |
| `storage/mvcc/mod.rs` | 849 | 100 | `#[error]` expanded 26, `#[from]`/`#[source]` 7, codec crate 2, concurrency_manager 1, engine_traits 1, error_code 23, kvproto 3, log_wrappers 2, pd_client 2, derive dropped 2, storage::kv 2, tests cfg-gated 1, derives expanded 2, thiserror import 1, tikv_util 2, txn_types 20, unported module 2, unported re-export 1 |
| `storage/mvcc/txn.rs` | 1,875 | 16 | concurrency_manager 1, crate-root 3, engine_traits 1, kvproto 7, storage::kv 1, txn_types 3 |
| `storage/mvcc/reader/mod.rs` | 93 | 5 | tests re-export cfg-gated 1, txn_types 2, unported module 1, unported re-export 1 |
| `storage/mvcc/reader/reader.rs` | 2,939 | 25 | concurrency_manager 1, crate-root 2, engine_rocks 2, engine_traits 2, kvproto 2, pd_client 1, raftstore 2, resource_metering 2, tests cfg-gated 1, tikv_kv 1, tikv_util 1, txn_types 8 |
| `storage/mvcc/reader/point_getter.rs` | 1,627 | 15 | codec crate 1, crate-root 2, engine_rocks 1, engine_traits 1, kvproto 2, resource_metering 1, tidb_query_datatype 1, tikv_kv 1, txn_types 5 |
| `tikv_util/src/codec/mod.rs` | 92 | 19 | `#[error]` expanded 6, `#[from]` 1, error_code 7, derive dropped 1, derive expanded 1, thiserror import 1, tikv_util 1, unported module (`stream_event`) 1 |
| `tikv_util/src/codec/bytes.rs` | 702 | 3 | byteorder 1, crate-root 2 |
| `tikv_util/src/codec/number.rs` | 644 | 3 | byteorder 1, crate-root 2 |
| `tikv_util/src/keybuilder.rs` | 162 | 0 | |
| `tikv_kv/src/cursor.rs` | 1,281 | 14 | crate-root 2, engine_rocks 1, engine_traits 2, kvproto 1, log_wrappers 4, raftstore 1, tikv_util 1, txn_types 2 |
| `codec/src/lib.rs` | 26 | 4 | extern crate 2, unported module (`byte`) 1, unported re-export 1 |
| `codec/src/buffer.rs` | 653 | 2 | crate-root 1, intrinsics hint 1 |
| `codec/src/number.rs` | 2,285 | 14 | byteorder 11, crate-root 2, intrinsics hint 1 |
| `codec/src/error.rs` | 60 | 16 | `#[error]` expanded 4, `#[from]` 2, error_code 4, derive dropped 2, derives expanded 2, static_assertions 1, thiserror import 1 |
| `codec/src/convert.rs` | 56 | 0 | |
| `farmhash/src/lib.rs` | 110 | 10 | edition-2015 use path 6, farmhash self-paths 4 |
| `farmhash/src/platform.rs` | 446 | 0 | |
| `farmhash/src/farmhash{na,mk,uo,xo,na_shared,cc_shared,mk_shared}.rs` | 621 | 22 | edition-2015 use path 17, range pattern 5 |
| **total** | | **344** | |

The expansion (T9-derive) in detail: `txn_types::{ErrorInner, Error}`, `mvcc::{ErrorInner, Error}`,
`tikv_util::codec::Error`, `codec::{ErrorInner, Error}`. For each enum: a `Display` with one arm per variant
(`write!(f, <the attribute's format string>, <its arguments>)`, struct fields bound by name, tuple fields as
`_0`, `_1`), an `Error::source` returning the `#[from]` / `#[source]` field (a boxed trait object dereferenced,
as `thiserror`'s `AsDynError` does), and one `From<T>` per single-field `#[from]` variant. For the two
`#[error(transparent)]` structs: `Display` and `source` delegate to the boxed inner error, `From<Box<ErrorInner>>`
is generated. Reviewable by reading the appended block of each file against the attributes in the pinned source
(`scripts/port_diff_tikv.sh <file>` shows both).

### 4.5 Seed, second round: the slice's files (2026-10-20)

`scripts/port_seed_tikv.py`, per file (the slice's additions; 813 rewrites over all 49 files after this round):

| upstream file | lines out | rewrites | detail |
|---|---|---|---|
| `txn/mod.rs` | 264 | 55 | `#[error]` expanded 13, `#[from]` 8, error_code 10, derives expanded 2, unported module 3 (`flow_controller`, `store`, `task`), unported re-export 6 (5 actions, `scheduler::TxnScheduler`), `RESOLVE_LOCK_BATCH_SIZE` re-export 1, tests cfg-gated 1, protobuf 1, concurrency_manager 1, … |
| `txn/latch.rs` | 555 | 2 | crossbeam 1, parking_lot 1 |
| `txn/txn_status_cache.rs` | 1,573 | 12 | fail (test-only paths) 5, fxhash 1, crossbeam 1, parking_lot 1, … |
| `txn/commands/mod.rs` | 873 | 163 | **excluded commands: 20 declarations, 20 re-exports, 20 variants, 13 request conversions, 80 dispatch arms**; tracker 1, kvproto 2, … |
| `txn/commands/macros.rs` | 175 | 24 | crate-root 16, tikv_util 5, tracker 2, txn_types 1 |
| `txn/commands/prewrite.rs` | 3,045 | 33 | concurrency_manager 8, crate-root 10, engine_traits 3, kvproto 3, … |
| `txn/commands/commit.rs` | 90 | 4 | crate-root 1, txn_types 3 |
| `txn/actions/mod.rs` | 20 | 10 | unported action 5, tests cfg-gated 1, crate-root 4 |
| `txn/actions/prewrite.rs` | 3,184 | 50 | crate-root 28, kvproto 8, `use fail::fail_point` dropped 1, futures_executor 1, tests cfg-gated 1, … |
| `txn/actions/commit.rs` | 739 | 24 | txn_types 7, crate-root 6, kvproto 4, tikv_util 4, tests cfg-gated 1, … |
| `txn/actions/common.rs`, `check_data_constraint.rs` | 91 + 157 | 6 + 5 | paths |
| `storage/types.rs` | 488 | 3 | paths |
| `storage/errors.rs` | 601 | 56 | `#[error]` expanded 19, `#[from]` 6, error_code 15, derives expanded 3, … |
| `storage/lock_manager/mod.rs` | 248 | 10 | unported module (`lock_waiting_queue`) 1, paths 9 |
| `tikv_util/src/deadline.rs`, `lru.rs` | 166 + 805 | 2 + 1 | `use fail::fail_point` dropped 1, kvproto 1; collections 1 |
| `fxhash/lib.rs` | 324 | 4 | byteorder 1, crate-root lint 1, edition-2015 anonymous parameter 1, extern crate 1 |

Two seed rules were added for this round and apply everywhere: members of a `use std::{..}` group are std's
(the `collections` crate rule no longer touches them), and `use fail::fail_point;` is dropped (the macro is in
textual scope from `shims/macros.rs`; `fail_point!` expands to nothing, as in a release TiKV).

### 4.2 Hand edits

None. Everything the port needed beyond the seed is in the port's own files (§4.4).

### 4.3 Compile fixes that turned out to be seed rules

Recorded so that a reader sees what a verbatim port of TiKV meets: (a) TiKV's `pub mod tests` are exported to
other crates and not `cfg(test)` upstream → T9-cfg; (b) `codec` means two crates (tidb's `codec` and
`tikv_util::codec`, both imported as `codec` in different files) → the seed's `codec` rule is per crate;
(c) `std::intrinsics::{likely, unlikely}` behind `core_intrinsics` → identity hints in `shims/mod.rs`;
(d) `#![feature(min_specialization)]` for the `default fn from` pattern → the crate feature; (e) `farmhash` is
edition 2015 → `use` paths and `...` patterns.

### 4.4 The port's own files

| File | Lines | Content |
|---|---|---|
| `mod.rs`, `shims/mod.rs`, `storage/mod.rs`, `storage/mvcc/metrics.rs` | 86 | declarations, the two hints, `need_check_locks`, the metrics no-ops |
| `storage/kv/mod.rs`, `storage/kv/stats.rs` | 312 | T9-subset (§2) |
| `shims/kvproto.rs` | 185 | the messages (§3.2) |
| `shims/engine_traits.rs`, `raftstore.rs`, `tikv_util/{mod,memory}.rs`, `byteorder.rs`, `error_code.rs`, `bitflags.rs` | 438 | faithful shims |
| `shims/concurrency_manager.rs`, `macros.rs`, `log_wrappers.rs`, `slog.rs`, `pd_client.rs`, `static_assertions.rs`, `collections.rs`, `thiserror.rs`, `resource_metering.rs`, `engine_rocks.rs`, `tidb_query_datatype.rs` | 113 | signature-level / no-op shims |
| `storage/mod.rs`, `storage/metrics.rs`, `txn/{scheduler, sched_pool}.rs`, `mvcc/reader/scanner.rs`, `lock_manager/lock_wait_context.rs`, `server/mod.rs` | 262 | T9-subset, second round (§2) |
| `shims/{crossbeam, parking_lot, tracker, protobuf, futures_executor}.rs`, `concurrency_manager.rs` (rewritten: `update_max_ts`, the refused `lock_key`), `pd_client.rs` (+ `Feature`), `kvproto.rs` (+ the requests, the error details, `MvccInfo`, the raftstore flags: 185 → 420 lines) | 574 | shims, second round |
| **total hand-written** | **1,970** | after the slice round |

### 4.6 Compile status after the slice round (2026-10-20)

The whole crate builds with the slice (0 errors; the port's warnings: two unused no-op macros, one unused doc
comment inside a carried macro). `scripts/port_diff_tikv.sh`: 49 files, 32,466 upstream lines, **96.8 %
verbatim**. The hub `txn/commands/mod.rs` is at 70.2 % (357 of 1,200 lines dropped: the excluded commands'
declarations, variants, conversions and arms, rule 3), `txn/actions/mod.rs` at 52.6 % (a 19-line file, 9 lines
of excluded declarations), `txn/mod.rs` 79.1 % and `storage/errors.rs` 91.6 % (the error expansion); every
other file of the slice is at 93.4 %–99.6 %, the decision-core bodies (`actions/prewrite.rs` 98.5 %,
`actions/commit.rs` 96.9 %, `commands/prewrite.rs` 98.9 %, `latch.rs` 99.6 %) untouched but for paths.

### 4.7 The slice's exec side enters `verus!` (2026-10-20)

The files the first certificate reads are in `verus!` with contracts: `txn_types/{mod,timestamp,types,write,
lock}.rs`, `storage/kv/{mod,stats,cursor}.rs`, `storage/mvcc/{mod,txn,metrics}.rs`, `storage/mvcc/reader/
{mod,reader}.rs`, `storage/txn/{mod,errors}.rs`, `storage/{types,metrics}.rs`, `storage/txn/actions/commit.rs`,
`storage/txn/commands/{mod,macros,commit}.rs`, and the shims they name (`shims/{tikv_util,engine_traits,
raftstore,kvproto}.rs`). The new port-side files are `surface/{codec,views,host_types,couple}.rs` (§4.4 of the
raft-rs audit: the trusted contracts and the Couple are the port's own, outside the verbatim count). The edits,
by category (every site carries a `[port, T-slice, …]` comment):

| Category | Sites | What |
|---|---|---|
| T9-vis | fields of `MvccTxn`, `MvccReader`, `Key`, `TimeStamp`, `ReleasedLocks`, `ReaderWithStats` made `pub` (upstream private / `pub(crate)`); `storage::types` made `pub mod`; `mvcc::reader` and `mvcc::txn` re-export their spec functions; `storage::txn` re-exports the prewrite action's specifications (`prewrite_step`, `lock_batch`, `lock_shape`, `lock_type_of`, `long_value`; the `actions` module is private upstream) for `surface/segments.rs`; `mvcc::reader` re-exports the point getter's specs (`pg_gate`, `pg_frame`, `read_lock_ok`, `read_value_ok`) for `surface/drivers.rs` | the specifications read the fields; the verifier has no `pub(crate)` for specs |
| T9-derive | `Structural` on the enums compared with `==` (`WriteType`, `LockType`, `LastChange`, `ScanMode`, `NewerTsCheckState`, `CommandKind`, `ResponsePolicy`, the kvproto request enums); hand-written `Ord`/`PartialOrd` for `TimeStamp` (with `OrdSpecImpl`), `Default` for `LastChange` and `ReleasedLocks`, `Clone` for `Mutation` and `TxnExtra` (outside `verus!`), the `Counter` newtype's `Add`/`AddAssign` through vstd's operator specs | the derives have no specification the verifier can use |
| T9-syntax | `Box<dyn Error + Send + Sync>` behind the `DynError` newtype (four error types); the specialized `impl From<ErrorInner> for Error { default fn }` dropped, the blanket `impl<T: Into<ErrorInner>> From<T>` alone covers it (vstd's reflexive `Into`); byte-string constants (`PROTECTED`) and `&'static` lifetimes on constants; `pub static` → `pub exec static` in the metrics shim | the verifier rejects `dyn`, the specialization pair and the constant forms |
| T9-call | `Cow::as_ref` / `Cow::into_owned` on `Cow<LockOrSharedLocks>` through two forwards (`cow_lock_ref`, `cow_lock_owned`; kad's precedent); `&mut reader` → `&mut reader.reader` where `ReaderWithStats` derefs to the reader | `assume_specification` must match the generic signature exactly; no `DerefMut` coercion |
| T3 | `.map(\|(w, _)\| w)` → a `match`; `while let Some(..) = self.seek_write(..)?` → `loop` + `match`; `let Some(v) = .. else { return }` → a `match`; `for modify in self.modifies.iter().rev()` → an index loop from the end; `for ts in &lock.rollback_ts` → an index loop; `for k in self.keys { push(commit(..)?) }` → an index loop with the key cloned out and the call hoisted into a `let`; `mut ts: TimeStamp` → a parameter copied into a mutable local; a `_` in a pattern bound (`c`) | the verifier's loops carry invariants, closures and `let-else` are unsupported, a shadowed name in a postcondition resolves to the local |
| T9-subset | `SnapshotExt::get_term` returns `Option<u64>` (upstream `Option<NonZeroU64>`: the type alias has no specification) | the host trait, read once |
| ghost | `let ghost` bindings, `proof { .. }` blocks, loop `invariant`/`decreases`, `requires`/`ensures` on the functions | no executable change |

**The prewrite action (same day).** `actions/prewrite.rs`, `actions/check_data_constraint.rs`, `actions/common.rs`
and `txn/sched_pool.rs` enter `verus!`. Edits: T9-call forwards for `txn.concurrency_manager.update_max_ts(ts, ||
format!(..))` (`update_max_ts_prewrite`), `primary.to_vec()` (`primary_to_vec`), `tls_can_enable(LAST_CHANGE_TS)`
(`last_change_ts_enabled`: the constant lives outside `verus!`) and the four `box_err!` sites (`box_error`,
`other_error`, `other_error_generation`; the macro formats the location); T3: `check_for_newer_version`'s
`while let` as a loop with a match, `prev_write.map(|(w, _)| w)` as a match, `assert_eq!(generation, 0)` as
`assert!`; the `#[cfg(debug_assertions)]` block of `write_lock` (a `debug_assert!` over a closure) additionally
gated `not(verus_keep_ghost)`; `external_body` at the signature for the gated-out paths (`check_assertion`,
`amend_pessimistic_lock`, `async_commit_timestamps`, `lock_info`, the two error builders, `next_last_change_info`);
the `max_commit_ts` `unreachable!()` as a `requires`. Trusted items 154 → 173 (`trusted.txt`). After it:
`actions/prewrite.rs` 96.5 % verbatim, `check_data_constraint.rs` 96.2 %, `common.rs` 91.2 %; the whole port
**95.8 %**.

**The prewrite command (same day).** `commands/prewrite.rs` and `mvcc/reader/scanner.rs` enter `verus!`; the request
context (`kvproto::Context`, `ResourceControlContext`) and `PrewriteResult` move into `verus!` (their getters
specified; the external type specs and the four getter `assume_specification`s withdrawn). Edits: T9-call forwards
for `OldValues::default()`, `WriteData::default()`, `snapshot.clone()`, `mutations.sort_by(..)`,
`txn_status_cache.get_committed_no_promote(..)` and `&mut reader` (the `DerefMut` coercion); T3: the
`filter(..).map(..)` chain and `as_ref().map(|_| vec![])` as matches, `Some(m.key()) == async_commit_pk` as a match
calling `Key::eq`, `mutations.first().unwrap()` / `.last().unwrap()` as index expressions, `assert_ne!` as
`assert!`, the mutation loop naming its iterator (`for m in it: ..`); T9-syntax: `can_skip_constraint_check` takes
`&mut Vec<_>` (upstream `&mut [_]`: no slice coercion), `into_prewriter` moved into its own `impl` block inside
`verus!` (the constructors beside it are test helpers), `FORWARD_MIN_MUTATIONS_NUM` declared inside `verus!`,
`can_skip_constraint_check`'s `impl Snapshot` / `impl LockManager` arguments as named type parameters (the verifier
does not carry a trait contract over an anonymous `impl` parameter into the implementation); `WriteCommand::gate`
takes the context's facts (`ContextFacts`: `extra_op`, `async_apply_prewrite`); `PrewriteKind` and `MutationLock`
gain `spec fn`s and contracts (`can_skip_constraint_check`'s contract states the reordering as a permutation and
keeps its hypotheses inside the implication); `external_body` at the signature for the 1PC helpers and the
pessimistic command. Trusted items 173 → 178.

**The point read (same day).** `mvcc/reader/point_getter.rs` enters `verus!` (with `storage::need_check_locks`, the
`resource_metering` shim's counter and `mvcc::default_not_found_error`, the last trusted at the signature). Edits:
T9-call forwards for `value.to_vec()`, `>=` on byte slices (the near-seek path) and the RC-check-TS conflict
literal; T3: `.map(|o| o.map(ValueEntry::from_value))` as matches, `debug_assert!` as `assert!` (a dead arm), the
`owned_value` declaration initialized (no deferred initialization), the two statistics sums wrapping
(`wrapping_add`: release builds carry no overflow check); `external_body` at the signature for
`load_data_from_lock` (access locks are outside the gate); the cursor contract's `seek_result`/`next_result` gain
the prefix clause (a found prefix seek shares the target's user key: RocksDB's `prefix_same_as_start`); the
specifications `is_data` / `is_newest_data` moved from the reader to `surface/views.rs` (shared with the getter and the
Couple). Trusted items 178 → 183.

`scripts/port_diff_tikv.sh` after these edits: 32,466 upstream lines, **96.0 % verbatim** (from 96.8 %); the
decision-core files: `actions/commit.rs` 96.2 %, `commands/commit.rs` 92.2 % (90 lines: the certificate's
`gate`/`cert` and the loop's invariants), `reader.rs` 97.1 %, `txn.rs` 97.9 %, `lock.rs` 97.8 %, `types.rs` 94.2 %,
`cursor.rs` 97.4 %; the hub `commands/mod.rs` 69.2 % (the excluded commands, §4.5). What the verifier takes on
faith is `surface/trusted.txt`: 154 items (the codec and cursor contracts as `uninterp` + `admit`; the host
types as `external_type`; the excluded features at the signature level as `external_body`), checked by the
lint.

## 5. Compile status (T1a acceptance)

2026-10-20: the whole crate builds with the port (`verus --crate-type=dylib src/lib.rs --no-verify`), 0 errors;
the only warnings from `src/ports/tikv/` are three unused no-op macros (`warn!`, `info!`, `trace!`).
`scripts/port_diff_tikv.sh`:

| Measure | Value |
|---|---|
| Upstream lines (physical, 29 files, tests included) | 18,692 |
| Kept verbatim | 98.0 % |
| Lowest file | `codec/src/lib.rs`, 70.0 % (26 lines; two `extern crate`, `byte`) |
| Next lowest | `txn_types/lib.rs` 78.4 %, `codec/error.rs` 78.1 %, `tikv_util/codec/mod.rs` 81.6 %, `mvcc/mod.rs` 86.1 % (the error files: the attributes removed, the impls appended) |
| Decision-core files other than `mvcc/mod.rs` and `txn_types/lib.rs` | 92.7 %–99.3 % |
| Highest | `keybuilder.rs`, `codec/convert.rs`, `farmhash/platform.rs`, 100 % |

For comparison: raft-rs 98 % at A1, Timely 97.8 % at D1, kad 98.1 % at K1.

## 6. Fidelity and performance

Not yet: the differential harness of `roadmap.md` §6 is T-slice's acceptance. The port's tests (TiKV's own
`#[cfg(test)]` modules, carried) are not compiled by the gate (the crate has no test job); they are the first
candidate for the harness's "recorded histories".

**The latch, 2026-10-20.** `txn/latch.rs` enters `verus!` (the queue `Latch`, the lock `Lock`, the latches
`Latches` with `acquire` / `release`; `Lock::new` and `Lock::hash`, generic over the key type's `Hash`, stay outside
and the slice's locks come from `lock_for_keys`). Edits: T3: `for (h, cid) in self.waiting.iter().flatten()` and
`for it in self.waiting.iter_mut() { .. it.take() }` as index loops (the latter's `take` through the `take_at`
forward); `while let Some(item) = self.waiting.front()` as a length-and-index test (no `front` in vstd);
`item.as_ref()` matched directly; `for &key_hash in &lock.required_hashes[lock.owned_count..] { .. break; }` as an
index loop whose condition carries the break; the peekable iterator over the kept hashes as an index `ki` (the
`None` case's empty `dummy_vec` is the index staying at zero); `(0..size).for_each(..)` as a loop; `assert_eq!` /
`assert!` as the verifier's assertions (they are the preconditions of `release`: the caller is at the front; the
kept hashes are a sorted subset); the tests' `let latches` → `let mut latches`. T9-syntax: `Vec<CachePadded<Mutex<
Latch>>>` → `Vec<Latch>` reached through `&mut self`, a slot taken out and put back around its use (`take_slot` /
`put_slot`, where the original locks and unlocks the slot mutex: std's `Mutex` has no specification; the
multi-threaded scheduler of T2 puts the mutex back around this sequential core); the padding is a layout matter.
T9-call: `take_at`, `shrink_if_small` (`capacity` / `shrink_to_fit`), `hash_key` (`Lock::hash` at `Key`),
`sort_dedup`, `next_power_of_two`. T9-vis: `storage::txn` re-exports `lock_for_keys` and `lemma_first_none`.

### 4.8 The regression harness (2026-10-21)

`scripts/bench/tikv/harness.rs` is a compilation root of its own (as `scripts/bench/raftrs/vbench.rs`): the port
(`ports/mod.rs` → `src/ports/tikv`), the spec and the ghost-log library it refers to (`protocol/mod.rs`), the two
std specifications the port takes from the crate's other ports (`to_owned`, `io::Error`), an in-memory engine
(`MemEngine`: three `BTreeMap`s behind the `Snapshot` / `Engine` contracts, every method `external_body`: a test
double), and the scenarios: the verified drivers run with concrete commands (`Prewrite` / `Commit` structs built
directly, `MockLockManager`, `ConcurrencyManager`, `TxnStatusCache::new_for_test`), and the trace of every effect
event (the batch entry by entry, hex) and every reply is compared with `expected.txt`. The harness runs the drivers
unverified (`--no-verify`): the drivers' `requires` are ghost; what the run checks is the executable behaviour of
the verified region on a real store, as a regression.

### 4.9 T1b: the remaining gated commands seeded (2026-10-21)

`scripts/port_seed_tikv.py` extended by eight files and `rollback`, `cleanup`, `check_txn_status`, `resolve_lock`,
`resolve_lock_lite`, `resolve_lock_readphase` (commands) and `cleanup`, `check_txn_status` (actions) taken off its
exclusion lists; the files seeded verbatim (the seed's rewrites only: import re-anchoring, the shims, the
`cfg(test)` gating), **3,531 upstream lines, 95.4 % verbatim over the whole port (35,997 lines)**:

| file | orig | port | added | removed | verbatim % |
|---|---|---|---|---|---|
| `commands/rollback.rs` | 136 | 136 | 4 | 4 | 97.1 |
| `commands/cleanup.rs` | 93 | 93 | 3 | 3 | 96.8 |
| `commands/check_txn_status.rs` | 1546 | 1547 | 18 | 17 | 98.9 |
| `commands/resolve_lock.rs` | 346 | 346 | 9 | 9 | 97.4 |
| `commands/resolve_lock_lite.rs` | 93 | 93 | 2 | 2 | 97.8 |
| `commands/resolve_lock_readphase.rs` | 296 | 296 | 8 | 8 | 97.3 |
| `actions/cleanup.rs` | 525 | 526 | 17 | 16 | 97.0 |
| `actions/check_txn_status.rs` | 496 | 496 | 3 | 3 | 99.4 |

The frozen files wired by hand (the seed does not touch them): `actions/mod.rs` (the two `pub mod`s back),
`commands/mod.rs` (the six module declarations and re-exports, the six `Command` variants, the `command_ext` /
`command_ext_mut` / `process_read` (`ResolveLockReadPhase`) / `process_write` / `approximate_heap_size` arms,
exactly the original's lines), `txn/mod.rs` (`cleanup::cleanup`, `commands::{Command, RESOLVE_LOCK_BATCH_SIZE}`: the
constant is back with `resolve_lock`). Shims (T9-import): `concurrency_manager` gains upstream's `IntoErrorSource` /
`MaxTsUpdateSource` (`new`, `require_request_origin_check`) as the argument type of `update_max_ts`;
`sched_pool::tls_collect_keyread_histogram_vec` a no-op metric (T9-subset). The `From<XxxRequest>` conversions of
the six commands stay out with the gRPC front (T9-subset). The crate compiles, 0 errors; nothing of the eight files
is in `verus!` yet (the contracts and certificates are T1c). `scripts/port_diff_tikv.sh` lists the eight files.

### 4.10 T1c exec, step 1: the rollback of one key (2026-10-21)

`actions/cleanup.rs` (`cleanup`) and `actions/check_txn_status.rs` (`check_determined_txn_status`,
`check_txn_status_missing_lock`, `rollback_lock`, `collapse_prev_rollback`, `make_rollback`, `MissingLockAction`)
are in `verus!` with contracts over the snapshot's view and the write buffer (`surface/abort.rs`: `cleanup_outcome`,
`rollback_outcome`, `missing_lock_outcome`, `collapse_outcome`, `determined_status`; the batches `rollback_batch` /
`rollback_put` / `unlock_batch`). Trusted at signature level (`trusted.txt`):
`check_txn_status_from_pessimistic_primary_lock` (pessimistic), `rollback_shared_lock` (shared locks),
`check_txn_status_lock_exists` (the next step's contract), `unexpected_txn_record` (below). The edits:

| where | edit | why |
|---|---|---|
| `rollback_lock` | the `panic!` arm (a commit record of the locker) moved into `unexpected_txn_record` (`external_body`, `requires false`); the verifier shows the arm unreachable from `lock_consistent` (the store's facts: a locker has no record on its key); the panic's text is the original's | T3: a `panic!` with a formatted message over `snapshot_ext()` (an `external` host call) cannot sit in verified code |
| `rollback_lock` | the record bound (`let rec = reader.get_txn_commit_record(&key)?`) before the match; `del_val` names the long-value condition; the unlock bound before `Ok` | T3: the proof names the value in the fall-through arm, the condition, and the final buffer |
| `cleanup` | `lock_or_shared_locks.and_then(\|x\| match x {..})` as a match; the call results bound before they are returned | T3: a closure's result is opaque to the verifier (no `ensures`); the proof asserts the outcome in each arm |
| `MvccTxn::mark_rollback_on_mismatching_lock` | verified (was `external_body`): `assert_ne!(a, b)` spelled `assert!(a != b)`; `requires !lock.use_async_commit` (the gate, RL2), `ensures *self == *old(self)`: the marking rewrites async-commit locks only, so under the gate it is a no-op | T3; the precondition is the gate's |
| `Write::new_rollback` | verified (was `external`): the marker read through `protected_marker_vec` (`external_body`: the constant `b"p"` lives outside `verus!`; `protected_marker()` is its specification) | the verifier does not model the byte-string constant |
| `WriteRef::is_protected` | `external_body` with `ensures r == protected_ref(*self)` (was `external`) | the marker compare is a closure over the constant |
| `TimeStamp::physical` | verified (was `external`): `ensures r == self.0 >> 18, r < 2^46` by bit-vector reasoning (a `let ghost x` for the bit-vector solver) | `cleanup`'s TTL check adds it to the TTL |
| `Key::is_encoded_from` | `external_body` with `ensures r == (self.0@ == enc_key(raw_key@))` (was `external`) | codec (trusted, C1): the chunk-wise compare decides encoding equality |
| `MissingLockAction` | `Structural` derived (T9-derive); `rollback_protect_spec`, the specification twin of `rollback_protect` | `==` on the enum is the specification's; the proof names the action |
| `MvccReader::get_txn_commit_record` | the contract strengthened: `None { overlapped_write }` says whether the slot at `start_ts` holds another transaction's record (`None`: no version at `start_ts`; `Some(ow)`: a version at `start_ts`, `ow.write` matching it); the loop's `ensures` and `lemma_commit_record_none(_below)` gain `!has_version(v, k, start_ts)` | `make_rollback`'s overlapped-rollback arm is shown dead under `slot_free` (no record at a begun transaction's timestamp: `fresh_start`) |
| `view_ok`, `lock_record_ok`, `prewriter_gate` | `l.ttl < TTL_BOUND` (2^63; `gate.md` G7); `lemma_lock_shape_ok`, `lemma_prewrite_segments`, `lemma_prewrite_log_composed` carry `ttl < TTL_BOUND` | `lock.ts.physical() + lock.ttl` (`cleanup`) must not overflow: a client-contract bound; the port changes no arithmetic |
| `lemma_prewrite_segments` | the lock-frame postcondition as a spec function (`prewrite_locks_framed`) with a quantifier-level trigger, proved by three small lemmas (`_zero`, `_mono` via `_at`, `_step`) | the clause `forall k2. A ==> (B && C)` carried an inline `#[trigger]` in `B` only; the verifier splits the conjunction into two quantifiers, and the `C` half was left to an automatic trigger that the added hypothesis stopped matching (brittle since the T-slice) |
| `view_ok`, `couple`, `store_facts` | the lock-above-versions clause withdrawn from `view_ok` (false of TiKV: a rollback record of another transaction is written under a lock on the missing-lock path); the Couple gains "the lock on a transaction's primary is not an aborted transaction's" (kept by the certificates; `lemma_commit_guard` reads `!aborted` from it); `store_facts` gains "a rollback record's transaction is known" (`Collapse`'s guard) | a modelling correction of the Collapse widening (`coupling.md` §1.3, §2) |
| `storage/txn/mod.rs` | `pub use actions::check_txn_status::MissingLockAction` (T9-vis) | named by `surface/abort.rs` |

The label of a rollback (`AbortPrimary` at the primary, `ResolveAbort` elsewhere) is a ghost choice from the
configuration; the lock's `primary` field is not coupled (it only decides the record's protection: `protected`).
The TTL comparison itself (`expire_time >= current_ts.physical()`) is unchanged; `current_ts` is the request's
(the clock is a host fact, `gate.md`).

Verified (default rlimit, module mode): the two actions, `surface/abort.rs` (the outcomes and the two certificates)
and the seventeen modules the TTL bound, the reader contract and the Couple correction touch, 284 items, 0 errors;
the manifest 196 items; the audit index 500 items (18 roots, 26 entry points, 23 host-trait methods). `scripts/port_diff_tikv.sh`:
`actions/cleanup.rs` 525 → 587 lines (87 added, 25 removed, 95.2 % verbatim), `actions/check_txn_status.rs` 496 →
695 (224 added, 25 removed, 95.0 %); the whole port 95.2 % over 35,997 upstream lines.
The certificates `lemma_abort_cert` and `lemma_collapse_cert` (`surface/abort.rs`) join the audit roots.

### 4.11 T1c exec, step 1c: the `Cleanup` command end to end (2026-10-21)

`commands/cleanup.rs` in `verus!` (`WriteCommand::gate` = `cleanup_gate`, `cert` = the key's `cleanup_outcome` from
an empty buffer); the bridge (`surface/abort.rs`: `lemma_cleanup_segments`, `lemma_cleanup_batch_view`, the view
lemmas of the three batch shapes, `lemma_slot_free_of`, `lemma_lock_consistent_of`), the composition
(`surface/compose_bridge.rs`: `lemma_ev_abort`, `lemma_cleanup_log_composed`; `lemma_run_state` also names
`abort_auth`) and the driver (`surface/drivers.rs`: `cleanup_ready`, `abort_evidence`, `drive_cleanup`). The edits:

| where | edit | why |
|---|---|---|
| `Cleanup::process_write` | `context.concurrency_manager.update_max_ts(self.start_ts, MaxTsUpdateSource::new(\|\| format!(..)).require_request_origin_check(..))?` forwarded through `update_max_ts_cleanup` (`external_body`, `trusted.txt`) | T9-call: the verifier has no `format!`; `max_ts` is never read for a decision under the gate |
| `Cleanup::process_write` | the `cleanup(..)?` call hoisted into `let rel`, the reader reached as `&mut reader.reader`, the result bound to `wr` before `Ok(..)` | T3 / T9-call: the proof's bookkeeping (as `Commit`) |

The whole command is verified at the default rlimit (the four modules: 76 items, 0 errors, with `abort.rs` at
21); the manifest 197 items; the audit index 526 items (18 roots, 30 entry points — the `Cleanup` command and the
driver join —, 23 host-trait methods). `scripts/bench/tikv` is unchanged (no cleanup scenario yet).

### 4.12 T1c exec, step 2: the check of a transaction's status (2026-10-21)

`check_txn_status_lock_exists` verified (was `external_body`): `requires` the gate, the lock as read and the two
store facts, `ensures` `lock_exists_outcome` (`surface/abort.rs`); `commands/check_txn_status.rs` in `verus!`
(`check_gate`, `cert` = `check_outcome`); the push's certificate `lemma_push_cert`; the bridge generalised to the
rollback shape (`rollback_shape_outcome`, `rb_witness` / `rb_stages` / `rb_log` / `rb_view`,
`lemma_rollback_segments`, `lemma_rollback_stages_view`; `cleanup_outcome` and the `cu_*` names are its
`(!protect, !protect)` instance) and the check's reading of it (`ck_*`, `lemma_check_is_rollback`,
`lemma_check_segments`, `lemma_check_batch_view`, `lemma_push_segment`); the composition (`lemma_rollback_log_composed`,
`lemma_ev_push`, `lemma_check_log_composed`); the driver (`check_ready`, `drive_check`). The edits:

| where | edit | why |
|---|---|---|
| `check_txn_status_lock_exists` | proof blocks only (the lock's gate facts; `expired`; the pushed record's size through `axiom_lock_bytes_len`; the outcome asserted at each return) | — |
| `CheckTxnStatus::process_write` | `update_max_ts(..)` with the closure forwarded through `update_max_ts_check` (`external_body`); `l.and_then(\|x\| ..)` as a match; the reader reached as `&mut reader.reader`; the status and the release copied to ghost before they move; the result bound to `wr` before `Ok(..)` | T9-call / T3 (as `Cleanup`) |
| `Error::from_mvcc` (`txn/mod.rs`) | moved into `verus!` as `external_body` (T9-vis) | named on the command's shared-lock arm (dead under the gate: `load_lock_result`), which must compile under the verifier |
| `MissingLockAction::rollback` | `rollback_spec`, its specification twin | the outcome names the action |
| `view_ok`, `lock_record_ok` | `secondaries@.len() == 0` (RL2) | `axiom_lock_bytes_len` (the pushed record's size) requires it; the prewrite's `lock_shape` already states it |

The TTL comparison and the minimum's arithmetic (`caller_start_ts.next()`, the `max` with `current_ts`) are
unchanged; `next()` carries the original's `assert!` as its precondition (`caller_start_ts` is not the point-get
marker on that path). The `verify_is_primary` mismatch path returns the error unchanged (the lock not pessimistic
under the gate, its `(false, true)` arm is dead); the async-commit and pessimistic arms are dead under `view_ok`.

Verified (default rlimit, module mode): the action and the command, `surface/abort.rs`, `compose_bridge.rs`, `drivers.rs`,
the cleanup command and action (the shape's instance), 190 + 82 + 45 items over the runs, 0 errors; the manifest 198
items; the audit index 550 items, 18 roots, 34 entry points, 23 host-trait methods.

### 4.13 T1c exec, step 3: the `Rollback` command (2026-10-21)

`commands/rollback.rs` in `verus!` (`rollback_gate`, `cert` = `rollback_chain`: the chain of the keys' unprotected
cleanups from an empty buffer); the chain's bridge (`surface/abort.rs`: `rollback_keys_cost` and its step/prefix
lemmas, `rollback_chain`, `lemma_cleanup_keeps_untouched`, `lemma_cleanup_outcome_stable`, `rb_run_view`,
`rollback_log` / `rollback_sched`, `lemma_rollback_chain_segments`, `lemma_rollback_chain_view`,
`lemma_rollback_stages_view_at` — the stages' view from a running buffer); the composition
(`surface/compose_bridge.rs`: `abort_evidence_keys`, `lemma_rollback_chain_composed`); the driver (`rollback_ready`,
`drive_rollback`). `lemma_abort_cert` and `lemma_rollback_segments` also name `abort_auth` unchanged (the
composition reads it for a secondary's evidence). The edits:

| where | edit | why |
|---|---|---|
| `Rollback::process_write` | `for k in self.keys { .. }` as an index loop with invariants (each key cloned out of the vector), the call hoisted into a `let`, the reader reached as `&mut reader.reader`, the result bound to `wr` before `Ok(..)` | T3 / T9-call (as `Commit`) |

Verified (default rlimit, module mode): `surface/abort.rs`, `compose_bridge.rs`, `drivers.rs`, the `Rollback` command (82 + 2 items
over the runs, 0 errors); the manifest 198 items; the audit index 562 items, 18 roots, 38 entry points, 23 host-trait methods.

### 4.14 T1c exec, step 4a: the `ResolveLockLite` command (2026-10-21)

`commands/resolve_lock_lite.rs` in `verus!` (`lite_gate`: the commit's gate with `start_ts < commit_ts`, or the
rollback's; `cert`: the commit chain or the rollback chain, the status cache's entry `lite_known`); the driver
`drive_resolve_lite` (`lite_ready`: the commit's premises and evidence, or the rollback's) reuses the two chains'
bridges. The edits:

| where | edit | why |
|---|---|---|
| `ResolveLockLite::process_write` | `for key in self.resolve_keys { released_locks.push(if .. { commit(..)? } else { cleanup(..)? }) }` as an index loop with invariants (the branch's outcome per key; `committing` names `!self.commit_ts.is_zero()` once), the reader reached as `&mut reader.reader`, the result bound to `wr` before `Ok(..)` | T3 / T9-call (as `Commit` and `Rollback`) |

Verified (default rlimit, module mode): the command and `drivers.rs`, 20 items, 0 errors; the manifest 198 items; the audit
index 571 items (18 roots, 42 entry points, 23 host-trait methods).

### 4.15 T1c exec, step 4b: the `ResolveLock` command (2026-10-21)

`commands/resolve_lock.rs` in `verus!` (`resolve_gate`, `cert` = `resolve_chain` over a prefix of the locks with the
status cache's entries from the chain); the heterogeneous chain's bridge (`surface/abort.rs`: `rl_txn` / `rl_cts` /
`rl_key`, `resolve_outcome_at`, `resolve_chain`, `rl_hosted`, `rl_fresh`, `resolve_log` / `resolve_sched`,
`rl_cost` / `resolve_keys_cost`, `rl_old` — the chain's state with the lock's transaction as the buffer's `start_ts`, which the
command resets per lock, so the state after one lock is not the buffer the next lock's action starts from —,
`lemma_commit_outcome_stable`, `lemma_resolve_chain_segments`, `lemma_resolve_chain_view`); the composition (`surface/compose_bridge.rs`: `resolve_evidence`,
`lemma_resolve_chain_composed`); the driver (`resolve_ready`, `drive_resolve`). The edits:

| where | edit | why |
|---|---|---|
| `ResolveLock::process_write` | `for (current_key, current_lock) in key_locks { .. break; }` as an index loop with invariants (the pair borrowed from the vector, the key cloned), the `break` as a flag in the loop condition; the status read into a `let`; `reader.start_ts = ..` as `reader.reader.start_ts = ..`; the result bound to `wr` before `Ok(..)` | T3 / T9-call (as `Commit`; the `break` as in the latch) |
| `ResolveLock::process_write` | `known_txn_status.sort(); known_txn_status.dedup();` forwarded through `sort_dedup_known` (`external_body`: the entries as a set unchanged); the continuation built by `next_read_phase` (`external_body`: a `Command`, a host type) | T9-call: vstd has no `sort` / `dedup` spec; the command enum is opaque to the verifier |
| `ResolveLock::process_write` | `txn_status.get(&ts).expect(..)` kept: vstd specifies `HashMap::get` and `Option::expect`; the key type's model is assumed (`axiom_timestamp_key_model`, `trusted.txt`) | the one assumption vstd asks for a user key type |
| `MAX_TXN_WRITE_SIZE` (`mvcc/txn.rs`) | moved into the `verus!` block (T9-vis) | read by the verified loop |
| `drive_latch_parked` (`surface/drivers.rs`) | `#[verifier::rlimit(30)]` | the module grew with the T1c drivers' specifications in scope; the latch driver's proof exceeded the default resource limit (a module-mode regression, not a change of the proof) |

Verified (default rlimit, module mode): `surface/abort.rs`, `compose_bridge.rs`, `drivers.rs`, the `ResolveLock` command (94 + 19 items
over the runs, 0 errors); the spec side with `Cancel` (`ghost_log`, `compose`, `compose_ext`, `compose_bridge`: 84 items, 0 errors); the
manifest 201 items; the audit index 593 items (18 roots, 46 entry points, 23 host-trait methods); the harness 91 lines.

### 4.16 T1c: `Cancel` supported; the harness's scenario F (2026-10-21)

The node log supports the environment's `Cancel{t}` (`ghost_log.rs`: guard `pending` as the client's claim about the
stores, no ticket as the node's own field; effect `cancelled ∋ t`; one record `Cancelled(t)`), the composition lifts
it (`compose.rs`: `lemma_compose_cancel`, the `ev_ok` row), and a run appends it (`compose_bridge.rs`: `cancel_label`,
`lemma_env_cancel`: `t` begun, not ticketed, not committed and not aborted at the store). The harness
(`scripts/bench/tikv/harness.rs`) gains scenario F over the T1c drivers: a cleanup at the primary, the status
observed, the secondary resolved by a lite resolve (F1); the status check pushing a live lock's minimum, rolling back
an expired lock, writing the protected record for a missing one (F2); a rollback of two keys, then a rollback on the
secondary collapsing the earlier unprotected record while the primary's protected record stays (F3); a resolve over
the locks of two transactions, one committed, one rolled back (F4). `expected.txt` re-recorded: 91 lines.

### 4.17 T1c: certificate stability for the T1c commands (2026-10-21)

`surface/abort.rs`: `lemma_rollback_chain_stable`, `lemma_resolve_chain_stable`, `lemma_check_outcome_stable` (with
`lemma_cleanup_outcome_stable_core` for the lock path) — the T1c analogues of `lemma_commit_chain_stable`: a
certificate reads its keys alone, so it holds at any view that differs from the snapshot's on other keys;
`surface/drivers.rs`: `drive_rollback_commit`, interleaving (i) with a rollback and a commit on disjoint keys.
`lemma_commit_segments` (`surface/segments.rs`) also names `abort_auth` unchanged (a rollback's evidence after a
commit's effect). No port edits.

### 4.18 T2-1: the latches' ownership tokens (2026-10-21)

`storage/txn/latch.rs`: ghost additions for the tokens of roadmap §3.5 (`coupling.md` §4.7). Port edits, all `[port, T2, …]`:

| tag | where | edit | why |
|---|---|---|---|
| T9-ghost | `Latch::new`, `Latches::new`, `Latches::acquire`, `Latches::release` | a `Tracked` argument each (the slot's tokens; the store's token map; the caller's token map in / consumed) | the ownership tokens are ghost state the original has no name for; the executable arguments and bodies are the original's |
| T9-syntax | `Latch` | `#[derive(Clone)]` dropped; the port's `Default` (the placeholder of `take_slot`) written out, outside `verus!` | a `Tracked` field derives neither; the original clones no slot |
| T9-ghost | the latch unit tests (`mod tests`) | `Tracked::assume_new()` passed for the ghost arguments (26 `acquire`, 14 `release`, 4 `new` calls) | the tests are unverified upstream code exercising the queue logic; the ghost arguments are erased at run time |

The queue methods (`pop_front`, `wait_for_wake`, `push_preemptive`, `maybe_shrink`) gain the ensures that the token
fields are unchanged (specification only). `surface/views.rs`: `HashSlice` / `slice_of` (the token's value).
`surface/drivers.rs`: `drive_latch_parked` passes the tokens; `lemma_tokens_disjoint_keys`, `lemma_empty_holds`.
`scripts/bench/tikv/harness.rs`: `Latches::new(16, Tracked::assume_new())` until T2-2 mints the map from the engine.
Trusted base unchanged (201 items); `Default for Latch` is plain Rust outside the verifier's view.

### 4.19 T2-3a: the scheduler's synchronous parts and the task, seeded as item subsets (2026-10-21)

`scripts/port_seed_tikv.py` gains **item subsets** (`ITEM_SUBSETS`, `subset_items`): a file of which the port carries
a subset of the items, verbatim; the items named are kept (for an `impl`, the members named), the others dropped
and counted, a stubbed member keeps its signature and gets an `unreachable!` body, and `use` items lose the members
the port has no counterpart of. Two files, both now frozen:

| upstream file | kept | dropped | stubbed | import members dropped | why |
|---|---|---|---|---|---|
| `src/storage/txn/scheduler.rs` (2,990 lines) | 883 lines: `TaskContext`, `SchedulerTaskCallback`, `TxnSchedulerInner` (the task slots, `acquire_lock_on_wakeup`), `TxnScheduler` (`release_latches`, `schedule_command`, `fail_fast_or_check_deadline`, `try_to_wake_up`, `finish_with_err`, `on_read_finished`, `on_write_finished`, the small helpers), `SchedulerDetails`, `CmdTimer`, the constants | 34 items, 2,134 lines: `new`, `run_cmd` and admission control, `execute`, `process`, `process_read`, `process_write`, `handle_task`, `handle_non_persistent_write_result`, `handle_flow_control`, `handle_async_write`, the pessimistic-lock handlers, the memory-quota and pool-size accessors, `mod tests` | `schedule_awakened_pessimistic_locks` (22 lines; the pessimistic path) | 8 (`DynamicConfigs`, `config::Config`, `get_causal_ts`, `get_raw_key_guard`, `FlowStatsReporter`, `SnapContext`, `LockWaitContext`, `WriteEvent`; the `smallvec!` macro import, the macro is textual) | the worker pool, the snapshot, the processing and the async write are the host's steps (roadmap §3.6 (a)); the sync parts around the latches are what T2 states and verifies |
| `src/storage/txn/task.rs` (135 lines) | 93 lines: `Task` and its accessors, `force_create`, `process_write`, `process_read` | `allocate` (the memory quota), `mod tests` (45 lines) | — | 1 (`MemoryQuotaExceeded`) | the task as the sync parts see it |

Hand edits of `scheduler.rs` (kept in a re-apply script; the file is frozen), all `[port, T2-3, …]`:

| tag | edit | why |
|---|---|---|
| T9-hook | `execute(&self, task)`: the task to the pool's ready queue (`SchedPool::enqueue`); `next_ready` | upstream spawns the command's processing on the worker pool; here the driver runs those steps against the store contract |
| T9-ctor | `new_for_port(latches, lock_mgr, concurrency_manager, txn_status_cache)` | the original `new` takes TiKV's configuration and engine (not carried); the other fields hold the shims' values |
| T9-syntax | `latches: Mutex<Latches>`, the three latch calls `.lock()` | T-slice made the slot mutexes explicit as `&mut self` in `latch.rs`; one mutex stands around the sequential core until T2-4 puts them back inside the slots |
| T9-ghost | `Tracked::assume_new()` as the latch calls' token argument | the task context carries the tokens from T2-3b on (then `Tracked(&mut tctx.toks)`) |
| T9-syntax | `#[derive(Clone)]` of `TxnScheduler` written out without the derive's `E: Clone` bound | upstream's `kv::Engine: Clone` supplied it; the store contract is not `Clone` (the derive would clone the reference, and the spawned futures would then capture `&TxnScheduler`) |
| T9-vis | `task.rs`: `pub(super)` → `pub` on `Task` and its accessors | the driver runs the tasks the pool holds |

Shims added for the subset's imports (T9-import): `causal_ts`, `resource_control`, `tokio::sync::Mutex`, `futures`
(`Future01CompatExt::compat` the identity), `smallvec` (a `Vec`), `tikv_util::{timer::GLOBAL_TIMER_HANDLE (a delay
future, pending until polled at its instant), quota_limiter, memory::{MemoryQuota, OwnedAllocated}}`, `tracker::GLOBAL_TRACKERS`
(a no-op slab), `pd_client::FeatureGate`, `kvproto::pdpb::QueryKind`, the scheduler's metrics (no-ops). Hand-written
subsets (T9-subset): `txn/flow_controller.rs`, `lock_manager/lock_waiting_queue.rs` (the queues stay empty under the
gate; what would enter them is `unreachable!`), `storage::get_priority_tag` (verbatim), `txn/sched_pool.rs`'s
`SchedPool` (a spawned future is queued, polled when the host says so; `execute`'s task is queued for the driver),
`kv::{Engine (= the store contract of `surface/store.rs`, which gains `Send + 'static` as upstream's and
`precheck_write_with_ctx` as a host method), with_tls_engine, set_tls_engine}`. The kept code compiles; it is not yet
in `verus!` (T2-3b). Trusted base unchanged (201 items).

### 4.20 T2-3b (i)–(ii): the scheduler's sync parts under the verifier's view (2026-10-21)

Two steps on the frozen subset of §4.19, both `[port, T2-3b, …]`. **(i) Interior mutability made explicit** — the
T-slice transformation of `latch.rs` applied to the scheduler: the sync parts run as one atomic step each in the
model (roadmap §5 T2-3), so what the original shares behind mutexes and atomics is reached through `&mut self`:

| tag | edit | why |
|---|---|---|
| T9-syntax | `TxnScheduler { inner: TxnSchedulerInner }` (no `Arc`); every method `&self` → `&mut self`; `task_slots: Vec<HashMap<u64, TaskContext>>` (no per-slot `Mutex`), `id_alloc: u64`, `running_write_bytes: usize`, `owned: bool` (no atomics), `latches: Latches` (no mutex), `get_sched_pool(&mut self) -> &mut SchedPool`; the derived `Clone` of the shared handle not carried | the slot mutexes, the atomics and the shared handle are the host's concurrency; T2-4 puts the locks back inside |
| T3 | `fetch_add` / `fetch_sub` as read-then-add (`gen_id`, `new_task_context`, `dequeue_task_context`); the `compare_exchange(false, true)` of `try_own` as test-and-set; `task_slot.entry(cid).or_insert_with(..)` as "the context built first, inserted if the slot has none for the cid" (the cids are fresh); the slot as a field borrow where the latches are borrowed beside it; `task.cmd().deadline()` copied out before the pre-check hook; the spawned error reply of `try_to_wake_up` run inline (a stack-depth matter: **not equivalent**, see `perf.md` §3.3, 2026-11-03: a chain of expired waiters recurses as deep as the queue, and TiKV's `test_accumulate_many_expired_commands` overflows the stack on the port's concurrent scheduler; fixed there in §4.139, the finish handed to the pool as upstream does); `finish_with_err`'s generic error as `StorageError` (callers convert) | equivalent forms the borrow checker and the verifier accept |
| T9-hook | `fail_fast_or_check_deadline(cid, deadline)`: the parked command noted for the host (`SchedPool::note_parked`); `host_deadline_exceeded(cid)`: the host's deadline event (the callback taken and answered `DeadlineExceeded`) | upstream spawns the pre-check and the deadline wait on the pool: the host's asynchronous events (the original body: the pinned `scheduler.rs:682-737`) |
| T9-ghost | `TaskContext.toks: Tracked<Toks>`; `TaskContext::new(.., toks)`; `release_latches(.., toks)`; the latch calls take the context's tokens (`Tracked::assume_new()` until (iii) wires `Tracked(&mut tctx.toks)`) | the tokens of T2-1 travel with the lock |

**(ii) Into `verus!`** with every body `external_body` (the bodies are verified one by one in (iii)): the items of
`scheduler.rs`, `task.rs` (`Task`), `sched_pool.rs` (`SchedPool`: the ready tasks and the parked commands as plain
queues, verified; the spawned futures opaque, `SpawnedFutures`), the shim `SmallVec<T>` (generic over the element,
in `verus!`); the std-trait impls (`Drop for CmdTimer`, `From for SchedulerTaskCallback`, `Send`) and the members
with an `async` block, iterator-generic parameters or a `&mut` return (`on_acquired_locks_finished`,
`gen_latches_for_lock_wait_entries`, `put_back_lock_wait_entries`, `get_task_slot`) outside, `#[verifier::external]`
(reached from `external_body` bodies only); `CommandStageKind` in `verus!`; the callback alias
`PessimisticLockKeyCallback` as a newtype (the verifier models no trait object with several bounds; `DynError` is the
precedent); `id_index` verified (`r < TASKS_SLOTS_NUM`). `surface/host_types.rs`: 18 external types the signatures name
and `assume_specification`s for the command accessors (`gen_lock`: well formed, nothing acquired; `tag`, `readonly`,
`write_bytes`, `priority`, `deadline`, `request_type`, `incr_cmd_metric`, `ctx`, `resource_control_ctx`). Trusted base
201 → 269 (the 66 new items are the (ii) bodies and these declarations; (iii) removes the bodies' lines as they are
verified). Compiles; the scheduler, task, pool, smallvec, host_types and metrics modules verify.

### 4.21 T2-3b (iii): the scheduler's sync parts verified (2026-10-21)

Every body of §4.20 (ii) verified under the scheduler invariant (`coupling.md` §4.9): `TaskContext::new` / `try_own`
/ `on_schedule`, `gen_id`, `new_task_context`, `dequeue_task_context`, `try_own_and_take_cb`,
`acquire_lock_on_wakeup`, the recursive group `release_latches` → `try_to_wake_up` → `finish_with_err` (its measure
`(ctx_count, phase)`: a finish drops a context; the phases 2 / 1 / 0 order the three), `schedule_command`,
`on_read_finished`, `on_write_finished`, `check_task_deadline_exceeded`, `early_response`, the hooks `execute` /
`next_ready` / `fail_fast_or_check_deadline` / `host_deadline_exceeded`; `Latches::collect_pending` and the
`wake_seq` of `Latches::release` (the wake-up list named as a sequence: distinct entries, each at the front of its
pending hash, which was `cid`'s). 333 items verify in the scheduler, task, pool, latch, storage and host_types
modules, no trigger note. The edits, all `[port, T2-3b, …]`:

| tag | edit | why |
|---|---|---|
| T3 | `schedule_command`: the slot as `take_map` / `put_map` and `task_slot.get_mut(&cid).unwrap()` as the context taken out of the slot and put back on every path (the pattern of `acquire_lock_on_wakeup`); `tctx.task.as_ref().unwrap().cmd()` as a match on the field; `now.saturating_elapsed().as_nanos() as u64` as `saturating_elapsed_nanos()` | no `HashMap::get_mut` / `entry` and no `Duration` in the verifier's view |
| T3 | `on_read_finished`, `on_write_finished`, `finish_with_err`: the context destructured (no piecemeal field moves); `pr.or(tctx.pr).unwrap()` as a match; `for (start_ts, commit_ts) in known_txn_status` as an index loop; the tracker's `Duration` chain as nanosecond calls | equivalent forms the verifier accepts |
| T3 | `on_write_finished`: `panic!("undetermined error ..")` and `assert!(pipelined \|\| async_apply_prewrite)` as `requires false` helpers (`panic_undetermined`, `unreachable_cb_taken`); the pessimistic wake-up branch (`gen_id`, `gen_latches_for_lock_wait_entries`, the release with a kept lock, `force_assume_acquired`, `schedule_awakened_pessimistic_locks`) as one `external_body` call, `wake_pessimistic_port(lock, cid, toks, list)`, `requires false`, the branch's text verbatim inside | both are dead under the host contract / the gate (`on_write_finished` requires determined outcomes and the callback owned; the list is empty by `ctx_ok`); the branch's calls are to members outside `verus!` |
| T3 | `host_deadline_exceeded`: `StorageErrorInner::DeadlineExceeded.into()` as `StorageError::from(..)`; `try_to_wake_up`: the spawn's unused arguments as `_` patterns (was `let _ = (..)`); `execute`, `next_ready`, `fail_fast_or_check_deadline`: the pool as the field path `self.inner.sched_worker_pool` (was `self.get_sched_pool()`, a `&mut` return the verifier does not take) | equivalent forms |
| T9-ghost | `schedule_command(.., Ghost(gcid), Ghost(glock))`: the admitted queue entries as ghost parameters (`inv_mod`: a finishing command's entries while its successor is scheduled before the release); the latch calls take `Tracked(tctx.toks.borrow_mut())` (the `Tracked::assume_new()` of (i) gone) | the chained command is scheduled between the dequeue and the release of its predecessor's latches, which the queues still name |
| T9-vis | `TxnScheduler._engine`, `new_for_port`, `next_ready`, `host_deadline_exceeded` `pub(crate)`; `get_priority_tag` (`storage/mod.rs`) moved into `verus!`, verbatim | a `pub` function's `ensures` must be well formed outside the crate; the drivers are in-crate; `schedule_command` calls `get_priority_tag` |
| T9-stub | `on_acquired_locks_finished` (outside `verus!`: an `async` block) under an `assume_specification`: with no lock acquired it returns at once, the scheduler untouched (its first line); `put_back_lock_wait_entries` in `verus!`, `external_body`, `requires false` | the gate admits no pessimistic lock |
| T9-call | `is_undetermined_error` `external_body` with `ensures r == undetermined(*e)` (a match on the engine's opaque error kind); `mem::drop` under an `assume_specification` | the engine's error kind is the host contract's `undetermined` |
| T9-ctor | `new_for_port` stays `external_body` with an interface: the given latches, the allocator at zero, the slots empty, the pool empty; `lemma_new_inv` derives the invariant from it on well-formed latches with empty queues (`Latches::new`) | the shims' constructors (atomics, mutexes, `Arc`) are outside the verifier's view |

Trusted base 269 → 273 items (270 lines): eleven bodies' lines removed (`release_latches`, `schedule_command`,
`fail_fast_or_check_deadline`, `try_to_wake_up`, `finish_with_err`, `on_read_finished`, `on_write_finished`,
`early_response`, `check_task_deadline_exceeded`, `next_ready`, `host_deadline_exceeded`; `TxnScheduler::execute` off
the `execute*2` line), six added (`panic_undetermined`, `unreachable_cb_taken`, `wake_pessimistic_port`,
`put_back_lock_wait_entries`, the two `assume_specification`s). What stays trusted in the scheduler is listed in
`trusted.txt` with its reason: the host callbacks (`SchedulerTaskCallback::execute`, `early_response`'s callee), the
constructor, the pessimistic stubs, the `&mut`-returning accessors, the error-kind read.

### 4.22 T2-3c: the host's steps over the verified scheduler, under any schedule (2026-10-22)

The host (`storage/txn/scheduler.rs`, `Host<E, L>`: the engine, the scheduler, the commands in flight with their
snapshots) has four verified steps — `arrive` (a commit request scheduled: latches acquired and pooled, or parked),
`run_next` (the next pooled task: the deadline check, the snapshot, the ownership of the context; in flight from
then on), `effect` (the certificate computed at the snapshot, carried to the current view by the context's tokens,
the segments folded and composed, the write under the latches, the finish with its wake-ups), `deadline` (the
deadline event of a parked command) — each requiring and ensuring `host_inv` (`coupling.md` §4.10). Any sequence
of steps keeps it (`theorem_host`: `run_ok`, so `drivers::theorem_run` applies at every point): the theorem over
interleaved executions is the conjunction of the four contracts; the harness's scenario H drives one schedule
(park, deadline event, effect out of order, wake-up, a woken command found owned). This cut takes commit commands
with distinct commit timestamps among the live commands (the other kinds' readiness frames are not in
`segments.rs` yet; a duplicate commit in flight stays `drive_duplicate_in_flight`'s case). 390 items verify in the
scheduler, task, host_types, commit, storage, codec and drivers modules, no trigger note. The edits, all
`[port, T2-3c, …]`:

| tag | edit | why |
|---|---|---|
| T9-vis | `enum Command` (`txn/commands/mod.rs`) inside `verus!` (its `ExCommand` external type gone); `pub(crate) mod task`; `TxnSchedulerInner::gen_id`, `TxnScheduler::{schedule_command, finish_with_err, on_read_finished, on_write_finished, check_task_deadline_exceeded}`, `SchedulerDetails(::new)` `pub(crate)`; `get_priority_tag` unchanged | the host's steps match on the command and call the scheduler's parts; the specifications read the variants (`commit_of`) |
| T9-ghost | the scheduler invariant widened: `ctx_ok` += a present task's lock covers its keys (`cmd_covers`: a commit's, `gen_lock`'s contract via `codec::keys_covered`) and no parked reply (`pr is None`); the pool clause += the pooled task has its command and its context's lock covers its keys; the relations `cmds_kept` / `cmds_kept_but` (no live command changes or appears: `cmd_of`, `pooled`, `pool_task`) and `exec_kept` (an executing context untouched) ensured by every step; `next_ready` requires and keeps `sched_inv` and says what it hands out | what the host's in-flight facts rest on across the scheduler's steps |
| T9-hook | `agree_hook(&self, e, cid)` (`Engine::agree` with the context's tokens), `effect_hook(&mut self, e, cid, batch, log2, sched2)` (`Engine::write_held` with the context's tokens; only their values change), `try_own_hook(&mut self, cid)` (upstream `process_write`'s `try_own` after the snapshot: false when the deadline event owned the context first) | the host's steps reach the context's tokens and ownership through the scheduler (the tokens live in the slot) |
| T3 | `Task::into_cmd` (the command out of the task: `process_write`'s `self.cmd.take().unwrap()`); the host's `match cmd { Command::Commit(c) => c, _ => { assert(false); return; } }` (an `external_body` helper returning a `Commit` makes Verus panic); the error of `process_write` converted at the caller (`StorageError::from`) | equivalent forms |
| (proof) | `Commit::cert` += `new_acquired_locks` empty (the loop invariant `txn.new_locks` empty; `commit` keeps it); `on_write_finished` ensures += no chained command ⟹ the allocator untouched | what the finish of a commit's effect reads |
| (layout) | the host lives in `scheduler.rs` (not `surface/host.rs`): a scheduler datatype in another module's signature makes Verus panic (vir/context.rs:233, bisected: `&TaskContext` alone suffices; `&Latches` does not); the in-flight entries beside their snapshots (`InFlights { entries }`, `snaps: Vec<E::Snap>`) | Verus |

Trusted base 273 → 274 items (`unreachable_no_ctx`, `unreachable_no_cmd_val`; `ExCommand` gone). The host contract's
rows for the host's steps in `host-contract.md` §3 (an arriving commit is ready with its evidence and a fresh commit
timestamp; the scheduled callback is the request's).

### 4.23 T2-3d: every gated write kind through the host (2026-10-22)

The host's steps (§4.22) admit six kinds — `Commit`, `Cleanup`, `Rollback`, `CheckTxnStatus`, `ResolveLockLite`,
`ResolveLock` (within the write-size bound `MAX_TXN_WRITE_SIZE`: it then resolves every lock and chains no read
phase; its certificate says so) — with one invariant: every live command (queued, parked, pooled or in flight) is ready at the current store with its
evidence (`ready.rs::cmd_ready`, the kind's `*_ready` of `drivers.rs`), and the live commands act for distinct
transactions (`txns_disjoint`). What keeps a live command ready across another's effect (`lemma_ready_kept`): a
readiness reads the history through its keys' freshness facts at its own timestamps (`fresh_at` at its commit
timestamp, `fresh_start` at its start timestamp) and the evidence fields; an effect writes freshness only at its own
timestamps (`eff_ex_at`, `eff_ex_start`); the spec's well-formedness at the run's state (`run_wf`, read back from
`lemma_final_inv` through `lemma_run_state`: the tickets injective and never a begun transaction's timestamp; a
decided-against transaction began) keeps the two apart when the commands act for distinct transactions. The effect
of a kind at a view later than its snapshot is `effects.rs::run_effect` (the drivers' bodies generalized over the
view: the certificate carried by `key_same`, the segments folded and composed at the current history, the batch held
by the command's tokens, the frame `log_frame` on the others' readiness). `Prewrite` is not admitted yet
(`cmd_ready` is false of it): its readiness is the transaction's status at the store (not committed, aborted,
pushed, ticketed or cancelled), framed per transaction — the follow-up. The edits, all
`[T2-3d]`, with the port edits tagged:

| tag | edit | why |
|---|---|---|
| (proof) | `segments.rs` / `abort.rs`: the frame clauses on the segment lemmas (`lemma_commit_segments`: `fresh_start` at any key for a start timestamp other than the commit timestamp; `lemma_rollback_segments` / `_cleanup_` / `_rollback_chain_` / `_check_` / `_resolve_chain_`: `fresh_at` at any timestamp but the transaction(s) rolled back, `fresh_start` everywhere, the evidence fields; `rl_excluded_at` / `rl_excluded_start` name a resolve's) | one command's effect leaves another's readiness |
| (proof) | `abort.rs`: the stability lemmas recast on `key_same` (`lemma_*_stable_same`; the delta versions are wrappers), the held-batch lemmas (`lemma_*_held`: a batch writes its keys' hashes alone), `lemma_lock_consistent_same` / `lemma_slot_free_same` | the certificate and the gate carried from the snapshot's view to the effect's by the tokens' agreement |
| (proof) | `compose_bridge.rs`: `run_wf` + `lemma_run_wf`; `resolve_evidence_at` named per lock (the forall over it) + `lemma_resolve_evidence_frame` | the uniqueness facts the frames need; a quantifier the solver can carry per lock |
| (proof) | `ready.rs` (new): `cmd_ready`, `cmd_view_ok`, `cmd_keys`, `cmd_has_txn`, `txns_disjoint`, `eff_ex_at` / `eff_ex_start`, `log_frame`, `lemma_not_excluded_at` / `_start`, `lemma_ready_kept`; `drivers.rs`: `check_ready` split into `check_ready_log` and `check_view_ok` | the host's live clause, kind by kind |
| (proof) | `effects.rs` (new): `run_effect`, `effect_ok`, `keys_carried` | the host's effect arm, kind by kind |
| T9-ghost | `gen_lock`'s contract: the lock covers the command's keys for every kind (`cmd_keys`); `cmd_covers` over it | the in-flight facts |
| (proof) | the six commands' certificates += `new_acquired_locks` empty (the loop invariant `txn.new_locks` empty; `MvccTxn::put_lock` += a rewritten lock is not a new one; `check_txn_status_lock_exists` += `new_locks` kept); `ResolveLock`'s += within the write-size bound every lock is resolved and the reply is `Res` (the loop invariants: a break only past the bound, the scan key unset without one) | what the scheduler's finish reads; a resolve that chains a read phase is outside the host |
| T9-call | `effects.rs::unreachable_kind_error` (a kind the host does not admit: `requires false`; a commit's own error value, never returned) | the match's remaining arms |
| T3 | `ResolveLock::process_write`: `self.scan_key.take()` as a move of the field (`self` is owned) | the request's scan key stays readable in the specification (a continuation of a read phase carries one; the host admits fresh requests, `scan_key is None`) |
| T9-hook | `Host::run_next` requires the request about to run fits the byte counter at the view it snapshots (`cmd_view_ok`: a check's pushed record) | a size premise the gate reads of the view |

Verus notes: a `match` arm with a wildcard payload (`Command::ResolveLock(_)`) loses the variant fact in the arm
(`assert(false)` under a `requires` that excludes the kind fails); a named binding (`Command::ResolveLock(c)`)
keeps it. Harness scenario H gained its second half (a cleanup, a rollback, a check pushing a live lock, a lite
resolve committing; all four in flight, taking effect out of arrival order; then a resolve over two transactions'
locks, one committed and one rolled back).

### 4.24 T2-4a: the latches with the slot mutexes real (2026-10-22)

The first of the T2-4 steps (roadmap §5): the latches as upstream has them — every slot behind its own mutex, the
`&self` signatures — with the mutexes vstd's `RwLock` and the proof going through them. **The abstract value**
(`latch.rs`): `LView { slots: Seq<Latch>, size, tok_id }`, a ghost struct; `Latches@` is it, and the 41
specification items of the sequential latches (`wf`, `queue`, `owner`, `queued`, `collected`, `holds`, `lock_ok`,
`lock_ready`, `lock_waiting`, `pushed_upto`, the release bookkeeping `released` / `processed_ok` / `untouched_ok` /
`wake_seq` / `wakeup_ok`, their lemmas) moved verbatim to `impl LView`; `Latches` keeps forwarders of the same
names, so that `scheduler.rs` and `drivers.rs` read as before. **The concurrent latches** (`clatch.rs`, new, 15
items, 0 trusted): `CLatches { slots: Vec<RwLock<SlotCell, SlotPred>>, size, tok_id, var_ids }`; a slot's cell is
the latch and one half of a ghost variable reading it (`GhostVar<Latch>`), the slot predicate is the sequential
`wf`'s clause for that slot plus the half's agreement; the other halves (`GhostVarAuth<Latch>`) are the client's
(`LatchClient`: `observe` before a step supplies the facts the step needs of the slot's content, `step` after it
moves the authority), so the authorities' value (`abs`) is the sequential `LView` at every instant; `new`,
`acquire`, `collect_pending`, `release` are the sequential bodies with the slot taken and put back
(`take_slot` / `put_slot`) replaced by `acquire_write` / `release_write` and the two hooks around each critical
section. The step vocabulary (`SlotStep`, `valid_step`: `Own` / `Wake` / `Park` / `Release { keep, wake }` /
`Collect`), the per-slot lemma (`lemma_step_slot_wf`), the value-level lemma (`lemma_step_view`: the other hashes
read as before, the step's hash as its kind says) and the stability lemma (`lemma_step_keeps_others`: another
command's step keeps `lock_ok` and `lock_ready ∨ lock_waiting`) are what the scheduler client (T2-4b) will use.
Record: [coupling.md](coupling.md) §4.11. The edits:

| tag | edit | why |
|---|---|---|
| T9-syntax | `Vec<CachePadded<Mutex<Latch>>>` → `Vec<RwLock<SlotCell, SlotPred>>` (`clatch.rs`): the padding dropped (a layout matter), the cell carrying the slot's ghost half beside the latch | std's `Mutex` has no specification; vstd's `RwLock` carries the slot invariant |
| T9-call | the slot mutex's `lock()` / the guard's drop → `acquire_write()` / `release_write(cell)` | the same critical section, under the verifier |
| T9-ghost | `acquire` / `collect_pending` / `release` take the client (`Tracked(c): Tracked<&mut C>`, `C: LatchClient`) beside the tokens of T2-1; `new` returns the authorities with the latches | the abstract value is shared ghost state; the client keeps the invariant over it |
| (proof) | `latch.rs`: `LView` + `impl View for Latches`; the specification items moved, the forwarders `#[verifier::inline]` (and the view itself), `lemma_slot_wf_at`, `lemma_slot_of_size`; `push_preemptive`, `next_power_of_two` `pub(crate)` | one vocabulary for the sequential value and the shared one |
| T9-vis | `txn/mod.rs`: `pub(crate) mod clatch` | — |

Verus notes. (1) A forwarder `Latches::owner(&self, h) { self@.owner(h) }` is a *different function symbol* from
`LView::owner`: a quantifier triggered on one is never instantiated by a term of the other, although the two are
equal — every proof reading `self.owner(h)` against a lemma stated of `self@` broke. `#[verifier::inline]` on the
spec forwarders (and on `view`) makes them one set of terms; proof-fn forwarders need no inlining. (2) After
inlining `view`, `self@` is a constructor term, and a `forall` whose trigger projects the bound value
(`slot_wf(self.size, self.tok_id, s, self.slots[s])` in `wf`) is not instantiated by the fields of the exec value
(`self.size`, `self.slots@[s]`): a lemma stated of the value (`lemma_slot_wf_at(&self, s)`) reaches it.
(3) `Map::dom().contains(s)` as one conjunct of a quantified body whose trigger is the map's index never proved on
its own (`--expand-errors` showed the conjunct failing with the index conjunct passing): two clauses, each with its
own trigger. (4) `x == SlotPred { .. }` needs parentheses around the literal inside `verus!`. (5) A struct with `int`
fields is `ghost struct`; an enum of exec-typed payloads stays a plain `enum`.

### 4.25 T2-4b (b1): the fine-grained scheduler invariant (2026-10-22)

Proof only: `txn/sched_view.rs` (new, 13 items) — `CtxView`, `SchedView` (with the releasing and the woken sets), `inv`, the
per-step preservation lemmas; `scheduler.rs` gains `ctx_view` (the `TaskContext` → `CtxView` projection; placed
there because the verifier panics — `vir/context.rs:233`, the known T2-3c crash — when `TaskContext` is named in a
signature outside its module) and the import. No exec change, no trusted item. Record: [coupling.md](coupling.md)
§4.12. Verus notes: an `as usize` of `owned_count + 1` in a spec needs the length bound as a premise (a `Vec`'s length
is a `usize` only where the exec code reads it); `Seq::push`'s `contains` wants the index witness spelled out.

### 4.26 T2-4b (b2): the authorities in an atomic invariant, the latch clients, the ghost steps (2026-10-22)

`txn/sched_ghost.rs` (new, proof only, 15 items): `SchedK`, `SchedGhost`, `FinePred` / `SchedInv`, `AcqClient` and
`RelClient` implementing `LatchClient` (with constructors and `finish` / `into_parts`), the ghost steps
`ghost_gen_id` / `ghost_ctx_insert` / `ghost_ctx_update` / `ghost_ctx_remove` / `ghost_pool_push` / `ghost_pool_pop`.
`sched_view.rs` (14 items) gains the issued cids and the taken tasks (with the pooled flag) beside the releasing and
the woken commands. `sched_view.rs`: the parked flag (`CtxView::parked`; `ctx_ok` split into `unparked_ok` /
`parked_ok`), `releasing_ok` bounds the cid by the allocator, `lemma_ready_of_woken` / `_unparked`. `clatch.rs`: the
client trait carries the call's position (`who`, `lock`, `mode`, `pos`, `bound`, `live`; `kind_in_mode`, `kind_continues`)
and its hooks may open invariants (`opens_invariants any` — a proof function's default is none);
`lemma_step_keeps_others` refined. Record: [coupling.md](coupling.md) §4.12–4.13. The edits:

| tag | edit | why |
|---|---|---|
| T9-ghost | `TaskContext::parked: Ghost<bool>` (set `false` by `new`; the sequential proofs do not read it) | the fine invariant's parked flag, read by `ctx_view` |
| T9-vis | `scheduler.rs`: `TASKS_SLOTS_NUM`, `id_index_spec`, `lemma_slots_num`, `cmd_covers` `pub`; `task.rs`: `Task`'s fields and `spec_cid` / `has_cmd` / `spec_cmd` `pub` | a trait implementation's spec bodies are public, so what they name must be; a datatype with one less visible field is opaque to public specifications |

Verus notes: (1) in this vstd `Set` and `Map` are always finite (`Set::new` returns an `Option`), so a view built
from an authoritative infinite map's value is an `IMap` / `ISet`; (2) facts established before a loop are not
available in its body unless carried as invariants (the mode of the client, pinned in a ghost variable, had to be
an invariant); (3) the verifier panics (`vir/context.rs:233`) when `TaskContext` is named in a signature outside
`scheduler.rs`, so `ctx_view` lives there.

### 4.27 T2-4b (b3), step 1: the concurrent scheduler's parts and its allocator (2026-10-22)

In `scheduler.rs` (the verifier panics on `TaskContext` named outside it; §4.26 note 3), a new section: the task
slot's cell (`TaskSlotCell`: the contexts and the slot's half; predicate `TaskSlotPred`, closed, unfolded by
`lemma_task_slot_inv`), the pool's cell (`PoolCell`: the pool, its half, the pooled tasks' tokens flagged pooled;
`PoolPred` / `pool_cell_ok`), the allocator's atomic (`AllocAtomic`: vstd's `PAtomicU64` with its permission and the
allocator's half in an `AtomicInvariant` of namespace 2 — vstd's `AtomicU64` wrapper fixes namespace 0 without
exporting it, and the allocator's ghost block opens the scheduler invariant, namespace 1, so the two must be told
apart), `CParts` (the slots, the allocator, `CLatches`, the pool, `SchedInv`) with `wf`, the verified constructor
`cnew_parts` (every slot empty, the allocator at zero, the pool empty; the authorities built and the invariant
created with the fine invariant proved of the initial value), and `CParts::gen_id` (`fetch_add(1) + 1` with the
new cid's issued token, `ghost_gen_id` inside the atomic's block). `CLatches::new` exports the initial value's
well-formedness. 71 items in the module, no new trusted item except the assumption below. The edits:

| tag | edit | why |
|---|---|---|
| T9-syntax | `Vec<CachePadded<Mutex<HashMap<u64, TaskContext>>>>` → `Vec<RwLock<TaskSlotCell, TaskSlotPred>>`; `AtomicU64` → `AllocAtomic`; the pool behind `RwLock<PoolCell, PoolPred>` | the shared parts carry the halves of the authorities |
| T9-ghost | `gen_id` returns the issued token beside the cid | the fresh cid's facts travel as a token to `schedule_command` |
| T9-assume | `gen_id`: `assume(value < u64::MAX - 1)` in the atomic's ghost block (the allocator does not reach `u64::MAX` within a run) | upstream's `fetch_add` wraps silently (cids would repeat); the fine invariant bounds every used cid by the allocator, which a wrap would break; stated as an assumption of the host contract |
| T9-ctor | `cnew_parts` builds the concurrent parts verified; the constructor wiring the other fields follows with the methods | the initial invariant is proved, not trusted |

Verus notes: a constant of type `int` is a `spec const`; `u64::MAX` is not resolvable in proof code inside the
invariant block (a literal instead); vstd's `atomic_ghost` wrappers hide their invariant's namespace, so an atomic
whose ghost block opens another invariant needs the `PAtomic` + `AtomicInvariant` pair spelled out.

### 4.28 T2-4b (b3), step 2: `schedule_command` on the concurrent scheduler (2026-10-22)

`CTxnSchedulerInner<L>` (`scheduler.rs`): `TxnSchedulerInner`'s fields with the shared parts concurrent (`CParts`'
fields: the slots, the allocator, `CLatches`, the pool, the invariant; `running_write_bytes` an `Arc<AtomicUsize>`
as upstream). Verified `&self` methods: `gen_id`, `new_task_context`, `execute` (the pool's lock; `ghost_pool_push`;
the task's token into the pool's cell), `fail_fast_or_check_deadline` (the pool's lock; the parked list is not in
the view), and **`schedule_command`**: the slot's `acquire_write`, the fresh context inserted (the `or_insert_with`
branch is the only one — `ghost_issued_unslotted`), `ghost_ctx_insert` with the issued token, the context taken
out, `CLatches::acquire` with an `AcqClient` built from the slot's half, the exec context's parked flag set to
`!acquired`, the view's context shown equal to the exec one (`lemma_acq_ctx_exec`: the owned count, the tokens —
the old ones kept, the collected ones reading the slots' values — the parked flag), then either `on_schedule` /
the task taken (`ghost_ctx_update`: the taken token out) / the slot released / `execute`, or the deadline hook with
the slot released. The client trait gained a **frozen identity** (`type Frozen`, `frozen()`, unchanged by every
step): the invariant's constant, the command, the initial context and the slot's other contexts — what the caller
reads back after the call, since the client's fields are opaque to `CLatches`. The edits:

| tag | edit | why |
|---|---|---|
| T9-call | `add_running_write_bytes` / `sub_running_write_bytes` (`external_body`): the byte counter's `fetch_add` / `fetch_sub` and the gauges | metrics behind `&self`; nothing the proof reads |
| T9-syntax | `task_slot.lock()` / the guard's drop → `acquire_write()` / `release_write(cell)` on the slot; `tctx` taken out of the map and put back (as T2-3b) | the cell's half travels with the client |
| T9-ghost | `schedule_command` takes the issued token; `execute` the task's token; `TaskContext::parked` set after the acquire; `TaskContext::new` ensures `!parked` | the fine invariant's token-carried facts |

Verus notes: a `tracked` struct's reference field (`&'a SchedInv`) needs the constructor's parameter `tracked`
too; the type of a `let tracked` client must be annotated for the generic `acquire::<C>` to resolve; a
`#[verifier::reject_recursive_types(L)]` on the struct holding `L` in a lock's type.

### 4.29 T2-4b (b3), step 2b: one state token per command (2026-10-22)

Before the wake-up / release group: the four token maps of §4.26 (issued, taken, releasing, woken) become **one
state token per command** (`sched_view.rs::CmdState`: `Issued`, `Acquiring`, `Parked`, `Woken`, `Taken(task,
pooled)`, `Finishing`, `Releasing(lock, j)`; `SchedView::cmd`), held by whoever acts on the command and deposited
in the invariant while it is parked (`SchedGhost::parked`). The reason: after `acquire_lock_on_wakeup` finds the
deadline passed and releases the task slot, `finish_with_err` re-locks it — and needs a token saying the context is
still unparked with its task present (`Finishing`); the separate sets could not say so without a fifth, and a
state per command says it for every phase at once. `sched_view.rs` rewritten accordingly (`cmd_ok` per state,
`lemma_behind_is_parked`, the step lemmas with `state_before_acq` / `state_after_acq`), `sched_ghost.rs` too
(`CmdTok`, `tok_is`; `AcqClient` holds the token in a map so a park can deposit it; `RelClient` takes the deposited
token of the command it wakes; `ghost_ctx_take_task` / `ghost_ctx_flags` in place of `ghost_ctx_update`;
`ghost_woken_facts`); `scheduler.rs`'s step-2 code follows (`gen_id` mints the token, `schedule_command` carries it,
the pool's cell keeps the pooled tasks'). No exec change beyond the token types; no new trusted item. Record:
[coupling.md](coupling.md) §4.12–4.13.

### 4.30 T2-4b (b3), step 3: the wake-up / release group on the concurrent scheduler (2026-10-22)

`CTxnSchedulerInner` gains, `&self` as upstream: `dequeue_task_context` (with the command's token — `Taken`, not
pooled, or `Finishing` — turned `Releasing` by `ghost_ctx_remove` under the slot's lock), `acquire_lock_on_wakeup`
(the `Woken` token in: the deadline passed, `collect_pending` through the acquire client in `Collect` mode and the
token back `Finishing` with the error — `lemma_collect_ctx_exec` shows the view's context is the exec one; else
`acquire` through the client in `Acq` mode, the task and its `Taken` token out on success, nothing on a park),
`release_latches` (the `Releasing` token in; `CLatches::release` through the release client; `RelClient::finish`
hands the woken tokens out, exactly the wake-up list's entries — `lemma_wakes_of_members`: every entry a step's
wake, pairwise distinct — each passed to `try_to_wake_up`), `try_to_wake_up` (runs, parks or finishes the woken
command as the sequential one) and `finish_with_err` (with the `Finishing` token: dequeue, callback, release). The
edits:

| tag | edit | why |
|---|---|---|
| T9-ghost | `acquire_lock_on_wakeup`'s `Err` tuple carries the `Finishing` token, its `Ok(Some)` the task's `Taken` token; `try_to_wake_up` / `finish_with_err` / `release_latches` / `dequeue_task_context` take the command's token | the token-carried facts travel with upstream's results |
| T9-call | `put_back_lock_wait_entries` on the concurrent scheduler (`external_body`, `requires false`: the gate's lists are empty) | as the sequential stub, `&self` |
| T9-syntax | the task slot's `lock()` / unlock → `acquire_write` / `release_write` in the three slot sections | as step 2 |
| (proof) | the recursive group `release_latches` → `try_to_wake_up` → `finish_with_err` → `release_latches` is marked `exec_allows_no_decreases_clause` | **a listed limitation:** a wake-up chain (a released hash's new front has an expired deadline, is finished, releases, wakes the next, ...) is bounded only by the arrivals, which a thread does not know; the sequential model (T2-3b) proved termination of the same group under atomic steps by the context count; the concurrent group is verified for partial correctness |

The token flows close here: `gen_id` → `schedule_command` (`Issued` → `Acquiring` → deposited `Parked` or
`Taken`) → the pool → (b3-4's `next_ready`, the executor) → `on_write_finished` / `on_read_finished` (b3-4) →
`dequeue` (`Releasing`) → `release_latches` (woken tokens → `try_to_wake_up` → `Acquiring` / `Finishing` →
`finish_with_err` → `dequeue` → ...).

### 4.31 T2-4b (b3), step 4: the finish handlers and the pool's pop (2026-10-23)

`CTxnSchedulerInner` gains `next_ready` (the pool's lock; the first task out with its token, turned not-pooled by
`ghost_pool_pop`; the cell's remaining tokens the remaining tasks'), `on_read_finished` and `on_write_finished`
(the executing thread, holding the task's `Taken` token: the dequeue, the chained next command — `gen_id`'s cid
and `Issued` token into `schedule_command` — or the callback, the release with the `Releasing` token), and the
`&self` twins of the pessimistic-path helpers (`is_undetermined_error`, `on_acquired_locks_finished`,
`wake_pessimistic_port`: trusted stubs as the sequential ones, listed). The edits:

| tag | edit | why |
|---|---|---|
| T9-ghost | `next_ready` returns the task's token; `on_read_finished` / `on_write_finished` take it | the executing thread's right to the command |
| T3 | `Task::force_create(self.inner.gen_id(), cmd)` as the id and its token first, then the task | the token beside the cid |
| T9-call | the three pessimistic-path helpers on the concurrent scheduler (`external_body`; `on_acquired_locks_finished` returns at once with no lock acquired, the rest is outside the gate) | as the sequential stubs, `&self` |
| T9-syntax | the pool's `lock()` → `acquire_write` / `release_write` on the pool's cell | the cell's half and tokens |

The executor's ownership as a token fact: `Taken(task, pooled, owned)` — the third flag is set by the executing
thread's `try_own` (`ghost_ctx_own`, `lemma_inv_ctx_own`: the context not owned yet, so its callback is present),
read by the finish handlers (an owned, not pooled token is the right to dequeue) and never changed by the other
steps (`lemma_inv_ctx_update` keeps `owned` and `cb_some`; the host's deadline event is its own step,
`ghost_ctx_deadline` / `lemma_inv_ctx_deadline`, on a context not owned). `dequeue_task_context` thus requires
`Taken(_, false, true)` or `Finishing`. 128 items verified across `sched_view` / `sched_ghost` / `scheduler`,
no trigger note.

What is left of (b3): the constructor wiring the concurrent parts with the other fields (`cnew_for_port`), the
host's deadline event on the concurrent scheduler (`ghost_ctx_deadline`), and the host over it — whose store-side
facts (`run_ok`, the in-flight commands' readiness at the current view) move into the atomic invariant with the
engine's ghost state, the engine's `write_held` being the effect's linearization point ((c)).

### 4.32 T2-4b (b3), step 5: the constructor, the executor's ownership, the host's deadline event (2026-10-23)

`CTxnSchedulerInner::cnew_for_port` builds the concurrent parts verified (`cnew_parts`) and takes the shims' fields
from one `external_body` constructor (`cmisc_fields`, listed), so nothing the proofs read is trusted; `try_own_c`
is the executing thread's `try_own` with its `Taken` token (the owned flag set in the token with the context,
`ghost_ctx_own`); `host_deadline_exceeded` `&self` is the host's deadline event (`try_own_and_take_cb` then the
`DeadlineExceeded` reply), racing `try_own_c` for the context under the slot's lock, the view recording the winner
(`ghost_ctx_deadline`). The edits:

| tag | edit | why |
|---|---|---|
| T9-ctor | `cmisc_fields` (`external_body`): the shim fields as `new_for_port` sets them, wired by the verified constructor | the shims' constructors are outside the verifier's view |
| T9-ghost | `try_own_c` takes the task's token `&mut` | the executing thread's right to own the context |
| T3 | `get_mut(&cid)` as remove / insert on the slot (as in T2-3b) | the verifier's map API |

89 items verified in `scheduler.rs`, no trigger note; the manifest 282 items.

### 4.33 T2-4c, step 1: the store in the fine invariant (2026-10-23)

`txn/sched_store.rs` ([coupling.md](coupling.md) §4.14): the engine's specification state as a ghost value
(`StoreSt`), the transactions in use and the pending arrivals, and the store layer `store_ok` of the atomic
invariant's predicate — every live command and every pending arrival ready at the store, their transactions
pairwise disjoint, the run a behaviour of the spec; the authorities join `SchedGhost`, the halves of the store's
value and of the set in use are for the engine's cell. Every ghost step keeps the layer (`lemma_store_ok_step`
with the step's own cids by cases; the slotting consumes the request's arrival token, `lemma_store_ok_insert`);
the new steps are the executing thread's effect (`ghost_ctx_effect`: the token `Done`, the store's value moved,
the other commands' readiness framed by T2-3d's `lemma_ready_kept`), the arrival event (`ghost_store_arrive`),
the refresh of the set in use (`ghost_store_gc`) and an environment event (`ghost_store_env`,
`lemma_ready_env_grows`). The token's owned flag became the record of the context's token map at the ownership
(`Taken(task, pooled, Option<IMap>)`), and `Done(task)` is the state after the effect. The edits:

| tag | edit | why |
|---|---|---|
| T9-ghost | `schedule_command` takes the request's arrival token; `cnew_parts` / `cnew_for_port` take the store's initial value and return the cell's halves | the premises as resources (coupling.md §4.14) |
| T9-ghost | `on_read_finished` requires no `NextCommand`; `on_write_finished` requires the reply is not `NextCommand` (`effect_ok` says so); the chained-command branches are dead under the gate (`proof_from_false` for the token they would need) | a chained request would need its own arrival token |

146 items verified across the four modules, no trigger note; no new trusted item.

### 4.34 T2-4c, step 2: the concurrent host (2026-10-23)

`CHost<E, L>` (`scheduler.rs`, the last section; a module of its own makes the verifier panic on `InFlight` in a
foreign signature): the engine behind `RwLock<ECell<E>, EPred>` with the store's half and the transactions-in-use
half in the cell (`EPred`: the store's half reads the engine), the concurrent scheduler, and the steps with `&self`:
`arrive` (the request's arrival token into `schedule_command`), `run_next` (the pool's pop with the token, the
deadline check, the snapshot and `try_own_agree` under the engine's read lock — the recorded token map reads the
snapshot's slices — the in-flight record, the snapshot and the token out to the calling thread, `exec_ok`),
`effect` (under the engine's write lock: `agree_c` — the tokens read the current slices, so the held keys look as
at the snapshot —, `run_effect`, `effect_c` — `write_held` with the context's tokens, the token `Done`, the store's
half moved —, then `on_write_finished`; or `finish_with_err`), `deadline`; the environment's events `env_arrive`,
`env_gc`, `env_begin`, `env_snapshot_ts`, `env_issue_commit` as calls with the cell in the caller's hands. The
scheduler gains the executing thread's lock-holding calls `check_task_deadline_exceeded` (`&self`, the token back
or consumed), `try_own_agree`, `agree_c`, `effect_c`, and the read steps `ghost_store_facts` / `ghost_exec_facts`.
The edits:

| tag | edit | why |
|---|---|---|
| T9-ghost | `finish_with_err` / `dequeue_task_context` admit a popped task's token (`Taken`, not pooled, not owned): the deadline passed after the pop | the pool path's finish |
| T9-hook | the host's steps as `&self` methods of `CHost`; the environment's events as lock-holding calls | the premises as preconditions on the locked engine (coupling.md §4.14) |
| T9-premise | `run_next` assumes `cmd_view_ok` at its snapshot (listed) | host-contract.md §3.y |
| T9-syntax | `Tracked(..)` patterns bound then destructured in `run_next`; the premise's trigger on the key set (`env_issue_commit`: with it on `locks[k]` the engine's precondition is not matched — probed) | the verifier's shapes |

162 items verified across the four modules, no trigger note; one new trusted item (the premise).

### 4.35 T2-4c, step 3: worker threads (2026-10-23)

`CHost::work_once` (one round: `run_next` to `effect`, the write context from the scheduler's lock manager,
concurrency manager and status cache), `CHost::worker` (`n` rounds), and `spawn_worker` over an `Arc<CHost<E, L>>`
through `vstd::thread::spawn`: the closure's precondition is the host's well-formedness, which every thread
sharing the `Arc` has, so any number of workers may run the steps in any interleaving — the invariant is the atomic
invariant's, held at every instant, and the theorem is the steps' contracts. The engine must be `Sync`
(`acquire_read` shares it for the snapshot); the two write-only locks' cells carry `unsafe impl Sync` markers
(listed, `T9-sync`): vstd's `RwLock` asks `Sync` of its contents because readers get shared references, upstream
keeps these in `parking_lot::Mutex` (which asks `Send` only), and the proof takes these two locks with
`acquire_write` alone. The environment's events (`env_*`) stay the harness's: their premises are the
environment's. The edits:

| tag | edit | why |
|---|---|---|
| T9-sync | `unsafe impl Sync for TaskSlotCell / PoolCell` | vstd `RwLock` vs upstream `Mutex` (above) |
| T9-hook | `work_once` / `worker` / `spawn_worker` | the thread shape of the host's steps |

107 items verified in `scheduler.rs`, no trigger note; two trusted markers.

### 4.36 T2-4d: the multi-threaded harness (2026-10-23)

Scenario M in `scripts/bench/tikv/harness.rs`: four worker threads (`spawn_worker`, 2,000 rounds each) over a
shared `Arc<CHost<MemEngine, MockLockManager>>` while the main thread delivers twelve commits — 24 distinct keys
over 16 latch slots, so the latches contend without any lock conflict — each through the arrival event under the
engine's lock (`env_arrive`) and then `arrive`; the main thread drains what the workers left. The engine's trace
is interleaving-dependent and not recorded; the recorded lines are interleaving-free: the number of effects
written (24: the twelve prewrites and the twelve commits), what the main thread drained (0: the workers took
everything), and the final state (no lock left, 24 write records). Two consecutive runs are identical; the gate's
rolling job compares against `expected.txt` (190 lines now). The harness is executable code outside the verifier:
the environment's premises (`env_arrive`'s readiness and disjoint transactions) are the scenario's own.

### 4.37 T2-4e, step 1: freshness as a current check — the commit and the abort kinds (2026-10-23)

`ready.rs`: `cmd_stable` (a command's readiness without its freshness facts: the kind's static premises and its
evidence), `lemma_fresh_start_of_begun` (an installed value is a ticket and a ticket is never a begun transaction's
timestamp, so `fresh_start` is evidence alone), `lemma_ready_of_stable` (the cleanup's, rollback's and check's
readiness from their stable part), `lemma_commit_fresh_from_view` (a key the commit's certificate commits has the
transaction's lock on it at the view the code checked, which the coupling turns into the key's freshness for the
commit timestamp: the locker installed nothing at it, no other transaction's record carries the ticket, no rollback
sits at it). `run_wf` (`compose_bridge.rs`) gains the two facts these read (an installed value is its transaction's
ticket — `partition_ok` and the spec's `wf` through `lemma_run_wf`; a rollback's transaction began).
`lemma_commit_segments` and `lemma_commit_log_composed` ask freshness of the committed keys alone (a duplicate's
`None` key gets no segment). `run_effect` requires `cmd_stable` and derives the rest; its two callers
(`Host::effect`, `CHost::effect`) pass `lemma_stable_of_ready`. The resolves keep their full readiness in
`cmd_stable` for now (their commit paths move next), and the store layer still carries `cmd_ready` with the
disjointness clauses until every kind is converted. No exec change. 117 items verified across `ready`,
`effects`, `scheduler` (159 across the six surface modules), no trigger note.

### 4.38 T2-4e, step 2: freshness as a current check — the resolves (2026-10-23)

`lite_static` / `resolve_static` (the resolves' readiness without `fresh_at` / `fresh_start` / `rl_fresh`),
`rl_fresh_of` (the freshness a resolve's chain needs: of a lock the chain commits, its key's freshness for the
commit timestamp; of a lock rolled back, for the start timestamp), `lemma_resolve_chain_segments` and
`lemma_resolve_chain_composed` on `rl_fresh_of` (the uniform `rl_fresh` implies it, `lemma_rl_fresh_of`, for the
sequential driver), `lemma_resolve_fresh_from_view` (a committed lock has its transaction's lock on the key at the
view, as the commit's; a rolled-back lock's transaction began), `lemma_lite_fresh_start` and
`lemma_resolve_abort_fresh_start` (the rollback paths' freshness from the evidence, used at the gates too).
`cmd_stable` now covers every admitted kind without a freshness clause. No exec change. 273 items verified
across the seven modules (the sequential drivers included), no trigger note.

### 4.39 T2-4e, step 3: the store layer on the stable part; the duplicate in flight (2026-10-23)

`sched_store.rs` ([coupling.md](coupling.md) §4.14): `store_ok` asks of every live command and every pending
arrival the stable part of its readiness (`cmd_stable`) and nothing of their transactions; `lemma_stable_kept`
(the evidence fields `log_frame` keeps) replaces `lemma_ready_kept` at the effect, `lemma_stable_env_grows` at the
environment's events; the set of transactions in use, its half in the engine's cell, `ghost_store_gc` / `env_gc`
and the pairwise-disjointness clauses are gone. The arrival event (`ghost_store_arrive`, `env_arrive`) asks the
stable part alone; `ghost_exec_facts` / `agree_c` hand the effect `cmd_stable`, which `run_effect` takes. Harness
scenario M2: the same commit twice and a lite resolve of the same transaction, three commands of one transaction in
flight on two worker threads — one writes, the others find the keys committed and write nothing (2 non-empty
batches: the prewrite and one commit; 2 write records, no lock); runs identical, `expected.txt` 198 lines. The
sequential `Host` keeps its `arrive` precondition (`cmd_ready`, disjoint transactions): its contract is unchanged.
145 items verified across `sched_store`, `sched_ghost`, `scheduler`, no trigger note.

### 4.40 T2-4f: the decision core off the engine's lock; the certificate re-based at the write (2026-10-23)

`effects.rs` in three parts: `cmd_gate` (the kinds' `WriteCommand::gate` at a view) with `lemma_cmd_gate` (the
gate at the snapshot, from the store's facts at a view the snapshot agrees with on the command's keys, the stable
readiness and the check's byte-bound premise); `run_effect_exec` (the decision core on the snapshot, off any lock,
as TiKV's `process_write`: its certificate `effect_cert` — the kinds' `WriteCommand::cert` — at the snapshot's
view); `lemma_effect_certify` (under the engine's lock, at the then-current history and view: the segments the
batch explains, the composed history, the frame — `effect_ok`; the held keys look as at the snapshot, so the
certificate computed there explains the batch now — framework §9.6's re-basing, with the latches as the reason
nothing in between wrote those keys). `run_effect` is the two in sequence for the sequential host. `CHost::effect`
runs the core off the lock and takes the engine's write lock only for `agree_c`, the certificate and `write_held`;
`CHost::run_next` derives the gate under the read lock at the snapshot (`exec_ok` carries it; `try_own_agree`
hands out the context's lock and the command's stable readiness through `ghost_exec_facts`). No exec change in the
port's own text; the host's lock scope matches TiKV's (the engine serialises the writes alone). Harness unchanged
(198 lines PASS). 111 items verified across `effects`, `scheduler`, no trigger note. Fidelity item (ii) done.

### 4.41 T2-4g: the prewrite through the host (2026-10-23)

The prewrite joins the admitted kinds: `cmd_keys` / `cmd_has_txn` arms (its mutations' keys — `gen_lock!`'s —, its
start timestamp), `prewrite_static` (the request's shape as `prewriter_gate`'s static clauses, the mutations
hosted for a known transaction, the floor, the TTL bound) with `begun` as its evidence in `cmd_stable`; the
freshness of its keys for the start timestamp is the transaction's having begun (`lemma_fresh_start_of_begun`).
`effects.rs`: `cmd_gate` / `effect_cert` / `lemma_cmd_gate` / `run_effect_exec` / `lemma_effect_certify` arms
(the empty batch — a key locked already, or the transaction committed already — as the completion without a
write; else the chain over a permutation of the mutations, as `drive_run`); `segments.rs`:
`lemma_prewrite_chain_stable_same` (the chain reads its keys alone), `lemma_lock_batch_held` /
`lemma_prewrite_chain_held` (the batch writes its keys' hashes alone), `lemma_prewrite_segments` frames
`abort_auth` too. Two contract changes: `prewriter_cert` names its reply (`PrewriteResult`: the scheduler's finish
reads that no command is chained), proved through `write_result`; the `new_acquired_locks` premise of the
scheduler's finish (`on_write_finished`, `on_acquired_locks_finished`, `effect_ok`) is gone — a prewrite's list is
its new locks, and the lock-wait queues are the gate's empty shim, so the pessimistic finish returns at once
whatever the list (the rely `gate.md` already states). `run_effect_exec` asks the write context's `ExtraOp::Noop`
(the hosts' contexts). Harness scenario M3: six prewrites of two keys each on three worker threads, then their
commits (12 locks after the prewrites, 12 write records and no lock at the end; 12 non-empty batches), runs
identical, `expected.txt` 233 lines. The sequential `Host` still admits no prewrite (`cmd_ready` is false of it):
its `arrive` precondition would need the transaction's status, framed per transaction — the concurrent host's
arrival event carries the stable part instead. 165 + 27 + 111 items verified across the touched modules, no
trigger note.

### 4.42 T2-4h: the fidelity baseline after the concurrency work (2026-10-23)

**diff-1** (`scripts/port_diff_tikv.sh`, the seeded files against the pin): 35,997 upstream lines, **94.9 %
verbatim** (95.4 % at T1b's seed, 96.0 % after T1c, 98.0 % at T1a). The drop is the proof's: `txn/latch.rs` 555
upstream lines, 2,643 in the port, 78.4 % (the latch's specification and `LView`); `commands/mod.rs` 72.0 % (the
command hub's excluded members); the error shells as before. `scheduler.rs` and `task.rs` are item subsets
(§4.19) and outside this table.

**diff-2** (`scripts/port_diff2_lint.py`, now parameterised: `--path`, `--own`, `--own-dirs`; the port's own files
— `surface/`, `shims/`, the `sched_*` / `clatch` modules, the pool and flow-controller shims — outside the rule):

| base | ghost lines added | registered exec rewrites | unregistered (added / removed) |
|---|---|---|---|
| d47dd8e3 (T-slice seed) | 6,766 | 5,120 | 532 / 238 |
| df8bd279 (T1b seed) | 4,182 | 2,325 | 42 / 133 |
| 2cfa250c (T2-3a seed) | 2,788 | 2,110 | 61 / 120 |

Against the T2-3a seed, `scheduler.rs` (2,056 ghost / 2,066 registered) and `task.rs` are clean once the five
T2-3b signature rewrites carry their inline tags (`&mut self`, `pub(crate)`, the plain `owned` flag, the `SVec`
alias; §4.20 recorded them in prose). What the lint still flags is its own classification (it was tuned on the
raft-rs port): lines of `proof fn` bodies in `latch.rs` written in proof mode, the `LView` ghost struct, the two
removed spec lines of a reshaped certificate in `resolve_lock.rs`, and the files seeded after a given base
appearing whole as additions against it. The rule's substance — every exec rewrite registered with its reason —
holds through the T ledger (§4.19–4.41); making the lint's classifier read Verus proof-mode bodies is a follow-up
on the tool, not on the port. The multi-threaded differential harness (scenarios M, M2, M3) is the executable side
of fidelity; its oracle is the engine's write order (roadmap §6).

### 4.43 [T3b-1] The concurrency manager shim rewritten (2026-10-23)

`shims/concurrency_manager.rs` (a T9-import shim, not upstream code): the signature-level stand-in (`lock_key` /
`with_lock` panicking, "the async path is outside the gate") becomes a working memory lock table with the same
API, and a `verus!` block the proof reads (roadmap §5, T3b-1). What the verbatim callers see: `ConcurrencyManager::{new, max_ts, update_max_ts, lock_key, lock_keys, read_key_check, read_range_check}` and
`KeyHandleGuard::with_lock` as before, `KeyHandleGuard` now a `verus!` struct with two ghost fields (the key, the
published lock) around the raw guard. Changes outside the shim: `surface/host_types.rs` declares the two raw guards
(`ExRawKeyGuard`, `ExRawSlotGuard`) in place of `ExKeyHandleGuard`; `surface/trusted.txt` lists the eight trusted
operations and the one trusted lemma. No ported line changed. Planned for T3b-2 (recorded here so the rewrite is
not mistaken for a logic change): `actions/prewrite.rs`'s `key_guard.with_lock(|l| { .. *l = Some(lock.clone()); .. })`
→ `let mut l = cm_lock_slot(..); .. slot_set(&mut l, Some(lock.clone())); .. cm_unlock_slot(&mut key_guard, l)` and
`txn.concurrency_manager.max_ts()` inside it → `slot_max_ts(&mut l)` — the same critical section as one guard object
instead of a closure, `[port, T3b, T9-closure]`: Verus closures cannot take `&mut` parameters, and the read of
`max_ts` under the slot is what the fence argument rests on.

### 4.44 [T3b-2 D1] Ghost calls at the commit-request hooks (2026-10-24)

`surface/drivers.rs` (`drive_run`'s issue step) and `storage/txn/scheduler.rs` (`CHost::env_issue_commit`): one
proof-block call each, `lemma_classic_no_async(..)`, before `lemma_env_issue_commit`, which now also asks that none
of the transaction's locks is an async one (the spec's `IssueCommit` claims the client fell back). Ghost code only;
no executable line changed. `drive_latch_parked`'s resource limit raised to 120 (the Couple grew by the minima
clauses).

### 4.45 [T3b-2 A] The async prewrite action verified (2026-10-24)

`storage/txn/actions/prewrite.rs`, the one function the gate had excluded, `async_commit_timestamps`, enters `verus!`:

- `[port, T3b-2, T9-closure]` `key_guard.with_lock(|l| { .. })` → `let mut slot = cm_lock_slot(..); .. cm_unlock_slot(&mut key_guard, slot);`
  with the closure's body between: Verus closures cannot take `&mut` parameters. The critical section is the same
  (the slot lock is held from `cm_lock_slot` to `cm_unlock_slot`); the closure's `return Err(..)` becomes
  `cm_unlock_slot(..); return Err(..)` (the closure's drop released the slot). Inside it, `*l = Some(lock.clone())`
  → `slot_set(&mut slot, Some(clone_lock(lock)))`, and `txn.concurrency_manager.max_ts()` → `slot_max_ts(&mut slot)`
  (the same atomic load, recorded by the slot as `max_ts_seen`: what `slot_set` checks the minimum against — the
  fence argument of roadmap T3b-1).
- `[port, T3b-2, T9-call]` `block_on(txn.concurrency_manager.lock_key(key))` → `cm_lock_key(&txn.concurrency_manager, key)`
  (the shim's blocking acquire; the `async fn` polled once by the port's executor is the same call).
- `[port, T3b-2, T9-call]` `cmp::max(a, b)` on timestamps → `ts_max(a, b)` (the port's specification of
  `core::cmp::max` says only "one of the two"; `ts_max` is the comparison on the inner `u64`).
- `[port, T3b-2, T9-call]` `secondary_keys.to_owned()` → `clone_secondaries(secondary_keys)`; `lock.clone()` →
  `clone_lock(lock)`; `ErrorInner::CommitTsTooLarge { .. }` (through the closure's `?`) → `commit_ts_too_large(..)`:
  three `external_body` helpers with the obvious contracts (vstd has no specification for `to_owned`, the derived
  `Clone`, or the error's `From`).

Contracts changed: `prewrite_gate` admits `secondary_keys is Some` with `CommitKind::Async` (optimistic, no 1PC) and
asks `start_ts < u64::MAX` (`.next()`); `prewrite_step` takes the secondaries and states the three outcomes (classic
record and 0; async record with the computed minimum above the start and at least the request's; the fallback
`CommitTsTooLarge` with the classic record written); `lock_cost` / `prewrite_cost` / `prewrite_fits` count the
secondaries' bytes (`sec_bytes`, a bound), `codec::axiom_lock_bytes_len` bounds the record with them (the only
trusted item touched: the bound grew by `sec_bytes`); `buffer_frame_g` lets an async prewrite push its key guard.
`commands/prewrite.rs` and `surface/segments.rs` pass `None` (the classic chain) until step B.

### 4.46 [T3b-2 B] The async prewrite command (2026-10-24)

`storage/txn/commands/prewrite.rs`: no executable line changed. Ghost code only: the loop's ghost state (`fallen`,
`fb`, `sk0`, the pre-push copies of the chain's sequences), proof blocks in the two fallback arms and the `Ok` arm,
the per-step cost and guards reasoning, and the certificate's assembly after the loop; the specifications
`secs_for`, `sec_at`, `fmax`, `async_wrote`, `guards_of`, `prewrite_chain_async`, the lemmas `lemma_fmax_prefix`,
`lemma_lock_batch_async_keeps_untouched`; `prewriter_gate` / `prewriter_cert` / `write_result`'s contract widened as
roadmap §5 (step B) records. `surface/ready.rs`: `prewrite_static` passes the request's secondaries to the cost
bound (`None` under the classic gate).

### 4.47 [T3b-2 C1] The view admits async records (2026-10-24)

No executable line changed. `surface/views.rs`: `view_ok`'s lock clause no longer denies `use_async_commit` and the
secondaries (1PC still denied); `classic_lock(v, k)` names the old clause per key. Ghost contracts: the gates of
`cleanup` / `check_txn_status` / `rollback` / `resolve_lock` (a rolled-back lock) carry `classic_lock`; the actions
`check_txn_status_lock_exists` (the lock classic) and `cleanup` (`classic_lock` at the key) require it; `cmd_view_ok`
states it per command kind; the abort certificate, the segment and chain lemmas and the composed lemmas take it as a
premise; `lemma_classic_no_async` is replaced by the host premises of host-contract §4; `lemma_prewrite_segments`
ensures the classic prewrite records no minimum.

### 4.48 [T3b-2 C2/C3] The async prewrite's certificate and chain (2026-10-24)

One executable line changed, [port, T3b-2, T9-call]: `cmp::max(..)` on two timestamps in the `should_not_write` path
spelled `ts_max(..)` (the port's own `max`, with the specification `core::cmp::max` lacks). Otherwise ghost only.
`storage/txn/actions/prewrite.rs`: `check_lock` ensures the minimum it reports of a
duplicate (the record's when async, 0 otherwise); `prewrite_step`'s duplicate / `CheckNotExists` branch states what
the step reports (the duplicate's as `check_lock`; a `CheckNotExists` under async commit a minimum above the
start). `storage/txn/mod.rs`: `lock_batch_async`, `lock_shape_async`, `too_large` re-exported. `surface/couple.rs`,
`surface/segments.rs`, `surface/compose_bridge.rs`: the certificate, the chain's log and the composed lemma of
coupling.md §4.16 (ghost only).

### 4.49 [T3b-3 steps 1–2] The fence (2026-10-24)

No executable line changed. `storage/txn/actions/check_txn_status.rs`: `collapse_prev_rollback`'s outcome states
that the record removed is unprotected (one proof line at the deletion). `storage/txn/actions/cleanup.rs`: the
rollback shape's collapse clause carries it (ghost). The node log, the composition (`protocol/TiKV`), the Couple and
the segment lemmas as coupling.md §4.17.

### 4.50 [T3b-3 step 3] `check_secondary_locks` ported and verified (2026-10-25)

`storage/txn/commands/check_secondary_locks.rs` seeded (496 lines, 14 mechanical rewrites: 4 crate-root re-anchors,
2 `txn_types`, 2 `tikv_util`, 2 `concurrency_manager`, one each of `kvproto`, `protobuf`, `resource_metering`, the
tests module cfg-gated). The command enters `verus!` with these edits, each tagged in the file:
- [T9-call] `reader.load_lock` / `reader.get_txn_commit_record` reached as `reader.reader.*` (the `DerefMut` coercion
  of `ReaderWithStats` made explicit), three sites.
- [T3] `l.map(|x| x.left().expect(..))` as a `match` (the `Right` arm precedes; a closure's result is opaque).
- [T3] `for key in self.keys { .. break .. }` as an index loop with a stop flag (`stopped`); each key cloned out of the
  vector; the loop's invariants carry the chain.
- [T3] `assert!(lock.is_pessimistic_lock())` spelled in the specification's terms (the branch is dead under the gate).
- [T3] `write.as_ref().to_bytes()` hoisted into a `let` (its length bound is asserted); the result bound to `wr`
  before `Ok(..)`.
- [T9-call] `update_max_ts(.., MaxTsUpdateSource::new(|| format!(..))..)` forwarded by `update_max_ts_csl`
  (`external_body`, as the cleanup's).
- [T9-call] `result_size += lock_info.compute_size() as u64` and `record_network_out_bytes(result_size)` forwarded by
  `meter_lock_info` / `meter_network_out` (`external_body`: a reply-size metric; the shim's `compute_size` is 0).
- [T3-panic] `TxnCommitRecord::unwrap_none(region_id)` on the pessimistic path as `unwrap_none_dead` (`requires false`).

`storage/txn/commands/mod.rs` (frozen, hand-wired as T1b): the module declaration, the re-export, the `Command`
variant, four match arms, tagged [T3b-3]. `storage/types.rs` (frozen): `SecondaryLocksStatus` moved into a `verus!`
block, `push` `external_body` with its contract (the `panic!` arm is dead under it). `surface/host_types.rs`:
`ExSecondaryLocksStatus` removed (the type is in the verifier's view now); manifest 302 (`push` and the four wrappers in). `shims/resource_metering.rs`:
`record_network_out_bytes` (a no-op); `shims/protobuf.rs`: the `Message` trait with `compute_size` (0).
`scripts/port_seed_tikv.py`: the file mapped, `check_secondary_locks` out of `EXCLUDED_COMMANDS`.

### 4.51 [T3b-3 step 4] `CheckSecondaryLocks` hosted (2026-10-25)

No executable line of the port changed: the kind's arms in `surface/ready.rs`, `surface/effects.rs` (the
`run_effect_exec` arm now calls `process_write`), `storage/txn/sched_store.rs` (ghost), the driver `drive_csl` and
the harness scenario N (`scripts/bench/tikv/harness.rs`, `expected.txt` re-recorded).

### 4.52 [T3b-4 step 1] The async decision in the node log and the composition (2026-10-25)

No executable line changed. `protocol/TiKV/ghost_log.rs` (`Proj.decided`, `Field::Decided`, `DecideAsync`'s guard /
effect / sets, the evidence fields, `lemma_action_seg_decided`), `protocol/TiKV/compose.rs` (the decisions' fold into
`tickets` / `async_decided`, `partition_ok`'s clause, `lemma_compose_decide_async`, the frame lemmas), the bridge's
classic-run clause in `store_composed` and the two global freshness lemmas' premise (`surface/couple.rs`), as
coupling.md §4.18.

### 4.53 [T3b-5 step 1] The overlapped rollback in the view and the Couple (2026-10-25)

No executable line changed. `surface/views.rs` (`view_ok`'s three write clauses for the flag and the fence,
`fence_target`), `surface/couple.rs` (`plain_rollback`, `rolls_back`'s flag disjunct, the fence clause), `surface/abort.rs`
(`no_record`'s `!rolls_back`, `plain_rollback` in the collapse premises and clauses, the fence-clause proofs, the
abort certificate's data-keys clause by cases), the readers (`mvcc/reader/reader.rs`: `fence_clear`, the `get_write`
family's ensures conditioned on it, the fence proofs in `get_write_with_commit_ts`'s loop, `get_txn_commit_record`'s
fence invariant and the `OverlappedRollback` / overlapped-write arms of `commit_record_result`; `point_getter.rs`'s
loop proof) and the three action / command files' collapse clauses, as coupling.md §4.19.

### 4.54 [T3b-5 step 2] Freshness off the view and the lock order (2026-10-25)

No executable line changed. `protocol/TiKV/ghost_log.rs` (the two prewrite guards' `<=`), `protocol/TiKV/compose.rs`
(the compose lemma's assert), `surface/couple.rs` (the prewrite certificates without `fresh_start`; the two global
freshness lemmas removed), `surface/segments.rs` (the prewrite chains' `fresh_start` clauses removed),
`surface/compose_bridge.rs` (`run_wf`'s lock-order and ticket-height clauses, the composed prewrite lemmas' premises),
`surface/abort.rs` (`lemma_fresh_start_of_slot_free`), `surface/ready.rs` (`cmd_overlap_free`, `rl_overlap_free`,
`lemma_overlap_free_same`; the freshness lemmas re-derived; `lemma_fresh_start_of_begun` removed),
`surface/effects.rs` and `storage/txn/scheduler.rs` (the premise carried: `exec_ok`, `lemma_effect_certify`), as
coupling.md §4.20 and host-contract.md §3.w.

### 4.55 [T3b-5 step 3a] The lock's rollback marks in the view (2026-10-25)

No executable line changed. `surface/views.rs` (`lock_marks_ok`, `rb_marked`, the three carrying lemmas;
`rolls_back` / `plain_rollback` moved in), `surface/couple.rs` (the re-export, the prewrite and commit certificates'
lock clauses, `commit_record` with the flag), `surface/abort.rs` (the push, abort, fence and collapse certificates'
lock clauses; the fence certificate's `classic_lock` premise; `fence_outcome`'s classic conjunct),
`surface/segments.rs` (`lemma_view_ok_lock_write`), `surface/codec.rs` (`rb_bytes`, the lock bound without its
empty-marks premise), `storage/txn/actions/commit.rs` (the mark loop's invariant and ensures; the record's flag),
`storage/txn/commands/check_secondary_locks.rs` (the classic fact at the fence's outcome), as coupling.md §4.21.

### 4.56 [T3b-5 step 3b] The commit over a rollback at its timestamp (2026-10-25)

No executable line changed. `surface/couple.rs` (`fresh_at` restructured over `fresh_installed`; `commit_marked`,
`lemma_marked_of_fresh`, `lemma_fresh_slot`; the commit certificate's premises and its proof by the record's flag),
`surface/segments.rs` and `surface/abort.rs` (the two chains derive the certificate's facts; the async step lemmas'
rlimit), as coupling.md §4.22.

### 4.57 [T3b-5 step 3c-i (A)] The flag put in the outcomes and the certificates (2026-10-25)

No executable line changed. `surface/abort.rs` (`flag_record`, `rb_record`, `rollback_bytes_ok` widened, `rb_put_ok`;
the four outcomes' put clause; `lemma_rb_witness`; the abort and fence certificates' premises and their flag case;
the abort certificate's rlimit), `storage/txn/actions/check_txn_status.rs` (the ghost copy of the overlapped write
before its move, `[port, T3b-5]`; the puts' `rb_put_ok`), `storage/txn/commands/check_secondary_locks.rs`
(`determined_outcome`'s free-slot fact; the fence put's `rb_put_ok`), as coupling.md §4.23.

### 4.58 [T3b-5 step 3c-i (B)] The premises off the abort side (2026-10-25)

Two hoists, no logic change: in `check_txn_status_missing_lock` and `rollback_lock` the record's bytes are bound to a
`let` before the put (`[port, T3b-5, T3]`, for the proof). `surface/abort.rs` (`overlap_protected`, `overlapped_ok`,
`lemma_overlapped_below`; the cost and `fence_batch`; the chains without freshness; four slot lemmas deleted),
`surface/views.rs` (the record's short-value bound), `surface/couple.rs` (the commit's record bound),
`surface/ready.rs` (`cmd_overlap_free`'s residual arms, `csl_ready`, `lemma_ready_of_stable` trivial,
`lemma_ready_kept`, two lemmas deleted), `surface/drivers.rs` and `surface/effects.rs` (the gates from the residual
premise), `surface/compose_bridge.rs`, the five commands' gates, `storage/txn/actions/{check_txn_status,cleanup}.rs`
and `storage/txn/commands/check_secondary_locks.rs` (the live overlapped arms; `construct_write`'s flagged ensures;
`determined_outcome`'s overlapped facts), as coupling.md §4.24.

### 4.59 [T3b-4 step 2a] The decision hook (2026-10-25)

No code change: `surface/store.rs` (`Engine::decide_async`), `surface/compose_bridge.rs` (the staging clause gone,
`lemma_run_wf`'s clauses, `lemma_decide_composed`, `decide_label`, the not-decided premises), `surface/couple.rs`
(the commits clauses, `store_facts`' decided clause, `lemma_store_facts` under `config_ok`, the commit certificate's
premise), `surface/abort.rs` / `surface/segments.rs` / `surface/effects.rs` / `surface/drivers.rs` /
`surface/ready.rs` (the premise threaded, the `decided` frames, the resolve freshness's abort arm trivial),
`storage/txn/{sched_store,sched_ghost,scheduler}.rs` (`lemma_stable_decide`, `lemma_store_ok_decide`,
`ghost_store_decide`, `CHost::env_decide_async`), `protocol/TiKV/{model,safety}.rs` (`wf`'s decided-minimum clause,
`lemma_wf_decided_min`), the harness engine's `decide_async` (a note line), as coupling.md §4.25.

### 4.60 [T3b-4 step 2b-1] The decided commit (2026-10-25)

No code change: `surface/couple.rs` (`commit_action` / `commit_label` by the projection, `decided_at`,
`decided_commit`, the commit guard and certificate under it), `surface/segments.rs` and `surface/abort.rs` (the
chains' labels off the log, `lemma_commit_keeps_facts` without its premise, the resolve chain's premise),
`surface/compose_bridge.rs` (`commit_evidence_at`, `lemma_decided_commit_of_evidence`, `lemma_ev_commit` by arms,
the composition premises, `resolve_evidence_at`, the evidence frame with `decided`), `surface/ready.rs`
(`log_frame`'s `decided`, `cmd_ticketed`, the kept-readiness premises, `lite_static`, the freshness lemmas off
`t < cts`), `surface/drivers.rs` / `surface/effects.rs` (the evidence disjunction, the derivations),
`storage/txn/{sched_store,sched_ghost,scheduler}.rs` (`lemma_stable_decide` by arms under monotone evidence, the
sequential host's `cmd_ticketed`), as coupling.md §4.26.

### 4.61 [T3b-4 step 2b-2] The decision as the authority; the async run (2026-10-26)

No code change: `protocol/TiKV/{model,safety}.rs` (`DecideAsync`'s authority, `wf`'s clause, `lemma_wf_decided_auth`,
`step_authority` by arms), `protocol/TiKV/{ghost_log,compose}.rs` (the node log's `Field::CommitAuth` set, the
composition's authority fold), `surface/couple.rs` (`store_facts`' two authority clauses), `surface/compose_bridge.rs`
(`decide_fresh`, `decide_segs`, `decide_sched`, `lemma_decide_composed` off the primary's lock floor, the observe's
authority facts), `surface/segments.rs` (`lemma_couple_same_proj`'s authority premises; the async step's floor frame
spelled out), `surface/store.rs` and `storage/txn/scheduler.rs` (the idempotent hook), `surface/drivers.rs`
(`async_max_min`, `drive_async_run`), the harness (`prewrite_async_cmd`, scenario AA; the trace re-recorded), as
coupling.md §4.27.

### 4.62 [T3b-4 step 2b-3-i] The check of an async primary (2026-10-26)

No code change: `storage/txn/actions/check_txn_status.rs` (the premise `force_sync_commit ⇒ !use_async_commit`
replaces the classic one; a proof block after the async early return), `storage/txn/commands/check_txn_status.rs`
(`check_gate` with `force_sync_commit`: `mismatch_classic` and the fallback's premise), `surface/views.rs`
(`lock_marks_ok`'s secondaries clause, `lemma_classic_of_not_async`, the marks lemmas' premises), `surface/abort.rs`
(`lock_exists_outcome`'s async arm, `ck_pushes`, `lemma_check_segments`, the push-held case), `surface/compose_bridge.rs`
(`lemma_check_log_composed`), `surface/ready.rs` (`cmd_classic`'s check arm), `surface/effects.rs` and
`surface/drivers.rs` (the check's premises), as coupling.md §4.28.

### 4.63 [T3b-4 step 2b-3-ii] The resolver's rollback under the fence (2026-10-26)

No code change: `protocol/TiKV/{ghost_log,compose}.rs` (`Ev.fenced`, `AbortPrimary`'s guard, `ev_ok`'s arms, the two
composition proofs), `surface/couple.rs` (`store_facts`: `mins ⊆ locks`, the abort authority; `mins_shrink` and its
composition), `surface/abort.rs` (`async_own`, `mismatch_classic_t`, `abort_ev` off the view, the certificate's premises,
the chains' premises and minima frames), `surface/compose_bridge.rs` (`fenced_at`, `async_own_proj`, `run_wf`'s fence
clause, `lemma_ev_abort`, `lemma_no_decided_of_fence`, the composed chains' premises and derivations,
`resolve_evidence_at`, `resolver_abort_evidence_keys`, the evidence frame, the three host-side helpers),
`surface/segments.rs` (the prewrite and commit chains' minima frames, `lemma_couple_same_proj`), `surface/ready.rs`
(`log_frame`'s two clauses, `cmd_classic`'s lite / resolve arms, `lite_static`, the kept-readiness arms,
`lemma_abort_key_begun`), `storage/txn/commands/{rollback,resolve_lock_lite,resolve_lock}.rs` and
`storage/txn/actions/cleanup.rs` (the gates and the action's premise), `surface/effects.rs`, `surface/drivers.rs`,
`storage/txn/{sched_store,sched_ghost,scheduler}.rs` (the premises at the sites; the decision's frames), as
coupling.md §4.29.

### 4.64 [T3b-5 step 3c-ii] The mark of a mismatching async lock (2026-10-26)

`storage/mvcc/txn.rs`: `mark_rollback_on_mismatching_lock` verified in full — its contract (`mark_due` ⇒ the lock
put with `marks_lock`, else the buffer untouched; the byte room `mark_lock_bytes`) and a ghost copy of the lock
before the mark (`[port, T3b-5, T3]`); the stub's premise `!use_async_commit` is gone. `storage/txn/actions/check_txn_status.rs`:
`check_txn_status_missing_lock` takes the key's lock as `mismatch_lock` and proves the batch with the mark (the
protection flag bound before the call, the buffer after the mark named: `[port, T3b-5, T3]`); the lock-exists
path's call notes nothing to mark. `storage/txn/commands/check_secondary_locks.rs`: the fence marks first (the
buffer after the mark named), `csl_marks_cost` and its lemmas, the gate's byte room, `mismatch_classic` deleted.
`storage/txn/actions/cleanup.rs`, `storage/txn/commands/{check_txn_status,rollback,resolve_lock}.rs`: the premises
at the call sites, the classic premises removed. No other logic change: `surface/{views,codec,couple,abort,
compose_bridge,ready,drivers,effects}.rs` (the marked lock, the Couple's blindness, the shapes, the outcomes, the
certificates, the chains' premises), as coupling.md §4.30.

### 4.65 [T3b-5 step 3c (C)] The unprotected rollback over another transaction's record (2026-10-26)

`storage/txn/actions/check_txn_status.rs`: `rollback_lock`'s premise `overlap_protected` gone, the no-record batch
proved (`protected == own_protected(v, kb)`; `make_rollback` returns `None`); `check_txn_status_missing_lock`'s
premise `has_version ⇒ !(action is Rollback)` gone, the collapse-alone batch proved (`construct_write` returns
`None`); `check_txn_status_lock_exists`'s premise gone. `storage/txn/actions/cleanup.rs`: the premise gone, the
no-record branch of the missing-lock path. `storage/txn/commands/{check_txn_status,cleanup,rollback,resolve_lock}.rs`:
the gates' `overlap_protected` conjuncts gone. No other logic change: `surface/abort.rs` (`own_protected`,
`rb_norec`, the no-record shapes, outcomes, witness, stages, views, logs, segments, `lemma_abort_norec_cert`, the
chain, the held / untouched / stable lemmas; `overlap_protected` deleted), `surface/couple.rs` (the Couple's
primary clause, the prewrite certificates' premise), `surface/segments.rs` (the prewrite chains' premise, the
certificates' derivation; `rlimit` on the two async steps, which verify alone within the default but not in module
mode), `surface/compose_bridge.rs` (the composed rollback / cleanup chains by segments, the check's), `surface/ready.rs`
(`cmd_overlap_free`'s abort arms withdrawn, `prewrite_static`'s primary clause), `surface/{drivers,effects}.rs` (the
premises gone, the schedules by segments, `prewrite_ready`'s clause), as coupling.md §4.31.

### 4.66 [T3b-6] The fence's general form: the manager's token on the read side (2026-10-26)

No port code change (`check_ts_conflict` called as upstream's read entry points call it, `Cow::Owned(Either::Left(lock))`
at `Si` with an empty bypass set; its error through the specified conversions). `surface/store.rs`: `read_snapshot`
takes the read's `Fence`; the trait's `fenced(g)` (a trusted host contract, documented in host-contract.md §4).
`surface/drivers.rs`: `drive_read` (new), `drive_read_after_effect` through `cm_peek_key` and the check; the async
prewrite drivers' premise replaced by the derivation off `guards_of` and `fenced`. `surface/segments.rs`: the chains'
reads clause narrowed to data keys, `lemma_async_written_lock`; `lemma_async_step_async` under `spinoff_prover` (its
fold is brittle in the module's context). `surface/compose_bridge.rs`: the composed chain's clause. The harness: one
manager per run (`shared_cm`), the engine's `read_snapshot` with the token and `fenced` assumed (the trusted double),
scenario AE; as coupling.md §4.32. The survey: `read-paths.md`.

### 4.67 [T3b-6c-1] Reads in the concurrent host (2026-10-26)

No port code change. `storage/txn/scheduler.rs` (the host, ours): `CHost::read_snap` / `read_get` beside the
environment's events (`u64::MAX` as the literal: the module's `u64` is the legacy module, which the verifier does
not support). The harness: scenario AF (`read_at` through the host, a worker pool committing), as coupling.md §4.33.

### 4.68 [T3b-6c-2] The async prewrite through the concurrent host (2026-10-26)

No port code change. Surface: `ready.rs` (`prewrite_static` without the no-secondaries clause; `async_prewrite`,
`mins_frame` in `log_frame`), `segments.rs` (the async chain re-based, held, untouched: three lemmas), `effects.rs`
(the async arm of `lemma_effect_certify`; `guards_fenced`; `prewrite_fallback_wrote` with the trusted
`premise_fallback_wrote`; `run_effect` takes the engine), `compose_bridge.rs` (`lemma_resolve_evidence_frame`'s
minima premise per resolved transaction). Hosts, ours: `sched_store.rs` (`effect_disjoint`, the kept lemmas'
disjointness), `sched_ghost.rs` (the premise assumed at the effect), `scheduler.rs` (both effects derive the fence
off the engine's `fenced` and call the fallback premise). The two premises and the reason they are premises:
host-contract.md §3.u. The harness: scenario AG (async prewrites on the worker pool, reads racing them, one
fallback), as coupling.md §4.34.

### 4.69 [C-2] The resolver's evidence (2026-10-27)

No port code change. Surface: `compose_bridge.rs` (`resolver_abort_evidence_keys` and `resolve_evidence_at` at the
primary: the abort authority or the fence, no clause on the locks; `abort_chain_premise_keys` with
`lemma_chain_premise_of_resolver`; `lemma_resolver_evidence_of_client` ensures the chain premise; `run_wf` gains
the authority-never-commits clause, `lemma_no_decided_of_auth`; `lemma_ev_abort`, `lemma_rollback_log_composed`,
`lemma_cleanup_log_composed`, `lemma_rollback_chain_composed`, `lemma_rollback_keys_premises`,
`lemma_resolve_locks_premises`, `lemma_resolve_evidence_frame` and the two per-key chain sites take the weaker
premise), `abort.rs` (`abort_action(cfg, k, t, ev)`: `ResolveAbort` at the primary under the authority;
`abort_ev(cfg, log, v, kb, t)` with `decided_against` from the log's `abort_auth`; `lemma_abort_cert` certifies
both primary cases), `ready.rs` (the Lite arm of `lemma_ready_kept`), `effects.rs` and `drivers.rs` (the resolver
paths call `lemma_chain_premise_of_resolver`). Hosts, ours: `sched_store.rs` (`effect_disjoint` deleted,
`lemma_store_ok_effect` and `lemma_stable_kept` without it), `sched_ghost.rs` (the `assume` gone). Manifest 304 → 303.
The client model: `src/ports/tikv/client/lock_resolver.rs` (client-model.md §6, ledger L1–L9).

### 4.70 [1PC-1, 1PC-2] One-phase commit in the action and the command (2026-10-28)

Port code changes, all `[port, 1PC-*]`: (i) `mvcc/txn.rs`: `put_locks_for_1pc` verified (its `external_body` removed; the body
unchanged); `take_locks_for_1pc` added, an `external_body` forward of `std::mem::take(&mut self.locks_for_1pc)` (T9-call: vstd's
`mem::take` says nothing of the default it leaves), as `take_guards` already is; (ii) `commands/prewrite.rs`: `handle_1pc_locks`
and `fallback_1pc_locks` verified (their `external_body` removed); in both, `for (key, lock, b) in std::mem::take(&mut
txn.locks_for_1pc)` became `let pending = txn.take_locks_for_1pc(); for e in it: pending` with `let (key, lock, b) = e;` first in
the body (T9-syntax: the verifier's `for` binds one name; T9-call: the take); `one_pc_commit`'s `assert_ne!(final_min_commit_ts,
TimeStamp::zero())` as `assert!(final_min_commit_ts.0 != 0)` (T9-call: no `PartialEq` for the verifier); (iii)
`Prewriter::prewrite` (the loop) carries `#[verifier::spinoff_prover]` and `#[verifier::rlimit(120)]` (two chains in one loop).
No other code change. Specifications: `actions/prewrite.rs` gains `prewrite_step_1pc`, `lock_shape_1pc`, `value_batch`,
`pending_1pc`, `value_cost`, the 1PC arm of `prewrite_outcome` and `write_lock`'s contract, `buffer_frame_g` admitting one pending
lock; `commands/prewrite.rs` gains `prewrite_chain_1pc(_to)`, `classic_of_pending`, `records_of_pending`, `pend_wf`,
`pending_bytes`, `guards_of_1pc`, `prewrite_keys_cost_1pc`, the gate's 1PC clauses (G5), the certificate's 1PC arm;
`actions/common.rs`: `check_committed_record_on_err` ensures the commit timestamp positive. `surface/drivers.rs`: the
sequential two-phase driver `drive_run` requires `!try_one_pc`. Manifest 303 → 301.

### 4.71 [1PC-3a] The Couple's minimum clause widened (2026-10-28)

No port code change. `ghost_log.rs`: `TCfg` gains `one_pc: Set<int>`, the transactions that commit in one phase (a client
contract, per transaction; `t0_instance.rs`'s `cfg0` has none). `surface/couple.rs`: `raised_classic(cfg, k, l)` — a classic
record at a secondary of a one-phase transaction whose minimum exceeds the transaction's initial floor — and `has_min = use_async_commit
∨ raised_classic`; the Couple's minimum clause reads `has_min` (was: `use_async_commit`). What it is for: a one-phase fallback
writes the pending locks as classic records that keep their computed minima; their spec counterpart is a fallen-back
transaction's per-key minimum. Fallout: three explicit restatements of the clause (`lemma_prewrite_async_cert`, two in
`abort.rs`), `lemma_resolver_evidence_of_client` (the async inference now at the primary only, where a minimum is still an
async record's), and the async chain's duplicate-fallback witness (the own classic lock carries no minimum: the request's
transaction is not a one-phase one — a new client-contract premise of the async segments and their composition, given by
`prewrite_static` and `prewrite_ready`). `compose.rs`'s `lemma_compose_gc_delete` gets `spinoff_prover` (a minima
equality turned brittle with the wider `TCfg`). Verified: the full crate 5,661/0 but that lemma, which then verifies alone
(compose 36/0); notes 0; audit index 761.

### 4.72 [1PC-3b] The one-phase write's surface history (2026-10-28)

Port code: `storage/txn/mod.rs` re-exports `prewrite_facts`, `prewrite_step_1pc`, `lock_shape_1pc`, `value_batch`,
`pending_1pc`, `value_cost` (T9-vis; the `actions` module is private upstream). `surface/codec.rs` gains one trusted
function and one axiom: `lock_enc(l)`, a lock record's encoding (`Lock::to_bytes`), with `axiom_lock_enc`:
`lock_of(lock_enc(l)) == Some(l)` (the codec's round trip, as `axiom_enc_dec` for keys); manifest and audit index updated.
The axiom is used only by `surface/onepc.rs`, where it gives the bytes of a pending lock in async shape (`virt_lock`: the
code never writes it). `surface/onepc.rs` (new): the store-level history of a one-phase write that does not fall back —
`PrewriteAsync{t, k, min_k}` per pending key over the virtual view (`lemma_onepc_prewrites`), the store's `DecideAsync`
(`lemma_onepc_decide`), and `Commit{t, k, c}` per pending key, the virtual locks replaced by the code's write records
(`lemma_onepc_commits`).

Second part. `commands/prewrite.rs`: `prewrite_chain_1pc` gains a clause, *without a fallback no step failed* (every
`outs[j]` is `Ok`); the loop proved it already (it is what gives the maximum above the start), and the proof now states
it before the chain. Port code unchanged. `surface/onepc.rs`: the composition (`lemma_onepc_composed`: each
`PrewriteAsync` with `lemma_ev_prewrite_async`, the decision with `lemma_decide_composed`, each commit with
`lemma_ev_commit` under the decision's authority; `t` neither committed nor aborted is read off the primary's
`prewrite_facts`), the chain's facts (`lemma_onepc_chain`: every step pended its key's lock, the maximum one of the
minima, the records, and the batch's view equal to the virtual history's end on the lock and write families), and the
whole (`lemma_onepc_write`: the certificate's arm without a fallback is `onepc_log`, composed, with `store_inv` at the
view the batch leaves). Its premises beyond the async prewrite's: the request carries every key of the transaction
(`onepc_req_cover`), no `CheckNotExists` or shared lock (`onepc_muts_ok`: a `CheckNotExists` key is the transaction's
but takes no lock, so `DecideAsync`'s `all_locked` would fail — out of scope), no async record of a one-phase
transaction in the view (`no_async_1pc`, a host invariant for 1PC-4: a duplicate step meets a classic own lock, which
reports no minimum and falls back), and the transaction begun and not cancelled (`DecideAsync`'s guard: the server
decides, so the client may not have given up on the transaction while the request was in flight).

### 4.73 [1PC-3c] The one-phase fallback's surface history (2026-10-29)

Port code unchanged. `commands/prewrite.rs` (proof only): the loop's invariant that every step went through now covers
the steps after the fallback too, but for a `CommitTsTooLarge` (the action's contract does not exclude it under two-phase
commit), and `prewrite_chain_1pc` states it: every step but the fallback step is `Ok` or `CommitTsTooLarge`.
`surface/segments.rs`: `lemma_lock_shape_ok` made `pub`. `surface/onepc.rs`: `pend_entry_ok` gains that a pending lock is
classic without secondaries; `lemma_onepc_chain_to` holds for any prefix before the fallback. `surface/onepc_fb.rs` (new):
the batch of a fallback (`lemma_onepc_fb_chain_to`: long values and lock records on distinct keys, each with its key's
prewrite facts; every key of the request has a record or the transaction's own classic lock), the history — the primary's
`Prewrite` at the initial floor, `PushMin` to its record's minimum when above it (`lemma_push_segment`), then each other
record in the batch's order, `Prewrite` at the initial floor or, for a raised record, `PrewriteAsync{t, k, min}` with
`fallen_back` witnessed by the primary (the async certificate on the record's async twin, then `lemma_raised_swap`: the
Couple and `view_ok` read the two alike) — its composition, and the whole (`lemma_onepc_fb_write`: `store_composed` and
`store_inv` at the view the batch leaves). A new premise, `onepc_fb_wrote`: the fallback step that reports
`CommitTsTooLarge` wrote its record, and no later step reports it — what `write_lock` does but the action's contract leaves
open, as `prewrite_fallback_wrote` for the async fallback (host-contract §3.z); it becomes a trusted premise of the host in
1PC-4.

### 4.74 [1PC-4a] The one-phase premise on the snapshot narrowed to the primary (2026-10-29)

Port code unchanged. `surface/onepc.rs`: the premise `no_async_1pc` (no async record of a one-phase transaction anywhere
in the view) is replaced by `prim_not_async` (none of its own at its primary), which the hosts can keep from the
minima's frame they already carry (`mins_frame`: a minimum after an effect was there before, or is the effect's own
prewrite's). The chain lemmas take the rest as the code allows it: a step that meets the transaction's own async lock at
a secondary (`own_async_sec`) reports its minimum and pends nothing; the key keeps its lock, counts in the decision
(`onepc_cover`, `onepc_max` over the pending and the own async minima), and stays locked by the decided transaction for
a later resolve. `chain_pend` now relates each pending lock to some step (no longer step `q` to entry `q`);
`lemma_onepc_chain_max` split out of `lemma_onepc_chain` (an rlimit). `surface/onepc_fb.rs`: the fallback's cover reads
the transaction's own lock of either kind (`own_lock`), and the primary's own lock is classic by `prim_not_async`.
Verified: `surface::onepc` 21/0, `surface::onepc_fb` 15/0; notes 0; manifest 303; audit 763.

### 4.75 [1PC-4b] One-phase commit in the sequential host (2026-10-29)

Port code unchanged. `surface/drivers.rs`: `prewrite_ready_1pc` (the request's mutations hosted, its primary and floor
the transaction's, the transaction a one-phase one, the request all of it, no `CheckNotExists`) and
`drive_prewrite_1pc`: the command runs at the snapshot; an empty batch completes; otherwise the certificate's one-phase
arm — without a fallback `lemma_onepc_write` (its fence from the pending locks' key guards, `Engine::fenced`), after one
`lemma_onepc_fb_write` — gives the history the write appends. The driver's premises beyond the readiness: the
transaction begun and not cancelled, and `prim_not_async` at the store's view. `surface/effects.rs`: the trusted
`premise_1pc_fallback_wrote` (`prewrite_1pc_fallback_wrote`: `onepc_fb_wrote` of every one-phase chain the certificate
exhibits; host-contract §3.u), manifest 304. `surface/onepc.rs`: `lemma_onepc_write`'s fence premise is stated per
pending lock (what the key guards give); `lemma_onepc_perm` (the one-phase facts through the processing permutation),
`lemma_onepc_log_extends`; `surface/onepc_fb.rs`: `lemma_onepc_fb_log_extends`. Harness scenario AH (one-phase success,
the fallback on `max_commit_ts`, a read before a one-phase write whose commit lands above it): PASS 527. Audit index
regenerated: 771 items (entries +1 `drive_prewrite_1pc`, trusted +1 `premise_1pc_fallback_wrote`, scope +1, other +5).
Verified: `surface::drivers` 30/0, `surface::effects` 6/0, `surface::onepc` + `onepc_fb` 42/0; notes 0.

### 4.76 [1PC-4c] One-phase commit in the concurrent host (2026-10-29)

Port code unchanged. `surface/ready.rs`: `prewrite_static_1pc` (the one-phase request's static premises), `cmd_stable`
admits it with `begun` and `!cancelled`; `eff_ex_at` / `eff_ex_start` of a one-phase prewrite exclude every timestamp
(its commit timestamp is the server's; `cmd_ready` never admits a prewrite, so `lemma_ready_kept` does not meet it);
`log_frame`'s decision evidence may grow (equal unless the effect is a one-phase prewrite); `async_prewrite` covers a
one-phase prewrite (the fallback's raised minima are its own transaction's); `lemma_prims_kept`. `storage/txn/sched_store.rs`:
`st_run_ok` carries `onepc_prims_ok`; `env_grows` keeps the cancelled set equal (host-contract §3.v).
`storage/txn/scheduler.rs`: `host_inv`, `effect_c`, `Host::new` / `CHost::new` and `lemma_effect_done` carry the
invariant; the concurrent effect calls the trusted `premise_1pc_fallback_wrote`. `surface/effects.rs`: `effect_ok` gains
`onepc_prims_ok`, every arm keeps it (`lemma_prims_kept`); the one-phase arm is `lemma_effect_certify_1pc` (the chain
re-based onto the effect's view, the fence off `guards_fenced`, `lemma_onepc_write` or `lemma_onepc_fb_write`, the
frame). `surface/onepc.rs`: `onepc_prims_ok`, `lemma_prim_not_async_of`, `cinv_others` in the commit invariant,
`locks_frame` and `onepc_end_frame` (what a one-phase write leaves of the projection), ensured by `lemma_onepc_write`.
`surface/onepc_fb.rs`: `locks_frame` in the fallback's invariants; `lemma_onepc_fb_write` ensures the frame, the locks
framed and the primary held without a minimum. `surface/onepc_host.rs` (new): `lemma_prewrite_chain_1pc_stable_same`,
`lemma_prewrite_chain_1pc_held`, `lemma_records_held`. Harness scenario AI (one-phase prewrites through the concurrent
host with racing reads; a fallback request): PASS 528. Verified: the full crate 5,713/0, notes 0; manifest 304; audit
771 unchanged.

**The harness's test double broke the cursor contract (found by scenario AI, fixed).** gate-ts78 at `623a4375` failed on
the harness alone (verification 5,713/0): in one run of AI a read that went through disagreed with the commit that
landed. Reproduced (8 of 48 runs under load), then deterministically: a read of a key with no version returned the next
key's value (`o10@7055` read `"vo2@7010"`). The point getter relies on prefix seek ("no need to compare user key because
it uses prefix seek"), as TiKV's does (`CursorBuilder::prefix_seek`, CF_WRITE's prefix extractor), and the trusted cursor
contract states it (`cur_prefix`: a seek that lands on another user key is a miss). The harness's `MemSnap::iter` ignored
the iterator options, so its `MemIter` crossed user keys: the test double, unverified by design, did not meet the
contract it is declared to. Fixed: `MemIter` honours `prefix_same_as_start` with `SeekMode::Prefix` (a seek or a step
off the target's user key is a miss). No earlier scenario's trace changed (528 lines identical); the reproduction reads
correctly and AI agreed in 48 of 48 stressed runs. Port code and proofs unchanged.

### 4.77 [T4a] The spec's pessimistic extension, seen from the ports (2026-10-29)

Port code unchanged. The spec gained pessimistic locks and conflict points (pessimistic.md §3.1); the ports carry no
pessimistic action yet. `client/gc_safe_point.rs`: the two intents of its spec-level instance name their lockable keys
(`Intent.lockable`, the transaction's keys). `surface/compose_bridge.rs`: `single(cfg)` adds `cfg.pessimistic` empty
(host-contract §4); `lemma_run_wf` reads the lock order at a lock's start from it (no conflict point), and
`lemma_ev_prewrite_async` reads that a fallback's witness lock is not a pessimistic one (the composed invariant through
`lemma_final_inv`). No host, command or action changed.

### 4.78 [T4b-1] The pessimistic commands and action seeded (2026-10-29)

Seeded by `scripts/port_seed_tikv.py` (the files mapped; `acquire_pessimistic_lock`, `pessimistic_rollback` and
`pessimistic_rollback_read_phase` out of the exclusion lists): `storage/txn/actions/acquire_pessimistic_lock.rs` (2,984
lines, 22 mechanical rewrites: 6 crate-root re-anchors, 6 `txn_types`, 4 `kvproto`, one each of `concurrency_manager`,
`engine_traits`, `log_wrappers`, `pd_client`, `tikv_util`, the tests module cfg-gated),
`storage/txn/commands/acquire_pessimistic_lock.rs` (541, 9), `storage/txn/commands/pessimistic_rollback.rs` (301, 12),
`storage/txn/commands/pessimistic_rollback_read_phase.rs` (165, 6: `pessimistic_rollback`'s follow-up command when the
request names a scan key rather than keys). Plain Rust for now (compiled, not verified), but for the command structs
the `command!` macro defines inside `verus!`.

Wiring: `storage/txn/actions/mod.rs` declares the action (re-seedable); `storage/txn/commands/mod.rs` (frozen,
hand-wired as T1b and T3b-3, each line tagged [T4b]): three module declarations, three re-exports, three `Command`
variants, their arms in `command_ext`, `command_ext_mut`, `process_write` / `process_read` and
`approximate_heap_size`; `storage/txn/mod.rs` (frozen): the action's re-export. Shims: `storage/mvcc/metrics.rs`
gains `ScanLockReadTimeSource::pessimistic_rollback` (the variant TiKV's `label_enum!` generates);
`surface/host_types.rs` gains `ExWaitTimeout`, the external type of the acquire's lock-wait timeout (manifest 305).
`surface/effects.rs`: `run_effect_exec` takes the three new kinds as unreachable, as the other kinds the host does not
admit (`cmd_gate` is false of them until T4c).

### 4.79 [T4b-2] `acquire_pessimistic_lock` (the action) in `verus!`, verified against `acquire_step` (2026-10-29)

`storage/txn/actions/acquire_pessimistic_lock.rs`: the non-test part enters `verus!`. Specification: `acquire_facts`
(on a free key, every record at or below the lock's `for_update_ts` — the request's, or under
`allow_lock_with_conflict` the newest record's commit timestamp above it — and no rollback of the transaction at its
start; on the transaction's own pessimistic lock, a larger `for_update_ts`) and `acquire_step` (nothing written, or one
`PessimisticLock` entry for the key with the request's primary, start, TTL and minimum, at a `for_update_ts` the facts
hold of). Contracts: `acquire_pessimistic_lock` requires the reader well formed on a well-formed view, an encoded key,
the buffer's and the reader's start equal and `!is_shared_lock_req` (shared locks are outside the gate); ensures the
reader's frame, the buffer's frame and `acquire_step` (`rlimit(40)`). `handle_existing_exclusive_lock` likewise, given
the lock found; `handle_existing_shared_lock` `requires false`; `load_old_value` the reader's frame. Edits, each tagged
in the file:
- [T9-call] `txn.concurrency_manager.update_max_ts(for_update_ts, || format!(..))?` forwarded by `update_max_ts_acquire`
  (`external_body`, as the prewrite's `update_max_ts_prewrite`).
- [T9-call] `primary.to_vec()` as `primary_to_vec(primary)` (four sites) and `primary.into()` as `primary_box(primary)`
  (three sites): vstd has no specification for `[T]::to_vec` or `From<&[u8]> for Box<[u8]>`.
- [T9-call] `tls_can_enable(LAST_CHANGE_TS)` as `last_change_ts_enabled()`.
- [T3] the two `check_data_constraint(..).or_else(|e| { .. })?` as `match`es (a closure's result is opaque); the arms are
  the closure's body with `return Err(e)` for its tail.
- Proof blocks (ghost) after the conflict check (every record at or below the lock's `for_update_ts`), after the
  rollback checks (no rollback at the start) and on the no-record path.
Elsewhere: `txn_types/lock.rs` — `PessimisticLock` enters `verus!` (the struct alone; its methods stay outside), and the
signatures of `SharedLocks::{is_shrink_only, new, insert_lock}` and `PessimisticLock::into_lock` on the shared-lock paths
(`assume_specification`, no ensures); `surface/host_types.rs` — `ExPessimisticLock` removed (the type is in the
verifier's view), `ExPessimisticLockKeyResult` and `new_success`'s signature added (the per-key reply);
`storage/mvcc/txn.rs` — `put_pessimistic_lock` (still `external_body`) ensures the batch's new
`Modify::PessimisticLock(key, lock)` entry and the buffer's frame; `storage/mvcc/reader/reader.rs` — the snapshot
reader's `get`, `load_data` and `get_old_value` (still `external_body`) ensure the reader's frame (reads; no scan mode,
so no cursor opens). Manifest 314.

### 4.80 [T4b-3a] The engine's pessimistic lock entry (2026-10-29)

Port code unchanged. `surface/couple.rs`: `apply_modify` gives `Modify::PessimisticLock(k, pl)` the engine's effect — a
CF_LOCK put of the bytes of `pl.into_lock()` (`tikv_kv/src/lib.rs:159-166, 821-824`) — and `concerns` makes it a lock
entry on its key. `surface/codec.rs`: `pess_record` (the fields `PessimisticLock::into_lock` builds) and the trusted
`pess_lock_bytes` / `axiom_pess_lock_bytes` (the bytes read back as that record; manifest 316). `surface/segments.rs`:
`plain`, `entry_cf`, `entry_key` take the pessimistic entry as the CF_LOCK put it is (the commutation lemmas cover it).
The harness's engine double applies it the same way. Every ports::tikv module verified (1,392/0 before the `plain`
fix, `segments` and `couple` 85/0 after).

### 4.81 [T4b-3b] The Couple with pessimistic records (2026-10-29)

Port code unchanged. `surface/couple.rs`: the Couple pairs the projection's pessimistic mark with the record — `pess[k]`
present iff the lock record at `k` is a pessimistic one (`is_pess_lock`), with the record's `for_update_ts`, which is
`cp[(locks[k], k)]`; a pessimistic lock's `lock_min` is its transaction's initial floor (the record's own minimum is not
coupled, the T4b decision of pessimistic.md §4); a prewrite record's minimum as before; the client contract on a lock's
kind for prewrite records only; `raised_classic` excludes pessimistic records. `lemma_couple_same_proj` asks the two
projections' `pess` and `cp` equal. The certificates' restatements of the clauses follow (`couple.rs`, `abort.rs`);
the push certificate (`lemma_push_cert`, `lemma_push_segment`, `ck_pushes`) and the commit guard and certificate take
a non-pessimistic lock (a pessimistic lock's push is physical only; its commit is T4c's); the read certificate lets a
pessimistic lock through by the projection's mark.

`view_ok` stays strict (no pessimistic record): the hosts' invariant is unchanged until T4c, when every command meets
pessimistic records (pessimistic.md §4). A widened view was tried first and set aside for the staging — under it the
commit, cleanup, check-status, prewrite and check-secondary actions reach their pessimistic paths (19 functions).

`surface/onepc.rs`: three proofs re-stated their invariant's body with `#[trigger]` inside a boolean equality, and with
the Couple's new quantifiers in context the solver stopped matching them to the definitions (`pinv_others`,
`cinv_others`, `recs_view_ok`'s frame): `pinv_others` is proved in place, `cinv_others` by `lemma_cinv_others_step`
(quantifier-level triggers), and `lemma_records_view` names the previous step's frame at the position.

### 4.82 [T4b-3c] The acquire's and the pessimistic rollback's certificates (2026-10-29)

Port code unchanged; specifications and proofs only.

- `surface/views.rs`: `view_ok_p`, the gate's view widened for pessimistic lock records — such a record is not an
  async-commit one and sits at a `for_update_ts` at or above its start; a prewrite record still carries none (the
  conversion's, T4c). The write clause is `view_ok`'s. `lemma_view_ok_p`: `view_ok` implies it.
- `storage/mvcc/reader/reader.rs`, `storage/txn/actions/check_data_constraint.rs`: the preconditions, loop invariants
  and helper lemmas read `view_ok_p` (their proofs use the write clause and a lock's decoding, which the two views
  share); every caller's `view_ok` gives it, with no change at a call site.
- `storage/txn/actions/acquire_pessimistic_lock.rs`: the action and `handle_existing_exclusive_lock` require
  `view_ok_p`, so the re-lock of the transaction's own pessimistic lock is now a reachable path; `acquire_step` adds
  that with the feature switch off (`gate.md` H1) the entry carries no last-change hint (a fresh lock's by the switch,
  a re-lock's copied from the standing record, which `view_ok_p` says has none). `acquire_facts` moved to
  `surface/couple.rs` (re-exported from the action) so that the certificate can read it.
- `surface/couple.rs`: `lemma_acquire_cert` (`acquire_step`'s entry to `AcquirePessimistic{t, k, f}` at the entry's
  `for_update_ts`: the local guard, the Couple to the effect, `view_ok_p` after) and `lemma_pess_rollback_cert` (the
  transaction's own pessimistic lock deleted with no record, to `PessimisticRollback{t, k}`). `pess_facts`, proved of
  every composed state by `lemma_pess_facts` and kept apart from `store_facts` so the other certificates' contexts do
  not grow: an installed version of a pessimistically locked key is at or below the lock's `for_update_ts`
  (`lock_order` at the conflict point, `pess_wf`), which the re-lock reads; a pushed transaction does not hold its
  primary pessimistically, which the rollback of a primary reads.
- **The P-1 premise** (`acquire_pending`, pessimistic.md §5.7). The fresh acquire's certificate cannot discharge two
  clauses of the local guard from the code: no record of `t` on the key (`!installed(t, k)`), and on the primary `t`
  neither committed nor aborted. The action's conflict check admits every record at or below the request's
  `for_update_ts`, and under `allow_lock_with_conflict` any record (the lock is then taken at the newest record's
  commit timestamp, which may be `t`'s own commit); its rollback check reads the record at `t`, which a collapsed
  rollback no longer has. The certificate takes the premise from the request; the verifier names it. Whether a request
  violating it reaches the store is the open half of P-1.
- `surface/abort.rs`: `lemma_push_cert` names the guard's new clause (the Couple's mark: no pessimistic lock).
- Protocol layer (`ghost_log.rs`, `compose.rs`): `AcquirePessimistic`'s local guard makes the record checks for a fresh
  lock only (TiKV makes none on a re-lock; the spec's clauses follow from `wf` on the composed state, the lock being
  `t`'s, and `lemma_compose_acquire` derives them); `PushMin`'s local guard excludes a pessimistic primary (the T4b
  decision, pessimistic.md §4); `store_ok` gains "a pushed transaction does not hold its primary pessimistically",
  which the acquire's lift keeps (a fresh lock on the primary is of an undecided, hence unpushed, transaction).
  `lemma_compose_resolve_abort`'s frame of `mins` was restated with explicit triggers after the larger `store_ok`
  unsettled it.

### 4.83 [T4c-1] The commit action under the widened view (2026-10-29)

Port code unchanged. `storage/txn/actions/commit.rs` requires `view_ok_p`: the action's branch for the transaction's own
pessimistic lock ("rollback a pessimistic lock when trying to commit": a lock left by a lost `PessimisticRollback` or a
stale acquire) becomes reachable — after the `min_commit_ts` check the lock is deleted with no record and the released
lock carries commit timestamp 0. `commit_outcome` (`surface/couple.rs`) states the two lock kinds as implications: a
prewrite lock's commit record and unlock as before; a pessimistic lock's unlock alone (`appended_del` on CF_LOCK). The
batch lemmas over commit and resolve chains (`lemma_commit_chain_held`, `lemma_commit_chain_untouched`,
`lemma_resolve_chain_held`) take the unlock-only case through `lemma_unlock_batch_held` and
`lemma_unlock_keeps_untouched`. The certificate of that case is the pessimistic rollback's (`lemma_pess_rollback_cert`),
wired in at the command level (T4c's host step).

Verification: the commit action 3/0, segments 66/0, abort + couple 118/0, the first module group 608/0. In the first
run of the second group two async-prewrite lemmas failed (`lemma_async_step_async_core`,
`lemma_prewrite_segments_async_base`) and passed on the rerun with no change to them: solver variance, to split if a
gate meets it.

The audit index of §4.83's commit gained `appended_del` (a view item: `commit_outcome` names it), not an item of the
commit action's reach.

### 4.84 [T4c-2] The abort side's actions under the widened view; the pessimistic primary's check in the gate (2026-10-29)

Port code unchanged; one `external_body` removed.

- `cleanup`, `rollback_lock`, `check_txn_status_missing_lock`, `check_determined_txn_status`, `collapse_prev_rollback`
  and the one-phase helper of `actions/common.rs` require `view_ok_p`, as do the write-record helper lemmas they call
  (`lemma_single_rollback`, `lemma_no_record_not_rolled_back`, `lemma_overlapped_below`, `lemma_rollback_own_ts`):
  their proofs read the write clause, which the views share. `rollback_lock` over a pessimistic lock is the same code
  as over a prewrite lock (the record is protected on the primary in either case).
- `rollback_outcome` no longer states the released lock's `pessimistic` flag (it feeds the lock manager's wake-ups,
  which the coupling does not read; the callers passed `false`, which a pessimistic lock's rollback does not give).
  `cleanup`'s proof hint "the gate: not pessimistic" is gone with it.
- `check_txn_status_from_pessimistic_primary_lock` is verified (was `external_body`, outside the gate since T1c; the
  manifest line removed, 315 items): `pess_primary_outcome` — unlocked alone (a stale lock-with-conflict over a decided
  transaction, the status its record's; or expired under `resolving_pessimistic_lock`), rolled back (expired
  otherwise), or nothing while alive. `check_txn_status_lock_exists` requires `view_ok_p` and, for a pessimistic lock
  checked as a primary on a prewrite lock's resolution, that the lock names the key as its primary (the Couple's
  clause; it makes the "invalid pessimistic primary" path dead); `lock_exists_outcome` gains the unlock-alone arm. A
  push of a pessimistic primary is the classic arm's code (a stutter in the ghost state, the T4b decision). The command
  keeps `!resolving_pessimistic_lock` in its gate until the missing-lock path's resolving branch is taken.

Verification: the two module groups 609/0 and 792/0 (the first group's extra function is the ported check).

### 4.85 [T4c-3] `check_secondary_locks` over the transaction's pessimistic lock (2026-10-30)

Port code unchanged; one wrapper's contract changed, one proof binding added.

- `commands/check_secondary_locks.rs`: `check_status_from_lock` requires `view_ok_p` and the transaction's own lock as
  read; its pessimistic branches are live — the lock is unlocked and its rollback reported due (`csl_pess_outcome`),
  under the store fact `csl_pess_clean` (the transaction's pessimistic lock on a key carries no record of the
  transaction there), now a clause of `csl_gate`. The lock-with-conflict path's early return (a record found) is dead
  under it. `unwrap_none_dead` (`requires false`) became `unwrap_none_checked`: `TxnCommitRecord::unwrap_none`'s
  overlapped write, `requires r is None` (the manifest line's reason updated); the record from
  `get_txn_commit_record` is bound to a ghost copy so the proof can show it is `None` (`[port, T4c, T3]`).
  `csl_key_outcome`'s `RolledBack` gains the own-pessimistic-lock case: the unlock, then the fence from the buffer
  after it. The loop's fence proof starts from that buffer (`txn_mid`); the unlock is paid from the key's share of the
  marks' budget (`mark_cost_opt` of the lock standing there). `check_determined_txn_status` (this file's) reads
  `view_ok_p`.
- `surface/abort.rs`: `lemma_csl_outcome_stable_same` and `lemma_csl_outcome_held` take the unlock-then-fence case
  (`lemma_fence_outcome_same`, the fence's view transfer, factored out).
- The store fact behind `csl_pess_clean`: `pess_facts` gains "a pessimistic lock's transaction has no rollback nor
  fence on the key". Its rollback half is a new `store_ok` clause of the composition, which the fresh acquire's local
  guard now keeps by refusing after the transaction's rollback at the key (the `decided_against` exception dropped:
  TiKV's acquire returns `PessimisticLockRolledBack` there, and the certificate always had the fact); its fence half is
  `wf`'s (a fence's transaction owns no lock on the key). The spec is unchanged.
- The certificate of the new case is the pessimistic rollback's then the fence's (`PessimisticRollback{t, k}`,
  `FenceSecondary{t, k}` with the lock gone), both existing ghost actions: the ghost-log layer needs no widened
  `FenceSecondary`. Wired in at the host step.

### 4.86 [T4c-4, T4c-5a] The resolve over pessimistic locks; the optimistic prewrite under the widened view (2026-10-30)

Port code unchanged.

- `commands/resolve_lock.rs`: the gate's clause "no pessimistic lock" (G1) is lifted — the resolve does not branch on
  the lock's kind; the commit removes a stale pessimistic lock with no record (§4.83), the cleanup rolls one back as a
  prewrite lock (§4.84). One path becomes live: TiKV skips a pessimistic lock the commit no longer finds
  (`TxnLockNotFound` on a pessimistic lock: nothing written), which `resolve_outcome_at`'s commit arm now admits; the
  commit action states that an error writes nothing (every check precedes the writes). `lemma_resolve_chain_segments`
  and `lemma_resolve_chain_stable_same` take the skip (a stutter, the view unread). The hosts' readiness for a resolve
  keeps its own "no pessimistic lock in the request" clause until the host step.
- `actions/prewrite.rs`: the prewrite, its generation variant and `check_for_newer_version` require `view_ok_p`;
  `check_lock` drops "the lock is not pessimistic" and states that an optimistic prewrite succeeds on a prewrite lock
  only (its transaction's own pessimistic lock gives `LockTypeNotMatch`, another transaction's `KeyIsLocked`). The
  pessimistic prewrite (the request's `for_update_ts`, the conversion, the amend) stays outside the gate: T4c-5b.

### 4.87 [T4c-5b-1] The widened view admits a converted prewrite record (2026-10-30)

Port code unchanged. `view_ok_p`'s lock clause: a prewrite record carries `for_update_ts` 0 (an optimistic
transaction's) or one at or above its start (a pessimistic transaction's conversion: `write_lock` keeps the larger of
the request's and the lock's). Every action under the widened view verifies unchanged (none reads a prewrite record's
`for_update_ts` beyond the released lock's flag, which the outcomes do not state); `lemma_acquire_cert`'s restatement
of the clause follows. The two module groups 609/0 and 793/0.

### 4.88 [T4c-5b-2] The pessimistic transaction's prewrite (the action) (2026-10-30)

- `actions/prewrite.rs`, the gate: a pessimistic transaction's two-phase prewrite of a key it checks
  (`DoPessimisticCheck`), at a `for_update_ts` at or above its start (the client contract), is admitted; its async and
  one-phase prewrites and the unchecked keys (`SkipPessimisticCheck`) stay outside.
- `prewrite_outcome` dispatches a pessimistic transaction to `prewrite_step_pess`: its own prewrite lock — a duplicate,
  nothing written; its own pessimistic lock — converted, the record (`lock_batch_p`, `lock_shape_pfree`) at the larger
  minimum and at one of the request's and the lock's TTL and `for_update_ts`; no lock — amended (`amend_facts`: every
  version below the start), the record at the request's. An error writes nothing.
- `check_lock`: the pessimistic transaction's branch (the `expected_for_update_ts` check, the TTL and the minimum
  raised to the lock's, `LockStatus::Pessimistic`). Port change `[port, T4c-5b, T9-call]`: the minimum's
  `std::cmp::max` is `ts_max` (the trusted `cmp::max` specification says "one of the two"; the certificate needs the
  larger). The TTL's and the `for_update_ts`'s stay `std::cmp::max`: either value serves.
- `amend_pessimistic_lock` is verified (was `external_body`; manifest 314): every version below the start. Port change
  `[port, T4c-5b, T3]`: `write.map(|(w, ts)| (ts, w))` as a `match`.
- `write_lock` admits the pessimistic record (amended: a new lock; converted: over the pessimistic one, not new) and
  states its fields; `from_mutation` states that a pessimistic transaction's `CheckNotExists` fails;
  `skip_constraint_check` that a checked pessimistic key skips the newer-version check.
- The prewrite action 21/0. The command (`Prewriter<Pessimistic>`), the certificates (the conversion as
  `PrewritePessimistic`, a pushed primary's then `PushMin`; the amend as `AcquirePessimistic` at the start then
  `PrewritePessimistic`) and the hosts come next.

### 4.89 [T4c-5b-3] The conversion's and the amend's certificates (2026-10-30)

Port code unchanged. `surface/couple.rs`:
- `lemma_conversion_cert`: the transaction's own pessimistic lock overwritten by its prewrite record is
  `PrewritePessimistic{t, k}` when the record's minimum is the transaction's floor; on the primary whose pessimistic
  record was pushed (the record's minimum above the floor: TiKV keeps the larger of the request's and the lock's), it
  is `PrewritePessimistic` then `PushMin{t, lock_floor(l)}` — `t` pending there by the Couple (not aborted) and by
  `store_facts` (nothing of it installed on the key; no decision, which holds a minimum the pessimistic lock does not).
  The client contract it names: the record's minimum at least the floor, and above it only on the primary.
- `lemma_amend_cert`: no lock and every version below the start (`amend_pessimistic_lock`) is
  `AcquirePessimistic{t, k, t}` then `PrewritePessimistic{t, k}`. Every clause of the acquire's guard follows from the
  amend's check (no record of `t` at or above the start; on the primary neither aborted nor committed): the amend
  needs no P-1 premise.
- Shared: `lemma_couple_pess_record` (the Couple after a prewrite record of `t` lands over its pessimistic lock or
  over no lock), `lemma_view_ok_p_record`, `lock_record_pess_ok`, `prewrite_pess_label`, `conv_pushed`.

The couple module verified (the conversion's certificate after its lock reading was split into steps).

### 4.90 [T4c-H1] No composition facts for the host to carry: two local guards relaxed, one Couple clause (2026-10-30)

Port code unchanged. Before the hosts move to the widened view, the pessimistic certificates' reliance on facts the
hosts do not carry (`pess_facts`, proved of the composed state) is removed:
- `AcquirePessimistic`'s local guard checks "every installed version at or below the lock's `for_update_ts`" for a
  fresh lock only; a re-lock's follows from `lock_order` at the conflict point (`pess_wf`), which
  `lemma_compose_acquire` now reads.
- `PessimisticRollback`'s local guard drops "not a pushed primary"; `lemma_compose_pess_rollback` reads it from
  `store_ok` (a pushed transaction does not hold its primary pessimistically).
- The Couple gains: a pessimistic lock's transaction has no rollback on the key (`!rolls_back`), which every
  certificate keeps (the acquire refuses after one; a rollback of the locker removes its lock). `check_secondary_locks`'
  store fact (`csl_pess_clean`) follows from it and `store_facts`.
- `pess_facts` and `lemma_pess_facts` are gone; `lemma_acquire_cert` and `lemma_pess_rollback_cert` need only the Couple
  and `store_facts`.
- `lemma_pess_frame`'s `commit_auth` frame restated with explicit triggers (solver variance after the guard change).

Protocol 135/0; ports 610/0 + 796/0.

### 4.91 [T4c-H2] One view: the hosts move to the widened `view_ok` (2026-10-30)

Port code unchanged. `view_ok` is now the widened view (a pessimistic record: not async, `for_update_ts` at or above
its start; a prewrite record: `for_update_ts` 0 or at or above its start); `view_ok_p` is folded into it and every use
renamed. The hosts' store invariant (`store_inv`), every certificate and every action read the one view.

What the switch needed:
- the certificates' restatements of the lock clause (the prewrite's, the async prewrite's, the push's, the one-phase
  fallback's) widened;
- the commit and resolve commands' "other keys untouched" proofs take the unlock-only case
  (`lemma_unlock_keeps_untouched`); `check_status_from_lock` states its buffer frame (`new_locks`, `locks_for_1pc`);
- `prewrite_step`: an optimistic duplicate meets a prewrite lock (`check_lock` refuses the transaction's
  pessimistic lock);
- the gates' new store facts discharged at the hosts: `csl_pess_clean` (`lemma_csl_pess_clean_of` from the Couple and
  `store_facts`, carried to the snapshot by `lemma_csl_pess_clean_same`) and the check's primary-name clause, now on
  the transaction's own lock (`lemma_pess_primary_named`);
- **staged until H-3**: the segment lemmas whose pessimistic branches are not yet wired at the hosts
  (`lemma_commit_segments`, `lemma_resolve_chain_segments`, `lemma_csl_chain_segments`, `lemma_csl_chain_composed`,
  `lemma_check_batch_view`) take `cfg.pessimistic` empty — the ports' configuration `single` — and read "no
  pessimistic lock at the key" from it (`lemma_no_pess_lock`: `store_facts` now says a pessimistic lock is a
  pessimistic transaction's, from `store_ok`); the drivers and the concurrent host's effect get it from
  `store_composed` (`lemma_single_no_pess`). H-3 lifts `single`'s clause and wires those branches.
- two brittle Couple instantiations split into steps (`lemma_prewrite_segments_async_base`, `lemma_effect_certify`).
Verification: the two module groups 610/0 and 800/0.

### 4.92 [T4c-H3a–d] The hosts' pessimistic branches wired: resolve, check, commit, check_secondary_locks (2026-10-30)

Port code unchanged. The four commands whose certificate builds a log over a lock-kind-agnostic action now pick each
key's label by the lock the action met, and their segment lemmas lose the staged `cfg.pessimistic` premise of §4.91:
- **H-3a, the resolve**: a stale pessimistic lock of the transaction, removed with no record (the released lock's
  `commit_ts` is 0), is `PessimisticRollback` (`resolve_log`, `lemma_resolve_chain_segments`,
  `lemma_resolve_chain_composed`); `lemma_pess_rollback_keeps_facts`: the store's facts survive it.
- **H-3b, the check over the transaction's pessimistic primary**: the unlock of a stale one (a lock-with-conflict over
  a decided transaction, or the resolving client's request) is `PessimisticRollback` (`ck_pess_unlock`); the push of a
  live one is a stutter that rewrites the record's minimum (`ck_pess_push`; `lemma_pess_push_couple`: the Couple does
  not couple a pessimistic record's minimum, the T4b decision); the expired one's rollback was already wired.
- **H-3c, the commit**: the transaction's stale pessimistic lock at a key it commits, removed with no record, is
  `PessimisticRollback` (`commit_log`, `lemma_commit_segments`, `lemma_commit_log_composed`). The segment lemma's
  "the primary is committed" clause now reads a released lock with a commit timestamp. The one driver that reads it
  (`drive_run`: the prewrite, then the primary's commit) still takes the primary's lock as a prewrite lock from
  `single` (`lemma_no_pess_lock`) until H-3e, where `pess_wf` at a ticketed transaction gives it.
- **H-3d, `check_secondary_locks` over the transaction's own pessimistic lock**: `PessimisticRollback`, then the fence
  and its collapse, read at the unlocked view (`csl_pess`, `csl_mid`; `lemma_fence_outcome_unlocked`: the fence reads
  the records, and the lock only for another transaction's marks). The chain's frame on the locks and the minima is
  now `mins_shrink` (a pessimistic rollback removes a lock), which is all the concurrent host's `log_frame` reads.

Still staged on `single`: the drivers' and the concurrent host's `lemma_single_no_pess` calls (now needed only by
`drive_run`), and the bridge's two uses of the clause (`run_wf`'s lock order, which under pessimistic locks bounds an
installed version by the locker's conflict point; the async fallback's witness, a prewrite lock). H-3e lifts them.
Verification: the two module groups 610/0 and 803/0.

### 4.93 [T4c-H3e] `single` without its pessimistic clause (2026-10-30)

Port code unchanged. The ports' configuration `single` is now one store and the environment; the configuration's
pessimistic transactions are admitted. What read the clause:
- **`run_wf`'s lock order**: an installed version of a key a transaction locks is at or below the locker's conflict
  point (`proj_cpt`: a pessimistic acquire's `for_update_ts`, else the start; the spec's `lock_order` read through the
  composition). The commit's freshness at its key (`lemma_installed_below_commit`, read by
  `lemma_commit_fresh_from_view`, `lemma_resolve_fresh_from_view` and the async driver) takes the conflict point below
  the commit timestamp from a new `run_wf_cp`: `pess_wf` bounds an unaborted transaction's conflict point on a key of its
  own below its ticket, the TSO's or its decision (`DecideAsync` sets the ticket); the transaction is not aborted (the
  Couple at its primary, the commit authority at a secondary: `authority_sound`, `wf`).
- **the async fallback's witness** (`lemma_ev_prewrite_async`: `fallen_back` excludes a pessimistic lock) and **the
  environment's ticket issue** (`IssueCommit`'s guard asks a pessimistic transaction for `cp_ok`): the transaction is an
  optimistic one. A client-contract clause on the optimistic and one-phase prewrite requests (`prewrite_ready`,
  `prewrite_ready_1pc`, `prewrite_static`, `prewrite_static_1pc`: `!cfg.pessimistic.contains(start_ts)`; in TiKV an
  optimistic request carries no `for_update_ts`, which a pessimistic transaction's prewrite always does), threaded
  through the async and one-phase fallback composition lemmas, `lemma_env_issue_commit` and the concurrent host's
  `CHost::env_issue_commit` (a host premise, host-contract.md).
- **`drive_run`'s primary**: a prewrite lock by the same contract (`lemma_no_pess_lock` now reads "an optimistic
  transaction's lock").
`lemma_single_no_pess` and its twelve calls are removed.
Verification: the two module groups 609/1 and 803/1, the one failure in both (`CHost::env_issue_commit`, the premise
not yet added) fixed and re-verified alone.

### 4.94 [T4c-H3f-1] The pessimistic rollback command: its certificate and both hosts (2026-10-30)

Port changes, `storage/txn/commands/pessimistic_rollback.rs` (logic unchanged):
- [port, T4c-H3f, T3] `for key in keys { .. }` as an index loop over the keys (each key cloned out of the vector),
  carrying the chain's invariants.
- [port, T4c-H3f, T9-call] `reader.load_lock(&key)` as `reader.reader.load_lock(&key)` (the `Deref` coercion made
  explicit).
- The `WriteCommand` impl moved into a `verus!` block. It sat outside any, so it was compiled but not verified (the
  acquire command's impl still is).

The gate (`pr_gate`): the widened view; encoded, distinct keys; the byte counter's room for every unlock
(`pr_keys_cost`); the keys form (`scan_key` none: the read phase stays out). The certificate: the batch is the chain of
the keys' outcomes (`pr_chain`, `pr_outcome_at`): the transaction's pessimistic lock at or below the request's
`for_update_ts` removed (`pr_rolls`, `unlock_key`), anything else left; no lock acquired. A negative control (an
`assert(false)` after the loop) fails as it should.

Surface: `pr_log` / `pr_sched` and `lemma_pr_segments` (each removed lock is the transaction's pessimistic lock:
`lemma_pess_rollback_cert`; the step writes the locks, their minima and the pessimistic marks alone, a frame stated as a
`Proj` equality), `lemma_pr_log_composed` (no evidence), `pr_ready`, `drive_pess_rollback` (the sequential host). The concurrent host
admits the kind: `cmd_ready` / `cmd_stable` (`pr_ready`, which reads no history, so every other effect keeps it), `cmd_keys`
(the latches: `gen_lock!(keys: multiple)`), `cmd_has_txn`, `cmd_gate`, `effect_cert` (the certificate, with the reply
`MultiRes` and no status learnt), the dispatch, and `lemma_effect_certify`'s arm (the chain re-read at the current view,
`lemma_pr_chain_stable_same`; the batch held, `lemma_pr_chain_held`; the frame `log_frame` from `mins_shrink`, no
freshness excluded). The certificate also states the reply kind and the empty status list, which the scheduler's finish
reads.
`lemma_async_step_none` (the async prewrite chain, untouched) failed once in a module run and passed alone: its closing
invariant is now asserted conjunct by conjunct.
Verification: the two module groups 615/0 and 816/0 (the command module joins the second).

### 4.95 [T4c-H3f-2a] The acquire's errors are never the shared-lock refusal (2026-10-30)

Port code unchanged; specifications and three trusted facts added (user decision, 2026-10-30).

Why. The acquire command (`commands/acquire_pessimistic_lock.rs`) matches the action's error: on `NotInShrinkMode` (the
action's refusal over a key holding shared locks alone) it rewrites the key's shared locks (`put_shared_locks`, an
`external_body` with no specification) and replies `KeyIsLocked`. Under the widened view there is no shared-lock record,
so the arm is dead; but the MVCC error conversions are uninterpreted (`error_from`) and the engine, codec and in-memory
lock-table reads constrain only their `Ok` results, so nothing said the action's error was not that variant.

What. `mvcc::not_shrink(e)` (the error is not `NotInShrinkMode`), and:
- three admitted conversion facts (`axiom_error_from_kv`, `axiom_error_from_codec`, `axiom_error_from_txn_types`; with
  `axiom_error_from_inner`, the broadcast group `group_error_not_shrink`): converting a kv, codec or txn_types error
  yields its own variant (the `From` impls in `mvcc/mod.rs`);
- `r is Err ==> not_shrink(r->Err_0)` added to the trusted wrappers on the acquire's path (`SnapshotReader::get`,
  `load_data`, `get_old_value`; `load_in_memory_pessimistic_lock`; `next_last_change_info`; `update_max_ts_acquire`),
  each a read's or the concurrency manager's error;
- the same clause proved of the verified functions on the path: `SnapshotReader::{load_lock, get_write,
  get_write_with_commit_ts, seek_write}`, `MvccReader::{load_lock, seek_write, get_write, get_write_with_commit_ts,
  create_write_cursor}`, `check_data_constraint`, the action's `handle_existing_exclusive_lock`, `load_old_value`,
  `into_write_conflict_error`, and `acquire_pessimistic_lock` itself (its own `NotInShrinkMode` sits in the shared-lock
  branch, which `load_lock_result` excludes under the widened view).
Trusted manifest: 317 items (three admits added; six reasons extended).
Verification: the two module groups 618/0 and 816/0.

### 4.96 [T4c-H3f-2b] The acquire command verified (2026-10-30)

Port changes, `storage/txn/commands/acquire_pessimistic_lock.rs` (logic unchanged):
- The `WriteCommand` impl moved into a `verus!` block (it was compiled, not verified), with `make_write_data`
  (`r.modifies@ == modifies@`).
- [port, T4c-H3f, T3] `for (k, should_not_exist, is_shared_lock) in keys { .. }` as an index loop (the entry's fields
  read out, the key cloned); the action's call hoisted into a `let` (its result recorded for the chain); the reader as
  `&mut reader.reader` (T9-call).
- [port, T4c-H3f, T9-call] forwarded helpers (`external_body`, each in the manifest): `multi_key_conflict_error`
  (`box_err!`), `old_values_default`, `waiter_lock_info` (`PessimisticLockParameters` and `WriteResultLockInfo::new` of
  the `KeyIsLocked` arm), `results_waiting` (`res.0.clear(); res.push(Waiting)`: the reply list is opaque), `shrink_arm`
  (the `NotInShrinkMode` arm's body, whole), `no_wait_reply` (`drain(..)`, `as_mut().unwrap()`), `record_reply_size`
  (the metric). Assumed specifications without a postcondition: `PessimisticLockResults::{with_capacity, push}`; the
  derived `WriteData::default`: no entry.

The gate (`acq_gate`): the widened view; the request's `for_update_ts` at or above its start (the action's client
contract); encoded, distinct keys; no shared lock requested. The certificate: the batch is empty (a lock met: the buffer
cleared, the request waits or fails) or the chain of every key's `acquire_step` at the snapshot's view (`acq_chain`,
`acq_at`); the reply `PessimisticLockRes`; no status learnt. The shared-lock arm is proved dead (§4.95's `not_shrink` on
the action's error). A negative control (an `assert(false)` before the result) fails as it should. Manifest 327.
Verification: the two module groups 621/0 and 819/0 (the command module joins the second).

### 4.97 [T4c-H3f-2c] The acquire in the sequential host (2026-10-30)

Port code unchanged. The sequential host runs the acquire (`drive_acquire`): its readiness `acq_ready` is
`acq_premises` at the run's history — a pessimistic transaction's request (`cfg.pessimistic`), on keys it may lock
(`lockable`), hosted, encoded and distinct, none shared; a TSO start, a `for_update_ts` at or above it, a bounded TTL,
the request's primary the transaction's, the feature switch off (H1) — and **P-1** at each key (`acquire_pending`: no
record of the transaction on the key, its primary neither aborted nor committed). P-1 is the client's protocol (it
acquires only while its transaction is pending); TiKV does not check it (findings T-3), so it stays a host premise
(host-contract.md).

The certificate is folded key by key (`acq_log`, `lemma_acq_segments`): each written lock's `acquire_step` facts are
re-read at the running view (`lemma_acquire_facts_same`; the keys are distinct, so earlier entries leave the key alone),
P-1 carries along the fold (an acquire writes the locks, their minima, the pessimistic marks and the conflict points
alone, a frame stated as a `Proj` equality), `lemma_acquire_cert` certifies `AcquirePessimistic{t, k, f}` at the lock's
`for_update_ts`, and `lemma_acquire_keeps_facts` keeps the store's facts (the fresh lock's guard: no record and no
rollback of the transaction at the key). The composition (`lemma_acq_log_composed`) reads the evidence `begun`
(`lemma_ev_acquire`, as a prewrite's). A lock met leaves the batch empty and the history as it was.

The concurrent host does not take the acquire yet: P-1 is not stable under another command's effect without a frame
saying that an effect changes the records and the status of its own transactions alone (the live commands are
transaction-disjoint); that frame is the next step.
Verification: the two module groups 621/0 and 827/0.

### 4.98 [T4c-H3g] The pessimistic prewrite command verified (2026-10-30)

Port changes, `storage/txn/commands/prewrite.rs` (logic unchanged):
- [port, T4c-H3g, T9-syntax] `PrewritePessimistic::into_prewriter` moved into a `verus!` block and forwarded
  (`external_body`: the iterator's `map(Into::into).collect()` and `box_err!` have no specification); specified for a
  request without `for_update_ts` constraints: it succeeds with a prewriter that matches the request (`matches_p`: each
  mutation with its action and no expectation, the other fields as they are). The manifest's `process_write` entry
  (the old `external_body`, `gate` false) is replaced by this one: 327 items.
- [port, T4c-H3g, T3] `PrewritePessimistic::process_write`'s `self.into_prewriter()?.process_write(..)` with the
  prewriter bound to a `let`.

The generic prewriter (`Prewriter<K>`, the 600-line loop) now verifies for both kinds. Its gate's kind clause is
`kind_ok`: an optimistic request (no pessimistic action, no expected `for_update_ts`), or a pessimistic transaction's
two-phase one (every mutation `DoPessimisticCheck`, no secondaries, no one-phase, the `for_update_ts` at or above the
start); `!skips` stays apart (the forward scan may set it). The kind trait gains `pess_fut` (`txn_kind` is
`Pessimistic(pess_fut)`, kept across the scan). The loop's chain clause reads a step by the kind (`prewrite_step_k`: the
optimistic step, or the action's `prewrite_step_pess` at the request's `for_update_ts`); the pessimistic step's record
concerns its key alone (`lemma_lock_batch_p_keeps_untouched`; it may rewrite the transaction's own lock). The certificate
gains the pessimistic chain (`prewrite_chain_pess`); the optimistic two-phase disjunct now names the kind.
`PrewritePessimistic`'s gate: no `for_update_ts` constraint, and the prewriter's gate of every matching prewriter; its
certificate: a matching prewriter's. A negative control (an `assert(false)` after the prewriter's run) fails as it
should.
Verification: the two module groups 623/0 and 829/0.

### 4.99 [T4c-H3g-2] The pessimistic prewrite in the sequential host (2026-10-30)

Port change: [port, T4c-H3g, T9-vis] `storage::txn` re-exports `prewrite_step_pess`, `lock_batch_p` and `batch_lock` (the
pessimistic step's specifications, for the surface). Otherwise port code unchanged.

The sequential host runs a pessimistic transaction's two-phase prewrite (`drive_prewrite_pess`): its premises are the
command's gate and the fold's premises of the prewriter the request becomes (`matches_p`), the transaction begun. The
fold's premises (`pp_premises`) are the optimistic prewrite's request contract (`muts_hosted`, the floor, the primary, a
TSO start, a bounded TTL) for a pessimistic transaction, on keys it may lock, at a `for_update_ts` at or above its start;
and one view premise: the transaction's pessimistic lock at a secondary carries a floor no higher than the transaction's.
The client takes `for_update_ts + 1` for both its acquires and its prewrite, and prewrites at its latest
`for_update_ts` (host-contract.md); TiKV keeps the larger of the request's and the lock's minimum, so a secondary's
record would otherwise carry a minimum above the transaction's floor.

The certificate is folded mutation by mutation (`pp_log`, `lemma_pp_segments`), each record written certifying as one
of two things:
- the conversion of the transaction's pessimistic lock (`lemma_conversion_cert`): `PrewritePessimistic`, then, on a
  pushed primary, `PushMin`;
- the amend over a free key (`lemma_amend_cert`: every version below the start): `AcquirePessimistic` at the start,
  then `PrewritePessimistic`.
Supporting lemmas: the view after the batch (`lemma_lock_batch_p_view`), the store's facts kept
(`lemma_prewrite_pess_keeps_facts`, `lemma_push_keeps_facts`, `lemma_acquire_keeps_facts`), the premises across the
certificate's permutation (`lemma_pp_premises_perm`). The composition (`lemma_pp_log_composed`) admits a step's two
segments in turn (the fold exports the log after the first, `pp_mid`): the push and the acquire read `begun`.
Verification: the two module groups 623/0 and 838/0.

### 4.100 [T4c-H3h] A pessimistic transaction's commit timestamp in the hosts (2026-10-30)

Port code unchanged. The TSO's issue (`IssueCommit{t, ts}`) asks a pessimistic transaction for the conversion claim
`cp_ok`: no pessimistic lock of `t` standing at its keys, and `ts` above each key's conflict point. The issue's label now
follows the transaction's kind (`issue_label_c`: the classic `issue_label` for an optimistic transaction, `issue_label_p`
with `cp_ok` for a pessimistic one), in `lemma_env_issue_commit`, the engine's `issue_commit` (a host-trait method:
ghost only) and the concurrent host's `CHost::env_issue_commit`. For a pessimistic transaction they take
`pess_issue_ok` (the client's claim after its prewrite replies; the TSO is monotonic and the client asks for the commit
timestamp after its last acquire), read through the composition by `lemma_issue_cp_ok` (the store's pessimistic marks
and conflict points are the composed state's). The optimistic transaction's premise of §4.93 becomes this conditional.
`drive_issue_commit` runs the issue alone in the sequential host, for either kind.
Verification: the two module groups 623/0 and 840/0.

### 4.101 [T4c-H3i] The transaction frame on the concurrent host's effects (2026-10-30)

Port code unchanged. The concurrent host's effect frame (`log_frame`) gains the transaction frame: a transaction the
effect does not act for (`!cmd_has_txn`) keeps its status and its records — no commit, no abort and no installed
record of it appears (`txn_kept`). It is what keeps P-1 (`acquire_pending`) across the other live commands' effects (the
live commands are transaction-disjoint), for the acquire's admission to the scheduler's sequential host (`Host`, §4.102).

Each effect arm discharges it from its segment lemmas' frames through `lemma_txn_kept_of`, explicitly (the effect
lemma's context is large: two arms that first carried the facts implicitly lost them when others were added).
`check_secondary_locks`, the rollback, the classic and async prewrites and the pessimistic rollback carried them
already; the segment lemmas of the others gained a per-transaction frame:
- `lemma_commit_segments`: a record appears for the committing transaction alone (the commit, the lite resolve's
  commit path);
- `lemma_rollback_segments`, `lemma_cleanup_segments`, `lemma_rollback_chain_segments`: an abort appears for the rolled
  back transaction alone (the cleanup, the lite resolve's rollback path);
- `lemma_check_segments`: no commit, no record, an abort of the checked transaction alone;
- `lemma_resolve_chain_segments`: a commit, an abort or a record appears for a resolved lock's transaction alone
  (`rl_txn_among`; each step's frame `rl_step_kept`);
- the one-phase write: `cinv_frame` (the commit stage) gains "the commits install `t`'s records alone", and
  `onepc_end_frame` the three frames (the prewrites leave the status and the records, the decision commits `t`).
Verification: the two module groups 623/0 and 841/0.

### 4.102 [T4c-H3j] The acquire in the scheduler's sequential host (2026-10-30)

Port code unchanged. The scheduler's sequential host (`Host`: its steps one at a time, several commands in flight with
their keys latched, the live commands acting for distinct transactions, `host_inv`) admits `AcquirePessimisticLock`:
its readiness is the driver's (`acq_ready`: the request contract and P-1 at the history) with the transaction begun, its stable
part the static premises (`acq_static`) and `begun`; its keys the requested ones; its gate and certificate the
command's (`acq_gate`, the chain `acq_chain` or an empty batch); the dispatch calls the verified `process_write`.

- P-1 survives the other live commands' effects through the transaction frame of §4.101 (`lemma_ready_kept`: the
  effect acts for another transaction, so `txn_kept`), and reaches the certificate through `run_effect`, which gains
  the premise "an acquire is ready at the current history" (`host_inv` gives it). No code check gives P-1
  (findings T-3), so it cannot be derived from the snapshot like the freshness facts.
- The certificate (`lemma_effect_certify`): an empty batch (a lock met, an error turned into a result) leaves the
  history; otherwise the chain is re-read at the current view (`lemma_acq_chain_stable_same`: every key held), folded
  (`lemma_acq_segments`), composed (`lemma_acq_log_composed`), and its writes are the held keys' (`lemma_acq_chain_held`;
  `held` admits a pessimistic lock's CF_LOCK put). The frame: no commit, abort or record (`txn_kept`), the freshness
  facts untouched, and `mins_shrink` — `lemma_acq_segments` now states that an existing lock keeps its owner (a fresh
  lock lands on a free key, a re-lock is the owner's), and a minimum is a lock's (`store_facts`).
- `acq_premises` is split into `acq_static` (what the stable readiness keeps) and `acq_pending_keys` (P-1).
- The concurrent host (`CHost`) admits no acquire: its fine invariant keeps the stable part of readiness for any mix
  of transactions in flight (a resolver's status check may roll the transaction back while its acquire waits), which
  P-1 is not. `fine_stable` (the stable readiness and not an acquire) replaces `cmd_stable` in its store invariant
  (`store_ok`), its arrival (`env_arrive`, `ghost_store_arrive`) and its execution facts (`ghost_exec_facts`,
  `agree_c`). A host-contract row records it.
Verification: `effects` 7/0, `ready` + `sched_store` + `sched_ghost` 55/0, `scheduler` 109/0, the three new segment
lemmas 1/0 each; the two module groups 623/0 and 843/0.

### 4.103 [T4c-H3k] The pessimistic prewrite in the concurrent host (2026-10-30)

Port code unchanged. The concurrent host (`CHost`, which runs the prewrites: the sequential host `Host` admits none,
`cmd_ready` has no prewrite arm) admits `PrewritePessimistic`. Its readiness reads no history (`pp_ready`: no
`for_update_ts` constraint; the drivers' premises but the floor, `pp_static_m`; and the gate of the prewriter the
request becomes at every well-formed view, as the gate reads the view's `view_ok` alone), so it is all stable
(`cmd_stable`, with `begun`) and fits the concurrent host's fine invariant. Its keys are the mutations' (`gen_lock!`),
its transaction the start's, its gate the command's (no constraint; the prewriter's gate) and its certificate the
command's (`matches_p` and `prewriter_cert`); the dispatch calls the verified `process_write`.
 [PL-3, 2026-11-02] Withdrawn: P-1 is gone (PL-2), the acquire's readiness is its static part, and `fine_stable` is `cmd_stable`.
- (Superseded by §4.104: the floor is the Couple's, and no view premise remains.) The floor premise (`pp_floor`, the
  view clause of `pp_premises` named by the request alone) is `cmd_view_ok`'s:
  read at the snapshot (the concurrent host's listed assumption, host-contract §3.y), turned into the gate there
  (`lemma_cmd_gate`), carried by `exec_ok` to the effect, and moved to the current view by the latches
  (`lemma_pp_floor_same`); `lemma_effect_certify` takes the gate of a pessimistic prewrite as a premise.
- The certificate (`lemma_effect_certify`): an empty batch leaves the history; otherwise the pessimistic chain over the
  mutations in the order processed is re-read at the current view (`lemma_prewrite_chain_pess_stable_same`), its
  premises assembled (`lemma_pp_premises_of`, `lemma_pp_premises_perm`), folded (`lemma_pp_segments`), composed
  (`lemma_pp_log_composed`) and held (`lemma_prewrite_chain_pess_held`, `lemma_lock_batch_p_held`). The frame as the
  acquire's: `lemma_pp_segments` now states that an existing lock keeps its owner (a conversion keeps the lock, an
  amend locks a free key), so `mins_shrink`; no commit, abort or record (`txn_kept`).
- A negative control (an `assert(false)` after the chain's folding in the new arm) fails as it should.
Verification: `effects` 7/0, `ready` + `sched_store` + `scheduler` 135/0, the six new or changed segment lemmas 1/0
each; the two module groups 623/0 and 849/0; the audit surface matches its index (825 items).

### 4.104 [T4c-H3l] A secondary's pessimistic floor in the Couple (2026-10-30)

Port code unchanged. The pessimistic prewrite's floor premise moves from the view to the Couple. A conversion keeps the
larger of the lock record's minimum and the request's, so at a secondary it needs the transaction's pessimistic lock
to carry a floor at most the transaction's. Until now that was a premise on the view: `pp_premises`' view clause on
the drivers, and on `CHost` `pp_floor` inside the assumed `cmd_view_ok` (§4.103).

- The Couple gains a clause: a pessimistic lock record at a secondary of its transaction has a floor (`lock_floor`) at
  most the transaction's (`initial_floor`). A primary's record is excluded, because `check_txn_status` may push it.
- The acquire establishes the clause (`lemma_acquire_cert`). The record's minimum is the request's (`acquire_step`,
  for a fresh lock and a re-lock alike), and the request carries the client contract `floor_of(start_ts,
  min_commit_ts) ≤ initial_floor` (`acq_static`, so a static premise of the acquire's readiness, checked at arrival).
  client-go takes `for_update_ts + 1` for its acquires and its prewrite, and prewrites at its latest `for_update_ts`.
- Every other step keeps the clause. A conversion, a pessimistic rollback, a commit or resolve of the stale lock and a
  fence remove the record. A push touches a primary's record only: `lemma_pess_push_couple` gains the premise that the
  pushed record is its transaction's primary, which `lemma_check_segments` has (the check's key). No other step
  writes a pessimistic record.
- The conversion reads the clause through `lemma_pess_floor` (in `lemma_pp_segments`). `pp_premises` loses its view
  parameter and clause. `pp_static_m`, `pp_floor`, `lemma_pp_premises_of` and `lemma_pp_floor_same` are deleted.
  `cmd_view_ok` loses its pessimistic prewrite arm, `cmd_gate` its floor conjunct, and `lemma_effect_certify` its
  premise "a pessimistic prewrite's gate". `CHost`'s snapshot assumption (host-contract §3.y) covers the byte bounds
  alone again.
Verification: the two module groups 623/0 and 848/0 (two lemmas deleted, `lemma_pess_floor` added); the audit surface
matches its index (825 items).

### 4.105 [T4c-H4] Harness scenarios for pessimistic transactions (2026-10-31)

Port code unchanged. The regression harness (`scripts/bench/tikv/harness.rs`, the verified drivers and hosts on the
in-memory engine; `expected.txt` 528 → 594 lines) gains seven scenarios, AJ–AP, the trace checked against TiKV's
behaviour at the pin (pessimistic.md §5):
- AJ, the normal path through the drivers: the acquires of a primary and a secondary (pessimistic records, minimum
  `for_update_ts + 1`), the two-phase prewrite converting both (prewrite records, the minimum kept), the ticket, the
  primary's commit then the secondary's, a read of each above the commit;
- AK, the amend: a prewrite checking pessimistic locks never taken, over keys with no newer version, writes the
  prewrite records (the spec's `AcquirePessimistic` at the start, then `PrewritePessimistic`);
- AL, a re-lock (`for_update_ts` raised) and a pushed primary: a status check sets the pessimistic record's minimum to
  `max(caller_start_ts + 1, current_ts)`, and the conversion keeps the larger of it and the request's;
- AM, the conflicts: `WriteConflict` under a newer commit (nothing written), the lock above it, another transaction's
  acquire answered with the lock (an empty batch);
- AN, the pessimistic rollback: the records deleted, no rollback record;
- AO, the sequential host `Host`: three transactions' acquires, a pessimistic rollback and an optimistic commit in
  flight together, effects out of arrival order, an acquire parked behind a latch then refused by the lock it waited on;
- AP, the concurrent host `CHost`: six transactions' pessimistic prewrites on three workers, reads racing them; recorded
  interleaving-free: every pessimistic record converted with the request's minimum, no read returned a value.
No deviation from TiKV's behaviour was found; the push's value (`current_ts` over `caller_start_ts + 1`) is the one
place the first reading of the trace had to be corrected against the source. T4c's host step is complete.

### 4.106 [MS-1a] The run of n stores: the threading (2026-10-31)

Port code unchanged. The composition's run gains the other stores' logs (coupling.md §4.35): `Engine::others` (a
host-trait spec accessor; the manifest's host-trait methods 30 → 31), `run_logs(cfg, log, env, others) = [log] +
others + [env]`, `store_composed(cfg, log, env, others, sched)`, and the new argument threaded through every
composed-run lemma of the bridge (`compose_bridge.rs`), the one-phase lemmas (`onepc.rs`, `onepc_fb.rs`), the effect
lemmas (`effects.rs`: `effect_ok`, `lemma_cmd_gate`, `lemma_effect_certify*`, `run_effect`), the drivers (`oth =
e.others()`), the scheduler's store state (`StoreSt.others`) and the harness engine. `single` is kept (`cfg.n == 1`,
so `others` is empty): no proof changes; every lemma re-verified as it was.

`lemma_effect_certify` exceeded its resource limit with the extra argument (it was at the edge: the H-3k negative
control had shown it); its acquire and pessimistic-prewrite arms are now their own lemmas
(`lemma_effect_certify_acq`, `lemma_effect_certify_pp`, as the one-phase arm was), each a spun-off prover.
Verification: the two module groups 623/0 and 850/0; the audit surface matches its index (827 items); the harness
trace unchanged (594 lines).

### 4.107 [MS-1b] The run of n stores: `single` lifted (2026-10-31)

Port code unchanged. `store_composed` no longer asks for one store (`tcfg_ok(cfg)` and `others.len() == cfg.n - 1`
in place of `single`); the environment node is index `cfg.n` throughout the bridge and the engine's hooks (the
literal `1` gone). `lemma_run_state` is general: every store's projection is its log's replay (`node_log`), the
global state's fields are theirs by home (`global_chars`, the partition, the spec's invariant), and this store's
fields are the composed state's at its keys and at the transactions whose primary it hosts, with the converse (a
fact of this store's is at its home, `store_ok`). `lemma_home_state` states the same for every home, in the terms of
`home_proj` / `prim_proj` (the projection of a key's home, of a transaction's primary home).

- `run_wf` carries the store's index and the locality facts; its installed clause is local now (a record's
  transaction began and the record is above its start; the record's commit lives at the transaction's primary
  store, which the lock-order proof reads through the partition). `run_wf_cp`'s conflict-point clauses hold for the
  transactions whose primary is this store's.
- The environment node's claims are stated by home: `issue_premises` (the transaction pending and unpushed at its
  primary's store, every key of its locked by it at the key's home, no async lock of it at any key it may lock —
  `no_async_lock`, over the keys it writes and its lockable keys, as `wf` places its locks — and, pessimistic, its
  conversion claim `pess_issue_ok` at the homes). `Engine::issue_commit`, `CHost::env_issue_commit`,
  `drive_issue_commit` and `lemma_env_issue_commit` take it; `lemma_env_cancel` likewise. `drive_run` discharges it
  for a transaction of this store's keys with the premise `txn_local` (no other store holds a lock of it).
- The evidence lemmas read the claims per transaction (the ticket: the environment's, a TSO ticket never a decided
  transaction's by the partition; the authority: the primary's store's, which is this store for `authorized(log)`).
Verification: the two module groups 623/0 and 851/0 (one lemma added); the audit surface matches its index (832 items); the
harness trace unchanged (594 lines). What remains for the claim: MS-1c, the cross-store evidence (a secondary's
commit authority and abort authority read off the primary's store, `others`), then the store's index (MS-2) and the
other stores' steps (MS-3).

### 4.108 [MS-1c] The cross-store evidence (2026-10-31)

Port code unchanged. The evidence a request carries about its transaction's status now reads the primary's store,
wherever it is: `prim_authorized` (the commit authority, the primary's `ObserveStatus`), `prim_abort_auth` (the abort
authority, the resolver's status check at the primary), `prim_decided_at` (the async decision), and `fenced_any` (a
fence of the transaction at any store: `check_secondary_locks`' record at a secondary). `commit_evidence_at`,
`commit_evidence`, `abort_evidence`, `abort_evidence_keys`, `resolver_abort_evidence_keys`, `resolve_evidence_at`,
`lite_ready`, `resolve_ready`, `abort_chain_premise_keys` and the readiness (`cmd_ready`, `cmd_stable`,
`fine_stable`) are stated in those terms, with the other stores' logs threaded through them and through the lemmas
that keep them (`lemma_ready_kept`, `lemma_stable_kept`, `lemma_stable_decide`, `lemma_stable_env_grows`,
`lemma_resolve_evidence_frame`).

- The evidence lemmas read the claims through `lemma_home_state`: a commit's `ev.commit` is the primary's store's
  authority, a rollback's `decided_against` the primary's abort authority, the environment's cancellation or a fence at
  any store (`lemma_fenced_any_global`).
- The chain premises that a fenced or abort-authorized transaction is not decided at this store
  (`lemma_no_decided_of_auth`, `lemma_no_decided_of_fence`, `lemma_rollback_keys_premises`,
  `lemma_resolve_locks_premises`) take the composed run in place of `run_wf`: the fact crosses stores (`wf`: a fenced
  transaction never commits; `authority_sound`: an abort authority's transaction is aborted).
- `run_wf` gains, for every store, that an abort authority's and a fence's transaction began (what
  `lemma_abort_key_begun` needs of a secondary's evidence).
- Stability: this store's effects leave the other stores' logs, so evidence read off them is kept outright; evidence
  read off this store (the primary here) is kept as before through `log_frame`.
- `run_wf` also states that a decision at a transaction's primary store is above its start, and `run_wf_cp` its
  conflict-point clauses for a transaction whose status lives at another store (read through `prim_proj`).
- `lemma_installed_below_commit`, `lemma_commit_fresh_from_view` and `lemma_resolve_fresh_from_view` take `i == 0`
  until MS-2 (the store's index generalized).
- The scheduler's store state keeps the other stores' logs across this store's steps: the ghost hooks
  (`ghost_ctx_effect`, `ghost_store_env`, `ghost_store_decide`) and `lemma_store_ok_effect` / `_env` / `_decide` take
  `others` unchanged, which the engine's contracts give.
Verification: the two module groups 623/0 and 855/0; the audit surface matches its index (837 items); the harness
trace unchanged (594 lines); the trusted manifest unchanged (327 items).
With this the theorem's gap is closed in substance: a transaction with keys on several stores commits and resolves
under the evidence the client carries between them. What remains is the form: the host store at index 0 (MS-2) and
the other stores' steps between this store's (MS-3).

### 4.109 [MS-2] The store at any index (2026-10-31)

Port code unchanged. Until now the engine's store was index 0 of the run (`run_ok`: `e.id() == 0`). The index is now
the engine's own (`Engine::id`, `si` in the proofs), any of `0..n-1`:

- `run_logs(cfg, si, log, env, others)` lays the run out by store index: this store's log at `si`, the other stores'
  in index order with `si` skipped (`store_log`), the environment's at `n`. `store_composed(cfg, si, ...)` requires
  `0 <= si < n`.
- A schedule entry, as the segment lemmas write it, is a position: 0 this store, 1..n-1 the others in order, `n` the
  environment; the composed run reads its store indices (`pos_idx`, `sched_idx`). So the schedule builders
  (`commit_sched`, `acq_sched`, `onepc_sched`, ...) are unchanged: they say "this store" without naming its index.
- `si` is threaded through the 99 composed-run functions that took the other stores' logs and had no index of their
  own (the bridge, the readiness, the evidence predicates, the effect certificates, the one-phase composition, the
  scheduler's store state); the literal 0 in their bodies (`(cfg, 0, ...)`, `primary_home(..) == 0`,
  `stores[0]`, `lock_min_ok(.., 0, ..)`, `home_of(..) == 0`) is `si`. The drivers bind `si = e.id()`, the scheduler
  `si = (self.)e.id()` or `st.id`. `run_ok` and `st_run_ok` drop `id == 0`.
- `txn_local` (a transaction with no lock at another store) is stated over `others` by position; MS-1c's temporary
  premises `i == 0` are gone; the store-state lemmas and ghost hooks carry `id` unchanged as they carry `others`.
- `keys_of_txn` takes the index. `lemma_store_composed_init` takes any index.
- `lemma_cinv_others_step` (1PC-4c) runs in its own solver instance (`spinoff_prover`) and states `cinv_others` with a
  quantifier-level trigger: in the module's grown context the final match was flaky (Verus's expansion proved every
  sub-assertion); `drive_async_run` takes an rlimit of 30.
Verification: the two module groups 623/0 and 855/0; the audit surface matches its index (840 items); the harness
trace unchanged (594 lines).

### 4.110 [MS-3] The other stores' steps (2026-10-31)

Port code unchanged. Until now the other stores' logs (`Engine::others`) were fixed for the engine's lifetime: the
run grew by this store's steps and the environment's. A step of another store now extends the run too:

- `Engine::other_step(j, label)` (a host-trait method, the 32nd): store `j` (not this one) took the action of
  `label`; the other stores' logs gain its segment (`others_after`: store `j`'s slot, `others_slot`), the schedule its
  position (`idx_pos`, the inverse of `pos_idx`); this store's history, view and environment are untouched. Its
  premise `other_step_ok`: a supported action other than `GcFence` whose local guard holds of store `j`'s projection,
  with its evidence at the composed state — what store `j`'s own verified instance establishes of each of its steps
  (`lemma_store_segment` there), relayed by the trusted host (raftstore, the cluster).
- `lemma_other_segment`: the run stays composed (`lemma_extend` at index `j`); store `j`'s projection is the action's
  local effect, every other log as it was.
- `evidence_grows` / `others_grow`: another store's step grows its evidence — the commit authority and the decisions
  keep their values, the abort authority and the fences only gain (`lemma_other_evidence`: an `ObserveStatus` over a
  recorded authority re-records the commit, `authority_sound`; a `DecideAsync` is of a pending transaction,
  `store_ok`; no fence is collected). `lemma_evidence_kept_others`: every cross-store evidence predicate (`prim_*`,
  `commit_evidence_at`, `fenced_any`) of a known transaction is kept (`others_grow` carries `tcfg_ok`: a known
  transaction's primary store is in range; an unknown one's index could fall outside `others`, where the two
  sequences need not agree).
- The readiness: `lemma_stable_others` / `lemma_ready_others` (`ready.rs`), per kind, the resolve per lock; the
  transactions known from the stable part (`lemma_stable_of_ready` for the ready form). No new host premise.
- The drivers: `drive_other_step`. The concurrent host: `CHost::env_other_step` under the engine's lock, the store's
  half through `ghost_store_other` (`lemma_store_ok_other`: every live and arrived command's stable readiness kept).
- The harness: `MemEngine` carries its index (`sid`, `new_store`); `other_step` notes the relay. Scenario AQ: a
  transaction with its primary on store 0 and a secondary on store 1; the primary's commit on store 0, the relay to
  store 1, the secondary's commit there.
Verification: the two module groups 626/0 and 866/0; the audit surface matches its index (847 items, 60 entry points,
32 host-trait methods); the trusted manifest unchanged (327 items); the harness trace 595 lines (the first 594
unchanged, AQ added: both keys committed at 10950, store 1's lock names qa as its primary, the relay before the
secondary's commit).

### 4.111 [T4d-1] A pessimistic transaction's async-commit prewrite: the action (2026-10-31)

Port code unchanged. The action (`actions/prewrite.rs`) admits a pessimistic transaction's async-commit request:

- `prewrite_gate`'s pessimistic arm: two-phase (no secondaries) or async commit (secondaries, `CommitKind::Async`); the
  request's `for_update_ts` below `u64::MAX` (a TSO timestamp: the async minimum is its successor). `write_lock`'s
  requires the same.
- `async_commit_timestamps` no longer requires `for_update_ts == 0`; it ensures the minimum is above the request's
  `for_update_ts` (`max(max(max_ts, start), for_update_ts).next()`).
- `prewrite_step_pess` takes the secondaries (`sec`). Two-phase: as before (`pess_rec_2pc`, the record T4c stated).
  Async: the record of `lock_shape_apfree` (the async flag and the secondaries; `lock_batch_ap`), its minimum the
  reported one — above the start, the request's `for_update_ts` and the two-phase minimum (`pess_min`: the larger of
  the request's and the converted lock's) — its TTL and `for_update_ts` as the two-phase record's. The fallback
  (`CommitTsTooLarge`) writes the two-phase record and reports the error. `write_lock` ensures the same per kind, with
  the guard pushed and the record published.
- What the code computes and what the spec's `PrewritePessimisticAsync` needs differ by one term: the minimum is
  above the *request's* `for_update_ts`, while the record carries the larger of the request's and the lock's
  (`for_update_ts_to_write`); the spec asks for the minimum above the lock's conflict point. Recorded in
  pessimistic.md (T4d plan, watch item); the certificate (T4d-3) decides what it needs.
- Every two-phase caller passes `None` (the command's `kind_ok` admits no pessimistic secondaries until T4d-2), and
  `kind_ok`'s pessimistic arm gains the `for_update_ts` bound.
Verification: the action 21/0, the command 49/0; the two module groups 626/0 and 866/0; the audit surface matches its
index (851 items); the trusted manifest unchanged (327 items); the harness trace unchanged (595 lines).

### 4.112 [T4d-2] A pessimistic transaction's async-commit prewrite: the command (2026-10-31)

Port code unchanged. The command (`commands/prewrite.rs`) admits a pessimistic request with secondaries:

- `kind_ok`'s pessimistic arm no longer requires "no secondaries" (one-phase stays excluded until T4d-5).
- `prewrite_chain_pess_async`: `prewrite_chain_async`'s shape (the fallback step, the steps before it reporting a
  minimum), each step `prewrite_step_pess` at the request's `for_update_ts` with `sec_at`'s secondaries. The command's
  loop needed no new invariant: its steps were already stated by kind (`prewrite_step_k`), which now hands the
  secondaries to the pessimistic step too.
- The certificate (`prewriter_cert`) gains the disjunct for it, with the reply's minimum and the key guards; the
  two-phase pessimistic disjunct and the optimistic async one name their kinds, so each request matches one. The
  loop's frame (the other keys untouched) takes the async record (`lemma_lock_batch_ap_keeps_untouched`).
- The hosts and drivers still run the two-phase request only: `pp_ready` and `drive_prewrite_pess` require no
  secondaries until T4d-4.
Verification: the command 50/0, the drivers 35/0; the two module groups 627/0 and 867/0; the audit surface matches its
index (852 items); the trusted manifest unchanged (327 items); the harness trace unchanged (595 lines).

### 4.113 [T4d-3a] A pessimistic transaction's async prewrite of one key: the certificates (2026-10-31)

Port code unchanged. `couple.rs`:

- `prewrite_pess_async_label(k, t, min, fb)` (`PrewritePessimisticAsync{t, k, min}`, the evidence `fallen_back`),
  `lock_record_pess_async_ok` (the async record of a pessimistic transaction: the flag, a `for_update_ts` at or above
  the start, the minimum above the start).
- `lemma_conversion_async_cert`: the transaction's own pessimistic lock overwritten by its async record. Its guard:
  the minimum above the start, at least the floor (the pessimistic lock's minimum, the Couple's), above the reads the
  store served at a data key unless the transaction fell back, and **above the lock's `for_update_ts`** — a premise:
  TiKV computes the minimum from the request's `for_update_ts`. Finding T-4 (findings.md): the TiKV side witnessed, the
  premise kept by stock TiDB on the paths tried.
- `lemma_amend_async_cert`: no lock, every version below the start: `AcquirePessimistic{t, k, t}` then
  `PrewritePessimisticAsync` (the conflict point the start, below the minimum).
- `no_protected_rb_from(v, kb, m)`: no protected rollback on the key at or above `m` — what an unmarked async record
  needs (`lock_marks_ok`); a premise of the conversion (TiKV's writers of protected rollbacks push `max_ts` first, and the
  minimum is above `max_ts`: not a defect), automatic for the amend. `lemma_view_ok_async_record`.
- `lemma_prewrite_pess_async_keeps_facts`; `lemma_couple_pess_record` generalized to an async record (its minimum set).
Verification: the module 39/0.

### 4.114 [T4d-3b] A pessimistic transaction's async prewrite chain as segments (2026-10-31)

Port code unchanged but one visibility line: `storage/txn/mod.rs` re-exports `lock_batch_ap`, `pess_rec_2pc`, `pess_min`,
`lock_idx`, `amend_facts` for the surface ([port, T4d-3b, T9-vis], as T4c-H3g's). A new surface module,
`surface/pess_async.rs`, in the shape of `segments.rs`'s async chain:

- `batch_layout`: what a pessimistic record's batch appends (a long value, then the lock); one set of view, commute,
  "alone" and frame lemmas for both records (`lemma_p_layout`, `lemma_ap_layout`).
- `lemma_pa_rec` (a two-phase record: the conversion, with `PushMin` on a pushed primary, or the amend) and
  `lemma_pa_async_rec` (an async record: `PrewritePessimisticAsync`, after the amend's `AcquirePessimistic` over a free
  key), each at a running log and view that agree with the snapshot at the key (`pa_key_ok`).
- `pa_log` (the fallback step's two-phase record at the base, so that the async records before it carry `fallen_back`;
  then a segment per record), `pa_pre` (the run's state, the chain, `pp_premises`, the transaction not one-phase, the
  fallback's record, **the client contract P-3**, the manager's protected-rollback and read facts), `pa_chain_inv`, and
  `lemma_pa_segments` by induction over the steps (`lemma_pa_base`, `lemma_pa_step_async`, `_classic`, `_none`,
  `_cross`). The fallback's witness excludes the pessimistic mark (`pa_fb_witness`: the spec's `fallen_back` does).
- `segments.rs`: `lemma_async_framed_mono/step/base/refl` and `lemma_secs_for_some` made public (reused).
Verification: the module 19/0; the two module groups 627/0 and 890/0; the audit surface matches its index (852 items);
the harness trace unchanged (595 lines).

### 4.115 [T4d-3c] The pessimistic async chain composed with the run (2026-10-31)

Port code unchanged. In `surface/pess_async.rs`:

- The record lemmas also certify the log after a two-step record's first segment (`pa_rec_mid`, `pa_async_mid`: the
  amend's `AcquirePessimistic`, the conversion's `PrewritePessimistic` before a push), carried by the induction
  (`pa_mids`); the schedule `pa_sched` (this store once per segment).
- `lemma_ev_prewrite_pess_async`: a fallen-back transaction's witness at this store is the spec's `fallen_back` at the
  composed state (through `lemma_home_state`: the key's lock, minimum and pessimistic mark are this store's).
- `lemma_pa_rec_composed` (a two-phase record's segments: `PrewritePessimistic` with no evidence, `PushMin` and
  `AcquirePessimistic` with the transaction begun) and `lemma_pa_log_composed` (the chain: the base, then each step;
  an amend's witness carried across its `AcquirePessimistic` of another key).
- Placement: the composition lemmas live in `pess_async.rs`, not `compose_bridge.rs`. Referencing this module from the
  bridge grew the bridge module's solver context with this module's definitions, and `lemma_run_wf_cp` (unchanged,
  brittle) failed there twice; the bridge is as committed.
Verification: the module 23/0; the two module groups 627/0 and 894/0; the audit surface matches its index (852 items);
the harness trace unchanged (595 lines).

### 4.116 [T4d-4a] A pessimistic async prewrite runs on the store (2026-10-31)

Port code unchanged. The sequential driver and a host contract:

- `Engine::rb_fenced(g)` (host-trait method 33; host-contract.md): a published async lock's minimum is above every
  protected rollback at its key (TiKV's writers of protected rollbacks push `max_ts` first). The user's decision
  (2026-10-31): a host contract for now, as `Engine::fenced`; the harness's engine assumes it.
- `lemma_pa_written_lock` (`pess_async.rs`): an async record written at a step is the lock its key guard published
  (`guards_of`), with the step's minimum; a lock met at the key is the transaction's own.
- `drive_prewrite_pess_async` (`drivers.rs`): `drive_prewrite_async`'s run for a pessimistic request — the
  certificate's pessimistic async chain; a fallback ends the run before the write; otherwise `pa_pre` from the request
  (`pp_premises` through the permutation, the transaction not one-phase, **P-3 as the driver's client contract**), the
  manager's facts through the guards (`fenced`, `rb_fenced`), then `lemma_pa_segments` and `lemma_pa_log_composed`
  before the write. The two-phase driver `drive_prewrite_pess` is unchanged.
- Harness scenario AR: t=11000 holds pessimistic locks on pr1 (primary) and pr2; its async prewrite of pr1, pr2, pr3
  converts the two and amends pr3: three async-commit records at `for_update_ts` 11000 with the minimum 11001, the
  primary listing two secondaries; the commit at 11001 and a read of pr1 above it.
Verification: pess_async 24/0, drivers 36/0; the two module groups 627/0 and 896/0; the audit surface matches its index
(855 items, 61 entry points, 33 host-trait methods); the trusted manifest unchanged (327 items); the harness trace 603
lines (the first 595 unchanged, AR added).

### 4.117 [T4d-4b] A pessimistic async prewrite as an effect in the hosts (2026-10-31)

Port code unchanged. Both hosts' effects (the sequential `run_effect`, the concurrent `CHost::effect`) admit a pessimistic
transaction's async-commit request:

- `pp_ready` (`ready.rs`): the clause "no secondaries" replaced by "an async request is not a one-phase transaction's"
  (the client contract, as `prewrite_static`'s).
- `pp_p3` (`ready.rs`): the client contract P-3 at the request's snapshot, a new arm of `cmd_view_ok` (the hosts'
  premise at the snapshot, host-contract.md §3.y); `exec_ok` carries it to the effect.
- `async_prewrite` (`ready.rs`): a pessimistic request with secondaries joins the effects whose new minima are their own
  transaction's (`mins_frame`'s exception); the readiness proofs that read it are unchanged.
- Two T9-premises (`pess_async.rs`, trusted manifest 327 -> 329; host-contract.md §3.u): `premise_pess_fallback_wrote`
  (the fallback step wrote its two-phase record, as `premise_fallback_wrote`) and `premise_pess_async_rb` (no protected
  rollback at or above the minimum of each async record the chain wrote, those before a fallback too: the command drops
  their key guards on the fallback, so `Engine::rb_fenced` does not reach them). The bundle `pp_async_premises` (with
  `guards_fenced` and `pp_p3`) is a new clause of `lemma_effect_certify` and `lemma_effect_certify_pp`.
- `lemma_pa_effect` (`pess_async.rs`, kept out of `effects.rs` for its module context): the certificate's chain re-based
  onto the effect's view (`lemma_pa_chain_stable_same`); P-3, the protected rollbacks and the fallback's record from the
  premises through the permutation; without a fallback the reads' fence off the key guards; `pa_pre`, the segments, the
  composition, the batch held (`lemma_pa_chain_held`); the frame as the optimistic async effect's, with
  `lemma_pa_chain_untouched` for a key whose step wrote nothing. `lemma_effect_certify_pp` branches to it on secondaries.
- Harness scenario AS: six pessimistic transactions' async prewrites through `CHost` on three workers, a read of each
  primary above its start from the main thread: all twelve records async with a minimum above the `for_update_ts`, and
  every read that returned no value below its primary's minimum (the trace is the same on six runs).
Verification: pess_async + ready 47/0, effects 9/0, scheduler 110/0; the two module groups 627/0 and 901/0, no trigger
notes; the audit surface matches its index (861 items, 61 entry points, 33 host-trait methods); the trusted manifest 329
items; the harness trace 604 lines (the first 603 unchanged, AS added).

### 4.118 [T4d-5a, T4d-5b] A pessimistic transaction's one-phase prewrite: the action and the command (2026-10-31)

Port code unchanged; the contracts admit a pessimistic transaction's one-phase request (`try_one_pc`), the hosts not yet
(`pp_ready` and `drive_prewrite_pess` ask `!try_one_pc` until T4d-5e).

- The action (T4d-5a, `actions/prewrite.rs`): `prewrite_gate`'s pessimistic arm admits `CommitKind::OnePc`; `write_lock`
  states the pessimistic one-phase lock — pending (`put_locks_for_1pc`) with the computed minimum above the request's
  `for_update_ts`, at the conversion's `for_update_ts`, flagged exactly when it converts the transaction's pessimistic lock
  (`lock_status.has_pessimistic_lock()`), its guard pushed with it published, the long value in the batch; or the
  fallback's two-phase record (`lock_batch_p`). New specs: `lock_shape_1pc_p`, `pending_1pc_p`, `prewrite_step_pess_1pc`
  (the step: a duplicate as `prewrite_step_pess`'s; otherwise the pending lock, the conversion's or the amend's); the
  two-phase pessimistic clause of `write_lock` now names `CommitKind::TwoPc`, the optimistic one-phase clause the
  optimistic kind.
- The command (T4d-5b, `commands/prewrite.rs`): `kind_ok`'s pessimistic arm admits `try_one_pc`; the loop's one-phase chain
  by the kind (`prewrite_step_1pc_k`, `prewrite_chain_1pc_k_to`; `lemma_chain_1pc_k_none` gives the optimistic
  `prewrite_chain_1pc_to` back), `prewrite_chain_1pc_pess` at the end; the pending locks well formed without the "no flag"
  clause (`pend_wf_p`; `pend_wf` for the optimistic kind). `handle_1pc_locks` verified for flagged locks too (the dead
  branch of 1PC-2 is live): each pending lock's commit record, a flagged lock's `Delete` right after it, released
  (`records_of_pending_p`, positions `pend_pos` / `rm_count`; `lemma_records_p_plain` gives `records_of_pending` without a
  flag); `fallback_1pc_locks` and `one_pc_commit` take `pend_wf_p`. The certificate (`prewriter_cert`): a pessimistic
  one-phase disjunct (the chain, the records with the deletions at the maximum, the reply's commit timestamp, the status,
  the guards; after a fallback the chain's last state); the optimistic one-phase disjunct names the optimistic kind, the
  pessimistic two-phase one `!try_one_pc`.
Verification: actions/prewrite 21/0, commands/prewrite 58/0 (`Prewriter::prewrite` and `handle_1pc_locks` re-run alone after
two fixes: a bound proved inside an `assert .. by` does not escape it; the loop's chain clause split into its conjuncts);
the two module groups 635/0 and 909/0, no trigger notes; the audit surface matches its index (872 items, 61 entry points, 33
host-trait methods); the trusted manifest unchanged (329 items); the harness trace unchanged (604 lines).

### 4.119 [T4d-5c] A pessimistic transaction's one-phase write: its history (2026-10-31)

Port code unchanged. A new module `surface/onepc_pess.rs` (`onepc.rs`'s, for the pessimistic kind):

- The pending locks' facts at the snapshot (`pend_entry_ok_p`): the record's shape, async once virtual
  (`lock_record_pess_async_ok(virt_lock(..))`); a flagged lock over the transaction's own pessimistic lock with the minimum
  above its `for_update_ts` (P-3), an unflagged one over a free key with every version below the start (the amend); no
  protected rollback at or above the minimum (the manager's fact).
- The prewrite segments over `onepc::virt_view` (the pending lock in async shape over the converted key's pessimistic lock
  or the free key): per pending key `pess_async::pa_async_log` — `PrewritePessimisticAsync`, after `AcquirePessimistic` for
  an amend — certified by `lemma_pa_virt_rec` (`lemma_pa_async_rec` for a given record: `lemma_conversion_async_cert` /
  `lemma_amend_async_cert`), folded (`lemma_onepc_p_prewrites`) and composed (`lemma_onepc_p_prewrites_composed`, the amend's
  first segment through `lemma_onepc_p_mid`); the frame `lemma_pinv_others_step` in its own context.
- The decision (`onepc::lemma_onepc_decide`'s through `lemma_decide_composed`) and the commits (`lemma_onepc_p_cstep`:
  `onepc_cpre` with the pessimistic facts and "no version at `c` on a pending key"), composed (`lemma_onepc_p_composed`,
  the end frame `onepc_end_frame`). The primary: not aborted, committed or decided — its pessimistic lock (the Couple) or a
  free key with every version below the start.
- From the command's chain (`lemma_onepc_p_chain_to`, `_chain_max`, `_chain`, `_write`): the pending locks with their facts
  (`onepc_p_chain_pre`: `prewrite_chain_1pc_pess`, `pp_premises`, the one-phase client contracts, P-3 at the snapshot, the
  manager's fact at each reported minimum); the view the batch leaves — the long values, the records, the converted keys'
  `Delete`s — is the one the virtual history ends at (`lemma_records_view_p` over `recs_layout_p`, `lemma_onepc_p_view`).
  "No version at `c`": an amended key's versions are below the start; a converted key's installed ones at or below its
  lock's conflict point (`run_wf`'s lock order, the Couple's `cp`), below the minimum; a rollback record at `c` is
  excluded by the premise of `lemma_onepc_p_write` (candidate P-4, pessimistic.md §5.7: TiKV writes the record unchecked).
- Visibility only: `onepc::lemma_cinv_others_step`, `commands::prewrite::{lemma_rm_count_prefix, lemma_pend_pos_below}` made
  `pub`; `storage::txn` re-exports `prewrite_step_pess_1pc`, `pending_1pc_p`, `lock_shape_1pc_p` ([T9-vis]).
Verification: onepc_pess 22/0 (`lemma_records_view_p` and `lemma_onepc_p_chain` split for the rlimit: the view step, the
frame of one record, the layout without the records' contents, the view equality); the two module groups 657/0 (with
`onepc_pess`) and 909/0, no trigger notes; the audit surface, the trusted manifest (329) and the harness trace (604 lines)
unchanged.
Nothing calls `lemma_onepc_p_write` yet (T4d-5e, after the fallback's history T4d-5d).

### 4.120 [T4d-5d] A pessimistic transaction's one-phase write that fell back: its history (2026-10-31)

Port code unchanged. A new module `surface/onepc_pfb.rs` (`onepc_fb.rs`'s, for the pessimistic kind):

- The batch's facts from the command's chain (`lemma_pfb_base`, `lemma_pfb_chain_to`; `pfb_chain_pre`: the chain's premises and
  the Couple at the snapshot): long values and lock records on distinct keys of the request (`pfb_batch_ok`), each record a
  two-phase pessimistic one (`pfb_lock_ok`: over the transaction's pessimistic lock or a free key with every version below the
  start; a raised one — a secondary's above the initial floor, a pending lock's — above the lock's `for_update_ts` with no
  protected rollback at or above its minimum); the fallback step's record and the later steps' (`lemma_pfb_rec_ok`: at the
  initial floor at a secondary, the Couple's bound on a secondary's pessimistic lock) and the pending locks' records
  (`classic_of_pending`); every key covered by a record or the transaction's own prewrite lock (`pfb_covered`).
- The history: the primary first (`lemma_pfb_prim`): the conversion's `PrewritePessimistic` (and `PushMin` above the floor,
  `lemma_pa_rec_lk`), or the amend's `AcquirePessimistic` and `PrewritePessimistic` at the initial floor and `PushMin`
  (`lemma_push_segment`), or the transaction's own two-phase lock already there; then each other record
  (`lemma_pfb_fstep_skip` / `_seg`): a two-phase record (`lemma_pa_rec_lk`, `pa_rec_log`), or a raised one as
  `PrewritePessimisticAsync` with `fallen_back` on its async twin (`lemma_pa_virt_rec_fb`, the amend's `AcquirePessimistic`
  first) and swapped in (`lemma_raised_swap_p`, the Couple reads a raised record as its twin), witnessed by the primary held
  without a minimum and without the pessimistic mark (`prim_held_p`); the projection's frame in its own context
  (`lemma_pfb_frame_step`).
- The composition (`lemma_pfb_prim_composed`, `lemma_pfb_fold_composed`) and the write (`lemma_onepc_pfb_write`): the batch's
  view is the history's end; no fence and no `!cancelled` (a fallback decides nothing), `onepc_fb_wrote` as for the optimistic
  fallback.
Verification: onepc_pfb 18/0 (`lemma_pfb_fstep` split in two and its frame moved out: the step was flaky as one function,
each conjunct proved alone); the two module groups 675/0 (with `onepc_pfb`) and 909/0, no trigger notes; the audit surface,
the trusted manifest (329) and the harness trace (604 lines) unchanged. Nothing calls `lemma_onepc_pfb_write` yet (T4d-5e).

### 4.121 [T4d-5e] A pessimistic transaction's one-phase prewrite in the hosts (2026-10-31)

Port code unchanged. Both hosts' effects admit a pessimistic transaction's one-phase request:

- `ready.rs`: `pp_ready` carries the one-phase client contracts instead of `!try_one_pc` (a one-phase transaction's request,
  the whole transaction, no `CheckNotExists`: `prewrite_static_1pc`'s); `cmd_stable` adds "not cancelled" for it (the hosts'
  events leave `cancelled`, `env_grows`); `async_prewrite`, `onepc_prewrite`, `eff_ex_at` / `eff_ex_start` cover it as they
  cover the optimistic one-phase prewrite (its minima its own, its decision, its commit timestamp unnamed).
- `surface/onepc_pess_host.rs` (`onepc_host.rs`'s): the chain at the effect's view (`lemma_prewrite_chain_1pc_pess_stable_same`),
  its batch held (`lemma_prewrite_chain_1pc_pess_held`; the records and deletions, `lemma_records_held_p`); three T9-premises
  (trusted manifest 329 -> 332, host-contract.md §3.u): the fallback's record (`premise_pess_1pc_fallback_wrote`), the
  manager's fact at each reported minimum (`premise_pess_1pc_rb`), no rollback record at the commit timestamp on a converted
  key (`premise_pess_1pc_fresh`, candidate P-4); and the effect `lemma_pp1_effect` (`lemma_effect_certify_1pc`'s): the
  certificate's chain re-based onto the effect's view, P-3 from `pp_p3`, the premises through the permutation
  (`lemma_pp1_perm` for the one-phase contracts), then `lemma_onepc_p_write` (the fence off the key guards) or
  `lemma_onepc_pfb_write`, and the frames. `lemma_effect_certify_pp` branches to it on `try_one_pc`; `lemma_effect_certify`
  and both hosts' effects carry and call the premises (`pp1_premises`).
- The sequential driver `drive_prewrite_pess` keeps `!try_one_pc`: the one-phase request runs through the hosts' effects.
- [T4d-6] Harness scenario AT: six pessimistic transactions' one-phase prewrites through `CHost` on three workers; the three
  even ones commit by the store's decision (each converted lock deleted, one commit record above the `for_update_ts`), the
  three odd ones, given a `max_commit_ts` below their minimum, fall back to two-phase records at the conversion's
  `for_update_ts` (the trace is the same on six runs).
Verification: onepc_pess_host + ready 24/0, effects + pess_async + drivers 74/0, scheduler + sched_store 123/0; the two module
groups 681/0 (with `onepc_pess_host`) and 909/0, no trigger notes; the audit surface matches its index (879 items, 61 entry
points, 33 host-trait methods); the trusted manifest 332 items; the harness trace 605 lines (the first 604 unchanged, AT
added).

### 4.122 [F-WR] The fallback-wrote premises discharged (2026-10-31)

Port code unchanged: contracts only (named results and `ensures` clauses). The four T9-premises that a step reporting
`CommitTsTooLarge` wrote its record, and that no step after a one-phase fallback reports it (host-contract.md §3.u), were
trusted because the `prewrite` action's early error paths left their error kinds open. Now:

- `storage/mvcc/mod.rs`: `ordinary_err(e)` (neither `NotInShrinkMode` nor `CommitTsTooLarge`); the three admitted
  conversion facts (`axiom_error_from_kv` / `_codec` / `_txn_types`) state it instead of `not_shrink`.
- The reader's thirteen error clauses, `check_data_constraint` and `next_last_change_info` state `ordinary_err`.
- `actions/prewrite.rs`: the trusted helpers `update_max_ts_prewrite`, `box_error`, `other_error`, `lock_info`,
  `write_conflict_error` ensure it of their error (each body builds one fixed kind); the verified `from_mutation`,
  `check_lock`, `check_for_newer_version`, `amend_pessimistic_lock` prove it (`amend_pessimistic_lock` now requires the
  gate's `assertion_level == Off`, so its closing `check_assertion` passes). The four step specs (`prewrite_step`,
  `prewrite_step_1pc`, `prewrite_step_pess`, `prewrite_step_pess_1pc`) read in their `Err` clause
  `(new == old && !too_large(r)) || (too_large(r) && <the record written>)`.
- The premises become proof functions of the same statements, proved from the chains:
  `lemma_fallback_wrote`, `lemma_1pc_fallback_wrote` (`surface/effects.rs`), `lemma_pess_fallback_wrote`
  (`surface/pess_async.rs`), `lemma_pess_1pc_fallback_wrote` (`surface/onepc_pess_host.rs`); their callers (both hosts'
  effects, `drivers.rs`, `scheduler.rs`) renamed. Trusted manifest 332 -> 328.
Verification: `actions::prewrite` 21/0; `effects` + `pess_async` + `onepc_pess_host` 48/0; the 75 TiKV modules in two groups,
737/0 (storage, shims, txn_types) and 497/0 (surface), no trigger notes; the audit surface regenerated (879 -> 871 items: the
four premises and the five statements only they carried leave it, `ordinary_err` joins); the trusted manifest 328 items.

### 4.123 [HB-1, HB-2] `TxnHeartBeat` seeded, wired and verified against its certificate (2026-10-31)

[HB-1] Seeded by `scripts/port_seed_tikv.py` (the file mapped; `txn_heart_beat` out of `EXCLUDED_COMMANDS`):
`storage/txn/commands/txn_heart_beat.rs` (420 lines, 12 mechanical rewrites: 4 crate-root re-anchors, 3 `txn_types`, 2
`tikv_util`, one each of `concurrency_manager` and `kvproto`, the tests module cfg-gated). Wiring in
`storage/txn/commands/mod.rs` (frozen, hand-wired, each line tagged [HB-1]): the module declaration, the re-export, the
`Command` variant, its arms in `command_ext`, `command_ext_mut`, `process_write` and `approximate_heap_size`.
`surface/effects.rs`: `run_effect_exec` takes the kind as unreachable (`cmd_gate` is false of it until the hosts admit it).

[HB-2] The command in `verus!`: `hb_gate` (`gate.md` G13: an encoded key, a TSO start, the advised TTL below `TTL_BOUND`,
room for the rewritten lock, `hb_cost`); the certificate: the transaction holds a lock at the primary, the batch is
`hb_batch` (the lock rewritten at the advised TTL when that is larger, `hb_lock`; nothing otherwise), the reply that lock
uncommitted, no status learnt, no lock acquired. Port changes: `reader.load_lock` → `reader.reader.load_lock`
(`[port, HB-2, T9-call]`, the `Deref` coercion made explicit, as the other commands); the result bound to `wr` before
`Ok(..)` (`[port, HB-2, T3]`); proof blocks. The pipelined branch (raise a `generation > 0` lock's minimum) is kept
verbatim and dead under `view_ok`; the shared-lock arm is dead (`load_lock_result`). 419 → 504 lines, 96.7% verbatim.
Verification: `commands::txn_heart_beat` 1/0, no trigger notes.

`scripts/port_diff_tikv.sh`'s map gains the seeded files it had missed since T3b-3 and T4b, and this one:
`commands/check_secondary_locks.rs` 91.5 %, `commands/acquire_pessimistic_lock.rs` 88.2 %, `commands/pessimistic_rollback.rs`
95.6 %, `commands/pessimistic_rollback_read_phase.rs` 97.0 %, `commands/txn_heart_beat.rs` 96.7 %,
`actions/acquire_pessimistic_lock.rs` 98.2 %. diff-1 total: 40,884 upstream lines, **94.8 % verbatim** (35,997 lines and
94.7 % over the old map). `scheduler.rs` and `task.rs` stay outside the table (item subsets, §4.42).

### 4.124 [HB-3, HB-4, HB-5] The heartbeat on the store and in both hosts (2026-11-01)

Port code unchanged. `surface/heartbeat.rs` (new): `lemma_hb_couple` (the TTL-only rewrite keeps the Couple with the same
projection and `view_ok`), `lemma_hb_marks`, `lemma_hb_write` (the stutter: `store_inv` at the view after the batch, the
batch held), `hb_ready`, `hb_view_ok`, `drive_heartbeat` (the sequential host). `surface/ready.rs`: the kind in `cmd_ready`,
`cmd_stable` (`hb_ready`, static), `cmd_keys` (the primary, `gen_lock!(primary_key)`), `cmd_view_ok` (`hb_view_ok`, the byte
bound: under the concurrent host the premise `cmd_view_ok` already assumes), `cmd_has_txn`. `surface/effects.rs`:
`cmd_gate` (`hb_gate`), `effect_cert` (the command's certificate), `run_effect_exec` (now `process_write`), and
`lemma_effect_certify`'s arm (`lemma_hb_write`; the history and schedule returned unchanged). Harness scenario AU: through
`drive_heartbeat`, a larger TTL rewrites an optimistic lock (5000), a smaller one leaves it, a heartbeat of a transaction
holding no lock fails with nothing written, a pessimistic lock's TTL is raised (20000); through `CHost` on three workers, six
heartbeats (TTL 9000) with six other transactions' commits in flight: all six locks at 9000, all six commits applied. The
trace 621 lines (the first 605 unchanged), the same on four runs. Verification: `surface::heartbeat` 4/0; `ready` +
`effects` + `heartbeat` 33/0; `scheduler` + `sched_store` + `drivers` 159/0; the 77 TiKV modules 738/0 + 501/0, no
trigger notes; the trusted manifest 328 (no item added).

The audit index (`audit_surface.py`, case `tikv`): its entry list had missed the commands admitted since T3b-3 / T4b
(`check_secondary_locks`, `acquire_pessimistic_lock`, `pessimistic_rollback`); they join with `txn_heart_beat` and
`surface/heartbeat.rs` (its driver). Regenerated: 871 -> 923 items, 61 -> 74 entry points (most of the growth is the
earlier commands' gates, certificates and chains, until now outside the index).

### 4.125 [RP] `CheckTxnStatus` with `resolving_pessimistic_lock` admitted (2026-11-01)

Port code unchanged. `surface/abort.rs`: `check_outcome` takes the flag (`resolving`) and hands it to
`missing_lock_outcome` (it passed `false`); the eight functions that carry `rollback_if_not_exist` alongside it
(`lemma_check_is_rollback`, `lemma_check_segments`, `lemma_check_batch_view`, `lemma_check_outcome_stable_same`,
`lemma_check_outcome_untouched`, `lemma_check_outcome_held`, `compose_bridge::lemma_check_log_composed`) take it too, and
their callers (the command's certificate, `effect_cert`, `lemma_effect_certify`, `drive_check`) pass the request's
`resolving_pessimistic_lock`. The exclusion `!resolving_pessimistic_lock` leaves `check_gate` (`gate.md` G9),
`check_ready_log` and `check_static`. No proof body changed: the expired pessimistic primary's unlock is
`ck_pess_unlock`'s stage, the missing lock's do-nothing no stage at all. Harness scenario AV: a live pessimistic primary
left, the expired one unlocked with no record, a missing one left alone (the control without the flag writes the
protected rollback record at 11710); six resolving checks through `CHost` on three workers: the three expired primaries
unlocked with no record, the three live ones kept. The trace 636 lines (the first 621 unchanged), the same on four runs.
Verification: `commands::check_txn_status` + `abort` + `compose_bridge` + `ready` 175/0; `effects` + `drivers` +
`scheduler` 157/0; the 77 TiKV modules 738/0 + 501/0, no trigger notes; the audit index unchanged (923 items); the
trusted manifest 328.

### 4.126 [CS-1, CS-2] The paper's three predicates named in the code (2026-11-01)

Port code unchanged; no proof body changed. [CS-1] `surface/store.rs`: `log_refines` (`log_inv && fully_closed`) and
`state_match` (`view_ok && couple`); `store_inv` restated as `log_refines && state_match && store_facts` (the 77 modules
738/0 + 501/0 with this alone: the extra definition layer costs no proof). [CS-2] IOMatch: `ready.rs` `io_in` (a
request's evidence, per kind) with `lemma_io_in_of_stable`; `store.rs` `read_out` (a read's value against its `ReadKey`
record's view) and `status_out` (the `ObserveStatus` record); the read contracts (`drive_read`, `drive_read_after_effect`,
`CHost::read_get`) and `Engine::observe`'s postcondition restated with them. coupling.md §4.38 maps the paper's names to
the code. Verification: the 77 modules 738/0 + 502/0 (`lemma_io_in_of_stable` the one added), no trigger notes; the
audit index regenerated (923 -> 927 items: `state_match`, `log_refines`, `read_out`, `status_out` join; the read drivers'
and `Engine::observe`'s rows name them); manifest 328.

### 4.127 [CS-3a, CS-3b, CS-3c (reads)] IOMatch's output half on the hosts' reply path: the record and the reads (2026-11-01)

Port code unchanged. [CS-3a] `surface/store.rs`: `Reply` (a status reply — the transaction, its commit timestamp — or a
point read's — the key, the timestamp, the view its snapshot read — each with the history's length `at` when it left),
`reply_matched` (the `ObserveStatus` / `ReadKey` segment closing at `at`; a status reply's commit authorized there), `io_out`
(every reply matched), `lemma_io_out_extends` (the history only grows: the records stay), `lemma_io_out_push`.
`Engine::observe` (a host-trait method) becomes ghost-conditional, as `decide_async` is: at the transaction's primary's
home store it appends `ObserveStatus{t}`, elsewhere nothing (a host replies to every commit alike; the precondition
`primary_home == id` dropped). [CS-3b] `CHost`: a ghost authority of the replies sent (`SchedGhost::outs`, its half in the
engine's cell, `ECell::out_half`; `SchedK::out_id`, `EPred::out_id`); `SchedGhost::wf` gains `io_out(store.log, outs)`; the
four store-authority updates (`ghost_ctx_effect`, `ghost_store_env`, `ghost_store_other`, `ghost_store_decide`) keep it, the
two that move the history now requiring that it only grows (`extends`: the effect's `effect_ok`, the decision's and the
read's segments); `ghost_store_reply` appends a matched reply. [CS-3c, reads] `CHost::read_snap` records the read's reply
with its `ReadKey` segment when the view admits the read (the value `read_get` returns off that snapshot is `read_out`'s).
Verification: the 77 modules 739/0 + 504/0, no trigger notes; harness PASS 636 (unchanged: the changes are ghost); the
audit index's `Engine::observe` row restated; manifest 328. Next: the commit's status reply (CS-3c, commits).

### 4.128 [CS-3c, commits] The commit's status reply in the concurrent host (2026-11-01)

Port code unchanged. The obligation: a commit's success reply at its transaction's primary's store comes with the commit
there at the request's timestamp. `surface/couple.rs`: `store_facts` is now `store_facts_g` (the spec invariant's facts,
what `lemma_store_facts` derives) and `prim_lock_live` (a transaction holding its primary's lock is not aborted — kept by the
store: the lock-taking actions' local guards check it at the primary, the abort unlocks it; not a spec invariant, the spec
letting an aborted transaction lock its primary again past a collapsed rollback, findings.md T-3's second variant); no proof
changed for it. `surface/compose_bridge.rs`: `run_wf_reply` / `lemma_run_wf_reply` (the spec's `pess_wf` and `wf` at the
primary's store: a ticketed, unaborted transaction holds no pessimistic lock on its keys; an installed primary record is a
commit). `surface/replies.rs` (new): `lemma_commit_reply` — after a commit's effect at the primary's store, the transaction is
committed there at the request's timestamp (the request's evidence authorized it already, or the request is the primary
alone and its record is in the view after the batch; the pessimistic arm of TiKV's commit — remove the lock, commit nothing,
return success — excluded by `prim_lock_live` and `pess_wf`); `lemma_commit_observe` — the `ObserveStatus` segment keeps the
store's run, moves the commit authority alone, and matches the reply. `CHost::effect`: for a commit naming keys, `observe`
under the engine's lock after the write; at the primary's store the store value follows (`ghost_store_decide`) and the
status reply joins the replies sent (`ghost_store_reply`). Verification: the 78 modules 739/0 + 507/0, no trigger notes;
harness PASS 636; the audit index regenerated (`store_facts_g`, `prim_lock_live` join the coupling category); manifest 328.
Next: the sequential host (`Host`).

### 4.129 [CS-3d] The commit's status reply in the sequential host; CS-3 complete (2026-11-01)

Port code unchanged. `surface/effects.rs`: `run_effect` gains the commit-reply postcondition (a commit naming keys at its
transaction's primary's store: committed there at the request's timestamp, `lemma_commit_reply`). `surface/replies.rs`:
`lemma_ready_observe` (a live command's readiness survives the `ObserveStatus` of a committed transaction — the projection
gains a commit authority and nothing else; `lemma_stable_decide` for the evidence, the freshness fields unchanged);
`lemma_commit_observe` states the exact frame (the replay after it is the one before, but for `commit_auth`). `Host`: a ghost
field `outs` (the replies sent), `host_inv` gains `io_out(e.log(), outs)`; `Host::effect` keeps it across the write
(`lemma_io_out_extends`) and, for a commit naming keys, calls `observe` before the reply leaves (`on_write_finished`): at the
primary's store the status reply joins `outs` and the other live commands stay ready (`lemma_ready_observe`);
`lemma_effect_done` takes the clause, `lemma_gone_live` the field's frame. Harness: the sequential host's four commits now
append `ObserveStatus` (four `observe` lines; trace 640, the rest unchanged, the same on four runs). Verification: scheduler +
effects + replies 124/0; the 78 modules 739/0 + 508/0, no trigger notes; the audit index unchanged (929 items); manifest 328.

### 4.130 [PL-6a] `AcquirePessimisticLockResumed` seeded and wired (2026-11-02)

Seeded by `scripts/port_seed_tikv.py` (the file mapped; `acquire_pessimistic_lock_resumed` out of `EXCLUDED_COMMANDS`):
`storage/txn/commands/acquire_pessimistic_lock_resumed.rs` (474 lines, 9 mechanical rewrites: 4 re-anchors in the body —
`kvproto`, `txn_types`, the storage root, `tikv_util` — and 5 in the tests module). Wiring in `storage/txn/commands/mod.rs`
(frozen, hand-wired, each line tagged [PL-6]): the module declaration, the re-export, the `Command` variant, its arms in
`command_ext`, `command_ext_mut`, `process_write` and `approximate_heap_size`. Shims: `lock_manager/lock_waiting_queue.rs`'s
`LockWaitEntry` gains upstream's fields (the command is built from them, `from_lock_wait_entries`) and the one type of the
`sync_wrapper` crate it names (`SyncWrapper`, a stand-in); `lock_manager/lock_wait_context.rs` gains upstream's `new_dummy`
(`#[cfg(test)]` there) for the harness. `scripts/port_diff_tikv.sh`'s map gains the file.

### 4.131 [PL-6b] The resumed acquire verified against its certificate (2026-11-02)

The item (`ResumedPessimisticLockItem`) is declared to the verifier; `surface/host_types.rs` makes what it carries visible:
`PessimisticLockParameters` and `LockWaitToken` transparent, `LockWaitContextSharedState` opaque (the item's opaque
declaration of PL-6a gone), and `Option::replace` specified (`assume_specification`: the old value returned, the new one
in place; vstd specifies `take` only). The command in `verus!`: `res_gate` (the widened view; each item's key encoded and
its `for_update_ts` at or above its start; the keys distinct across the items, the queues' contract, `host-contract.md`
§3); the certificate `res_chain`: the acquire's chain with the request read per item (`res_at`: `acquire_step` at the
snapshot's view with the item's start, primary, TTL, `for_update_ts` and minimum, conflicts allowed), the batch the
transactions' buffers concatenated in order (`buffered`; `lemma_step_behind`: a step is the same behind a prefix of the
batch), the reply a lock result, no status learnt. Port changes, each tagged `[port, PL-6b, ..]`: the loop's iterator named
for its invariant (`for item in it: ..`); `txn`'s type written (upstream's came from the closure's annotation); [T3]
`txn.as_ref().is_none_or(|t| ..)` as a `match` (a closure's result is opaque); [T3] `let txn = txn.as_mut().unwrap();
let reader = reader.as_mut().unwrap();` as moves out of the options, put back after the key; [T3] the action's result
bound before the `match`; [T9-call] `Vec::extend` forwarded (`extend_vec`), `snapshot.clone()` as `snapshot_clone`
(C3, shared with the prewrite), `OldValues::default()` as the acquire's `old_values_default`; [T9-call] the three error
arms' bodies forwarded whole (`waiting_arm`; `shrink_arm`, dead under the gate: the action's error is never
`NotInShrinkMode`; `failed_arm`), as the acquire's; [T9-vis] `snapshot_clone` and `old_values_default` made `pub(super)`.
474 → 645 lines, 88.8 % verbatim (the acquire's: 88.2 %). Verification: the module 3/0, no trigger notes.

### 4.132 [PL-6c] The resumed acquire on the store and in both hosts (2026-11-02)

Port code unchanged. `surface/resumed.rs` (new): `item_static` (the acquire's `acq_static` read per item), `res_static`
(every item's, the keys distinct), `res_begun`; `res_log` (an `AcquirePessimistic` segment per lock written, at the item's
transaction and the lock's `for_update_ts`); `lemma_res_segments`, `lemma_res_log_composed`, `lemma_res_chain_held`,
`lemma_res_chain_stable_same` (the acquire's `lemma_acq_*` with the request read per item; the per-key certificate
`lemma_acquire_cert` unchanged); `lemma_effect_certify_res` (the effect: chain re-read at the effect's view, folded,
composed, held, framed). The command's arms: `cmd_gate`, `effect_cert`, `run_effect_exec` (the unreachable arm of PL-6a
replaced by the call), `lemma_effect_certify` (`effects.rs`); `cmd_ready` and `cmd_stable` (`res_static` and
`res_begun`), `cmd_keys` (the items' keys: `gen_lock!(items: multiple(|x| &x.key))`), `cmd_has_txn` (any item's
transaction), `io_in` (`res_begun`), `lemma_ready_of_stable` (`ready.rs`); `lemma_stable_env_grows`
(`sched_store.rs`); `lemma_cmd_gate` (the gate from the items' static premises); `CHost::effect` derives its readiness
from the stable part, as the acquire's (`scheduler.rs`); `run_effect`'s and `lemma_effect_certify`'s premise "an acquire
is ready" covers it. Harness scenario AY (lock waiting through the concurrent host): a holder locks two keys and commits;
two waiters begun before that commit are woken together into one resumed acquire with an item of each transaction, and
fair locking takes both locks at the holder's commit timestamp (`LockedWithConflict`: `fut=12205`); both then prewrite and
commit (trace 643, the same on three runs). Verification: the 80 TiKV modules 701/0 + 922/0, no trigger notes; the audit
index regenerated (945 items: the forwarded arms and `extend_vec` join the trusted category); manifest 333 (+ the shared
state's opaque type, `Option::replace`, `extend_vec` and the three arms; − the item's opaque type of PL-6a).

### 4.133 [PL-7] Pipelined pessimistic locks in the concurrent host (2026-11-02)

`storage/txn/scheduler.rs`, each change tagged `[port, PL-7, ..]`. `CHost::effect` follows upstream's `process_write` and
`handle_async_write` for a pipelined command: `pipelined` as upstream computes it (`can_be_pipelined()` and the dynamic
switch `pipelined_pessimistic_lock`, forwarded: `pipelined_for`, T9-call); [T3] the async write's event loop as its two
stages in order — the proposal's reply (`ResponsePolicy::OnProposed` and pipelined: `take_task_cb`, `early_response`, the
result taken out of `final_pr`), then the finish (`on_write_finished` with `final_pr`, the write's result and `pipelined`);
the engine's write being one step, the reply goes out after it under the latches, which is upstream's order with respect
to every other command (the latches are released at the finish). The proposal may be refused (the new host-trait method
`Engine::proposal_refused`, host-contract.md §1): nothing is written (`refused_c`: the token `Done` with the store
unchanged), the finish carries the error, and a pipelined command whose proposal was made has replied already.
`CTxnSchedulerInner::take_task_cb` is upstream's (`get_mut(&cid).unwrap().cb.take()` as remove / insert on the slot, T3).
`on_write_finished`'s branch for a callback already taken — upstream's `assert!(pipelined || async_apply_prewrite)`,
before an unreachable helper — is now reachable and its assertion a precondition the token meets
(`assert_cb_taken_early`). The ghost state: `Done(task, replied)` (coupling.md §4.40). The sequential `Host` stays
unpipelined. Harness scenario AZ (the switch on): an acquire replies at its proposal and its lock is written; one whose
proposal is refused after it was made replies "locked" with no lock written, and its transaction's pessimistic prewrite
amends the lock and prewrites; one refused before it was made replies the error (trace 650, the same on three runs). Verification: the 80 TiKV modules 705/0 + 926/0, no trigger notes; the
audit index regenerated (948 items; the host trait's 34th method `proposal_refused`); manifest 335.

### 4.134 [PL-9a] A ticketed commit's overlap freedom proved (2026-11-02)

Port code unchanged but for the proof block of `CHost::run_next` (`storage/txn/scheduler.rs`): its `assume` of the
snapshot premise narrows from `cmd_view_ok` to `view_premise` (`surface/ready.rs`), which leaves out a ticketed commit's
overlap freedom; `lemma_view_ok_of_premise` gives `cmd_view_ok` back. `cmd_view_ok` is split (`cmd_view_bounds`, the
resource bounds, beside `cmd_classic` and `cmd_overlap_free`; the same predicate). `lemma_commit_overlap_free`: a rollback
record at a key's commit timestamp is a spec rollback or a fence (the Couple) of a begun transaction (`run_wf`), and a TSO
ticket is never a begun transaction's start (`run_wf`) — so a commit at its ticket overwrites no rollback. Remaining of
the premise's commit arm: a commit at an async decision and the resolvers' commit arms (host-contract.md §3.w). Verification:
the 80 TiKV modules 705/0 + 928/0, no trigger notes; the audit index unchanged (948 items).

### 4.135 [PL-9(i)] The commit arms narrowed to the unprotected overwrite (2026-11-02)

Port code unchanged. `surface/ready.rs`: the commit arms of `cmd_overlap_free` (the client's commit, the lite resolve's
commit, the resolve's committed locks) read `commit_overlap_ok` — where the commit writes, a rollback at its timestamp
is a protected one over an async lock — instead of "no rollback at the timestamp"; `lemma_commit_overlap_ok_same`;
`lemma_commit_marked_from_view` (replacing `lemma_commit_fresh_from_view`, deleted): the committed keys hold no installed
record at the timestamp (the lock order) and a rollback there is marked on the lock (M2'; a commit record there would be
an installed version). `surface/segments.rs`: `commit_key_ok`; the commit fold `lemma_commit_segments_m` takes it and
carries `fresh_installed` (and the rollbacks unchanged), `lemma_commit_segments` keeps its classic-freshness interface as
a wrapper (the drivers' callers unchanged). `surface/compose_bridge.rs`: `lemma_commit_log_composed_m` likewise, with the
wrapper. `surface/abort.rs`: `rl_key_ok_of`, `lemma_rl_key_ok_of_fresh`; the resolve fold carries the commit-ready form.
`surface/effects.rs`: the commit and lite-resolve effects use the marked fold. Remaining assumed: an unprotected rollback
record at a commit's timestamp (host-contract.md §3.w). Verification: the 80 TiKV modules 705/0 + 932/0, no trigger
notes; harness PASS 650; the audit index regenerated (950 items; the root `lemma_commit_fresh_from_view` replaced by
`lemma_commit_marked_from_view` in `scripts/locality/audit_surface.py`).

### 4.136 [PL-8a] The in-memory pessimistic-lock table: the read side (2026-11-02)

The rely RL1 (the table holds nothing) replaced by the table's contract (host-contract.md §1). `storage/kv/mod.rs`: the
`Snapshot` trait gains `mem_keys` (the table's keys); `get_cf` / `get_cf_opt` read `raw_cf` (CF_LOCK without those keys:
the snapshot's `mvcc_view().lock` is the effective column, the table over CF_LOCK). `storage/kv/cursor.rs`: `cb_mem`
carried by the builder, a cursor walks `raw_cf`. `storage/mvcc/reader/reader.rs`: `load_in_memory_pessimistic_lock`'s
contract (still `external_body`, upstream's body): the effective lock at a table key, nothing elsewhere; `load_lock`
verified unchanged (the table first, then CF_LOCK, which agrees off the table). `storage/mvcc/reader/point_getter.rs`:
`pg_gate` gains `mem_ok` (the table holds pessimistic locks); `load_and_check_lock` reads CF_LOCK directly and misses a
table lock, which lets the read through anyway (a pessimistic lock never blocks a read). `surface/store.rs`: the
engine's snapshots ensure `mem_ok`. `surface/views.rs`: `raw_cf`, `mem_ok`. The harness's snapshot has no table yet
(`mem_keys` empty): the write side is PL-8b. Port code unchanged.

### 4.137 [PL-8b] The in-memory pessimistic-lock table: the write side (2026-11-02)

`storage/txn/scheduler.rs` (frozen; each change tagged `[port, PL-8, ..]`): `IN_MEMORY_PESSIMISTIC_LOCK` and
`PessimisticLockMode` carried verbatim, `pessimistic_lock_mode` carried onto the concurrent scheduler (upstream's body,
`self.inner.<field>` as `self.<field>`: the port's `CTxnSchedulerInner` carries the fields), the file's "Not carried"
header and `ITEM_SUBSETS` updated; `pipelined_for` now upstream's `can_be_pipelined() && pessimistic_lock_mode() ==
Pipelined` (PL-7 had read the pipelined switch alone; the same while the in-memory switch was off); `in_memory_for`
(upstream's check in `handle_non_persistent_write_result`, forwarded); `effect_mem_c` (`effect_c` through the engine's
`try_write_in_memory`, nothing changed when the table refuses); `CHost::effect` tries the table first for the acquire
kinds in `InMemory` mode, then the proposal and Raft. `surface/store.rs`: the host-trait method `try_write_in_memory`
(`write_held`'s contract when it takes the batch). `shims/pd_client.rs`: `FeatureGate::can_enable` (the cluster is v8.5:
every feature this gate is asked for is on). `shims/raftstore.rs`: `PeerPessimisticLocks::insert_entry` for the harness's
table. The verified side is unchanged: whichever way the batch goes, the effective view is the batch's (the T-5 row of
host-contract.md §1 is what TiKV's host breaks of that). Harness: the test double holds a table (its snapshot's
`txn_ext`, a direct CF_LOCK read skipping its keys; a CF_LOCK write through Raft drops the key's entry, as the contract
asks); scenario BA (an acquire into the table, a read passing it, a full table falling back to Raft, the prewrite
converting the locks and emptying the table; trace 657, the same on three runs). Verification (PL-8a and PL-8b): the 80 TiKV
modules 706/0 + 933/0, no trigger notes; audit index 958 items (36 host-trait methods: `Snapshot::mem_keys`,
`Engine::try_write_in_memory`); manifest 337.

### 4.138 [PL-8c] The in-memory table lost (2026-11-02)

Port code unchanged. `surface/mem_table.rs` (new): `table_ok` (the table's keys distinct, hosted, encoded, pessimistic
locks in the effective column), `lose_view` / `lost_view`, `lose_log` (a `PessimisticRollback` of each lost lock's
transaction at its key), `lemma_lose_segments` (each lost lock certified by `lemma_pess_rollback_cert` at the running
view), `lemma_lose_composed`, `lemma_lose_view`. `surface/store.rs`: the host-trait methods `mem_seq`, `table_facts` (the
contract) and `lose_mem_locks` (the T1 interface, as `write`). `surface/drivers.rs`: `drive_lose_mem_locks`. The
concurrent host does not model the loss (host-contract.md §1). Harness: the test double's loss (`lose_mem_locks`), the
helper `acquire_into_table`; scenario BB (two locks into the table, lost at a step-down, another transaction's commit at
one key; the owner's prewrite amends the other and is refused there: `LockMissingAmendFail`); trace 671, the same on three
runs. Verification: the 81 TiKV modules 712/0 + 934/0, no trigger notes; audit index 965 items (39
host-trait methods; the driver a new entry point); manifest 337.

### 4.139 [fix 2026-11-03] The error finish of an expired woken command handed to the pool (found by the TiKV perf fork)

Found by TiKV's own test `test_accumulate_many_expired_commands` on the B1 fork (`perf.md` §3.3): the port's concurrent
`try_to_wake_up` ran the error finish of a woken command whose deadline passed inline, where TiKV spawns it on the
pool "to avoid stack overflow when many queuing tasks fail successively". The T3 row of §4.20 listed the inline run as an
equivalent form, and §4.30 carried it to the concurrent scheduler ("as the sequential one"); it is not. Each expired waiter's finish releases its latches and wakes the next, so
a queue of them is one recursion `release_latches` → `try_to_wake_up` → `finish_with_err` → `release_latches` as deep
as the queue, and the test (65,536 expired commands behind one latch) overflows the stack. The proof does not see it:
the group carries `exec_allows_no_decreases_clause` (partial correctness, the "(proof)" row of §4.30) and stack depth
is not in Verus's model.

The fix, upstream's shape:

| tag | edit | why |
|---|---|---|
| T9-ghost | `PoolCell` gains `fin` (the deferred finishes: cid, the spawn's request source and priority, the error) and `ftoks` (their `Finishing` tokens, by cid); `pool_cell_ok` gains three conjuncts: each entry's token in the cell, `Finishing`; no other token; one entry per command | the pool's queue of spawned finishes, with the tokens the finish needs |
| T3 | `try_to_wake_up`'s `Err` arm: `self.defer_finish(cid, request_source, pri, err, ftok)` in place of `self.finish_with_err(cid, err, None, ftok)` | upstream's spawn onto the pool (the spawn's resource metadata is not carried: its lifetime is the command's) |
| (new) | `defer_finish` (verified): the entry and its token into the cell; the token is the command's only one (`GhostIPointsTo::disjoint` against a token already in the cell), so the entries stay distinct | the spawn |
| (new) | `next_finish` (verified, `pub(crate)`): the front entry with its token, `tok_is(.., Finishing)` | the pool thread taking the spawned finish |
| T3 | `CHost::work_once`: a deferred finish first (`next_finish`, then `finish_with_err` from the worker's stack) | the pool thread running it |

The sequential scheduler (§4.20–4.22) keeps the inline run: it is the model whose atomic steps prove the group's
termination, and stack depth is outside it. The fork's glue drains the queue onto TiKV's pool, one spawned future per
entry, as TiKV spawns one. Verification: `ports::tikv::storage::txn::scheduler` 115 verified, 0 errors (113 before; the
two new functions), at the default rlimit, no trigger notes. `surface/trusted.txt`: the `PoolCell` `unsafe impl Sync`
note now names the deferred errors (the claim is unchanged: the cell is taken with `acquire_write` only).
Gate (a36789de, 2026-11-03): the six jobs green; rolling 8,697 verified, 0 errors (8,695 at the merge of `tikv-txn`),
no trigger notes; the TiKV harness passes.

### 4.140 [TIO-1..4] The I/O records on the library's `IoRec` (2026-11-22; coupling.md §4.42)

| tag | edit | why |
|---|---|---|
| ghost | the reply paths of both schedulers take the send record (or the invariant and a reply's ticket) as tracked arguments: `execute_recorded`, `finish_with_err`, `release_latches`, `try_to_wake_up`, `on_read_finished`, `on_write_finished`, `early_response`, `check_task_deadline_exceeded`, `host_deadline_exceeded`, `wake_pessimistic_port`; `execute_recorded_c`, `early_response_c`, `read_snap`, `read_get` | the wrapper crosses the record at the hand-over |
| T3 | `CHost::read_get`: `builder.build()?` and `getter.get(key)?` spelled out as `match` with `Err(e) => return Err(From::from(e))` | the error reply crosses the send record before it leaves (a `?` exit runs no proof block) |
| ghost | `ECell::out_half` and `EPred::out_id` removed; `cnew_parts` / `cnew_for_port` return the store's half only | the replies' record is the atomic invariant's, crossed with no lock held |

No other executable change. The harness (`scripts/bench/tikv/harness.rs`, compiled without verification) passes the
new ghost arguments as `Tracked::assume_new()`.

# TiKV transaction-layer port audit (diff-1 ledger)

> Started 2026-10-20 at T1a (`roadmap.md` §5). Subject: TiKV at `a1fdd6a` (v8.5.8), pinned in
> `third_party/tikv.lock`; `scripts/fetch_tikv.sh` fetches the reference copy, `scripts/port_seed_tikv.py` seeds the
> port from it, and `scripts/port_diff_tikv.sh` measures every entry of this ledger file by file. The port is
> `src/ports/tikv/`. It is a port of the **unmodified** upstream code (`work/tikv-2pc`'s core is a rewrite,
> `roadmap.md` §0: not reused).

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
3. **The derive is expanded, not dropped.** TiKV's error types rest on `thiserror`: `?` converts through the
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
| T9-subset | | `storage/kv/mod.rs`: the items of `tikv_kv/src/lib.rs` the ported code names, copied item by item (`Modify`, `WriteData`, `Snapshot`, `SnapshotExt`, `Iterator`, `ScanMode`, the error type, `SEEK_BOUND`, `ErrorCodeExt`); `stats.rs`: `Statistics` / `CfStatistics` / `StatsCollector` without the prometheus and protobuf conversions; `need_check_locks` from `storage/mod.rs` | — | 214 + 98 + 15 lines (§4.4) | none |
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
| `src/storage/txn/{commands, actions, latch, scheduler}.rs` | — | T-slice / T1b / T2 |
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
| **total hand-written** | **1,134** | |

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

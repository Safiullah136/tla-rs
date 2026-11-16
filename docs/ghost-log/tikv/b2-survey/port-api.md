# The raft-rs port and raft-rs 0.7: public API, for sizing a TiKV adapter

> Inventory for [`../b2-survey.md`](../b2-survey.md), produced 2026-11-04 by scripts over the sources. The scripts
> are in `scripts/bench/tikv/perf/b2survey/`; their intermediate outputs (the non-test copy `nt/`, the `.tsv`
> tables, `rows.json`, the dry-run tree) were scratch files and are not kept. Spot-checked, not re-derived.

Compared: the Verus port (`src/ports/raftrs`, worktree `tikv-perf`, HEAD `dfa558ae`) and tikv/raft-rs at
`ad13f3d90780f53aea2488c6a4b76c0d334bf136` (`third_party/raft-rs`). TiKV v8.5.8 pins the same commit: its
`Cargo.lock` has `raft` and `raft-proto` at `git+https://github.com/tikv/raft-rs?branch=master#ad13f3d9...`, with
feature `protobuf-codec`, pingcap's rust-protobuf fork `v2.8`, and `bytes` 1.11.1 (`third_party/tikv/Cargo.toml:206-208, 424-426`).
Paths below are relative to the worktree root. Line numbers are those of the files as checked out.

**What "same" means.** It is about a plain build, where Verus has erased the ghost code. The exec signature text is
identical once three things are normalized: Verus's named returns (`-> (r: T)` read as `-> T`), `pub` qualifiers, and
`crate::` paths. A type name in a signature (`Message`, `Entry`, `Snapshot`, `ConfState`, `HardState`, `Logger`,
`Bytes`, `Error`, `HashSet`) denotes each crate's **own** type. Those types differ (§2, §4, §3.8), so "same" means
"source-compatible once the types are mapped", not "the same type".

**How it was determined.**
- Signatures: a brace-aware extractor (`b2-survey/tools/sigs.py` with `regions.py`) lists every `pub` exec fn in
  each file pair, including trait-impl methods. Spec and proof fns are skipped. For each fn it records:
  - its `impl` context and its `requires`;
  - whether it is `#[verifier::external_body]`;
  - whether it sits inside or outside `verus! { }`.

  `compare.py` matches the two sides by (impl type, name) and compares normalized signatures. 341 rows: 277 same, 15
  differ, 2 removed, 47 port-only (the port-only rows include the hand-written `Default`, getset and thiserror items,
  which exist upstream as derives).
- Fields: the struct definitions were diffed by hand.
- Generated protobuf: read in two build outputs of raft-proto:
  - TiKV's build, rust-protobuf 2.8.0 (pingcap fork):
    `/dev/shm/tikv-fixcheck/target/debug/build/raft-proto-38f8115cc6965011/out/protos/eraftpb.rs`;
  - the raftrs-perf `orig` build, rust-protobuf 2.28.0:
    `.../scratchpad/rrbuild/t-orig/release/build/raft-proto-c6882ab76ba0d3a6/out/protos/eraftpb.rs`.

  Both have the same accessor list (diffed).
- Erasure: read in Verus's `builtin_macros` source. Only rev `3cf1832` is checked out locally
  (`~/.cargo/git/checkouts/verus-e4ebf515fa1de14c/3cf1832/source/builtin_macros/src/{lib.rs,syntax.rs,syntax_trait.rs}`).
  The release that verifies the port, `0.2026.10.18.7d82994`, ships binaries only, so the claims about erasure come
  from the older source.
- Ledger: grep of `docs/ghost-log/raftrs/port-audit.md` for each deviation (the row is cited where found). Also read:
  gate.md, fixes.md, `surface/trusted.txt` and audit-surface.md.
- No build was run.

## 1. Crate root: `third_party/raft-rs/src/lib.rs` vs `src/ports/raftrs/mod.rs`

| raft-rs item | Upstream | Port | Same name and path? | Difference |
|---|---|---|---|---|
| `pub use raft::{vote_resp_msg_type, Raft, SoftState, StateRole, CAMPAIGN_ELECTION, CAMPAIGN_PRE_ELECTION, CAMPAIGN_TRANSFER, INVALID_ID, INVALID_INDEX}` | lib.rs:520-523 | mod.rs:124-127 | yes | `Raft` has no `DerefMut` and carries ghost fields (§3.3) |
| `pub use confchange::{Changer, MapChange}` | lib.rs:524 | mod.rs:128 | yes | |
| `pub use config::Config` | lib.rs:525 | mod.rs:129 | yes | fields identical (§3.8) |
| `pub use errors::{Error, Result, StorageError}` | lib.rs:526 | mod.rs:130 | yes | variant payloads differ, plus 6 new variants (§3.8) |
| `pub use log_unstable::Unstable` | lib.rs:527 | mod.rs:131 | yes | fields identical; `logger` is the unit `Logger` |
| `JointConfig`, `MajorityConfig` | lib.rs:528-529 | mod.rs:132-133 | yes | `vote_result` gains a `Ghost` parameter (§3.6) |
| `pub use raft_log::{RaftLog, NO_LIMIT}` | lib.rs:530 | mod.rs:134 | yes | ghost field `universe`; `snapshot` gains a `Ghost` parameter |
| `pub use raft_proto::eraftpb` | lib.rs:531 | mod.rs:107 `pub mod eraftpb` | same path `eraftpb` | **the port's own module** (`src/ports/raftrs/eraftpb.rs`): plain structs, not raft-proto (§4) |
| `pub use raft_proto::protocompat` | lib.rs:532 | mod.rs:135 (`shims.rs:433-435`) | yes | only `PbError` (a `String` newtype), `PbMessage` (`compute_size`) and `PbMessageExt` (the ConfChange codec) are there. `pbcrate` and `ProtobufEnum` are missing |
| `is_empty_snap` (deprecated) | lib.rs:534 | mod.rs:137 | yes | same |
| `pub use raw_node::{LightReady, Peer, RawNode, Ready, SnapshotStatus}` | lib.rs:535 | mod.rs:138 | yes | §3.1, §3.2 |
| `pub use read_only::{ReadOnlyOption, ReadState}` | lib.rs:536 | mod.rs:139 | yes | `ReadState` has no `Default` (§3.8) |
| `pub use status::Status` | lib.rs:537 | mod.rs:140 | yes | identical (`status.rs` differs only in import lines) |
| `pub use storage::{GetEntriesContext, RaftState, Storage}` | lib.rs:538 | mod.rs:141 | yes | §3.7 |
| `pub use tracker::{Inflights, Progress, ProgressState, ProgressTracker}` | lib.rs:539 | mod.rs:142 | yes | §3.5 |
| `pub use util::majority` | lib.rs:540 | mod.rs:143 | yes | same |
| `pub mod raw_node`, `pub mod storage`, `pub mod util` | lib.rs:513, 516, 518 | mod.rs:117, 120, 122 | yes | |
| `pub mod prelude` | lib.rs:542-570 | mod.rs:145-155 | yes | same item list, the port's types |
| `pub fn default_logger() -> slog::Logger` (`cfg(any(test, feature = "default-logger"))`) | lib.rs:574-575 | **missing** | no | dropped with slog (T1). The port's own `#[cfg(test)]` modules still call `crate::ports::raftrs::default_logger` (raft_log.rs:1746, log_unstable.rs:476 ff.) |
| (private) `type DefaultHashBuilder / HashMap / HashSet` | lib.rs:597-599 | mod.rs:160-162, now `pub` | n/a | hasher `shims::fx::FxBuildHasher` (the port's own struct, shims.rs:351-421), not `BuildHasherDefault<fxhash::FxHasher>`. Every public signature that names `HashSet<u64>` or `HashMap<u64, _>` carries this hasher type (§3.5) |
| (new) `pub mod alpha, coupling, ghost_fields_gen, certs, outputs, surface, shims` | | mod.rs:101-108 | | port-owned. Mostly ghost, but `coupling.rs` and `ghost_fields_gen.rs` contain exec functions the core calls (§6) |
| `fatal!` macro | lib.rs (`fatal!` at the end of the macro section) | mod.rs:44-48 | | routes to `shims::abort(msg)` (`std::panic!`). The format arguments are dropped |
| `assert!`, `assert_eq!`, `unreachable!`, `panic!`, `unimplemented!`, `debug_assert*!`, `warn!` | std | mod.rs:52-97 | | shadowed textually. They abort with the literal message only; `warn!` expands to `()` |

## 2. Cross-cutting differences (each applies to many rows below)

1. **Message types.** `eraftpb` is the port's own (T2, port-audit §4.0, line 154). Every `Message`, `Entry`,
   `Snapshot`, `HardState` and `ConfState` crossing the API is a different Rust type from raft-proto's. kvproto's
   `RaftMessage` embeds raft-proto's `eraftpb::Message` (kvproto depends on `raft-proto` in TiKV's `Cargo.lock`), so
   an adapter must convert at every crossing (§4.4).
2. **Payload type.** `Bytes = Arc<Vec<u8>>` (`eraftpb.rs:156`; `raw_node.rs:65-68` keeps upstream's
   `#[cfg(feature = "protobuf-codec")] type Bytes = bytes::Bytes`, but that cfg is always false in the port).
3. **Logger.** The `logger: &Logger` parameters and fields are kept, but `Logger` is a unit struct (`shims.rs:261`).
   All slog macros expand to `()` (`shims.rs:275-284`, T1; 87 call sites per port-audit §2). raft-rs logs nothing, and
   `fatal!` loses its formatted values.
4. **Errors.** Payloads change: `Io(String)`, `StorageError::Other(String)`, `CodecError(PbError(String))`. Six
   variants are added (§3.8).
5. **No `DerefMut for Raft`** (T4-a). Reads through `Deref` still work (`raft.term`). Writes must name `.r` (`raft.r.term = ..`).
6. **Hasher type** in the public `HashMap`/`HashSet` signatures: see §1.
7. **Ghost parameters.** Three public exec fns gain `Ghost<..>` parameters: `RawNode::new_from_store`,
   `Raft::restore`, `RaftLog::snapshot`; so does `vote_result` on both quorum configs. Under erasure the parameter
   stays: `Ghost<T>` is a zero-sized type (`builtin_macros/src/syntax.rs:489-532` rewrites only the pattern), and a
   plain caller passes `Ghost::assume_new()`. Ghost **fields** stay as zero-sized fields:
   - `Raft.log`, `Raft.c`, `Raft.universe` (raft.rs:328-337);
   - `RaftLog.universe`;
   - `Snapshot.prefix` (eraftpb.rs:504).
8. **`requires` clauses are not checked at run time** in a plain build. A host that calls `step` and `advance`
   directly runs upstream's code paths unchecked. The `*_checked` entry points check part of the clauses at run time;
   the rest stay host obligations.
9. **Intended behaviour changes:**
   - fixes F1, F2, F3, F5/F6, F7, F8, F9 (fixes.md §2). F9 changes the heartbeat context to an 8-byte id
     (`read_only.rs:401`) and `add_request`'s return type;
   - a stored `ConfState` with no voter or a bad shape makes `Raft::new` return `Err(StoreInvalid)`
     (`raft.rs:847-849`, `coupling.rs:172-176`; port-audit §6.18 line 864). Upstream accepts an empty voter set,
     which is how TiKV creates an uninitialized peer;
   - ConfChange payloads use the port's fixed little-endian layout, not protobuf (`eraftpb.rs:1219-1309`);
   - `RawNode::ready` uses `saturating_add` on `max_number` (`raw_node.rs:1407`).

## 3. Per-area comparison

The "requires" column names the predicates of the port's `requires` (comparison-only conjuncts are not listed).
Appendix A gives the verbatim clauses for every `RawNode` method.

### 3.1 RawNode

| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |
|---|---|---|---|---|---|---|
| `is_local_msg` | third_party/raft-rs/src/raw_node.rs:62 | src/ports/raftrs/raw_node.rs:91 | same | `fn is_local_msg(t: MessageType) -> bool` |  |  |
| `is_empty_snap` | third_party/raft-rs/src/raw_node.rs:86 | src/ports/raftrs/raw_node.rs:126 | same | `fn is_empty_snap(s: &Snapshot) -> bool` |  |  |
| `RawNode::new` | third_party/raft-rs/src/raw_node.rs:308 | src/ports/raftrs/raw_node.rs:582 | same | `fn new(config: &Config, store: T, logger: &Logger) -> Result<Self>` | requires `wf`, `spec_first_index`, `spec_snapshot_index`, `spec_hard_state`, `spec_last_index` | `Logger` is the port's unit struct (`shims.rs:261`). Runtime: `Raft::new` returns `Err(StoreInvalid)` when the stored `ConfState` has no voter or a bad shape (`coupling.rs:172-176`, `raft.rs:847-849`); upstream accepts an empty voter set. |
| `RawNode::with_default_logger` | third_party/raft-rs/src/raw_node.rs:334 | src/ports/raftrs/raw_node.rs:1139 | same | `fn with_default_logger(c: &Config, store: T) -> Result<Self>` | `external_body` | Behind `#[cfg(feature = "default-logger")]` (`raw_node.rs:1136`): the crate has no such feature (`mod.rs:28-30`), so the item is never compiled. `default_logger` itself is missing from `mod.rs`. |
| `RawNode::set_priority` | third_party/raft-rs/src/raw_node.rs:340 | src/ports/raftrs/raw_node.rs:1145 | same | `fn set_priority(&mut self, priority: i64)` | requires `wf` |  |
| `RawNode::tick` | third_party/raft-rs/src/raw_node.rs:348 | src/ports/raftrs/raw_node.rs:1163 | same | `fn tick(&mut self) -> bool` | requires `wf`, `headroom`, `singleton_persisted` |  |
| `RawNode::campaign` | third_party/raft-rs/src/raw_node.rs:353 | src/ports/raftrs/raw_node.rs:1171 | same | `fn campaign(&mut self) -> Result<()>` | requires `wf`, `headroom`, `singleton_persisted` |  |
| `RawNode::propose` | third_party/raft-rs/src/raw_node.rs:360 | src/ports/raftrs/raw_node.rs:1183 | same | `fn propose(&mut self, context: impl Into<Bytes>, data: impl Into<Bytes>) -> Result<()>` | requires `wf`, `index_headroom` | `Bytes` is `Arc<Vec<u8>>` (`raw_node.rs:65-68`, `eraftpb.rs:156`), not `bytes::Bytes`. A `Vec<u8>` still converts (`From<T> for Arc<T>`). `bytes::Bytes` and `&'static [u8]` do not. |
| `RawNode::ping` | third_party/raft-rs/src/raw_node.rs:374 | src/ports/raftrs/raw_node.rs:1201 | same | `fn ping(&mut self)` | requires `wf` |  |
| `RawNode::propose_conf_change` | third_party/raft-rs/src/raw_node.rs:383 | src/ports/raftrs/raw_node.rs:1218 | same | `fn propose_conf_change(&mut self, context: impl Into<Bytes>, cc: impl ConfChangeI) -> Result<()>` | outside `verus!` | Plain Rust. `ConfChangeI` is the port's trait over the port's types (`eraftpb.rs:1065`). `write_to_bytes` uses the port's fixed little-endian layout (`eraftpb.rs:1224`, `:1265`), not protobuf. |
| `RawNode::apply_conf_change` | third_party/raft-rs/src/raw_node.rs:406 | src/ports/raftrs/raw_node.rs:1252 | same | `fn apply_conf_change(&mut self, cc: &impl ConfChangeI) -> Result<ConfState>` | outside `verus!` | Plain Rust, unverified wrapper. The verified version is `apply_conf_change_v2`. |
| `RawNode::step` | third_party/raft-rs/src/raw_node.rs:411 | src/ports/raftrs/raw_node.rs:1263 | same | `fn step(&mut self, m: Message) -> Result<()>` | requires `wf`, `step_pre`, `propose_in_universe` | Same body. The preconditions (`step_pre`: the B rows) are checked at run time only by `step_checked`. |
| `RawNode::on_entries_fetched` | third_party/raft-rs/src/raw_node.rs:429 | src/ports/raftrs/raw_node.rs:1287 | same | `fn on_entries_fetched(&mut self, context: GetEntriesContext)` | requires `wf`, `outside_gate` | `outside_gate()` is `false` (`raw_node.rs:107`), so no verified caller can call this. In a plain build it is callable; the body is upstream's. |
| `RawNode::ready` | third_party/raft-rs/src/raw_node.rs:487 | src/ports/raftrs/raw_node.rs:1384 | same | `fn ready(&mut self) -> Ready` | requires `wf` | `max_number.saturating_add(1)` instead of `+= 1` (`raw_node.rs:1407`). Otherwise upstream's body. |
| `RawNode::has_ready` | third_party/raft-rs/src/raw_node.rs:562 | src/ports/raftrs/raw_node.rs:1541 | same | `fn has_ready(&self) -> bool` | requires `wf` |  |
| `RawNode::on_persist_ready` | third_party/raft-rs/src/raw_node.rs:626 | src/ports/raftrs/raw_node.rs:1647 | same | `fn on_persist_ready(&mut self, number: u64)` | requires `wf`, `snap_records_ok` |  |
| `RawNode::advance` | third_party/raft-rs/src/raw_node.rs:663 | src/ports/raftrs/raw_node.rs:1722 | same | `fn advance(&mut self, rd: Ready) -> LightReady` | requires `wf`, `persist_contract`, `snap_records_ok`, `index_headroom`, `ready_matches`, `apply_ok` | `persist_contract`, `ready_matches`, `apply_ok`: the host promises the Ready was persisted and its configuration changes applied. `advance_checked` checks the records at run time. |
| `RawNode::advance_append` | third_party/raft-rs/src/raw_node.rs:678 | src/ports/raftrs/raw_node.rs:1745 | same | `fn advance_append(&mut self, rd: Ready) -> LightReady` | requires `wf`, `persist_contract`, `ready_matches`, `snap_records_ok` | As `advance`. |
| `RawNode::advance_append_async` | third_party/raft-rs/src/raw_node.rs:706 | src/ports/raftrs/raw_node.rs:1817 | same | `fn advance_append_async(&mut self, rd: Ready)` | requires `wf`, `persist_contract`, `ready_matches` | `persist_contract`: the store already holds the Ready's entries and hard state (upstream's documentation asks the same: readable through `Storage` before the call). Several Readies may be outstanding; `on_persist_ready` acknowledges them later. |
| `RawNode::advance_apply` | third_party/raft-rs/src/raw_node.rs:712 | src/ports/raftrs/raw_node.rs:1826 | same | `fn advance_apply(&mut self)` | requires `wf`, `index_headroom`, `apply_ok` |  |
| `RawNode::advance_apply_to` | third_party/raft-rs/src/raw_node.rs:718 | src/ports/raftrs/raw_node.rs:1836 | same | `fn advance_apply_to(&mut self, applied: u64)` | requires `wf`, `index_headroom`, `apply_ok` |  |
| `RawNode::snap` | third_party/raft-rs/src/raw_node.rs:724 | src/ports/raftrs/raw_node.rs:1865 | same | `fn snap(&self) -> Option<&Snapshot>` |  |  |
| `RawNode::status` | third_party/raft-rs/src/raw_node.rs:730 | src/ports/raftrs/raw_node.rs:1876 | same | `fn status(&self) -> Status<'_>` | outside `verus!` | Plain Rust, same. |
| `RawNode::report_unreachable` | third_party/raft-rs/src/raw_node.rs:735 | src/ports/raftrs/raw_node.rs:1887 | same | `fn report_unreachable(&mut self, id: u64)` | requires `wf` |  |
| `RawNode::report_snapshot` | third_party/raft-rs/src/raw_node.rs:744 | src/ports/raftrs/raw_node.rs:1901 | same | `fn report_snapshot(&mut self, id: u64, status: SnapshotStatus)` | requires `wf` | Inside the gate (A10). |
| `RawNode::request_snapshot` | third_party/raft-rs/src/raw_node.rs:757 | src/ports/raftrs/raw_node.rs:1918 | same | `fn request_snapshot(&mut self) -> Result<()>` | requires `wf`, `outside_gate` | `outside_gate()`. It calls `Raft::request_snapshot`, which is `external_body` with upstream's body (`raft.rs:5955`). |
| `RawNode::transfer_leader` | third_party/raft-rs/src/raw_node.rs:762 | src/ports/raftrs/raw_node.rs:1927 | same | `fn transfer_leader(&mut self, transferee: u64)` | requires `wf` | Inside the gate (A7-4). |
| `RawNode::read_index` | third_party/raft-rs/src/raw_node.rs:773 | src/ports/raftrs/raw_node.rs:1944 | differs | `fn read_index(&mut self, rctx: impl Into<Bytes>)`<br>port: `fn read_index(&mut self, rctx: Vec<u8>)` | requires `wf` | `rctx: Vec<u8>` instead of `impl Into<Bytes>` (`[port, T2]` comment at the line). Also requires a non-empty context (B32) and `next_id < u64::MAX` (fix F9). |
| `RawNode::store` | third_party/raft-rs/src/raw_node.rs:784 | src/ports/raftrs/raw_node.rs:1961 | same | `fn store(&self) -> &T` |  |  |
| `RawNode::mut_store` | third_party/raft-rs/src/raw_node.rs:790 | src/ports/raftrs/raw_node.rs:1972 | same | `fn mut_store(&mut self) -> &mut T` | outside `verus!` | Plain Rust, same. |
| `RawNode::skip_bcast_commit` | third_party/raft-rs/src/raw_node.rs:796 | src/ports/raftrs/raw_node.rs:1986 | same | `fn skip_bcast_commit(&mut self, skip: bool)` | requires `wf` |  |
| `RawNode::set_batch_append` | third_party/raft-rs/src/raw_node.rs:802 | src/ports/raftrs/raw_node.rs:1995 | same | `fn set_batch_append(&mut self, batch_append: bool)` | requires `wf`, `outside_gate` | `outside_gate()`. `batch_append` is a gate flag (gate.md `no-batching`, B6/B30). |
| `RawNode::snap_records_check` | - | src/ports/raftrs/raw_node.rs:447 | port-only | `fn snap_records_check(&self) -> bool` | requires `wf` |  |
| `RawNode::persist_records_check` | - | src/ports/raftrs/raw_node.rs:535 | port-only | `fn persist_records_check(&self, rd_number: u64) -> bool` | requires `wf` |  |
| `RawNode::config_in_gate` | - | src/ports/raftrs/raw_node.rs:624 | port-only | `fn config_in_gate(c: &Config) -> bool` |  |  |
| `RawNode::new_gated` | - | src/ports/raftrs/raw_node.rs:639 | port-only | `fn new_gated(config: &Config, store: T, logger: &Logger) -> Result<Self>` | requires `wf`, `synchronous` | Verified constructor (port-audit §4.0, A3/A4). Refuses a configuration outside the gate (`ConfigOutsideGate`) and any non-empty store (`StoreNotEmpty`). |
| `RawNode::config_in_gate_restart` | - | src/ports/raftrs/raw_node.rs:746 | port-only | `fn config_in_gate_restart(c: &Config) -> bool` |  |  |
| `RawNode::new_from_store` | - | src/ports/raftrs/raw_node.rs:917 | port-only | `fn new_from_store(config: &Config, store: T, logger: &Logger, Ghost(u): Ghost<Set<u64>>, Ghost(prev): Ghost<Seq<GhostEntry>>) -> Result<Self>` | requires `wf`, `synchronous`, `spec_first_index`, `spec_snapshot_index`, `restart_cert_ok` | Restart constructor (A11). Its two `Ghost<..>` parameters stay in the signature as zero-sized values; a plain caller passes `Ghost::assume_new()`. |
| `RawNode::gated_msg_type` | - | src/ports/raftrs/raw_node.rs:1077 | port-only | `fn gated_msg_type(t: MessageType) -> bool` |  |  |
| `RawNode::step_checked` | - | src/ports/raftrs/raw_node.rs:1088 | port-only | `fn step_checked(&mut self, m: Message) -> Result<()>` | requires `wf`, `propose_in_universe`, `snapshot_ok_ghost`, `universe` | Runs `valid_incoming` and returns `StepInvalid` when it fails, then calls `step`. |
| `RawNode::advance_checked` | - | src/ports/raftrs/raw_node.rs:1113 | port-only | `fn advance_checked(&mut self, rd: Ready) -> Result<LightReady>` | requires `wf`, `index_headroom`, `persist_storage_ok`, `ready_matches`, `apply_ok` | Checks the persist records at run time (`PersistContractViolated`), then calls `advance`. |
| `RawNode::apply_conf_change_v2` | - | src/ports/raftrs/raw_node.rs:1853 | port-only | `fn apply_conf_change_v2(&mut self, cc: &ConfChangeV2) -> Result<ConfState>` | requires `wf`, `apply_pre` | Verified `apply_conf_change`; requires `apply_pre(cc)`. |


**Fields.** `RawNode.raft: Raft<T>` is `pub` on both sides (raw_node.rs:408 / upstream 295). The port also makes
`prev_ss`, `prev_hs`, `max_number`, `records` and `commit_since_index` `pub` (raw_node.rs:409-415), and `ReadyRecord`
with its fields (raw_node.rs:343-349; private upstream, raw_node.rs:237).

### 3.2 Ready, LightReady

| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |
|---|---|---|---|---|---|---|
| `Ready::number` | third_party/raft-rs/src/raw_node.rs:117 | src/ports/raftrs/raw_node.rs:199 | same | `fn number(&self) -> u64` |  |  |
| `Ready::ss` | third_party/raft-rs/src/raw_node.rs:125 | src/ports/raftrs/raw_node.rs:209 | same | `fn ss(&self) -> Option<&SoftState>` |  |  |
| `Ready::hs` | third_party/raft-rs/src/raw_node.rs:132 | src/ports/raftrs/raw_node.rs:216 | same | `fn hs(&self) -> Option<&HardState>` |  |  |
| `Ready::read_states` | third_party/raft-rs/src/raw_node.rs:138 | src/ports/raftrs/raw_node.rs:222 | same | `fn read_states(&self) -> &Vec<ReadState>` |  |  |
| `Ready::take_read_states` | third_party/raft-rs/src/raw_node.rs:144 | src/ports/raftrs/raw_node.rs:230 | same | `fn take_read_states(&mut self) -> Vec<ReadState>` |  |  |
| `Ready::entries` | third_party/raft-rs/src/raw_node.rs:150 | src/ports/raftrs/raw_node.rs:238 | same | `fn entries(&self) -> &Vec<Entry>` |  |  |
| `Ready::take_entries` | third_party/raft-rs/src/raw_node.rs:156 | src/ports/raftrs/raw_node.rs:244 | same | `fn take_entries(&mut self) -> Vec<Entry>` |  |  |
| `Ready::snapshot` | third_party/raft-rs/src/raw_node.rs:162 | src/ports/raftrs/raw_node.rs:250 | same | `fn snapshot(&self) -> &Snapshot` |  |  |
| `Ready::committed_entries` | third_party/raft-rs/src/raw_node.rs:170 | src/ports/raftrs/raw_node.rs:258 | same | `fn committed_entries(&self) -> &Vec<Entry>` |  |  |
| `Ready::take_committed_entries` | third_party/raft-rs/src/raw_node.rs:176 | src/ports/raftrs/raw_node.rs:264 | same | `fn take_committed_entries(&mut self) -> Vec<Entry>` |  |  |
| `Ready::messages` | third_party/raft-rs/src/raw_node.rs:184 | src/ports/raftrs/raw_node.rs:272 | same | `fn messages(&self) -> &[Message]` |  |  |
| `Ready::take_messages` | third_party/raft-rs/src/raw_node.rs:194 | src/ports/raftrs/raw_node.rs:284 | same | `fn take_messages(&mut self) -> Vec<Message>` |  |  |
| `Ready::persisted_messages` | third_party/raft-rs/src/raw_node.rs:205 | src/ports/raftrs/raw_node.rs:298 | same | `fn persisted_messages(&self) -> &[Message]` |  |  |
| `Ready::take_persisted_messages` | third_party/raft-rs/src/raw_node.rs:215 | src/ports/raftrs/raw_node.rs:321 | same | `fn take_persisted_messages(&mut self) -> Vec<Message>` |  |  |
| `Ready::must_sync` | third_party/raft-rs/src/raw_node.rs:230 | src/ports/raftrs/raw_node.rs:336 | same | `fn must_sync(&self) -> bool` |  |  |
| `LightReady::commit_index` | third_party/raft-rs/src/raw_node.rs:259 | src/ports/raftrs/raw_node.rs:365 | same | `fn commit_index(&self) -> Option<u64>` |  |  |
| `LightReady::committed_entries` | third_party/raft-rs/src/raw_node.rs:267 | src/ports/raftrs/raw_node.rs:373 | same | `fn committed_entries(&self) -> &Vec<Entry>` |  |  |
| `LightReady::take_committed_entries` | third_party/raft-rs/src/raw_node.rs:273 | src/ports/raftrs/raw_node.rs:379 | same | `fn take_committed_entries(&mut self) -> Vec<Entry>` |  |  |
| `LightReady::messages` | third_party/raft-rs/src/raw_node.rs:279 | src/ports/raftrs/raw_node.rs:385 | same | `fn messages(&self) -> &[Message]` |  |  |
| `LightReady::take_messages` | third_party/raft-rs/src/raw_node.rs:285 | src/ports/raftrs/raw_node.rs:396 | same | `fn take_messages(&mut self) -> Vec<Message>` |  |  |
| `Default for Ready::default` | - | src/ports/raftrs/raw_node.rs:154 | same (derived upstream, hand-written here) | `fn default() -> Ready` |  | Hand-written Default (upstream derives it): same value. |
| `Default for ReadyRecord::default` | - | src/ports/raftrs/raw_node.rs:172 | port-only (`ReadyRecord` private upstream) | `fn default() -> ReadyRecord` |  | `ReadyRecord` is `pub` in the port (private upstream). |
| `Default for LightReady::default` | - | src/ports/raftrs/raw_node.rs:180 | same (derived upstream, hand-written here) | `fn default() -> LightReady` |  | Hand-written Default (upstream derives it). |


The private fields of `Ready` and `LightReady` are identical (raw_node.rs:133-151 / upstream 93-111; 354-358 / 248-252).
The port adds `closed spec fn` views (`spec_number`, `spec_messages`, ...), which are erased.

### 3.3 Raft and RaftCore

| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |
|---|---|---|---|---|---|---|
| `UncommittedState::is_no_limit` | third_party/raft-rs/src/raft.rs:105 | src/ports/raftrs/raft.rs:139 | same | `fn is_no_limit(&self) -> bool` |  |  |
| `UncommittedState::maybe_increase_uncommitted_size` | third_party/raft-rs/src/raft.rs:109 | src/ports/raftrs/raft.rs:145 | same | `fn maybe_increase_uncommitted_size(&mut self, ents: &[Entry]) -> bool` |  |  |
| `UncommittedState::maybe_reduce_uncommitted_size` | third_party/raft-rs/src/raft.rs:131 | src/ports/raftrs/raft.rs:178 | same | `fn maybe_reduce_uncommitted_size(&mut self, ents: &[Entry]) -> bool` |  |  |
| `Deref for Raft::deref` | third_party/raft-rs/src/raft.rs:276 | src/ports/raftrs/raft.rs:345 | same | `fn deref(&self) -> &RaftCore<T>` |  |  |
| `DerefMut for Raft::deref_mut` | third_party/raft-rs/src/raft.rs:283 | - | removed | `fn deref_mut(&mut self) -> &mut Self::Target` |  | Removed (T4-a: port-audit §5, lines 243-245; `raft.rs:354-357`). Writes such as `raft.term = x` must be written `raft.r.term = x`. `Deref` is kept. |
| `vote_resp_msg_type` | third_party/raft-rs/src/raft.rs:311 | src/ports/raftrs/raft.rs:497 | same | `fn vote_resp_msg_type(t: MessageType) -> MessageType` | requires `t == MessageType::MsgRequestVote \|\| t == MessageType::MsgReq...` | Precondition: a vote type. Upstream panics otherwise, and so does the port at run time. |
| `Raft::new` | third_party/raft-rs/src/raft.rs:322 | src/ports/raftrs/raft.rs:715 | same | `fn new(c: &Config, store: T, logger: &Logger) -> Result<Self>` | requires `wf`, `spec_first_index`, `spec_snapshot_index`, `spec_hard_state`, `spec_last_index` | Same as `RawNode::new`: unit `Logger`, `StoreInvalid` on an empty or malformed `ConfState`. |
| `Raft::set_priority` | third_party/raft-rs/src/raft.rs:405 | src/ports/raftrs/raft.rs:920 | same | `fn set_priority(&mut self, priority: i64)` | requires `wf` |  |
| `Raft::with_default_logger` | third_party/raft-rs/src/raft.rs:414 | src/ports/raftrs/raft.rs:933 | same | `fn with_default_logger(c: &Config, store: T) -> Result<Self>` | `external_body` | `#[cfg(feature = "default-logger")]` on both sides (`raft.rs:931`), so it is compiled out in the port. It names the missing `crate::ports::raftrs::default_logger`. |
| `Raft::store` | third_party/raft-rs/src/raft.rs:420 | src/ports/raftrs/raft.rs:939 | same | `fn store(&self) -> &T` |  |  |
| `Raft::mut_store` | third_party/raft-rs/src/raft.rs:426 | src/ports/raftrs/raft.rs:948 | same | `fn mut_store(&mut self) -> &mut T` | `external_body`; requires `wf` | Body unchanged (`&mut self.r.raft_log.store`). |
| `Raft::snap` | third_party/raft-rs/src/raft.rs:432 | src/ports/raftrs/raft.rs:957 | same | `fn snap(&self) -> Option<&Snapshot>` |  |  |
| `Raft::pending_read_count` | third_party/raft-rs/src/raft.rs:438 | src/ports/raftrs/raft.rs:963 | same | `fn pending_read_count(&self) -> usize` |  |  |
| `Raft::ready_read_count` | third_party/raft-rs/src/raft.rs:444 | src/ports/raftrs/raft.rs:969 | same | `fn ready_read_count(&self) -> usize` |  |  |
| `Raft::soft_state` | third_party/raft-rs/src/raft.rs:449 | src/ports/raftrs/raft.rs:974 | same | `fn soft_state(&self) -> SoftState` |  |  |
| `Raft::hard_state` | third_party/raft-rs/src/raft.rs:457 | src/ports/raftrs/raft.rs:982 | same | `fn hard_state(&self) -> HardState` |  |  |
| `Raft::in_lease` | third_party/raft-rs/src/raft.rs:466 | src/ports/raftrs/raft.rs:998 | same | `fn in_lease(&self) -> bool` |  |  |
| `Raft::set_randomized_election_timeout` | third_party/raft-rs/src/raft.rs:472 | src/ports/raftrs/raft.rs:1004 | same | `fn set_randomized_election_timeout(&mut self, t: usize)` | requires `wf` |  |
| `Raft::election_timeout` | third_party/raft-rs/src/raft.rs:478 | src/ports/raftrs/raft.rs:1014 | same | `fn election_timeout(&self) -> usize` |  |  |
| `Raft::heartbeat_timeout` | third_party/raft-rs/src/raft.rs:483 | src/ports/raftrs/raft.rs:1019 | same | `fn heartbeat_timeout(&self) -> usize` |  |  |
| `Raft::heartbeat_elapsed` | third_party/raft-rs/src/raft.rs:488 | src/ports/raftrs/raft.rs:1024 | same | `fn heartbeat_elapsed(&self) -> usize` |  |  |
| `Raft::randomized_election_timeout` | third_party/raft-rs/src/raft.rs:493 | src/ports/raftrs/raft.rs:1029 | same | `fn randomized_election_timeout(&self) -> usize` |  |  |
| `Raft::skip_bcast_commit` | third_party/raft-rs/src/raft.rs:499 | src/ports/raftrs/raft.rs:1035 | same | `fn skip_bcast_commit(&mut self, skip: bool)` | requires `inv` |  |
| `Raft::set_batch_append` | third_party/raft-rs/src/raft.rs:505 | src/ports/raftrs/raft.rs:1046 | same | `fn set_batch_append(&mut self, batch_append: bool)` | requires `wf` |  |
| `Raft::enable_group_commit` | third_party/raft-rs/src/raft.rs:515 | src/ports/raftrs/raft.rs:1062 | same | `fn enable_group_commit(&mut self, enable: bool)` | requires `inv` |  |
| `Raft::group_commit` | third_party/raft-rs/src/raft.rs:523 | src/ports/raftrs/raft.rs:1080 | same | `fn group_commit(&self) -> bool` |  |  |
| `Raft::assign_commit_groups` | third_party/raft-rs/src/raft.rs:533 | src/ports/raftrs/raft.rs:1094 | same | `fn assign_commit_groups(&mut self, ids: &[(u64, u64)])` | requires `inv` |  |
| `Raft::clear_commit_group` | third_party/raft-rs/src/raft.rs:549 | src/ports/raftrs/raft.rs:1132 | same | `fn clear_commit_group(&mut self)` | requires `inv` |  |
| `Raft::check_group_commit_consistent` | third_party/raft-rs/src/raft.rs:559 | src/ports/raftrs/raft.rs:1164 | same | `fn check_group_commit_consistent(&mut self) -> Option<bool>` | requires `inv` |  |
| `Raft::commit_to_current_term` | third_party/raft-rs/src/raft.rs:583 | src/ports/raftrs/raft.rs:1191 | same | `fn commit_to_current_term(&self) -> bool` | requires `wf` |  |
| `Raft::apply_to_current_term` | third_party/raft-rs/src/raft.rs:590 | src/ports/raftrs/raft.rs:1205 | same | `fn apply_to_current_term(&self) -> bool` | requires `wf` |  |
| `Raft::set_max_committed_size_per_ready` | third_party/raft-rs/src/raft.rs:597 | src/ports/raftrs/raft.rs:1213 | same | `fn set_max_committed_size_per_ready(&mut self, size: u64)` | requires `wf` |  |
| `Raft::set_check_quorum` | third_party/raft-rs/src/raft.rs:602 | src/ports/raftrs/raft.rs:1221 | same | `fn set_check_quorum(&mut self, check_quorum: bool)` | requires `wf` |  |
| `Raft::set_max_apply_unpersisted_log_limit` | third_party/raft-rs/src/raft.rs:607 | src/ports/raftrs/raft.rs:1232 | same | `fn set_max_apply_unpersisted_log_limit(&mut self, limit: u64)` | requires `inv` | Requires a leader with no pending snapshot (B48). Upstream has no such condition. |
| `Raft::inflight_buffers_size` | third_party/raft-rs/src/raft.rs:882 | src/ports/raftrs/raft.rs:1831 | same | `fn inflight_buffers_size(&self) -> usize` | `external_body` |  |
| `Raft::send_append` | third_party/raft-rs/src/raft.rs:892 | src/ports/raftrs/raft.rs:1843 | same | `fn send_append(&mut self, to: u64)` | requires `inv` |  |
| `Raft::bcast_append` | third_party/raft-rs/src/raft.rs:904 | src/ports/raftrs/raft.rs:1885 | same | `fn bcast_append(&mut self)` | requires `inv` |  |
| `Raft::ping` | third_party/raft-rs/src/raft.rs:915 | src/ports/raftrs/raft.rs:1928 | same | `fn ping(&mut self)` | requires `inv` |  |
| `Raft::bcast_heartbeat` | third_party/raft-rs/src/raft.rs:922 | src/ports/raftrs/raft.rs:1939 | same | `fn bcast_heartbeat(&mut self)` | requires `inv` |  |
| `Raft::maybe_commit` | third_party/raft-rs/src/raft.rs:939 | src/ports/raftrs/raft.rs:2009 | same | `fn maybe_commit(&mut self) -> bool` | requires `inv` |  |
| `Raft::commit_apply` | third_party/raft-rs/src/raft.rs:960 | src/ports/raftrs/raft.rs:2071 | same | `fn commit_apply(&mut self, applied: u64)` | requires `inv`, `index_headroom`, `apply_ok` |  |
| `Raft::reset` | third_party/raft-rs/src/raft.rs:1008 | src/ports/raftrs/raft.rs:2210 | same | `fn reset(&mut self, term: u64)` | requires `wf`, `gate_base`, `coupled`, `c_bound`, `log_inv`, `log_wf`, ... |  |
| `Raft::append_entry` | third_party/raft-rs/src/raft.rs:1043 | src/ports/raftrs/raft.rs:2439 | differs | `fn append_entry(&mut self, es: &mut [Entry]) -> bool`<br>port: `fn append_entry(&mut self, es: &mut Vec<Entry>) -> bool` | requires `inv`, `spec_last_index`, `is_conf_type` | `&mut [Entry]` becomes `&mut Vec<Entry>` (T5, `raft.rs:2435`). |
| `Raft::on_persist_entries` | third_party/raft-rs/src/raft.rs:1060 | src/ports/raftrs/raft.rs:2557 | same | `fn on_persist_entries(&mut self, index: u64, term: u64)` | requires `inv` |  |
| `Raft::on_persist_snap` | third_party/raft-rs/src/raft.rs:1085 | src/ports/raftrs/raft.rs:2617 | same | `fn on_persist_snap(&mut self, index: u64)` | requires `inv` |  |
| `Raft::tick` | third_party/raft-rs/src/raft.rs:1090 | src/ports/raftrs/raft.rs:2634 | same | `fn tick(&mut self) -> bool` | requires `inv`, `headroom`, `singleton_persisted` |  |
| `Raft::tick_election` | third_party/raft-rs/src/raft.rs:1103 | src/ports/raftrs/raft.rs:2653 | same | `fn tick_election(&mut self) -> bool` | requires `inv`, `headroom`, `singleton_persisted` |  |
| `Raft::become_follower` | third_party/raft-rs/src/raft.rs:1148 | src/ports/raftrs/raft.rs:2725 | same | `fn become_follower(&mut self, term: u64, leader_id: u64)` | requires `inv_core` |  |
| `Raft::become_candidate` | third_party/raft-rs/src/raft.rs:1176 | src/ports/raftrs/raft.rs:2810 | same | `fn become_candidate(&mut self)` | requires `inv_core`, `log_conf_free`, `log_view`, `conf_g` |  |
| `Raft::become_pre_candidate` | third_party/raft-rs/src/raft.rs:1199 | src/ports/raftrs/raft.rs:2870 | same | `fn become_pre_candidate(&mut self)` | requires `inv`, `log_conf_free`, `log_view`, `conf_g` |  |
| `Raft::become_leader` | third_party/raft-rs/src/raft.rs:1226 | src/ports/raftrs/raft.rs:2929 | same | `fn become_leader(&mut self)` | requires `inv_mid`, `index_headroom`, `at_boundary`, `seg_trigger`, `no_read_answer_trigger`, `election_quorum_ok`, ... |  |
| `Raft::campaign` | third_party/raft-rs/src/raft.rs:1283 | src/ports/raftrs/raft.rs:3046 | same | `fn campaign(&mut self, campaign_type: &'static [u8])` | `external_body`; requires `wf`, `headroom` | `external_body` wrapper: maps the byte tag to `CampaignType`, then calls the verified `campaign_kind` (`raft.rs:3040-3058`, T3). |
| `Raft::step` | third_party/raft-rs/src/raft.rs:1346 | src/ports/raftrs/raft.rs:3422 | same | `fn step(&mut self, m: Message) -> Result<()>` | requires `inv`, `step_pre`, `propose_in_universe` |  |
| `Raft::request_snapshot` | third_party/raft-rs/src/raft.rs:2457 | src/ports/raftrs/raft.rs:5955 | same | `fn request_snapshot(&mut self) -> Result<()>` | `external_body`; requires `wf` | Upstream's body, unverified (outside the gate). |
| `Raft::handle_append_entries` | third_party/raft-rs/src/raft.rs:2499 | src/ports/raftrs/raft.rs:6008 | same | `fn handle_append_entries(&mut self, m: &Message)` | requires `inv_mid`, `at_boundary`, `seg_trigger`, `rank`, `universe`, `msg_view`, ... |  |
| `Raft::handle_heartbeat` | third_party/raft-rs/src/raft.rs:2562 | src/ports/raftrs/raft.rs:6238 | same | `fn handle_heartbeat(&mut self, mut m: Message)` | requires `inv_mid`, `at_boundary`, `seg_trigger`, `rank`, `universe`, `msg_view`, ... |  |
| `Raft::restore` | third_party/raft-rs/src/raft.rs:2611 | src/ports/raftrs/raft.rs:6386 | differs | `fn restore(&mut self, snap: Snapshot) -> bool`<br>port: `fn restore(&mut self, snap: Snapshot, Ghost(from): Ghost<u64>) -> bool` | requires `inv_mid`, `at_boundary`, `universe`, `snapshot_ok`, `seg_trigger`, `rank` | Extra `Ghost(from): Ghost<u64>` (the sender; a ghost addition, `raft.rs:6386`). Fix F1: declines a snapshot below `applied`. |
| `Raft::post_conf_change` | third_party/raft-rs/src/raft.rs:2714 | src/ports/raftrs/raft.rs:6822 | same | `fn post_conf_change(&mut self) -> ConfState` | requires `inv_sans_promotable`, `all_voters` |  |
| `Raft::has_pending_conf` | third_party/raft-rs/src/raft.rs:2789 | src/ports/raftrs/raft.rs:7008 | same | `fn has_pending_conf(&self) -> bool` |  |  |
| `Raft::should_bcast_commit` | third_party/raft-rs/src/raft.rs:2794 | src/ports/raftrs/raft.rs:7015 | same | `fn should_bcast_commit(&self) -> bool` |  |  |
| `Raft::promotable` | third_party/raft-rs/src/raft.rs:2800 | src/ports/raftrs/raft.rs:7021 | same | `fn promotable(&self) -> bool` |  |  |
| `Raft::apply_conf_change` | third_party/raft-rs/src/raft.rs:2805 | src/ports/raftrs/raft.rs:7033 | same | `fn apply_conf_change(&mut self, cc: &ConfChangeV2) -> Result<ConfState>` | requires `inv`, `apply_pre` |  |
| `Raft::prs` | third_party/raft-rs/src/raft.rs:2820 | src/ports/raftrs/raft.rs:7351 | same | `fn prs(&self) -> &ProgressTracker` |  |  |
| `Raft::mut_prs` | third_party/raft-rs/src/raft.rs:2825 | src/ports/raftrs/raft.rs:7362 | same | `fn mut_prs(&mut self) -> &mut ProgressTracker` | `external_body` | Body unchanged. |
| `Raft::load_state` | third_party/raft-rs/src/raft.rs:2831 | src/ports/raftrs/raft.rs:7370 | same | `fn load_state(&mut self, hs: &HardState)` | requires `wf`, `spec_last_index` |  |
| `Raft::pass_election_timeout` | third_party/raft-rs/src/raft.rs:2849 | src/ports/raftrs/raft.rs:7396 | same | `fn pass_election_timeout(&self) -> bool` |  |  |
| `Raft::reset_randomized_election_timeout` | third_party/raft-rs/src/raft.rs:2854 | src/ports/raftrs/raft.rs:7401 | same | `fn reset_randomized_election_timeout(&mut self)` | requires `wf` |  |
| `Raft::send_timeout_now` | third_party/raft-rs/src/raft.rs:2879 | src/ports/raftrs/raft.rs:7438 | same | `fn send_timeout_now(&mut self, to: u64)` | requires `inv` |  |
| `Raft::abort_leader_transfer` | third_party/raft-rs/src/raft.rs:2885 | src/ports/raftrs/raft.rs:7450 | same | `fn abort_leader_transfer(&mut self)` | requires `wf` |  |
| `Raft::reduce_uncommitted_size` | third_party/raft-rs/src/raft.rs:2919 | src/ports/raftrs/raft.rs:7509 | same | `fn reduce_uncommitted_size(&mut self, ents: &[Entry])` | requires `wf` |  |
| `Raft::maybe_increase_uncommitted_size` | third_party/raft-rs/src/raft.rs:2940 | src/ports/raftrs/raft.rs:7533 | same | `fn maybe_increase_uncommitted_size(&mut self, ents: &[Entry]) -> bool` | requires `wf` |  |
| `Raft::uncommitted_size` | third_party/raft-rs/src/raft.rs:2946 | src/ports/raftrs/raft.rs:7543 | same | `fn uncommitted_size(&self) -> usize` |  |  |
| `Raft::maybe_free_inflight_buffers` | third_party/raft-rs/src/raft.rs:2953 | src/ports/raftrs/raft.rs:7551 | same | `fn maybe_free_inflight_buffers(&mut self)` | requires `inv` |  |
| `Raft::adjust_max_inflight_msgs` | third_party/raft-rs/src/raft.rs:2961 | src/ports/raftrs/raft.rs:7576 | same | `fn adjust_max_inflight_msgs(&mut self, target: u64, cap: usize)` | requires `inv` |  |
| `append_msg_ok` | - | src/ports/raftrs/raft.rs:421 | port-only | `fn append_msg_ok(m: &Message) -> bool` |  |  |
| `campaign_transfer_context` | - | src/ports/raftrs/raft.rs:459 | port-only | `fn campaign_transfer_context() -> crate::eraftpb::Bytes` | `external_body` |  |
| `Raft::campaign_kind` | - | src/ports/raftrs/raft.rs:3069 | port-only | `fn campaign_kind(&mut self, campaign_type: CampaignType)` | requires `inv`, `headroom`, `log_conf_free`, `log_view`, `conf_g`, `singleton_persisted` | Verified body of `campaign` (T3). |
| `Raft::conf_proposal_shape_ok` | - | src/ports/raftrs/raft.rs:3216 | port-only | `fn conf_proposal_shape_ok(e: &Entry) -> bool` |  |  |
| `Raft::valid_incoming` | - | src/ports/raftrs/raft.rs:3310 | port-only | `fn valid_incoming(&self, m: &Message) -> bool` | requires `inv`, `snapshot_ok_ghost`, `universe` |  |
| `Raft::step_checked` | - | src/ports/raftrs/raft.rs:3400 | port-only | `fn step_checked(&mut self, m: Message) -> Result<()>` | requires `inv`, `propose_in_universe`, `snapshot_ok_ghost`, `universe` | `valid_incoming` and then `step`. |


**Fields** (`raft.rs:211-312` vs upstream `raft.rs:158-260`; `Raft` at 317-338 vs 263-270):

| Field | Upstream | Port |
|---|---|---|
| `Raft.prs` | private (access through `prs()` / `mut_prs()`) | `pub` |
| `Raft.msgs`, `Raft.r` | `pub` | `pub` |
| `Raft.log`, `Raft.c`, `Raft.universe` | n/a | `pub` ghost (`Ghost<Seq<GhostEntry>>`, `Ghost<LConstants>`, `Ghost<Set<u64>>`): zero-sized, but their types come from `crate::protocol::Raft` (§6) |
| `RaftCore.{term, vote, id, read_states, raft_log, max_inflight, max_msg_size, pending_request_snapshot, state, leader_id, lead_transferee, pending_conf_index, read_only, election_elapsed, check_quorum, pre_vote, priority}` | `pub` | `pub`, same types |
| `RaftCore.{promotable, heartbeat_elapsed, skip_bcast_commit, batch_append, disable_proposal_forwarding, heartbeat_timeout, election_timeout, randomized_election_timeout, min_election_timeout, max_election_timeout, uncommitted_state}` | private | `pub` (`[port, T9]`) |
| `RaftCore.logger`, `RaftCore.max_committed_size_per_ready` | `pub(crate)` | `pub`; `logger` is the unit `Logger` |
| `UncommittedState` and its fields | private struct | `pub` |

`Deref<Target = RaftCore<T>> for Raft<T>` is kept (raft.rs:341-350). `DerefMut` is removed (raft.rs:354-357; port-audit §5
lines 243-245: 73 write sites rewritten to `self.r.x`). `impl<T: Storage + Send> AssertSend for Raft<T>` is kept
(raft.rs:361). The Verus build compiles it, so `Raft<T>` is still `Send` when `T: Send`.

### 3.4 RaftLog, Unstable

| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |
|---|---|---|---|---|---|---|
| `Display for RaftLog::fmt` | third_party/raft-rs/src/raft_log.rs:76 | src/ports/raftrs/raft_log.rs:91 | same | `fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result` | outside `verus!` |  |
| `RaftLog::new` | third_party/raft-rs/src/raft_log.rs:91 | src/ports/raftrs/raft_log.rs:358 | same | `fn new(store: T, logger: Logger, cfg: &Config) -> RaftLog<T>` | requires `wf`, `spec_first_index`, `spec_snapshot_index` |  |
| `RaftLog::last_term` | third_party/raft-rs/src/raft_log.rs:111 | src/ports/raftrs/raft_log.rs:393 | same | `fn last_term(&self) -> u64` | requires `wf` |  |
| `RaftLog::store` | third_party/raft-rs/src/raft_log.rs:124 | src/ports/raftrs/raft_log.rs:410 | same | `fn store(&self) -> &T` |  |  |
| `RaftLog::mut_store` | third_party/raft-rs/src/raft_log.rs:130 | src/ports/raftrs/raft_log.rs:424 | same | `fn mut_store(&mut self) -> &mut T` | outside `verus!` |  |
| `RaftLog::term` | third_party/raft-rs/src/raft_log.rs:135 | src/ports/raftrs/raft_log.rs:433 | same | `fn term(&self, idx: u64) -> Result<u64>` | requires `wf` |  |
| `RaftLog::first_index` | third_party/raft-rs/src/raft_log.rs:160 | src/ports/raftrs/raft_log.rs:473 | same | `fn first_index(&self) -> u64` | requires `wf` |  |
| `RaftLog::last_index` | third_party/raft-rs/src/raft_log.rs:172 | src/ports/raftrs/raft_log.rs:488 | same | `fn last_index(&self) -> u64` | requires `wf` |  |
| `RaftLog::find_conflict` | third_party/raft-rs/src/raft_log.rs:195 | src/ports/raftrs/raft_log.rs:514 | same | `fn find_conflict(&self, ents: &[Entry]) -> u64` | requires `wf`, `spec_first_index` |  |
| `RaftLog::find_conflict_by_term` | third_party/raft-rs/src/raft_log.rs:222 | src/ports/raftrs/raft_log.rs:577 | same | `fn find_conflict_by_term(&self, index: u64, term: u64) -> (u64, Option<u64>)` | requires `wf` |  |
| `RaftLog::match_term` | third_party/raft-rs/src/raft_log.rs:251 | src/ports/raftrs/raft_log.rs:621 | same | `fn match_term(&self, idx: u64, term: u64) -> bool` | requires `wf` |  |
| `RaftLog::maybe_append` | third_party/raft-rs/src/raft_log.rs:262 | src/ports/raftrs/raft_log.rs:641 | same | `fn maybe_append(&mut self, idx: u64, term: u64, committed: u64, ents: &[Entry]) -> Option<(u64, u64)>` | requires `wf` |  |
| `RaftLog::commit_to` | third_party/raft-rs/src/raft_log.rs:299 | src/ports/raftrs/raft_log.rs:784 | same | `fn commit_to(&mut self, to_commit: u64)` | requires `wf`, `spec_last_index` |  |
| `RaftLog::applied_to` | third_party/raft-rs/src/raft_log.rs:322 | src/ports/raftrs/raft_log.rs:814 | same | `fn applied_to(&mut self, idx: u64)` | requires `wf` |  |
| `RaftLog::applied` | third_party/raft-rs/src/raft_log.rs:346 | src/ports/raftrs/raft_log.rs:851 | same | `fn applied(&self) -> u64` |  |  |
| `RaftLog::stable_entries` | third_party/raft-rs/src/raft_log.rs:352 | src/ports/raftrs/raft_log.rs:857 | same | `fn stable_entries(&mut self, index: u64, term: u64)` | requires `wf`, `spec_last_index`, `last`, `persisted_window_matches` |  |
| `RaftLog::stable_snap` | third_party/raft-rs/src/raft_log.rs:357 | src/ports/raftrs/raft_log.rs:885 | same | `fn stable_snap(&mut self, index: u64)` | requires `wf`, `spec_snapshot_index`, `spec_first_index`, `spec_last_index`, `persisted_snapshot_matches` |  |
| `RaftLog::unstable` | third_party/raft-rs/src/raft_log.rs:362 | src/ports/raftrs/raft_log.rs:957 | same | `fn unstable(&self) -> &Unstable` |  |  |
| `RaftLog::unstable_entries` | third_party/raft-rs/src/raft_log.rs:367 | src/ports/raftrs/raft_log.rs:962 | same | `fn unstable_entries(&self) -> &[Entry]` |  |  |
| `RaftLog::unstable_snapshot` | third_party/raft-rs/src/raft_log.rs:372 | src/ports/raftrs/raft_log.rs:969 | same | `fn unstable_snapshot(&self) -> &Option<Snapshot>` |  |  |
| `RaftLog::append` | third_party/raft-rs/src/raft_log.rs:377 | src/ports/raftrs/raft_log.rs:976 | same | `fn append(&mut self, ents: &[Entry]) -> u64` | requires `wf`, `spec_last_index` |  |
| `RaftLog::entries` | third_party/raft-rs/src/raft_log.rs:401 | src/ports/raftrs/raft_log.rs:1060 | same | `fn entries(&self, idx: u64, max_size: impl Into<Option<u64>>, context: GetEntriesContext) -> Result<Vec<Entry>>` | requires `wf`, `spec_last_index` |  |
| `RaftLog::all_entries` | third_party/raft-rs/src/raft_log.rs:417 | src/ports/raftrs/raft_log.rs:1137 | same | `fn all_entries(&self) -> Vec<Entry>` | outside `verus!` |  |
| `RaftLog::is_up_to_date` | third_party/raft-rs/src/raft_log.rs:437 | src/ports/raftrs/raft_log.rs:1162 | same | `fn is_up_to_date(&self, last_index: u64, term: u64) -> bool` | requires `wf` |  |
| `RaftLog::next_entries_since` | third_party/raft-rs/src/raft_log.rs:442 | src/ports/raftrs/raft_log.rs:1174 | same | `fn next_entries_since(&self, since_idx: u64, max_size: Option<u64>) -> Option<Vec<Entry>>` | requires `wf`, `synchronous` |  |
| `RaftLog::next_entries` | third_party/raft-rs/src/raft_log.rs:470 | src/ports/raftrs/raft_log.rs:1222 | same | `fn next_entries(&self, max_size: Option<u64>) -> Option<Vec<Entry>>` | requires `wf`, `synchronous` |  |
| `RaftLog::has_next_entries_since` | third_party/raft-rs/src/raft_log.rs:476 | src/ports/raftrs/raft_log.rs:1230 | same | `fn has_next_entries_since(&self, since_idx: u64) -> bool` | requires `wf` |  |
| `RaftLog::has_next_entries` | third_party/raft-rs/src/raft_log.rs:483 | src/ports/raftrs/raft_log.rs:1240 | same | `fn has_next_entries(&self) -> bool` | requires `wf` |  |
| `RaftLog::snapshot` | third_party/raft-rs/src/raft_log.rs:488 | src/ports/raftrs/raft_log.rs:1256 | differs | `fn snapshot(&self, request_index: u64, to: u64) -> Result<Snapshot>`<br>port: `fn snapshot(&self, request_index: u64, to: u64, Ghost(base): Ghost<Seq<LLogEntry>>) -> Result<Snapshot>` | requires `wf`, `spec_snapshot_index`, `spec_hard_state`, `spec_last_index`, `spec_first_index` | Extra `Ghost(base): Ghost<Seq<LLogEntry>>` (A14 H3). Requires `request_index == 0`, so snapshot requests are gated. |
| `RaftLog::maybe_commit` | third_party/raft-rs/src/raft_log.rs:525 | src/ports/raftrs/raft_log.rs:1375 | same | `fn maybe_commit(&mut self, max_index: u64, term: u64) -> bool` | requires `wf` |  |
| `RaftLog::maybe_persist` | third_party/raft-rs/src/raft_log.rs:540 | src/ports/raftrs/raft_log.rs:1406 | same | `fn maybe_persist(&mut self, index: u64, term: u64) -> bool` | requires `wf` |  |
| `RaftLog::maybe_persist_snap` | third_party/raft-rs/src/raft_log.rs:572 | src/ports/raftrs/raft_log.rs:1447 | same | `fn maybe_persist_snap(&mut self, index: u64) -> bool` | requires `wf` |  |
| `RaftLog::slice` | third_party/raft-rs/src/raft_log.rs:638 | src/ports/raftrs/raft_log.rs:1535 | same | `fn slice(&self, low: u64, high: u64, max_size: impl Into<Option<u64>>, context: GetEntriesContext) -> Result<Vec<Entry>>` | requires `wf`, `spec_last_index` |  |
| `RaftLog::restore` | third_party/raft-rs/src/raft_log.rs:688 | src/ports/raftrs/raft_log.rs:1661 | same | `fn restore(&mut self, snapshot: Snapshot)` | requires `wf`, `prefix_ok` |  |
| `RaftLog::commit_info` | third_party/raft-rs/src/raft_log.rs:712 | src/ports/raftrs/raft_log.rs:1717 | same | `fn commit_info(&self) -> (u64, u64)` | requires `wf` |  |
| `RaftLog::entries_opt` | - | src/ports/raftrs/raft_log.rs:1084 | port-only | `fn entries_opt(&self, idx: u64, max_size: Option<u64>, context: GetEntriesContext) -> Result<Vec<Entry>>` | requires `wf`, `spec_last_index` | `Option` twin of `entries`; `entries` calls it (port-audit §4.1, A3 `maybe_send_append` row). |
| `RaftLog::slice_opt` | - | src/ports/raftrs/raft_log.rs:1568 | port-only | `fn slice_opt(&self, low: u64, high: u64, max_size: Option<u64>, context: GetEntriesContext) -> Result<Vec<Entry>>` | requires `wf`, `spec_last_index` | `Option` twin of `slice`. |
| `Unstable::new` | third_party/raft-rs/src/log_unstable.rs:55 | src/ports/raftrs/log_unstable.rs:81 | same | `fn new(offset: u64, logger: Logger) -> Unstable` | requires `offset >= 1` |  |
| `Unstable::maybe_first_index` | third_party/raft-rs/src/log_unstable.rs:67 | src/ports/raftrs/log_unstable.rs:96 | same | `fn maybe_first_index(&self) -> Option<u64>` | requires `wf` |  |
| `Unstable::maybe_last_index` | third_party/raft-rs/src/log_unstable.rs:74 | src/ports/raftrs/log_unstable.rs:108 | same | `fn maybe_last_index(&self) -> Option<u64>` | requires `wf` |  |
| `Unstable::maybe_term` | third_party/raft-rs/src/log_unstable.rs:82 | src/ports/raftrs/log_unstable.rs:122 | same | `fn maybe_term(&self, idx: u64) -> Option<u64>` | requires `wf` |  |
| `Unstable::release_entry_buffer` | third_party/raft-rs/src/log_unstable.rs:106 | src/ports/raftrs/log_unstable.rs:161 | same | `fn release_entry_buffer(&mut self)` | requires `wf` |  |
| `Unstable::stable_entries` | third_party/raft-rs/src/log_unstable.rs:129 | src/ports/raftrs/log_unstable.rs:195 | same | `fn stable_entries(&mut self, index: u64, term: u64)` | requires `wf`, `last` |  |
| `Unstable::stable_snap` | third_party/raft-rs/src/log_unstable.rs:158 | src/ports/raftrs/log_unstable.rs:237 | same | `fn stable_snap(&mut self, index: u64)` | requires `wf` |  |
| `Unstable::restore` | third_party/raft-rs/src/log_unstable.rs:179 | src/ports/raftrs/log_unstable.rs:264 | same | `fn restore(&mut self, snap: Snapshot)` | requires `wf`, `prefix_ok` |  |
| `Unstable::truncate_and_append` | third_party/raft-rs/src/log_unstable.rs:192 | src/ports/raftrs/log_unstable.rs:285 | same | `fn truncate_and_append(&mut self, ents: &[Entry])` | requires `wf` |  |
| `Unstable::slice` | third_party/raft-rs/src/log_unstable.rs:223 | src/ports/raftrs/log_unstable.rs:387 | same | `fn slice(&self, lo: u64, hi: u64) -> &[Entry]` | requires `wf` |  |
| `Unstable::must_check_outofbounds` | third_party/raft-rs/src/log_unstable.rs:233 | src/ports/raftrs/log_unstable.rs:402 | same | `fn must_check_outofbounds(&self, lo: u64, hi: u64)` | requires `wf` |  |


**Fields.** `RaftLog` has `store, unstable, committed, persisted, applied, max_apply_unpersisted_log_limit` on both
sides, all `pub`, plus the ghost `universe: Ghost<Set<u64>>` in the port (raft_log.rs:42-56 vs 33-46). `Unstable`
has `snapshot, entries, entries_size, offset, logger` on both sides (log_unstable.rs:44 vs 36). The difference is
the types: the port's `Snapshot` and `Entry`, and the unit `Logger`.

### 3.5 Tracker

| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |
|---|---|---|---|---|---|---|
| `std::fmt::Display for Configuration::fmt` | third_party/raft-rs/src/tracker.rs:94 | src/ports/raftrs/tracker.rs:111 | same | `fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result` | outside `verus!` |  |
| `Configuration::new` | third_party/raft-rs/src/tracker.rs:137 | src/ports/raftrs/tracker.rs:156 | same | `fn new(voters: impl IntoIterator<Item = u64>, learners: impl IntoIterator<Item = u64>) -> Self` | outside `verus!` |  |
| `Configuration::to_conf_state` | third_party/raft-rs/src/tracker.rs:159 | src/ports/raftrs/tracker.rs:190 | same | `fn to_conf_state(&self) -> ConfState` |  |  |
| `AckedIndexer for ProgressMap::acked_index` | third_party/raft-rs/src/tracker.rs:181 | src/ports/raftrs/tracker.rs:227 | same | `fn acked_index(&self, voter_id: u64) -> Option<Index>` |  |  |
| `ProgressTracker::new` | third_party/raft-rs/src/tracker.rs:209 | src/ports/raftrs/tracker.rs:278 | same | `fn new(max_inflight: usize) -> Self` | requires `max_inflight <= usize::MAX / 2` |  |
| `ProgressTracker::with_capacity` | third_party/raft-rs/src/tracker.rs:214 | src/ports/raftrs/tracker.rs:286 | same | `fn with_capacity(voters: usize, learners: usize, max_inflight: usize) -> Self` | requires `max_inflight <= usize::MAX / 2` |  |
| `ProgressTracker::enable_group_commit` | third_party/raft-rs/src/tracker.rs:228 | src/ports/raftrs/tracker.rs:305 | same | `fn enable_group_commit(&mut self, enable: bool)` |  |  |
| `ProgressTracker::group_commit` | third_party/raft-rs/src/tracker.rs:233 | src/ports/raftrs/tracker.rs:312 | same | `fn group_commit(&self) -> bool` |  |  |
| `ProgressTracker::is_singleton` | third_party/raft-rs/src/tracker.rs:245 | src/ports/raftrs/tracker.rs:342 | same | `fn is_singleton(&self) -> bool` |  |  |
| `ProgressTracker::get` | third_party/raft-rs/src/tracker.rs:251 | src/ports/raftrs/tracker.rs:350 | same | `fn get(&self, id: u64) -> Option<&Progress>` |  |  |
| `ProgressTracker::get_mut` | third_party/raft-rs/src/tracker.rs:257 | src/ports/raftrs/tracker.rs:363 | same | `fn get_mut(&mut self, id: u64) -> Option<&mut Progress>` |  |  |
| `ProgressTracker::iter` | third_party/raft-rs/src/tracker.rs:266 | src/ports/raftrs/tracker.rs:402 | differs | `fn iter(&self) -> impl ExactSizeIterator<Item = (&u64, &Progress)>`<br>port: `fn iter<'a>(&'a self) -> std::collections::hash_map::Iter<'a, u64, Progress>` |  | Concrete `hash_map::Iter` instead of `impl ExactSizeIterator` (T3, `tracker.rs:400`). Source-compatible for callers. |
| `ProgressTracker::iter_mut` | third_party/raft-rs/src/tracker.rs:275 | src/ports/raftrs/tracker.rs:419 | same | `fn iter_mut(&mut self) -> impl ExactSizeIterator<Item = (&u64, &mut Progress)>` | outside `verus!` | Plain Rust (it cannot be modelled), same. |
| `ProgressTracker::maximal_committed_index` | third_party/raft-rs/src/tracker.rs:284 | src/ports/raftrs/tracker.rs:436 | same | `fn maximal_committed_index(&mut self) -> (u64, bool)` |  |  |
| `ProgressTracker::reset_votes` | third_party/raft-rs/src/tracker.rs:291 | src/ports/raftrs/tracker.rs:480 | same | `fn reset_votes(&mut self)` |  |  |
| `ProgressTracker::record_vote` | third_party/raft-rs/src/tracker.rs:297 | src/ports/raftrs/tracker.rs:493 | same | `fn record_vote(&mut self, id: u64, vote: bool)` |  |  |
| `ProgressTracker::tally_votes` | third_party/raft-rs/src/tracker.rs:303 | src/ports/raftrs/tracker.rs:505 | same | `fn tally_votes(&self) -> (usize, usize, VoteResult)` |  |  |
| `ProgressTracker::vote_result` | third_party/raft-rs/src/tracker.rs:328 | src/ports/raftrs/tracker.rs:583 | same | `fn vote_result(&self, votes: &HashMap<u64, bool>) -> VoteResult` |  |  |
| `ProgressTracker::quorum_recently_active` | third_party/raft-rs/src/tracker.rs:336 | src/ports/raftrs/tracker.rs:608 | same | `fn quorum_recently_active(&mut self, perspective_of: u64) -> bool` | requires `wf` |  |
| `ProgressTracker::has_quorum` | third_party/raft-rs/src/tracker.rs:357 | src/ports/raftrs/tracker.rs:671 | same | `fn has_quorum(&self, potential_quorum: &HashSet<u64>) -> bool` |  | `&HashSet<u64>` uses the port's hasher `shims::fx::FxBuildHasher` (`mod.rs:160`), not `BuildHasherDefault<fxhash::FxHasher>`. A set built by the caller with fxhash's hasher does not type-check. |
| `ProgressTracker::apply_conf` | third_party/raft-rs/src/tracker.rs:370 | src/ports/raftrs/tracker.rs:852 | same | `fn apply_conf(&mut self, conf: Configuration, changes: MapChange, next_idx: u64)` | requires `wf` |  |
| `Configuration::voters` | - | src/ports/raftrs/tracker.rs:100 | same (getset-generated upstream) | `fn voters(&self) -> &JointConfig` |  | Hand-written in place of getset's `#[get = "pub"]` (T9, port-audit §4.1 tracker.rs row). Same signature as the generated getter. |
| `Configuration::learners` | - | src/ports/raftrs/tracker.rs:101 | same (getset-generated upstream) | `fn learners(&self) -> &HashSet<u64>` |  | As `voters`. |
| `Configuration::learners_next` | - | src/ports/raftrs/tracker.rs:102 | same (getset-generated upstream) | `fn learners_next(&self) -> &HashSet<u64>` |  | As `voters`. |
| `Configuration::auto_leave` | - | src/ports/raftrs/tracker.rs:103 | same (getset-generated upstream) | `fn auto_leave(&self) -> &bool` |  | As `voters`. |
| `ProgressTracker::conf` | - | src/ports/raftrs/tracker.rs:270 | same (getset-generated upstream) | `fn conf(&self) -> &Configuration` |  | As `voters` (getset). |
| `ProgressTracker::votes` | - | src/ports/raftrs/tracker.rs:272 | same (getset-generated upstream) | `fn votes(&self) -> &HashMap<u64, bool>` |  | As `voters` (getset). |
| `Progress::new` | third_party/raft-rs/src/tracker/progress.rs:60 | src/ports/raftrs/tracker/progress.rs:79 | same | `fn new(next_idx: u64, ins_size: usize) -> Self` | requires `ins_size <= usize::MAX / 2, next_idx >= 1` |  |
| `Progress::become_probe` | third_party/raft-rs/src/tracker/progress.rs:94 | src/ports/raftrs/tracker/progress.rs:128 | same | `fn become_probe(&mut self)` | requires `wf` |  |
| `Progress::become_replicate` | third_party/raft-rs/src/tracker/progress.rs:110 | src/ports/raftrs/tracker/progress.rs:153 | same | `fn become_replicate(&mut self)` | requires `wf` |  |
| `Progress::become_snapshot` | third_party/raft-rs/src/tracker/progress.rs:117 | src/ports/raftrs/tracker/progress.rs:165 | same | `fn become_snapshot(&mut self, snapshot_idx: u64)` | requires `wf` |  |
| `Progress::snapshot_failure` | third_party/raft-rs/src/tracker/progress.rs:124 | src/ports/raftrs/tracker/progress.rs:177 | same | `fn snapshot_failure(&mut self)` |  |  |
| `Progress::is_snapshot_caught_up` | third_party/raft-rs/src/tracker/progress.rs:130 | src/ports/raftrs/tracker/progress.rs:185 | same | `fn is_snapshot_caught_up(&self) -> bool` |  |  |
| `Progress::maybe_update` | third_party/raft-rs/src/tracker/progress.rs:136 | src/ports/raftrs/tracker/progress.rs:193 | same | `fn maybe_update(&mut self, n: u64) -> bool` | requires `wf` |  |
| `Progress::update_committed` | third_party/raft-rs/src/tracker/progress.rs:151 | src/ports/raftrs/tracker/progress.rs:217 | same | `fn update_committed(&mut self, committed_index: u64)` |  |  |
| `Progress::optimistic_update` | third_party/raft-rs/src/tracker/progress.rs:159 | src/ports/raftrs/tracker/progress.rs:227 | same | `fn optimistic_update(&mut self, n: u64)` | requires `n < u64::MAX` |  |
| `Progress::maybe_decr_to` | third_party/raft-rs/src/tracker/progress.rs:166 | src/ports/raftrs/tracker/progress.rs:237 | same | `fn maybe_decr_to(&mut self, rejected: u64, match_hint: u64, request_snapshot: u64) -> bool` | requires `wf` |  |
| `Progress::is_paused` | third_party/raft-rs/src/tracker/progress.rs:208 | src/ports/raftrs/tracker/progress.rs:293 | same | `fn is_paused(&self) -> bool` |  |  |
| `Progress::resume` | third_party/raft-rs/src/tracker/progress.rs:218 | src/ports/raftrs/tracker/progress.rs:311 | same | `fn resume(&mut self)` |  |  |
| `Progress::pause` | third_party/raft-rs/src/tracker/progress.rs:224 | src/ports/raftrs/tracker/progress.rs:319 | same | `fn pause(&mut self)` |  |  |
| `Progress::update_state` | third_party/raft-rs/src/tracker/progress.rs:229 | src/ports/raftrs/tracker/progress.rs:326 | same | `fn update_state(&mut self, last: u64)` | requires `wf`, `spec_full` |  |
| `Inflights::new` | third_party/raft-rs/src/tracker/inflights.rs:39 | src/ports/raftrs/tracker/inflights.rs:68 | same | `fn new(cap: usize) -> Inflights` | requires `cap <= usize::MAX / 2` |  |
| `Inflights::set_cap` | third_party/raft-rs/src/tracker/inflights.rs:51 | src/ports/raftrs/tracker/inflights.rs:83 | same | `fn set_cap(&mut self, incoming_cap: usize)` | requires `wf` |  |
| `Inflights::full` | third_party/raft-rs/src/tracker/inflights.rs:87 | src/ports/raftrs/tracker/inflights.rs:129 | same | `fn full(&self) -> bool` |  |  |
| `Inflights::add` | third_party/raft-rs/src/tracker/inflights.rs:92 | src/ports/raftrs/tracker/inflights.rs:137 | same | `fn add(&mut self, inflight: u64)` | requires `wf`, `spec_full` |  |
| `Inflights::free_to` | third_party/raft-rs/src/tracker/inflights.rs:118 | src/ports/raftrs/tracker/inflights.rs:166 | same | `fn free_to(&mut self, to: u64)` | requires `wf` |  |
| `Inflights::free_first_one` | third_party/raft-rs/src/tracker/inflights.rs:156 | src/ports/raftrs/tracker/inflights.rs:218 | same | `fn free_first_one(&mut self)` | requires `wf` |  |
| `Inflights::reset` | third_party/raft-rs/src/tracker/inflights.rs:165 | src/ports/raftrs/tracker/inflights.rs:230 | same | `fn reset(&mut self)` | requires `wf` |  |
| `Inflights::count` | third_party/raft-rs/src/tracker/inflights.rs:175 | src/ports/raftrs/tracker/inflights.rs:243 | same | `fn count(&self) -> usize` |  |  |
| `Inflights::buffer_capacity` | third_party/raft-rs/src/tracker/inflights.rs:182 | src/ports/raftrs/tracker/inflights.rs:250 | same | `fn buffer_capacity(&self) -> usize` |  |  |
| `Inflights::buffer_is_allocated` | third_party/raft-rs/src/tracker/inflights.rs:189 | src/ports/raftrs/tracker/inflights.rs:257 | same | `fn buffer_is_allocated(&self) -> bool` |  |  |
| `Inflights::maybe_free_buffer` | third_party/raft-rs/src/tracker/inflights.rs:195 | src/ports/raftrs/tracker/inflights.rs:263 | same | `fn maybe_free_buffer(&mut self)` | requires `wf` |  |
| `Display for ProgressState::fmt` | third_party/raft-rs/src/tracker/state.rs:33 | src/ports/raftrs/tracker/state.rs:52 | same | `fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result` | outside `verus!` |  |
| `Default for ProgressState::default` | - | src/ports/raftrs/tracker/state.rs:42 | same (derived upstream, hand-written here) | `fn default() -> ProgressState` |  |  |


**Fields.**
- `tracker::Configuration`: upstream has `pub(crate) voters, learners, learners_next, auto_leave` with
  `#[get = "pub"]`; the port makes them `pub` and writes the getters out (tracker.rs:45-104).
- `ProgressTracker`: upstream fields `progress`, `conf`, `votes`, `max_inflight`, `group_commit` are private, with
  getset getters; all are `pub` in the port (tracker.rs:247-253). The getters are written out at tracker.rs:268-273.
  `max_inflight()` stays `pub(crate)`.
- `Progress` and `Inflights`: field lists are byte-identical (diffed).
- `ProgressState`: same variants; `Default` is hand-written.
- `ProgressMap = HashMap<u64, Progress>` is the same alias, but with the port's hasher.
- `JointConfig` / `MajorityConfig`: struct definitions are identical (diffed). `Deref`/`DerefMut` to `HashSet<u64>`
  are kept (majority.rs:528, 543; `DerefMut` is outside `verus!`).

### 3.6 Quorum

| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |
|---|---|---|---|---|---|---|
| `std::fmt::Display for Configuration::fmt` | third_party/raft-rs/src/quorum/majority.rs:19 | src/ports/raftrs/quorum/majority.rs:32 | same | `fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result` | outside `verus!` |  |
| `Configuration::new` | third_party/raft-rs/src/quorum/majority.rs:34 | src/ports/raftrs/quorum/majority.rs:49 | same | `fn new(voters: HashSet<u64>) -> Configuration` |  |  |
| `Configuration::with_capacity` | third_party/raft-rs/src/quorum/majority.rs:39 | src/ports/raftrs/quorum/majority.rs:90 | same | `fn with_capacity(cap: usize) -> Configuration` |  |  |
| `Configuration::ids` | third_party/raft-rs/src/quorum/majority.rs:46 | src/ports/raftrs/quorum/majority.rs:100 | same | `fn ids(&self) -> Iter<'_, u64>` |  |  |
| `Configuration::slice` | third_party/raft-rs/src/quorum/majority.rs:51 | src/ports/raftrs/quorum/majority.rs:105 | same | `fn slice(&self) -> Vec<u64>` |  |  |
| `Configuration::raw_slice` | third_party/raft-rs/src/quorum/majority.rs:58 | src/ports/raftrs/quorum/majority.rs:112 | same | `fn raw_slice(&self) -> Vec<u64>` |  |  |
| `Configuration::committed_index` | third_party/raft-rs/src/quorum/majority.rs:70 | src/ports/raftrs/quorum/majority.rs:130 | same | `fn committed_index(&self, use_group_commit: bool, l: &impl AckedIndexer) -> (u64, bool)` |  |  |
| `Configuration::vote_result` | third_party/raft-rs/src/quorum/majority.rs:130 | src/ports/raftrs/quorum/majority.rs:316 | differs | `fn vote_result(&self, check: impl Fn(u64) -> Option<bool>) -> VoteResult`<br>port: `fn vote_result(&self, check: impl Fn(u64) -> Option<bool>, Ghost(f): Ghost<spec_fn(u64) -> Option<bool>>) -> VoteResult` | requires `forall\|id: u64\| #[trigger] check.requires((id,)), forall\|id:...` | Extra `Ghost(f): Ghost<spec_fn(u64) -> Option<bool>>` (port-audit §4.1, A3 row). |
| `Deref for Configuration::deref` | third_party/raft-rs/src/quorum/majority.rs:245 | src/ports/raftrs/quorum/majority.rs:532 | same | `fn deref(&self) -> &HashSet<u64>` |  |  |
| `DerefMut for Configuration::deref_mut` | third_party/raft-rs/src/quorum/majority.rs:252 | src/ports/raftrs/quorum/majority.rs:545 | same | `fn deref_mut(&mut self) -> &mut HashSet<u64>` | outside `verus!` |  |
| `Configuration::contains_id` | - | src/ports/raftrs/quorum/majority.rs:58 | port-only | `fn contains_id(&self, id: u64) -> bool` |  |  |
| `Configuration::insert_id` | - | src/ports/raftrs/quorum/majority.rs:66 | port-only | `fn insert_id(&mut self, id: u64)` |  |  |
| `Configuration::remove_id` | - | src/ports/raftrs/quorum/majority.rs:72 | port-only | `fn remove_id(&mut self, id: u64)` |  |  |
| `Configuration::extend_from` | - | src/ports/raftrs/quorum/majority.rs:83 | port-only | `fn extend_from(&mut self, other: &Configuration)` | `external_body` |  |
| `Configuration::clear` | - | src/ports/raftrs/quorum/majority.rs:521 | port-only | `fn clear(&mut self)` |  |  |
| `Configuration::new` | third_party/raft-rs/src/quorum/joint.rs:19 | src/ports/raftrs/quorum/joint.rs:72 | same | `fn new(voters: HashSet<u64>) -> Configuration` |  |  |
| `Configuration::with_capacity` | third_party/raft-rs/src/quorum/joint.rs:35 | src/ports/raftrs/quorum/joint.rs:88 | same | `fn with_capacity(cap: usize) -> Configuration` |  |  |
| `Configuration::committed_index` | third_party/raft-rs/src/quorum/joint.rs:47 | src/ports/raftrs/quorum/joint.rs:102 | same | `fn committed_index(&self, use_group_commit: bool, l: &impl AckedIndexer) -> (u64, bool)` |  |  |
| `Configuration::vote_result` | third_party/raft-rs/src/quorum/joint.rs:56 | src/ports/raftrs/quorum/joint.rs:124 | differs | `fn vote_result(&self, check: impl Fn(u64) -> Option<bool>) -> VoteResult`<br>port: `fn vote_result(&self, check: impl Fn(u64) -> Option<bool>, Ghost(f): Ghost<spec_fn(u64) -> Option<bool>>) -> VoteResult` | requires `forall\|id: u64\| #[trigger] check.requires((id,)), forall\|id:...` | As MajorityConfig. |
| `Configuration::clear` | third_party/raft-rs/src/quorum/joint.rs:70 | src/ports/raftrs/quorum/joint.rs:149 | same | `fn clear(&mut self)` |  |  |
| `Configuration::is_singleton` | third_party/raft-rs/src/quorum/joint.rs:77 | src/ports/raftrs/quorum/joint.rs:157 | same | `fn is_singleton(&self) -> bool` |  |  |
| `Configuration::ids` | third_party/raft-rs/src/quorum/joint.rs:82 | src/ports/raftrs/quorum/joint.rs:172 | same | `fn ids(&self) -> Union<'_>` |  |  |
| `Configuration::contains` | third_party/raft-rs/src/quorum/joint.rs:88 | src/ports/raftrs/quorum/joint.rs:178 | same | `fn contains(&self, id: u64) -> bool` |  |  |
| `Configuration::incoming_is_empty` | - | src/ports/raftrs/quorum/joint.rs:46 | port-only | `fn incoming_is_empty(&self) -> bool` |  |  |
| `Configuration::outgoing_is_empty` | - | src/ports/raftrs/quorum/joint.rs:56 | port-only | `fn outgoing_is_empty(&self) -> bool` |  |  |
| `Configuration::incoming_len` | - | src/ports/raftrs/quorum/joint.rs:165 | port-only | `fn incoming_len(&self) -> usize` |  |  |


### 3.7 Storage, RaftState, GetEntriesContext, MemStorage

**The `Storage` trait.**

| Method | Upstream (storage.rs) | Port (storage.rs) | Exec signature | Port adds |
|---|---|---|---|---|
| `initial_state(&self) -> Result<RaftState>` | 112 | 171 | same | `requires wf`; `ensures` it returns the stored hard state and conf state |
| `entries(&self, low, high, max_size: impl Into<Option<u64>>, context: GetEntriesContext) -> Result<Vec<Entry>>` | 128 | 190 | same | `requires low < high <= last+1`; `ensures`: contiguous from `low`, contents equal the stored entries, never `Compacted`/`Unavailable` inside the window, at least one entry, `Ok` when `synchronous()` |
| `term(&self, idx) -> Result<u64>` | 140 | 222 | same | `ensures`: the stored term; the only errors are `Compacted`/`Unavailable` |
| `first_index(&self) -> Result<u64>` | 147 | 244 | same | `ensures Ok`, index facts |
| `last_index(&self) -> Result<u64>` | 150 | 263 | same | `ensures Ok`, `< u64::MAX` |
| `snapshot(&self, request_index, to) -> Result<Snapshot>` | 159 | 282 | same | `requires` commit inside the stored window; `ensures` the snapshot is at the commit index with the stored conf state, and the only error is `SnapshotTemporarilyUnavailable` |
| `spec fn wf, spec_first_index, spec_last_index, spec_snapshot_index, spec_conf_state, spec_entry_term, spec_entry_data, spec_entry_type, spec_hard_state, synchronous` | n/a | 127-164 | ghost | erased in a cargo build |
| `proof fn lemma_index_facts` | n/a | 255 | ghost | erased in a cargo build |

So the exec surface of the trait is **the same six methods with the same signatures**. What differs is the types:
the port's `Entry`, `Snapshot`, `HardState` and `ConfState`, and the port's `Error`. The contracts are host
obligations (audit-surface.md "Host contracts"); nothing checks them at run time.

In a plain cargo build (Verus `EraseAll`), spec and proof trait items are removed from the trait and from its impls
(`syntax.rs:2439-2452`, `2343-2361`). A `Storage` impl written in plain Rust outside `verus!` therefore needs only the
six methods. Under `verus --compile --no-verify` (`Erase` mode) the spec methods stay as abstract trait items
(`syntax_trait.rs:291-325`); there, a plain-Rust impl would not compile.

`GetEntriesContext` is identical (storage.rs:78 vs 61; `GetEntriesFor` stays `pub(crate)`). `RaftState` has the same
fields and the same `new` / `initialized`. Its `Default` is hand-written, and the getset derive had no field
attributes, so there are no generated methods on either side.

| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |
|---|---|---|---|---|---|---|
| `RaftState::new` | third_party/raft-rs/src/storage.rs:47 | src/ports/raftrs/storage.rs:64 | same | `fn new(hard_state: HardState, conf_state: ConfState) -> RaftState` |  |  |
| `RaftState::initialized` | third_party/raft-rs/src/storage.rs:54 | src/ports/raftrs/storage.rs:71 | same | `fn initialized(&self) -> bool` |  |  |
| `GetEntriesContext::empty` | third_party/raft-rs/src/storage.rs:65 | src/ports/raftrs/storage.rs:82 | same | `fn empty(can_async: bool) -> Self` |  |  |
| `GetEntriesContext::can_async` | third_party/raft-rs/src/storage.rs:70 | src/ports/raftrs/storage.rs:87 | same | `fn can_async(&self) -> bool` |  |  |
| `MemStorageCore::set_hardstate` | third_party/raft-rs/src/storage.rs:182 | src/ports/raftrs/storage.rs:384 | same | `fn set_hardstate(&mut self, hs: HardState)` |  |  |
| `MemStorageCore::hard_state` | third_party/raft-rs/src/storage.rs:187 | src/ports/raftrs/storage.rs:391 | same | `fn hard_state(&self) -> &HardState` |  |  |
| `MemStorageCore::mut_hard_state` | third_party/raft-rs/src/storage.rs:192 | src/ports/raftrs/storage.rs:402 | same | `fn mut_hard_state(&mut self) -> &mut HardState` | outside `verus!` |  |
| `MemStorageCore::commit_to` | third_party/raft-rs/src/storage.rs:201 | src/ports/raftrs/storage.rs:416 | same | `fn commit_to(&mut self, index: u64) -> Result<()>` | requires `wf`, `spec_has_entry_at` |  |
| `MemStorageCore::set_conf_state` | third_party/raft-rs/src/storage.rs:214 | src/ports/raftrs/storage.rs:432 | same | `fn set_conf_state(&mut self, cs: ConfState)` |  |  |
| `MemStorageCore::apply_snapshot` | third_party/raft-rs/src/storage.rs:242 | src/ports/raftrs/storage.rs:482 | same | `fn apply_snapshot(&mut self, mut snapshot: Snapshot) -> Result<()>` | requires `wf`, `prefix_ok` |  |
| `MemStorageCore::compact` | third_party/raft-rs/src/storage.rs:294 | src/ports/raftrs/storage.rs:574 | same | `fn compact(&mut self, compact_index: u64) -> Result<()>` | requires `wf`, `spec_last_index` |  |
| `MemStorageCore::append` | third_party/raft-rs/src/storage.rs:321 | src/ports/raftrs/storage.rs:616 | same | `fn append(&mut self, ents: &[Entry]) -> Result<()>` | requires `wf`, `spec_first_index`, `spec_last_index` |  |
| `MemStorageCore::commit_to_and_set_conf_states` | third_party/raft-rs/src/storage.rs:348 | src/ports/raftrs/storage.rs:712 | same | `fn commit_to_and_set_conf_states(&mut self, idx: u64, cs: Option<ConfState>) -> Result<()>` | requires `wf`, `spec_has_entry_at` |  |
| `MemStorageCore::trigger_snap_unavailable` | third_party/raft-rs/src/storage.rs:357 | src/ports/raftrs/storage.rs:724 | same | `fn trigger_snap_unavailable(&mut self)` |  |  |
| `MemStorageCore::trigger_log_unavailable` | third_party/raft-rs/src/storage.rs:362 | src/ports/raftrs/storage.rs:729 | same | `fn trigger_log_unavailable(&mut self, v: bool)` |  |  |
| `MemStorageCore::take_get_entries_context` | third_party/raft-rs/src/storage.rs:367 | src/ports/raftrs/storage.rs:734 | same | `fn take_get_entries_context(&mut self) -> Option<GetEntriesContext>` |  |  |
| `MemStorage::new` | third_party/raft-rs/src/storage.rs:386 | src/ports/raftrs/storage.rs:763 | same | `fn new() -> MemStorage` |  |  |
| `MemStorage::new_with_conf_state` | third_party/raft-rs/src/storage.rs:396 | src/ports/raftrs/storage.rs:800 | same | `fn new_with_conf_state<T>(conf_state: T) -> MemStorage` | outside `verus!` | `ConfState: From<T>`, but the port's `ConfState` has only `From<(Vec<u64>, Vec<u64>)>` (`eraftpb.rs:394`). |
| `MemStorage::initialize_with_conf_state` | third_party/raft-rs/src/storage.rs:408 | src/ports/raftrs/storage.rs:812 | differs | `fn initialize_with_conf_state<T>(&self, conf_state: T)`<br>port: `fn initialize_with_conf_state<T>(&mut self, conf_state: T)` | outside `verus!` | `&mut self` (T7). |
| `MemStorage::rl` | third_party/raft-rs/src/storage.rs:425 | src/ports/raftrs/storage.rs:773 | differs | `fn rl(&self) -> RwLockReadGuard<'_, MemStorageCore>`<br>port: `fn rl(&self) -> &MemStorageCore` |  | No `Arc<RwLock<_>>` (T7, port-audit §5 line 271). Returns a plain reference, not a guard. |
| `MemStorage::wl` | third_party/raft-rs/src/storage.rs:431 | src/ports/raftrs/storage.rs:792 | differs | `fn wl(&self) -> RwLockWriteGuard<'_, MemStorageCore>`<br>port: `fn wl(&mut self) -> &mut MemStorageCore` | outside `verus!` | `&mut self` and a plain `&mut` (T7). `MemStorage: Clone` deep-copies the core; upstream's clone shares it through the `Arc`. |
| `Storage for MemStorage::initial_state` | third_party/raft-rs/src/storage.rs:438 | src/ports/raftrs/storage.rs:853 | same | `fn initial_state(&self) -> Result<RaftState>` |  |  |
| `Storage for MemStorage::entries` | third_party/raft-rs/src/storage.rs:443 | src/ports/raftrs/storage.rs:862 | same | `fn entries(&self, low: u64, high: u64, max_size: impl Into<Option<u64>>, context: GetEntriesContext) -> Result<Vec<Entry>>` |  |  |
| `Storage for MemStorage::term` | third_party/raft-rs/src/storage.rs:478 | src/ports/raftrs/storage.rs:909 | same | `fn term(&self, idx: u64) -> Result<u64>` |  |  |
| `Storage for MemStorage::first_index` | third_party/raft-rs/src/storage.rs:496 | src/ports/raftrs/storage.rs:933 | same | `fn first_index(&self) -> Result<u64>` |  |  |
| `Storage for MemStorage::last_index` | third_party/raft-rs/src/storage.rs:501 | src/ports/raftrs/storage.rs:941 | same | `fn last_index(&self) -> Result<u64>` |  |  |
| `Storage for MemStorage::snapshot` | third_party/raft-rs/src/storage.rs:506 | src/ports/raftrs/storage.rs:949 | same | `fn snapshot(&self, request_index: u64, _to: u64) -> Result<Snapshot>` |  |  |
| `Default for RaftState::default` | - | src/ports/raftrs/storage.rs:55 | same (derived upstream, hand-written here) | `fn default() -> RaftState` |  |  |
| `Default for MemStorageCore::default` | - | src/ports/raftrs/storage.rs:321 | same (derived upstream, hand-written here) | `fn default() -> MemStorageCore` |  |  |
| `Default for MemStorage::default` | - | src/ports/raftrs/storage.rs:754 | same (derived upstream, hand-written here) | `fn default() -> MemStorage` |  |  |


### 3.8 Config, errors, status, read_only, util

| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |
|---|---|---|---|---|---|---|
| `Default for Config::default` | third_party/raft-rs/src/config.rs:111 | src/ports/raftrs/config.rs:122 | same | `fn default() -> Self` |  |  |
| `Config::new` | third_party/raft-rs/src/config.rs:138 | src/ports/raftrs/config.rs:148 | same | `fn new(id: u64) -> Self` |  |  |
| `Config::min_election_tick` | third_party/raft-rs/src/config.rs:147 | src/ports/raftrs/config.rs:157 | same | `fn min_election_tick(&self) -> usize` |  |  |
| `Config::max_election_tick` | third_party/raft-rs/src/config.rs:157 | src/ports/raftrs/config.rs:178 | same | `fn max_election_tick(&self) -> usize` | requires `self.election_tick <= usize::MAX / 2` |  |
| `Config::validate` | third_party/raft-rs/src/config.rs:166 | src/ports/raftrs/config.rs:194 | same | `fn validate(&self) -> Result<()>` | requires `self.election_tick <= usize::MAX / 2` |  |
| `PartialEq for Error::eq` | third_party/raft-rs/src/errors.rs:53 | src/ports/raftrs/errors.rs:108 | same | `fn eq(&self, other: &Error) -> bool` | outside `verus!` |  |
| `PartialEq for StorageError::eq` | third_party/raft-rs/src/errors.rs:92 | src/ports/raftrs/errors.rs:171 | same | `fn eq(&self, other: &StorageError) -> bool` | outside `verus!` |  |
| `std::fmt::Display for Error::fmt` | - | src/ports/raftrs/errors.rs:70 | same (thiserror-generated upstream) | `fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result` | outside `verus!` |  |
| `From::from` | - | src/ports/raftrs/errors.rs:96 | differs (thiserror `#[from]` upstream) | `fn from(e: std::io::Error) -> Error` | outside `verus!` | Four `From` impls are hand-written (`errors.rs:95-105`, `:166-168`). `From<std::io::Error>` stores `e.to_string()` because the variant is `Io(String)`; `From<Box<dyn Error+Send+Sync>>` builds `StorageError::Other(String)`. |
| `std::fmt::Display for StorageError::fmt` | - | src/ports/raftrs/errors.rs:152 | same (thiserror-generated upstream) | `fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result` | outside `verus!` |  |
| `ReadOnly::new` | third_party/raft-rs/src/read_only.rs:68 | src/ports/raftrs/read_only.rs:368 | same | `fn new(option: ReadOnlyOption) -> ReadOnly` |  |  |
| `ReadOnly::add_request` | third_party/raft-rs/src/read_only.rs:82 | src/ports/raftrs/read_only.rs:401 | differs | `fn add_request(&mut self, index: u64, req: Message, self_id: u64)`<br>port: `fn add_request(&mut self, index: u64, req: Message, self_id: u64) -> Vec<u8>` | requires `wf` | Returns the 8-byte id it assigned (fix F9, fixes.md Finding 9). |
| `ReadOnly::recv_ack` | third_party/raft-rs/src/read_only.rs:100 | src/ports/raftrs/read_only.rs:532 | differs | `fn recv_ack(&mut self, id: u64, ctx: &[u8]) -> Option<&HashSet<u64>>`<br>port: `fn recv_ack(&mut self, id: u64, ctx: &[u8]) -> Option<HashSet<u64>>` | requires `wf` | Returns a copy of the acks, not a reference (T3, port-audit line 488). |
| `ReadOnly::advance` | third_party/raft-rs/src/read_only.rs:110 | src/ports/raftrs/read_only.rs:644 | same | `fn advance(&mut self, ctx: &[u8], logger: &Logger) -> Vec<ReadIndexStatus>` | requires `wf` |  |
| `ReadOnly::last_pending_request_ctx` | third_party/raft-rs/src/read_only.rs:128 | src/ports/raftrs/read_only.rs:832 | same | `fn last_pending_request_ctx(&self) -> Option<Vec<u8>>` |  |  |
| `ReadOnly::pending_read_count` | third_party/raft-rs/src/read_only.rs:133 | src/ports/raftrs/read_only.rs:848 | same | `fn pending_read_count(&self) -> usize` |  |  |
| `Default for ReadOnlyOption::default` | - | src/ports/raftrs/read_only.rs:59 | same (derived upstream, hand-written here) | `fn default() -> ReadOnlyOption` |  |  |
| `Status::new` | third_party/raft-rs/src/status.rs:40 | src/ports/raftrs/status.rs:45 | same | `fn new<T: Storage>(raft: &'a Raft<T>) -> Status<'a>` | outside `verus!` |  |
| `limit_size` | third_party/raft-rs/src/util.rs:51 | src/ports/raftrs/util.rs:57 | same | `fn limit_size<T: PbMessage + Clone>(entries: &mut Vec<T>, max: Option<u64>)` |  |  |
| `is_continuous_ents` | third_party/raft-rs/src/util.rs:78 | src/ports/raftrs/util.rs:111 | same | `fn is_continuous_ents(msg: &Message, ents: &[Entry]) -> bool` | requires `last` |  |
| `slog::Serializer for FormatKeyValueList::emit_arguments` | third_party/raft-rs/src/util.rs:91 | - | removed | `fn emit_arguments(&mut self, key: slog::Key, val: &fmt::Arguments) -> slog::Result` |  | `FormatKeyValueList` and `format_kv_list` are deleted (T1, port-audit §4.1 util.rs row). Both are private upstream. |
| `majority` | third_party/raft-rs/src/util.rs:117 | src/ports/raftrs/util.rs:126 | same | `fn majority(total: usize) -> usize` |  |  |
| `Union::new` | third_party/raft-rs/src/util.rs:129 | src/ports/raftrs/util.rs:145 | same | `fn new(first: &'a HashSet<u64>, second: &'a HashSet<u64>) -> Union<'a>` |  |  |
| `Union::contains` | third_party/raft-rs/src/util.rs:135 | src/ports/raftrs/util.rs:151 | same | `fn contains(&self, id: u64) -> bool` |  |  |
| `Union::iter` | third_party/raft-rs/src/util.rs:140 | src/ports/raftrs/util.rs:162 | differs | `fn iter(&self) -> impl Iterator<Item = u64> + '_`<br>port: `fn iter(&self) -> Vec<u64>` | `external_body` | `external_body`. Returns a materialized `Vec<u64>` in std's union order (T3, port-audit line 740). `for id in u.iter()` still works; iterator adapters on the result do not. |
| `Union::is_empty` | third_party/raft-rs/src/util.rs:145 | src/ports/raftrs/util.rs:173 | same | `fn is_empty(&self) -> bool` |  |  |
| `Union::len` | third_party/raft-rs/src/util.rs:152 | src/ports/raftrs/util.rs:180 | same | `fn len(&self) -> usize` |  |  |
| `entry_approximate_size` | third_party/raft-rs/src/util.rs:160 | src/ports/raftrs/util.rs:192 | same | `fn entry_approximate_size(e: &Entry) -> usize` |  |  |


**`Config`.** The 18 fields are identical (diffed; config.rs:34 vs 26). `Default`, `new`, `min_election_tick` and
`max_election_tick` are the same. `validate` has the same signature and checks. It requires
`election_tick <= usize::MAX / 2` (raft-rs's latent overflow in `max_election_tick`), and its messages come from
`config_error`, an `external_body` helper (config.rs:249-262).

**`Error` and `StorageError`** (errors.rs:17 vs 6; 133 vs 70):

| Variant | Upstream payload | Port payload |
|---|---|---|
| `Io` | `std::io::Error` (`#[from]`) | `String` (`From<io::Error>` stores `to_string()`). `PartialEq` compares the strings, upstream the `kind()` |
| `Store` | `StorageError` | `StorageError` |
| `StepLocalMsg`, `StepPeerNotFound`, `ProposalDropped`, `RequestSnapshotDropped` | unit | unit |
| `ConfigInvalid`, `ConfChangeError` | `String` | `String` |
| `CodecError` | `protobuf::ProtobufError` (`protocompat::PbError`) | the port's `PbError(String)` (eraftpb.rs:1148) |
| `Exists`, `NotExists` | `{ id: u64, set: &'static str }` | same |
| `StepInvalid`, `StepOutsideGate`, `ConfigOutsideGate`, `StoreNotEmpty`, `StoreInvalid`, `PersistContractViolated` | n/a | new (errors.rs:55-61) |
| `StorageError::{Compacted, Unavailable, LogTemporarilyUnavailable, SnapshotOutOfDate, SnapshotTemporarilyUnavailable}` | unit | unit |
| `StorageError::Other` | `Box<dyn Error + Sync + Send>` (`#[from]`) | `String` (`From<Box<..>>` stores `to_string()`) |

The `Display` texts are verbatim. `std::error::Error` is implemented by hand (T8; port-audit §4.1 errors.rs row, and §5
line 270: "the `Io/Other` payloads become String").

**`read_only`.**
- `ReadState { index, request_ctx: Vec<u8> }` has the same fields but **no `Default`**. Upstream derives it
  (read_only.rs:46 vs port 79-85).
- `ReadIndexStatus` and `ReadOnly` also lose `Default` (port 87-103).
- `ReadOnly` gains two `pub` fields, `pending_ids` and `next_id` (fix F9).
- `ReadOnlyOption` has the same variants; its `Default` (`Safe`) is hand-written.

**`util`.**
- The same as upstream: `NO_LIMIT`, `limit_size<T: PbMessage + Clone>`, `is_continuous_ents`, `majority` and
  `entry_approximate_size`. But `PbMessage` is the port's trait (eraftpb.rs:1170), implemented only for the port's
  `Entry`, `Message`, `Snapshot`, `SnapshotMetadata` and `ConfState`.
- `Union` keeps the same methods except `iter`.

### 3.9 confchange

| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |
|---|---|---|---|---|---|---|
| `IncrChangeMap::into_changes` | third_party/raft-rs/src/confchange/changer.rs:23 | src/ports/raftrs/confchange/changer.rs:256 | same | `fn into_changes(self) -> MapChange` |  |  |
| `Changer::new` | third_party/raft-rs/src/confchange/changer.rs:48 | src/ports/raftrs/confchange/changer.rs:944 | same (lifetime spelled out) | `fn new(tracker: &ProgressTracker) -> Changer<'_>`<br>port: `fn new(tracker: &'a ProgressTracker) -> Changer<'a>` |  | Lifetime written out; same type. |
| `Changer::enter_joint` | third_party/raft-rs/src/confchange/changer.rs:68 | src/ports/raftrs/confchange/changer.rs:1204 | same | `fn enter_joint(&self, auto_leave: bool, ccs: &[ConfChangeSingle]) -> Result<(Configuration, MapChange)>` | requires `spec_tracker`, `conf_shape_ok`, `gated_singles` |  |
| `Changer::leave_joint` | third_party/raft-rs/src/confchange/changer.rs:106 | src/ports/raftrs/confchange/changer.rs:1326 | same | `fn leave_joint(&self) -> Result<(Configuration, MapChange)>` | requires `spec_tracker`, `conf_shape_ok` |  |
| `Changer::simple` | third_party/raft-rs/src/confchange/changer.rs:136 | src/ports/raftrs/confchange/changer.rs:1453 | differs | `fn simple(&mut self, ccs: &[ConfChangeSingle]) -> Result<(Configuration, MapChange)>`<br>port: `fn simple(&self, ccs: &[ConfChangeSingle]) -> Result<(Configuration, MapChange)>` | requires `spec_tracker`, `conf_shape_ok` | `&self` instead of `&mut self` (T3, port-audit line 1069). Callers are unaffected. |
| `simple_gated` | - | src/ports/raftrs/confchange/changer.rs:42 | port-only | `fn simple_gated(prs: &ProgressTracker, ccs: &[ConfChangeSingle]) -> crate::Result<(Configuration, MapChange)>` | requires `conf_shape_ok` |  |
| `leave_joint_gated` | - | src/ports/raftrs/confchange/changer.rs:86 | port-only | `fn leave_joint_gated(prs: &ProgressTracker) -> crate::Result<(Configuration, MapChange)>` | requires `conf_shape_ok` |  |
| `enter_joint_gated` | - | src/ports/raftrs/confchange/changer.rs:129 | port-only | `fn enter_joint_gated(prs: &ProgressTracker, auto_leave: bool, ccs: &[ConfChangeSingle]) -> crate::Result<(Configuration, MapChange)>` | requires `conf_shape_ok`, `gated_singles` |  |
| `restore` | third_party/raft-rs/src/confchange/restore.rs:91 | src/ports/raftrs/confchange/restore.rs:401 | same | `fn restore(tracker: &mut ProgressTracker, next_idx: u64, cs: &ConfState) -> Result<()>` | requires `wf`, `empty`, `incoming_view`, `outgoing_view`, `cs_shape_ok`, `cs_ids_nonzero` | Not exported at the crate root on either side. |
| `restore_gated` | - | src/ports/raftrs/confchange/restore.rs:672 | port-only | `fn restore_gated(tracker: &mut ProgressTracker, next_idx: u64, cs: &ConfState) -> Result<()>` | requires `wf`, `empty`, `incoming_view`, `outgoing_view`, `cs_shape_ok`, `cs_ids_nonzero` |  |


`MapChangeType` and `MapChange` are the same (changer.rs:22, 28 vs 8, 14). `IncrChangeMap::into_changes` is the same.

## 4. eraftpb: the port's `eraftpb.rs` vs raft-proto's generated code

### 4.1 Definitions

raft-proto with `protobuf-codec` (TiKV's build) generates its types from `proto/proto/eraftpb.proto` with
`option (rustproto.carllerche_bytes_for_bytes_all) = true` (proto/proto/eraftpb.proto:5). As generated:
- `bytes` fields are `::bytes::Bytes`;
- repeated message fields are `::protobuf::RepeatedField<T>` (repeated `u64` fields are `Vec<u64>`);
- singular message fields are `::protobuf::SingularPtrField<T>`;
- every message has `pub unknown_fields: UnknownFields` and `pub cached_size: CachedSize`;
- messages implement `protobuf::Message` (`write_to_bytes`, `merge_from_bytes`, `compute_size`, `descriptor`, ...),
  `Clear`, `ProtobufValue` and (pingcap fork) `PbPrint`; enums implement `ProtobufEnum` (`value()`, `from_i32()`).

The port has plain structs with `pub` fields, no protobuf runtime, and a hand-written subset of the accessors.

| Message | Port (eraftpb.rs) | Generated (TiKV build, line) | Fields: port type / generated type (only where they differ) |
|---|---|---|---|
| `Entry` | 169 | 30 | `entry_type, term, index, sync_log` same; `data, context`: `Arc<Vec<u8>>` / `bytes::Bytes` |
| `SnapshotMetadata` | 421 | 402 | `conf_state`: `Option<ConfState>` / `SingularPtrField<ConfState>`; `index, term` same |
| `Snapshot` | 493 | 675 | `data`: `Arc<Vec<u8>>` / `bytes::Bytes`; `metadata`: `Option<..>` / `SingularPtrField<..>`; port-only `prefix: Ghost<Seq<LLogEntry>>` (zero-sized) |
| `Message` | 596 | 918 | the 16 proto fields are all present. `entries`: `Vec<Entry>` / `RepeatedField<Entry>`; `snapshot`: `Option<Snapshot>` / `SingularPtrField<Snapshot>`; `context`: `Arc<Vec<u8>>` / `bytes::Bytes`; the rest are the same scalars (`priority: i64`, `deprecated_priority: u64`) |
| `HardState` | 850 | 1689 | same (the port's is also `Copy`) |
| `ConfState` | 280 | 1940 | same (`Vec<u64>` x4, `auto_leave: bool`) |
| `ConfChange` | 895 | 2289 | `context`: `Vec<u8>` / `bytes::Bytes`; `change_type, node_id, id` same |
| `ConfChangeSingle` | 948 | 2580 | same |
| `ConfChangeV2` | 981 | 2790 | `changes`: `Vec<_>` / `RepeatedField<_>`; `context`: `Vec<u8>` / `bytes::Bytes` |

Neither side has `unknown_fields` or `cached_size` in the port.

**Derives.**
- The port's `Entry` derives `Debug, PartialEq`, with `Default` and `Clone` hand-written.
- `Message`, `ConfChange`, `ConfChangeSingle` and `ConfChangeV2` derive `Debug, Clone, PartialEq`.
- `Snapshot`'s `Clone`, `Debug` and `PartialEq` are hand-written on the real fields (eraftpb.rs:406-416, 829).
- There is no `impl Default for &Entry`.

**Enums.** `EntryType` (3), `MessageType` (19), `ConfChangeTransition` (3) and `ConfChangeType` (3) have the same
variant names and discriminants (eraftpb.rs:92-144 vs generated 3058-3313). They derive
`Debug, Clone, Copy, PartialEq, Eq, Hash` (plus `PartialOrd, Ord` for the first two) and `Structural`, with a
hand-written `Default`. There is no `ProtobufEnum`, so no `value()` or `from_i32()`; an `as i32` cast works on both sides.

### 4.2 Accessors

Generated accessors are `new()`, `get_x`, `set_x`, `clear_x`, `mut_x`, `take_x` and `has_x`. They were diffed per
message. The port has none of the `clear_*` accessors and no `new()`: `Entry` and `Message` have `new_()` instead,
the prost-wrapper spelling. The other gaps and changes:

| Message | Missing in the port | Different signature in the port | Port-only |
|---|---|---|---|
| `Entry` | `mut_data`, `mut_context` | `set_data(Vec<u8>)` and `set_context(Vec<u8>)` (generated: `bytes::Bytes`); `take_data`/`take_context` return `Arc<Vec<u8>>` | `compute_size` (inherent) |
| `Snapshot` | `mut_data` | `set_data(Vec<u8>)`; `take_data -> Arc<Vec<u8>>` | `set_metadata_index`, `compute_size` (`is_empty` exists on both, from raft-proto's lib.rs) |
| `SnapshotMetadata` | none | none | `compute_size` |
| `Message` | `mut_context`, `get_/set_deprecated_priority` | `set_entries(Vec<Entry>)`, `mut_entries -> &mut Vec<Entry>`, `take_entries -> Vec<Entry>` (generated: `RepeatedField<Entry>`); `set_context(Vec<u8>)`, `take_context -> Arc<Vec<u8>>` | `compute_size` |
| `HardState`, `ConfChangeSingle` | none | none | none |
| `ConfState` | none | none | `compute_size` |
| `ConfChange` | `mut_context` | `set_context(Vec<u8>)`, `take_context -> Vec<u8>` | none |
| `ConfChangeV2` | `mut_context` | `set_changes`/`mut_changes`/`take_changes` on `Vec`; `set_context(Vec<u8>)`, `take_context -> Vec<u8>` | `enter_joint`, `leave_joint` (raft-proto's confchange.rs, same) |

Free functions:
- `new_conf_change_single`, `ConfChangeI` (`into_v2`/`as_v2`/`as_v1`) and `conf_state_eq` are present
  (eraftpb.rs:1057-1137).
- `parse_conf_change` and `stringify_conf_change` (raft-proto confchange.rs:22, 51) are missing.
- raft-proto's generic `From<(Iter1, Iter2)> for ConfState` is only `From<(Vec<u64>, Vec<u64>)>` (eraftpb.rs:394, T3).
- `compute_size` reproduces the protobuf3 wire size exactly (module doc, eraftpb.rs:11-13), so that `limit_size`
  batches the same way.

### 4.3 Codec

The port has **no protobuf encoder or decoder** for any message. The only (de)serialization is `PbMessageExt` for
`ConfChange` and `ConfChangeV2` (eraftpb.rs:1213-1309), a fixed little-endian layout, and the trusted parsers
`parse_conf_change_v1/v2` (eraftpb.rs:1317-1346). The ConfChange layout is **wire-incompatible with protobuf**:
- `RawNode::propose_conf_change` writes it (raw_node.rs:1224, 1226);
- the leader parses it (`raft.rs:3220-3225`, `5252-5260`);
- TiKV's apply path decodes the entry data as protobuf.

In the proof, the codec is only uninterpreted (`spec_cc_v1/v2`, `surface/views.rs:61-63`) plus one axiom, "an empty
payload is the default message" (`axiom_spec_cc_v2_empty`), which protobuf also satisfies. Swapping the bodies of
`PbMessageExt`, `parse_conf_change_v1/v2` for protobuf should therefore change no proof. That is an inference from
`trusted.txt` and the codec's place in the proof, not checked.

### 4.4 What a conversion copies

| Field kind | raft-proto to port | port to raft-proto |
|---|---|---|
| scalars, enums | copy (enums by discriminant) | copy |
| `bytes::Bytes` to `Arc<Vec<u8>>` (`Entry.data/context`, `Message.context`, `Snapshot.data`) | `Arc::new(Vec::from(bytes))`. `Vec::from(Bytes)` reuses the buffer only when the handle is unique (bytes-1.11.1 `src/bytes.rs:1044`, `shared_to_vec_impl` copies otherwise), then one small `Arc` allocation | zero-copy with `bytes::Bytes::from_owner(W(arc))`, where `W` is a newtype implementing `AsRef<[u8]>` (bytes 1.11.1 `src/bytes.rs:250`, bound `AsRef<[u8]> + Send + 'static`; TiKV's lock has 1.11.1). Otherwise copy |
| `Vec<u8>` to `bytes::Bytes` (`ConfChange[V2].context`) | `Vec::from(bytes)` (as above) | `Bytes::from(vec)`, no copy |
| `RepeatedField<T>` to `Vec<T>` | `into_vec()`: the container moves, but each element is converted (per-entry payload as above) | `RepeatedField::from_vec`, after converting each element |
| `SingularPtrField<T>` to `Option<T>` | `into_option()` (unboxes) | `SingularPtrField::from_option` (boxes) |
| `Vec<u64>` (`ConfState`) | move | move |
| `Snapshot.prefix` | `Ghost::assume_new()` (or `..Default::default()`) | dropped |
| entry payload of `EntryConfChange`/`EntryConfChangeV2` | re-encode protobuf to the port's layout, or swap the codec (§4.3) | re-encode, or swap the codec |

The crossings for a TiKV host:
- `step(Message)` in;
- `Ready.messages`, `persisted_messages` and `LightReady.messages` out;
- `Ready.entries`, `snapshot`, `committed_entries` and `hs` out;
- `Storage::{entries, snapshot, initial_state}` in.

The likely copies are on the "in" side, and those copies sit on the hot path. TiKV's entry cache and the network
decoder probably hand out shared `Bytes`, so `Vec::from` would copy every payload fetched through `Storage::entries`
(appends to followers, committed entries) and every inbound append. Not measured.

## 5. Inside the gate, outside it, removed, stubbed

### 5.1 Inside the gate (verified)

Per gate.md, port-audit §3.2/§3.3 and fixes.md, the following are verified:
- election with pre-vote and check-quorum;
- replication with batching (`max_size_per_msg` arbitrary, A7-5);
- group commit (A7-3);
- leader transfer and proposal forwarding (A7-4);
- `skip_bcast_commit` (2026-09-24);
- priority (A7-2);
- ReadIndex with `ReadOnlyOption::Safe` (A8);
- single-node membership changes, joint consensus with the automatic leave, and learners (A9-1, A9-2);
- **snapshots and log compaction** (A10: `MsgSnapshot` is a modeled message; `report_snapshot` is inside);
- restart (`new_from_store`, A11);
- apply-unpersisted (A12, B48);
- `advance_append_async` / `on_persist_ready` (contracts verified; the host must meet `persist_contract`).

The TiKV perf plan (`docs/ghost-log/tikv/perf.md` §4) lists snapshots, joint consensus, the async Ready,
`skip_bcast_commit` and priorities as "outside the gate". The gate documents say otherwise. Two smaller notes:
- `RawNode::step_checked` does not refuse snapshots: `gated_msg_type` is `false` for every type (raw_node.rs:1077-1082).
- `step_checked` does refuse a message whose `from` the node does not track (`raft.rs:3326-3333`), for appends,
  heartbeats, snapshots, votes and read answers. A peer whose configuration does not yet contain the sender (a
  freshly created TiKV peer waiting for its first snapshot) therefore cannot receive it through `step_checked`.
  Upstream's `RawNode::step` refuses only responses from untracked peers.

### 5.2 Outside the gate: present and callable, not proved

| What | Where | How it is kept out |
|---|---|---|
| `request_snapshot` (both levels) and `send_request_snapshot` | raw_node.rs:1918; raft.rs:5955, 7458 | `external_body`, upstream's bodies; `RawNode::request_snapshot` requires `outside_gate()` (false); gate clauses `no-request-snapshot`, `no-progress-requests-snapshot` |
| `batch_append` / `try_batching` | raw_node.rs:1995; raft.rs:1510 | `try_batching` is `external_body` with upstream's body; `set_batch_append` requires `outside_gate()`; config gate `!batch_append`; gate clause `no-batching` (B6, B30) |
| asynchronous entry fetch (`on_entries_fetched`, a store returning `LogTemporarilyUnavailable`) | raw_node.rs:1287; gate clause `sync-store` | requires `outside_gate()`; the gated constructors require `store.synchronous()` |
| `ReadOnlyOption::LeaseBased` | config gate (`config_in_gate_spec`, raw_node.rs:615-622) | `new_gated`/`new_from_store` refuse it (`ConfigOutsideGate`); plain `RawNode::new` accepts it |
| membership changes naming an id outside the initial voter set | gate clauses `*-in-universe` (B34); `step_checked` requires `propose_in_universe` (ghost) | not checkable at run time. The universe is fixed at construction to the initial voters, so a TiKV region adding a brand-new store's peer is outside the theorem |
| starting from a non-empty store | `new_gated` returns `StoreNotEmpty` (raw_node.rs:662-667); `new_from_store` needs the ghost certificate `prev` (B46/B47) | for a restart the host must supply `Ghost` arguments; in a plain build they are `assume_new()`, i.e. unchecked |
| B45 (send a Ready's messages only after persisting it) | `ready`'s `ensures` and `light_certified` | a host obligation. TiKV's leader sends before persisting (tikv/perf.md §4) |
| plain-Rust wrappers outside `verus!`: `propose_conf_change`, `apply_conf_change`, `status`, `mut_store` (RawNode); `ProgressTracker::iter_mut`; `MemStorage::{wl, new_with_conf_state, initialize_with_conf_state}`; `RaftLog::{mut_store, all_entries, scan}` | raw_node.rs:1212-1255, 1873-1878, 1969-1975; tracker.rs:413-422; storage.rs:787-825; raft_log.rs:419-427, 1134-1140, 1501 | not verified; `apply_conf_change_v2` is the verified twin |
| `external_body` helpers with upstream or trivial bodies | `surface/trusted.txt` (69 items). raft-rs-level ones: `Raft::{campaign (wrapper), mut_prs, mut_store, inflight_buffers_size, with_default_logger}`, `tracker::clear` (tracker.rs:322), `MajorityConfig::extend_from` (majority.rs:83), `Union::iter` (util.rs:162), `config_error`, `cc_error` | trusted contracts |

### 5.3 Removed

| Item | Upstream | Port | Ledger |
|---|---|---|---|
| `impl DerefMut for Raft<T>` | raft.rs:281-286 | comment at raft.rs:354-357 | T4-a, port-audit §5 lines 243-245 |
| `default_logger()` | lib.rs:574-595 | missing | T1 (slog dropped); `with_default_logger` on `Raft` and `RawNode` remains but is `cfg`-gated off (raft.rs:931, raw_node.rs:1136) |
| `util::FormatKeyValueList` and `format_kv_list` (private) | util.rs:86-115 | missing | T1, port-audit §4.1 util.rs row |
| `MemStorage`'s `Arc<RwLock<MemStorageCore>>` (shared clones, lock guards) | storage.rs:380-433 | storage.rs:749-825 | T7, port-audit §5 line 271 |
| the `*/datadriven_test.rs` harnesses (`cfg(test)`) | confchange/, quorum/ | missing, while `#[cfg(test)] pub mod datadriven_test;` is still declared (confchange.rs:8-9, quorum.rs:7-8) | port-audit §3.1. A `cargo test` of the port fails on these and on the missing `default_logger` |
| `Default` on `ReadState`, `ReadIndexStatus`, `ReadOnly` | read_only.rs:45, 53, 60 | not derived | not found in the ledger |
| `protocompat::{pbcrate, ProtobufEnum}`, raft-proto's `parse_conf_change` / `stringify_conf_change`, protobuf `Message` trait impls | raft-proto | missing | T2 (eraftpb.rs is port-owned) |

### 5.4 Stubbed

None found in the exec code:
- grep over the port's exec files finds no `unimplemented!`, `todo!`, `assume(` or `unreachable!` call site. The
  only `admit()` calls are four axioms in shims.rs (lines 94, 104, 114, 370), all proof-only.
- Every `external_body` raft-rs function keeps upstream's body, read for `request_snapshot`, `send_request_snapshot`,
  `try_batching` and `campaign`.
- The panic family is shadowed but still panics (`shims::abort` is `std::panic!`, shims.rs:37-43).
- `requires false` on `abort` is what makes reaching a panic a proof failure inside the gate; at run time it changes
  nothing.

## 6. Building the port as an ordinary cargo crate

**What exists.**
- **raftrs-perf** (`origin/raftrs-perf` 1c52b445). It did **not** use cargo:
  - `scripts/bench/raftrs/perf/build.sh` runs `verus vperf.rs --compile --no-verify -C opt-level=3 -C codegen-units=1`;
  - the roots `vperf.rs` and `vnode.rs` mount the module closure the port needs through `#[path]`:
    `scripts/bench/raftrs/ports/mod.rs` (`src/ports/raftrs/mod.rs`), `protocol/mod.rs` (`src/protocol/Raft/mod.rs`
    plus the 14 `src/protocol/ghost_log_*.rs`) and `common/collections.rs` (`src/common/collections/sets.rs`);
  - perf.md §1 says "the port is not a cargo crate", and notes that vstd carries no LLVM bitcode, so there is no LTO;
  - `perf/prelude_port.rs` is a small API shim over the port: unit logger, `log_mut` through `r.raft_log` because
    `DerefMut` is gone, and `new_gated`/`step_checked`/`advance_checked`.
- **TiKV B1 fork.** It does use cargo:
  - `scripts/bench/tikv/perf/make_fork.py`: vstd as a git dependency at rev `7d829946...` (Verus 0.2026.10.18, the
    release the raft-rs fixes verify on);
  - `outside_verus_attrs` turns `#[verifier::..]` outside `verus!` into `cfg_attr`;
  - `cleanup` guards vstd spec-trait impls (`*SpecImpl`);
  - the spec modules are compiled when exec signatures name their datatypes inside `Ghost<..>`/`Tracked<..>`
    (`PROTOCOL_COMPILED`);
  - glue passes `Tracked::assume_new()`;
  - `scripts/bench/tikv/perf/ghost_imports.py` guards `use` leaves that name spec or proof items, resolving each leaf
    to its file, which handles names that are both spec and exec;
  - the result is built and run in TiKV on rustc 1.99.1 (`build_tikv.sh`; vstd is not in its `RUSTC_BOOTSTRAP` list).
- **openraft** `scripts/bench/openraft/fork/make_portcheck.sh` is the closest template: "the port alone as a plain
  cargo crate". It copies `src/ports/openraft`, `src/protocol/RaftOR` and `src/common/collections/sets.rs` into a
  crate with the same module layout, writes a `lib.rs` with `#![allow(..)]` only, adds
  `vstd = { git = .., rev = "3cf1832..." }`, then runs `fork_ghost_imports.py` and the `cfg_attr` rewrite.
  Name-based `fork_ghost_imports.py` variants also exist for timely, smoltcp and libp2p-kad. `fork/env.sh` holds the
  toolchain recipe: Verus's rustc and a private `CARGO_HOME`.

**What erasure does in a cargo build.** Without `verus_keep_ghost`, the mode is `EraseAll` (builtin_macros
`lib.rs:136-159`):
- spec and proof fns and consts are deleted (`syntax.rs:1838-1858`), in traits and impls too (2343-2361, 2439-2452);
- `assume_specification` and `broadcast use` become `const _: () = ();` (2042-2078);
- datatypes are kept "because they can be used as `Ghost<D>`" (1857);
- `Ghost(e)` and `Tracked(e)` expressions become `assume_new_fallback(|| unreachable!())` (3534-3546). Inside the
  port this `unreachable!` is the port's own macro, which calls `shims::abort`, so it type-checks;
- `verifier::`/`verus::` attributes inside `verus!` are filtered (544-551).

`FnSpec` (the type of `spec_fn(..)`) and the `Ghost::assume_new*` constructors exist unconditionally in the builtin
crate (`builtin/src/lib.rs:2026`, 507-575).

**Obstacles, with evidence:**
1. **Absolute paths.** The port names `crate::ports::raftrs::..`, `crate::protocol::Raft::..`,
   `crate::protocol::ghost_log_node::..` and `crate::common::collections::sets`, so the crate must reproduce that
   layout (as portcheck does) or rewrite the paths.
2. **The spec must be compiled, not dropped.**
   - The ghost fields and parameters name its datatypes: `GhostEntry`, `LConstants`, `LLogEntry` (raft.rs:328-337,
     eraftpb.rs:504, raw_node.rs:917).
   - The "Verus-only" files contain exec functions the core calls: `coupling.rs` (`cs_shape_check`, `vec_has`,
     `ghost_mark_ready`, `open_recv`, `ghost_send`, `settle`, `load_config`, ...: 21 inherent exec fns, plus the `LogNode` impl's `push` and `set_log`) and `ghost_fields_gen.rs` (14 setters).
   - Those call `crate::protocol::ghost_log_node::{open_group, record_set, record_send, record_mark, close_group, settle}`
     (6 exec fns) and implement its trait `LogNode` (coupling.rs:1530).
   - Closure to compile: `src/ports/raftrs/**` (29.5K lines) + `src/protocol/Raft/**` + the 14 `src/protocol/ghost_log_*.rs`
     (32.4K lines together) + `src/common/collections/sets.rs`. `compose_bridge.rs` is not needed: it is declared from
     `src/ports/mod.rs`, not the port's `mod.rs`.
3. **`use` statements naming erased items.** A dry run of the name-based guard (timely's script with the protocol
   prefix changed; on a copy in `b2-survey/dryrun`) guards **612 use leaves**:
   - 49 statements in 16 port files: raft.rs, raw_node.rs, raft_log.rs, coupling.rs, alpha.rs (a `pub use` mixing spec
     fns and the `CcView` type), ...;
   - 26 statements in `protocol/Raft`;
   - 25 statements in `ghost_log_*`.

   Mechanical, but untested here. TiKV's path-resolving `ghost_imports.py` is the safer of the two scripts if names collide.
4. **No `#[verifier::..]` outside `verus!`.** A brace-aware scan of the port finds 0, so no `cfg_attr` pass is needed
   in the port. The crate root needs none of `src/lib.rs`'s `#![verifier::..]`, `#![verus::trusted]` or
   `#![feature(allocator_api)]`: the `Allocator`-generic shims are `assume_specification`s, which are erased.
5. **`verus --compile` vs cargo.** Only the cargo (`EraseAll`) build lets plain-Rust code implement the port's
   traits (`Storage`, `PbMessage`, `LogNode`). Under `Erase`, their spec methods stay abstract (§3.7). So an adapter
   whose `Storage` impl wraps TiKV's `PeerStorage` needs the cargo route, or the impl must sit inside `verus!`.
6. **Test builds.** `#[cfg(test)] pub mod datadriven_test;` points at files that do not exist (confchange.rs:8-9,
   quorum.rs:7-8), and the port's unit tests call the missing `default_logger`. `cargo build` is unaffected;
   `cargo test` is not.
7. **Hasher and orphan rules.** Restoring `DerefMut for Raft` or changing the `HashSet` alias's hasher must happen
   inside the port's crate (orphan rule): plain-Rust additions outside `verus!`, cheap, but they are edits to the port.
8. **Toolchain.** vstd at the pinned revision is built for Verus's rustc (1.98.1 or 1.99.1 in the env.sh files).
   TiKV's fork already builds with vstd 7d82994 on 1.99.1, so the adapter can share that setup.

## 7. What this means for the adapter

The adapter has to provide the following, roughly in order of size:
1. Conversion between raft-proto's and the port's message types at every crossing (§4.4), including the
   ConfChange payload encoding, or a codec swap in the port.
2. A `port::Storage` impl over `S: raft::Storage`: the six methods, converting `Entry`, `Snapshot`, `HardState`,
   `ConfState` and errors.
3. A `RawNode`, `Ready` and `LightReady` facade whose accessors return raft-proto types.
4. `raft_group.raft.*` access: TiKV reads and writes these fields directly (a rough grep of raftstore and
   raftstore-v2 non-test code finds 173 lines naming `.raft.{raft_log, term, state, leader_id, ...}` and 22 naming
   `.raft.prs()`/`mut_prs`). This needs `DerefMut`, field types that leak the port's eraftpb (`msgs`,
   `raft_log.unstable`, `read_states`), and the hasher type in `has_quorum`.
5. Error mapping: `Io`, `Other` and `CodecError` payloads, and the new variants.
6. A slog `Logger` dropped at the boundary.
7. A decision about `cs_shape_check`, which blocks TiKV's uninitialized peers (empty `ConfState`), and about the
   gated features in §5.2 that TiKV uses: lease-based reads, new store ids, async fetch, `request_snapshot`.

## Appendix A: `requires` of every public `RawNode` method (port)

| Method | Port line | `requires` (verbatim, whitespace collapsed) |
|---|---|---|
| `RawNode::new` | src/ports/raftrs/raw_node.rs:582 | `config.id != 0, store.wf(), config.max_inflight_msgs <= usize::MAX / 2, config.applied < u64::MAX, config.election_tick <= usize::MAX / 2, store.spec_first_index() - 1 == store.spec_snapshot_index(), store.spec_hard_state() != (HardState { term: 0, vote: 0, commit: 0 }) ==> store.spec_first_index() - 1 <= store.spec_hard_state().commit <= store.spec_last_index(), store.spec_hard_state().term < u64::MAX` |
| `RawNode::with_default_logger` | src/ports/raftrs/raw_node.rs:1139 | `(none)` |
| `RawNode::set_priority` | src/ports/raftrs/raw_node.rs:1145 | `old(self).wf()` |
| `RawNode::tick` | src/ports/raftrs/raw_node.rs:1163 | `old(self).wf(), old(self).raft.headroom(), old(self).raft.singleton_persisted()` |
| `RawNode::campaign` | src/ports/raftrs/raw_node.rs:1171 | `old(self).wf(), old(self).raft.headroom(), old(self).raft.singleton_persisted()` |
| `RawNode::propose` | src/ports/raftrs/raw_node.rs:1183 | `old(self).wf(), old(self).raft.index_headroom()` |
| `RawNode::ping` | src/ports/raftrs/raw_node.rs:1201 | `old(self).wf()` |
| `RawNode::propose_conf_change` | src/ports/raftrs/raw_node.rs:1218 | `(none)` |
| `RawNode::apply_conf_change` | src/ports/raftrs/raw_node.rs:1252 | `(none)` |
| `RawNode::step` | src/ports/raftrs/raw_node.rs:1263 | `old(self).wf(), old(self).raft.step_pre(m), old(self).raft.propose_in_universe(m)` |
| `RawNode::on_entries_fetched` | src/ports/raftrs/raw_node.rs:1287 | `old(self).wf(), outside_gate()` |
| `RawNode::ready` | src/ports/raftrs/raw_node.rs:1384 | `old(self).wf(), (old(self).prev_ss.raft_state != StateRole::Leader && old(self).raft.r.state == StateRole::Leader) ==> forall\|i: int\| 0 <= i < old(self).records@.len() ==> (#[trigger] old(self).records@[i]).last_entry is None && old(self).records@[i].snapshot is None` |
| `RawNode::has_ready` | src/ports/raftrs/raw_node.rs:1541 | `self.wf()` |
| `RawNode::on_persist_ready` | src/ports/raftrs/raw_node.rs:1647 | `old(self).wf(), old(self).snap_records_ok()` |
| `RawNode::advance` | src/ports/raftrs/raw_node.rs:1722 | `old(self).wf(), old(self).persist_contract(), old(self).snap_records_ok(), old(self).raft.prs.conf.auto_leave && old(self).raft.r.state == StateRole::Leader ==> old(self).raft.index_headroom(), old(self).ready_matches(rd), old(self).raft.apply_ok(old(self).commit_since_index as int)` |
| `RawNode::advance_append` | src/ports/raftrs/raw_node.rs:1745 | `old(self).wf(), old(self).persist_contract(), old(self).ready_matches(rd), old(self).snap_records_ok()` |
| `RawNode::advance_append_async` | src/ports/raftrs/raw_node.rs:1817 | `old(self).wf(), old(self).persist_contract(), old(self).ready_matches(rd)` |
| `RawNode::advance_apply` | src/ports/raftrs/raw_node.rs:1826 | `old(self).wf(), old(self).raft.prs.conf.auto_leave && old(self).raft.r.state == StateRole::Leader ==> old(self).raft.index_headroom(), old(self).raft.apply_ok(old(self).commit_since_index as int)` |
| `RawNode::advance_apply_to` | src/ports/raftrs/raw_node.rs:1836 | `old(self).wf(), old(self).raft.prs.conf.auto_leave && old(self).raft.r.state == StateRole::Leader ==> old(self).raft.index_headroom(), old(self).raft.r.raft_log.applied <= applied <= old(self).commit_since_index, old(self).raft.apply_ok(applied as int)` |
| `RawNode::snap` | src/ports/raftrs/raw_node.rs:1865 | `(none)` |
| `RawNode::status` | src/ports/raftrs/raw_node.rs:1876 | `(none)` |
| `RawNode::report_unreachable` | src/ports/raftrs/raw_node.rs:1887 | `old(self).wf()` |
| `RawNode::report_snapshot` | src/ports/raftrs/raw_node.rs:1901 | `old(self).wf()` |
| `RawNode::request_snapshot` | src/ports/raftrs/raw_node.rs:1918 | `old(self).wf(), outside_gate()` |
| `RawNode::transfer_leader` | src/ports/raftrs/raw_node.rs:1927 | `old(self).wf()` |
| `RawNode::read_index` | src/ports/raftrs/raw_node.rs:1944 | `old(self).wf(), rctx@.len() > 0, old(self).raft.r.state == StateRole::Leader ==> old(self).raft.r.read_only.next_id < u64::MAX` |
| `RawNode::store` | src/ports/raftrs/raw_node.rs:1961 | `(none)` |
| `RawNode::mut_store` | src/ports/raftrs/raw_node.rs:1972 | `(none)` |
| `RawNode::skip_bcast_commit` | src/ports/raftrs/raw_node.rs:1986 | `old(self).wf()` |
| `RawNode::set_batch_append` | src/ports/raftrs/raw_node.rs:1995 | `old(self).wf(), outside_gate()` |
| `RawNode::snap_records_check` | src/ports/raftrs/raw_node.rs:447 | `self.wf()` |
| `RawNode::persist_records_check` | src/ports/raftrs/raw_node.rs:535 | `self.wf()` |
| `RawNode::config_in_gate` | src/ports/raftrs/raw_node.rs:624 | `(none)` |
| `RawNode::new_gated` | src/ports/raftrs/raw_node.rs:639 | `store.wf(), store.synchronous()` |
| `RawNode::config_in_gate_restart` | src/ports/raftrs/raw_node.rs:746 | `(none)` |
| `RawNode::new_from_store` | src/ports/raftrs/raw_node.rs:917 | `store.wf(), store.synchronous(), store.spec_first_index() - 1 == store.spec_snapshot_index(), Self::restart_cert_ok(*config, store, u, prev)` |
| `RawNode::gated_msg_type` | src/ports/raftrs/raw_node.rs:1077 | `(none)` |
| `RawNode::step_checked` | src/ports/raftrs/raw_node.rs:1088 | `old(self).wf(), old(self).raft.propose_in_universe(m), (m.msg_type == MessageType::MsgSnapshot && m.snapshot is Some) ==> crate::ports::raftrs::coupling::snapshot_ok_ghost(old(self).raft.universe(), old(self).raft.c@, m.snapshot.unwrap())` |
| `RawNode::advance_checked` | src/ports/raftrs/raw_node.rs:1113 | `old(self).wf(), old(self).raft.prs.conf.auto_leave && old(self).raft.r.state == StateRole::Leader ==> old(self).raft.index_headroom(), old(self).persist_storage_ok(), old(self).ready_matches(rd), old(self).raft.apply_ok(old(self).commit_since_index as int)` |
| `RawNode::apply_conf_change_v2` | src/ports/raftrs/raw_node.rs:1853 | `old(self).wf(), old(self).raft.apply_pre(*cc)` |


## Appendix B: the tools used (`scripts/bench/tikv/perf/b2survey/`)

`b2-survey/tools/`:
- `regions.py`: inside or outside `verus!`;
- `sigs.py`: exec signatures with `requires` and attributes;
- `compare.py`: produces `rows.json`;
- `gen_tables.py` with `notes.py`: the §3 tables;
- `tikv_pb_methods.txt`: the generated accessors;
- `ghost_imports_raft.py`: the dry-run guard. Its output is in `b2-survey/dryrun/`, a copy of the trees; the repo is
  untouched.

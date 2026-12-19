# How TiKV v8.5.8 uses raft-rs (`raft`) and `raft-proto` (eraftpb)

> Inventory for [`../b2-survey.md`](../b2-survey.md), produced 2026-11-04 by scripts over the sources. The scripts
> are in `scripts/bench/tikv/perf/b2survey/`; their intermediate outputs (the non-test copy `nt/`, the `.tsv`
> tables, `rows.json`, the dry-run tree) were scratch files and are not kept. Spot-checked, not re-derived.

Purpose: an exact inventory, so we can size an adapter that puts a different implementation of
raft-rs's API under TiKV.

## 0. Sources, scope, and how the counts were made

| Item | Value |
|---|---|
| TiKV tree | `.claude/worktrees/tikv-perf/third_party/tikv` at `a1fdd6a` (v8.5.8 branch head: "server: retry raft address resolution when store is not found (#19993) (#19999)") |
| raft-rs tree | `.claude/worktrees/tikv-perf/third_party/raft-rs` at `ad13f3d` ("try to shrink unstable entries buffer to avoid memory leak (#589)") |
| Pin | `Cargo.toml:204-207` `[patch.crates-io] raft/raft-proto = { git = tikv/raft-rs, branch = master }`; `Cargo.lock:6027-6037` (raft 0.7.0 `#ad13f3d9…`), `Cargo.lock:6085-6092` (raft-proto 0.7.0, same commit; deps `bytes`, `protobuf 2.8.0`, `protobuf-build`, no `prost`) |
| kvproto | `Cargo.lock:4405-4415`: `release-8.5 #07aa8c6a`, depends on `raft-proto` (read from `~/.cargo/git/checkouts/kvproto-c8adeadf1a603148/07aa8c6`) |
| raft-engine | `Cargo.lock:6041-6043`: `tikv-8.5 #3d844051` (read from `~/.cargo/git/checkouts/raft-engine-aebf03c5dccc7789/3d84405`) |

All `file:line` references are relative to the TiKV checkout root unless they say `raft-rs:` (relative to the
raft-rs checkout). In the long tables two prefixes are abbreviated: **`rs/` = `components/raftstore/src/`** and
**`rs2/` = `components/raftstore-v2/src/`**.

**Non-test tree.** Every count is taken over a copy of the TiKV sources with test-only code blanked out, line numbers
preserved (script `strip_tests.py` in this directory). Blanked: every item, field, match arm or statement carrying
`#[cfg(test)]`, `#[cfg(any(test, feature = "testexport"))]`, `#[cfg(feature = "testexport")]`, or
`#[cfg(any(test, feature = "failpoints"))]`; files declared as `#[cfg(test)] mod x;`. Skipped whole: `tests/`,
`benches/`, `fuzz/`, `examples/`, `components/test_*`, `components/engine_test`, `components/engine_traits_tests`.
The blanked regions were checked by `check_strip.py` (every blanked region that is not a `mod` was listed and
inspected; all are test-gated). Inline `fail_point!` macros are left in (they compile to nothing without the
`failpoints` feature).

**Counting rules.**
- *RawNode members and raft internals*: `chains.py` finds every occurrence of the RawNode handle
  (`raft_group`, `raft_group()`, `raft_group_mut()`) followed by a member chain (whitespace and newlines allowed),
  and records the chain (`raft.raft_log.committed`, `step()`, …) and whether it is directly assigned (`=`, `+=`, …).
  One occurrence = one site. Hand-added: the three places that bind the inner `Raft` to a local
  (`let raft = &mut self.raft_group.raft;`, `rs/store/peer.rs:5335`, `:5409`, `rs/store/fsm/peer.rs:7597`;
  `rs2/operation/life.rs:986`) and the `node: &RawNode` parameter of `util::check_conf_change`
  (`rs/store/util.rs:1001-1110`). Data: `v1_chains.tsv`, `v2_chains.tsv`, `v1_alias.tsv`, `v2_alias.tsv`.
- *Named raft items* (types, traits, consts, enums, fns): `raft_imports.py` expands every `use raft…` /
  `use raft_proto…` tree per file (aliases kept) and every inline `raft::a::b` path outside `use` statements;
  `item_sites.py` then counts each imported leaf identifier in that file outside `use` statements and `//`
  comments. Module imports (`use raft::eraftpb;`) count qualified `eraftpb::X` paths. Glob `prelude::*` counts
  only the eraftpb type names. Data: `raft_refs.tsv`, `item_sites.tsv`.
- *Ready/LightReady accessors, eraftpb accessors*: `grep` over the non-test tree, comment lines dropped; the
  exact patterns are given with each table.
- Counts are syntactic. Known imprecision: a `MessageType` count includes the arms of a metrics `match`;
  two uses on one line appear twice in the example column; eraftpb getter names shared with kvproto types
  (e.g. `get_term`) are not attributed (see §5).

Test-only use is reported separately in §7.

## 1. Crates, binary, default engine

### 1.1 Workspace crates that depend on `raft` / `raft-proto`

Normal (non-dev) dependencies, from each crate's `Cargo.toml`. "In `tikv-server`" = reachable from
`cmd/tikv-server` over normal dependencies (`closure.py`, a BFS over the `[dependencies]` of workspace crates).

| Crate | Path | Depends on | In `tikv-server` (via) | What it uses (non-test) |
|---|---|---|---|---|
| tikv (root lib) | `.` (`Cargo.toml:145`) | raft | yes (tikv-server) | `RawNode`+`Config` in the debug service, `SnapshotStatus`, `StateRole`, eraftpb `Message`/`MessageType`/`Entry` |
| raftstore (v1) | `components/raftstore` (`Cargo.toml:62-63`) | raft, raft-proto (`default-features = false`) | yes (tikv_kv) | everything: §2 |
| raftstore-v2 | `components/raftstore-v2` (`Cargo.toml:49-50`) | raft, raft-proto (default features) | yes (tikv) | §3 |
| server | `components/server` (`Cargo.toml:59`) | raft | yes (tikv-server) | `eraftpb::Entry` (raft-engine switch) |
| tikv_kv | `components/tikv_kv` (`Cargo.toml:35`) | raft | yes (tikv) | `SnapshotStatus` in the `RaftExtension` trait |
| engine_traits | `components/engine_traits` (`Cargo.toml:21`) | raft | yes (api_version) | `eraftpb::Entry` in `RaftEngine`; `raft::Error`/`StorageError` conversion |
| raft_log_engine | `components/raft_log_engine` (`Cargo.toml:17`) | raft | yes (tikv) | `eraftpb::Entry` (raft-engine `MessageExt`) |
| engine_rocks | `components/engine_rocks` (`Cargo.toml:45`) | raft | yes (sst_importer) | `eraftpb::Entry` (RocksDB as raft engine) |
| engine_panic | `components/engine_panic` (`Cargo.toml:16`) | raft | yes (tikv_kv) | `eraftpb::Entry` (stub engine) |
| hybrid_engine | `components/hybrid_engine` (`Cargo.toml:23`) | raft | yes (tikv) | `StateRole`, `eraftpb::Message` (observer) |
| cdc | `components/cdc` (`Cargo.toml:53`) | raft | yes (server) | `StateRole`, `INVALID_ID` |
| resolved_ts | `components/resolved_ts` (`Cargo.toml:40`) | raft | yes (server) | `StateRole` |
| backup | `components/backup` (`Cargo.toml:57`) | raft | yes (server) | `StateRole` |
| backup-stream | `components/backup-stream` (`Cargo.toml:66`) | raft | yes (server) | `StateRole` |
| error_code | `components/error_code` (`Cargo.toml:19`) | raft | yes (tikv_util) | `raft::Error` variants → error codes |
| into_other | `components/into_other` (`Cargo.toml:11`) | raft | yes (raftstore) | `raft::Error`, `StorageError::Other` |
| tidb_query_common | `components/tidb_query_common` (`Cargo.toml:21`) | raft | yes (tidb_query_datatype) | `StateRole` re-export |
| test_pd_client | `components/test_pd_client` (`Cargo.toml:17`) | raft | linked (causal_ts lists it as a normal dependency, `components/causal_ts/Cargo.toml:25-27`) | `eraftpb::ConfChangeType` in the mock PD; test helper code |
| tikv-ctl | `cmd/tikv-ctl` (`Cargo.toml:58`) | raft | no (separate binary) | eraftpb `Entry`, `EntryType`, `ConfChange(V2)` for log dumps |
| test_raftstore, test_raftstore-v2, tests | | raft | no | test-only |

Nobody depends on the `raft` crate's `failpoints` or `default-logger` features: the workspace dependency is
`raft = { version = "0.7.0", default-features = false, features = ["protobuf-codec"] }` (`Cargo.toml:424-426`),
and the locked `raft` package has no `fail`/`slog-*` logger dependencies (`Cargo.lock:6030-6037`). TiKV passes its
own `slog` logger to `RawNode::new`.

### 1.2 Default engine

- `storage.engine` is `EngineType { RaftKv, RaftKv2 /* alias "partitioned-raft-kv" */ }`
  (`src/storage/config.rs:71-75`); the default is **`EngineType::RaftKv` = raftstore v1** (`src/storage/config.rs:128`).
- The configured value is overridden by what is on disk: v1 KV data present ⇒ RaftKv; v2 tablets present ⇒
  RaftKv2; both ⇒ error (`src/storage/config.rs:165-186`).
- `cmd/tikv-server/src/main.rs:248-253` dispatches at run time: `RaftKv ⇒ server::server::run_tikv`,
  `RaftKv2 ⇒ server::server2::run_tikv`.
- **raftstore-v2 is always compiled in**: it is a non-optional normal dependency of the root `tikv` crate
  (`Cargo.toml:148`) and of `server` (`components/server/Cargo.toml:62`), next to raftstore (`Cargo.toml:147`,
  `components/server/Cargo.toml:61`). Both raftstores share code: v2 reuses v1's `EntryStorage`
  (`rs2/raft/storage.rs:19,32`), `util::check_conf_change`, `propose_read_index`, `Config::new_raft_config`.

## 2. raftstore v1 (`components/raftstore`) in detail

The RawNode lives in `Peer::raft_group: RawNode<PeerStorage<EK, ER>>`, a **public field**
(`rs/store/peer.rs:717`), created once per peer at `rs/store/peer.rs:1000`. All raft calls are made from
`rs/store/peer.rs` (the peer), `rs/store/fsm/peer.rs` (the peer FSM), `rs/store/util.rs`
(`check_conf_change`), and `rs/store/peer_storage.rs` / `rs/store/entry_storage.rs` (the `Storage` impl).
The apply FSM (`rs/store/fsm/apply.rs`) never touches the RawNode; it only parses eraftpb `Entry`s.

### 2.1 Named raft / raft-proto items (non-test sites)

| Item | Sites | Files | Examples |
|---|---:|---:|---|
| `eraftpb::MessageType` | 51 | 5 | `rs/store/util.rs:86`, `rs/store/util.rs:86`, `rs/store/util.rs:101` |
| `eraftpb::ConfChangeType` | 43 | 5 | `rs/store/util.rs:178`, `rs/store/util.rs:180`, `rs/store/util.rs:181` |
| `raft::StateRole` | 40 | 6 | `rs/store/region_meta.rs:71`, `rs/store/region_meta.rs:72`, `rs/store/region_meta.rs:74` |
| `eraftpb::Message` | 29 | 6 | `rs/store/util.rs:84`, `rs/store/util.rs:99`, `rs/store/util.rs:111` |
| `eraftpb::Entry` | 26 | 6 | `rs/store/util.rs:762`, `rs/store/peer_storage.rs:278`, `rs/store/entry_storage.rs:38` |
| `eraftpb::Snapshot` | 22 | 7 | `rs/store/util.rs:144`, `rs/store/util.rs:145`, `rs/store/peer_storage.rs:92` |
| `raft::Error` | 19 | 4 | `rs/store/peer_storage.rs:119`, `rs/store/peer_storage.rs:120`, `rs/errors.rs:109` |
| `raft::Result` | 14 | 2 | `rs/store/peer_storage.rs:268`, `rs/store/peer_storage.rs:278`, `rs/store/peer_storage.rs:284` |
| `raft::INVALID_ID` | 13 | 3 | `rs/store/peer.rs:962`, `rs/store/peer.rs:1691`, `rs/store/fsm/peer.rs:1283` |
| `raft::StorageError` | 10 | 2 | `rs/store/peer_storage.rs:116`, `rs/store/entry_storage.rs:707`, `rs/store/peer_storage.rs:479` |
| `raft::GetEntriesContext` | 10 | 5 | `rs/store/peer_storage.rs:277`, `rs/store/entry_storage.rs:777`, `rs/store/entry_storage.rs:913` |
| `eraftpb::EntryType` | 9 | 3 | `rs/store/util.rs:763`, `rs/store/peer.rs:4490`, `rs/store/peer.rs:4491` |
| `raft::ProgressState` | 8 | 2 | `rs/store/region_meta.rs:46`, `rs/store/region_meta.rs:47`, `rs/store/region_meta.rs:49` |
| `eraftpb::ConfChangeV2` | 6 | 2 | `rs/store/util.rs:960`, `rs/store/util.rs:967`, `rs/store/util.rs:968` |
| `raft::SnapshotStatus` | 5 | 4 | `rs/router.rs:77`, `rs/store/msg.rs:506`, `rs/store/msg.rs:509` |
| `eraftpb::ConfChange` | 5 | 2 | `rs/store/util.rs:943`, `rs/store/util.rs:950`, `rs/store/util.rs:951` |
| `raft::INVALID_INDEX` | 5 | 3 | `rs/store/util.rs:136`, `rs/store/peer.rs:1051`, `rs/store/peer.rs:4404` |
| `raft::Ready` | 5 | 2 | `rs/store/peer_storage.rs:981`, `rs/store/peer.rs:914`, `rs/store/peer.rs:1843` |
| `raft::RawNode` | 4 | 2 | `rs/store/util.rs:1003`, `rs/store/peer.rs:515`, `rs/store/peer.rs:717` |
| `raft::RaftState` | 4 | 1 | `rs/store/peer_storage.rs:268`, `rs/store/peer_storage.rs:365`, `rs/store/peer_storage.rs:376` |
| `raft::Storage` | 4 | 4 | `rs/store/peer_storage.rs:263`, `rs/store/util.rs:1003`, `rs/store/peer.rs:514` |
| `eraftpb::ConfState` | 3 | 2 | `rs/store/util.rs:846`, `rs/store/util.rs:847`, `rs/store/peer_storage.rs:376` |
| `raft::Status` | 3 | 1 | `rs/store/region_meta.rs:269`, `rs/store/region_meta.rs:106`, `rs/store/region_meta.rs:107` |
| `raft::util::limit_size` | 3 | 1 | `rs/store/entry_storage.rs:801`, `rs/store/entry_storage.rs:810`, `rs/store/entry_storage.rs:820` |
| `raft::NO_LIMIT` | 3 | 2 | `rs/store/peer.rs:4483`, `rs/store/fsm/peer.rs:1114`, `rs/store/fsm/peer.rs:4969` |
| `raft_proto::ConfChangeI` | 2 | 1 | `rs/store/util.rs:934`, `rs/store/util.rs:1007` |
| `eraftpb::ConfChangeTransition` | 2 | 1 | `rs/store/util.rs:982`, `rs/store/util.rs:985` |
| `raft::Progress` | 2 | 2 | `rs/store/region_meta.rs:33`, `rs/store/fsm/peer.rs:7609` |
| `eraftpb::HardState` | 2 | 2 | `rs/store/peer_storage.rs:367`, `rs/store/entry_storage.rs:1078` |
| `eraftpb::ConfChangeSingle` | 1 | 1 | `rs/store/util.rs:973` |
| `raft::Changer` | 1 | 1 | `rs/store/util.rs:1014` |
| `raft::LightReady` | 1 | 1 | `rs/store/peer.rs:1856` |
| `raft::Config` | 1 | 1 | `rs/store/peer.rs:979` |
| `raft::util` | 1 | 1 | `rs/store/peer.rs:5304` |

Not used anywhere in non-test TiKV: `raft::Peer` (bootstrap peers), `Raft::new`, `RaftLog::new`, `Unstable`
(as a type), `Inflights`, `JointConfig`, `MajorityConfig`, `MapChange`, `majority`, `is_empty_snap`,
`vote_resp_msg_type`, `CAMPAIGN_*`, `default_logger`, `protocompat`, `ReadOnlyOption`, `SoftState` (as a type name;
its fields are read through `Ready::ss()` / `Status::ss`), `commit_to_current_term`.

### 2.2 RawNode methods called (v1 and v2 side by side)

Of the 30 public methods of `RawNode` (`raft-rs:src/raw_node.rs:308-806`), TiKV calls 26. Never called:
`with_default_logger`, `advance` (the combined one), `advance_apply`, `set_batch_append`.

| RawNode method | v1 sites | v1 examples | v2 sites | v2 examples |
|---|---:|---|---:|---|
| `new()` | 1 | `rs/store/peer.rs:1000` | 1 | `rs2/raft/peer.rs:171` |
| `tick()` | 2 | `rs/store/fsm/peer.rs:2417`, `rs/store/fsm/peer.rs:2426` | 1 | `rs2/operation/ready/mod.rs:235` |
| `step()` | 2 | `rs/store/fsm/peer.rs:1879`, `rs/store/peer.rs:2043` | 3 | `rs2/operation/command/admin/split.rs:883`, `rs2/operation/ready/mod.rs:460`, `rs2/operation/unsafe_recovery/force_leader.rs:174` |
| `propose()` | 1 | `rs/store/peer.rs:4747` | 1 | `rs2/operation/command/mod.rs:277` |
| `propose_conf_change()` | 1 | `rs/store/peer.rs:5213` | 1 | `rs2/operation/command/admin/conf_change.rs:125` |
| `apply_conf_change()` | 1 | `rs/store/fsm/peer.rs:4342` | 1 | `rs2/operation/command/admin/conf_change.rs:147` |
| `campaign()` | 4 | `rs/store/fsm/peer.rs:1335`, `rs/store/fsm/peer.rs:1805`, `rs/store/peer.rs:1100` | 5 | `rs2/operation/command/admin/split.rs:929`, `rs2/operation/unsafe_recovery/force_leader.rs:113`, `rs2/operation/unsafe_recovery/force_leader.rs:225` |
| `read_index()` | 3 | `rs/store/fsm/peer.rs:7081`, `rs/store/peer.rs:522`, `rs/store/peer.rs:4215` | 1 | `rs2/operation/query/replica.rs:46` |
| `transfer_leader()` | 1 | `rs/store/peer.rs:4062` | 1 | `rs2/operation/command/admin/transfer_leader.rs:214` |
| `ping()` | 2 | `rs/store/peer.rs:1708`, `rs/store/peer.rs:4069` | 3 | `rs2/operation/command/admin/conf_change.rs:192`, `rs2/operation/command/admin/transfer_leader.rs:132`, `rs2/operation/ready/snapshot.rs:224` |
| `has_ready()` | 1 | `rs/store/peer.rs:2918` | 1 | `rs2/operation/ready/mod.rs:750` |
| `ready()` | 1 | `rs/store/peer.rs:2946` | 1 | `rs2/operation/ready/mod.rs:763` |
| `advance_append()` | 2 | `rs/store/peer.rs:3094`, `rs/store/peer.rs:3491` | 1 | `rs2/operation/ready/mod.rs:855` |
| `advance_append_async()` | 2 | `rs/store/peer.rs:3061`, `rs/store/peer.rs:3479` | 1 | `rs2/operation/ready/mod.rs:875` |
| `on_persist_ready()` | 2 | `rs/store/peer.rs:3446`, `rs/store/peer.rs:3485` | 1 | `rs2/operation/ready/mod.rs:906` |
| `advance_apply_to()` | 2 | `rs/store/peer.rs:2735`, `rs/store/peer.rs:3768` | 2 | `rs2/operation/command/mod.rs:444`, `rs2/operation/ready/snapshot.rs:298` |
| `on_entries_fetched()` | 1 | `rs/store/fsm/peer.rs:2108` | 1 | `rs2/operation/ready/mod.rs:506` |
| `report_unreachable()` | 3 | `rs/store/fsm/peer.rs:1567`, `rs/store/fsm/peer.rs:1581`, `rs/store/peer.rs:1950` | 3 | `rs2/operation/ready/mod.rs:240`, `rs2/operation/ready/mod.rs:247`, `rs2/operation/ready/mod.rs:620` |
| `report_snapshot()` | 2 | `rs/store/fsm/peer.rs:2178`, `rs/store/peer.rs:1952` | 2 | `rs2/operation/ready/mod.rs:622`, `rs2/operation/ready/snapshot.rs:250` |
| `request_snapshot()` | 1 | `rs/store/fsm/peer.rs:6324` | 0 |  |
| `set_priority()` | 2 | `rs/store/fsm/peer.rs:7305`, `rs/store/peer.rs:3393` | 0 |  |
| `skip_bcast_commit()` | 3 | `rs/store/peer.rs:2426`, `rs/store/peer.rs:3231`, `rs/store/peer.rs:3993` | 3 | `rs2/operation/command/admin/mod.rs:269`, `rs2/operation/ready/mod.rs:727`, `rs2/operation/ready/mod.rs:1075` |
| `snap()` | 1 | `rs/store/peer.rs:1840` | 4 | `rs2/operation/command/admin/split.rs:868`, `rs2/operation/command/admin/split.rs:884`, `rs2/raft/peer.rs:461` |
| `status()` | 9 | `rs/store/fsm/peer.rs:1265`, `rs/store/peer.rs:1568`, `rs/store/peer.rs:1604` | 5 | `rs2/operation/command/admin/merge/mod.rs:105`, `rs2/operation/command/admin/transfer_leader.rs:431`, `rs2/operation/pd.rs:129` |
| `store()` | 10 | `rs/store/fsm/peer.rs:1112`, `rs/store/fsm/peer.rs:1403`, `rs/store/fsm/peer.rs:1404` | 12 | `rs2/operation/unsafe_recovery/force_leader.rs:355`, `rs2/raft/peer.rs:172`, `rs2/raft/peer.rs:180` |
| `mut_store()` | 9 | `rs/store/fsm/peer.rs:2097`, `rs/store/fsm/peer.rs:4518`, `rs/store/fsm/peer.rs:4526` | 2 | `rs2/raft/peer.rs:381`, `rs2/raft/peer.rs:401` |
| **total** | **69** | | **57** | |

Signatures that matter for an adapter (raft-rs, protobuf codec): `propose(&mut self, context: impl Into<Bytes>,
data: impl Into<Bytes>)` (`raft-rs:src/raw_node.rs:360`; TiKV passes `Vec<u8>`), `read_index(rctx: impl Into<Bytes>)`
(`:773`), `propose_conf_change(context, cc: impl ConfChangeI)` (`:383`), `apply_conf_change(&impl ConfChangeI)
-> Result<ConfState>` (`:406`, result ignored by TiKV), `tick() -> bool` (`:348`, the bool is used: "has ready"),
`snap() -> Option<&Snapshot>` (`:724`, the pending unstable snapshot), `status() -> Status<'_>` (`:730`, borrows the
`ProgressTracker`), `on_entries_fetched(GetEntriesContext)` (`:429`), `on_persist_ready(number)` (`:626`),
`advance_append(Ready) -> LightReady` (`:678`), `advance_append_async(Ready)` (`:706`), `advance_apply_to(u64)`
(`:718`), `request_snapshot() -> Result<()>` (`:757`), `set_priority(i64)` (`:340`), `skip_bcast_commit(bool)`
(`:796`).

`propose` drop detection relies on raft internals: TiKV reads `raft.raft_log.last_index()` before and after
`propose`/`propose_conf_change` and treats "unchanged" as a silent drop (`rs/store/peer.rs:4746-4751`,
`:5211-5218`; `next_proposal_index()` = `raft.raft_log.last_index() + 1`, `rs/store/peer.rs:1196-1198`).
`propose_read_index` (`rs/store/peer.rs:514-530`, also used by v2) detects a dropped read index the same way,
from `raft.pending_read_count()` / `raft.ready_read_count()` before and after `read_index`.

### 2.3 Ready / LightReady accessors

Pattern: `grep -o '\b(ready|light_rd|light_ready)\.(accessor)\('` plus the one multi-line call; `rs/store/peer.rs`
and `rs/store/peer_storage.rs` (v1), `rs2/operation/ready/mod.rs` and `rs2/operation/query/mod.rs` (v2) are the
only files with `Ready` values.

| Accessor | v1 sites | v1 examples | v2 sites | v2 examples |
|---|---:|---|---:|---|
| `Ready::number()` | 3 | `rs/store/peer_storage.rs:987`, `rs/store/peer.rs:3029`, `:3476` | 2 | `rs2/operation/ready/mod.rs:814`, `:852` |
| `Ready::ss()` | 3 | `rs/store/peer.rs:2398`, `:2999`, `:3740` | 2 | `rs2/operation/query/mod.rs:249`, `rs2/operation/ready/mod.rs:1048` |
| `Ready::hs()` | 4 | `rs/store/peer_storage.rs:1015`, `rs/store/peer.rs:2489`, `:2963` | 2 | `rs2/operation/ready/mod.rs:778`, `:1317` |
| `Ready::read_states()` | 1 | `rs/store/peer.rs:3714` | 1 | `rs2/operation/query/mod.rs:218` |
| `Ready::entries()` | 6 | `rs/store/peer_storage.rs:1008`, `rs/store/peer.rs:1849`, `:2951` | 3 | `rs2/operation/ready/mod.rs:765`, `:816`, `:1312` |
| `Ready::take_entries()` | 1 | `rs/store/peer_storage.rs:1009` | 1 | `rs2/operation/ready/mod.rs:1315` |
| `Ready::snapshot()` | 8 | `rs/store/peer_storage.rs:989`, `:995`, `:1021` | 2 | `rs2/operation/ready/mod.rs:1300`, `:1302` |
| `Ready::committed_entries()` | 2 | `rs/store/peer.rs:1848`, `:2990` | 1 | `rs2/operation/ready/mod.rs:808` |
| `Ready::take_committed_entries()` | 1 | `rs/store/peer.rs:2991` | 1 | `rs2/operation/ready/mod.rs:809` |
| `Ready::messages()` | 2 | `rs/store/peer.rs:1844`, `:2982` | 1 | `rs2/operation/ready/mod.rs:792` |
| `Ready::take_messages()` | 1 | `rs/store/peer.rs:2984` | 1 | `rs2/operation/ready/mod.rs:795` |
| `Ready::persisted_messages()` | 0 | | 1 | `rs2/operation/ready/mod.rs:824` |
| `Ready::take_persisted_messages()` | 2 | `rs/store/peer_storage.rs:998`, `rs/store/peer.rs:3030` | 1 | `rs2/operation/ready/mod.rs:827` |
| `Ready::must_sync()` | 1 | `rs/store/peer.rs:2960` | 0 | |
| `Ready::take_read_states()` | 0 | | 0 | |
| `LightReady::commit_index()` | 2 | `rs/store/peer.rs:3098`, `:3505` | 2 | `rs2/operation/ready/mod.rs:861`, `:866` |
| `LightReady::committed_entries()` | 3 | `rs/store/peer.rs:1864`, `:3113`, `:3525` | 1 | `rs2/operation/ready/mod.rs:869` |
| `LightReady::take_committed_entries()` | 2 | `rs/store/peer.rs:3114`, `:3526` | 1 | `rs2/operation/ready/mod.rs:870` |
| `LightReady::messages()` | 4 | `rs/store/peer.rs:1860`, `:3104`, `:3108` | 2 | `rs2/operation/ready/mod.rs:861`, `:865` |
| `LightReady::take_messages()` | 1 | `rs/store/peer.rs:3520` | 0 | |

Fields of `ss()` / `hs()` read: `ss.raft_state`, `ss.leader_id`; `hs.get_term()`, `hs.get_vote()`, `hs.get_commit()`
(`rs/store/peer.rs:2399`, `:2476-2481`, `:2963-2975`). v1 also keeps a whole `Ready` alive across calls
(`unpersisted_ready: Option<Ready>`, `rs/store/peer.rs:914`, used only with the synchronous writer).

The v1 ready loop, `Peer::handle_raft_ready_append` (`rs/store/peer.rs:2859-3175`, raft part from `:2918`):
`has_ready()` → `ready()` → `on_role_changed(&ready)` (ss) → `hs()` commit tracking → **send `take_messages()`
immediately, asserting `is_leader()`** (`:2982-2986`) → `apply_reads(&ready)` (read_states) →
`take_committed_entries()` to the apply FSM (`:2990-2992`) → `PeerStorage::handle_raft_ready(&mut ready)` builds a
`WriteTask` from `snapshot()`, `take_entries()`, `hs()` (`rs/store/peer_storage.rs:979-1050`) →
`take_persisted_messages()` attached to the write task (`rs/store/peer.rs:3030-3036`) → `advance_append_async(ready)`
(`:3061`); later `on_persist_ready(number)` (`:3446`). With no I/O the loop calls `advance_append(ready)` and asserts
the light ready has no commit index and no messages (`:3094-3110`). The synchronous-writer variant is
`handle_raft_ready_advance` (`:3469-3530`).

### 2.4 Direct access to raft internals from outside raft (v1)

`RawNode::raft` is `pub raft: Raft<T>` (`raft-rs:src/raw_node.rs:293-295`); `Raft` derefs to `RaftCore`
(`raft-rs:src/raft.rs:272-285`), so `raft.term` and `raft.r.term` are the same field. "Kind": `read`;
`WRITE` = field assigned from TiKV; `mut-call` = a `&mut self` method of `Raft`/`RaftLog`/`Unstable` called from TiKV.
A row marked `WRITE/read` has both; the writes are listed in the next table.

| Object | Member | Sites | Kind | Examples (file:line) |
|---|---|---:|---|---|
| ProgressTracker via mut_prs() | `maximal_committed_index()` | 1 | read | `rs/store/peer.rs:5819` |
| ProgressTracker via prs() | `has_quorum()` | 5 | read | `rs/store/fsm/peer.rs:423`, `rs/store/fsm/peer.rs:1779`, `rs/store/fsm/peer.rs:5057` |
| ProgressTracker via prs() | `iter()` | 3 | read | `rs/store/fsm/peer.rs:3078`, `rs/store/fsm/peer.rs:6150`, `rs/store/peer.rs:2322` |
| ProgressTracker via prs() | `get()` | 2 | read | `rs/store/peer.rs:2293`, `rs/store/peer.rs:5362` |
| ProgressTracker via prs() | `(handle bound to a local)` | 2 | read | `rs/store/peer.rs:5058`, `rs/store/peer.rs:5766` |
| ProgressTracker via prs() | `votes()` | 2 | read | `rs/store/fsm/peer.rs:1817`, `rs/store/fsm/peer.rs:2014` |
| ProgressTracker via prs() | `conf()` | 1 | read | `rs/store/peer.rs:5305` |
| Raft | `election_elapsed` | 7 | read | `rs/store/fsm/peer.rs:1701`, `rs/store/fsm/peer.rs:1722`, `rs/store/fsm/peer.rs:1997` |
| Raft | `adjust_max_inflight_msgs()` | 6 | mut-call | `rs/store/fsm/peer.rs:4392`, `rs/store/peer.rs:4766`, `rs/store/peer.rs:5337` |
| Raft | `assign_commit_groups()` | 5 | mut-call | `rs/store/fsm/peer.rs:1611`, `rs/store/fsm/peer.rs:4380`, `rs/store/fsm/peer.rs:5453` |
| Raft | `enable_group_commit()` | 5 | mut-call | `rs/store/peer.rs:1119`, `rs/store/peer.rs:1129`, `rs/store/peer.rs:1175` |
| Raft | `lead_transferee` | 5 | read | `rs/store/fsm/peer.rs:7016`, `rs/store/peer.rs:1634`, `rs/store/peer.rs:2495` |
| Raft | `term` | 5 | read | `rs/store/fsm/peer.rs:1029`, `rs/store/peer.rs:1680`, `rs/store/peer.rs:5309` |
| Raft | `state` | 5 | read | `rs/store/fsm/peer.rs:2007`, `rs/store/fsm/peer.rs:2010`, `rs/store/peer.rs:1769` |
| Raft | `leader_id` | 4 | read | `rs/store/fsm/peer.rs:1283`, `rs/store/peer.rs:1691`, `rs/store/peer.rs:1695` |
| Raft | `pending_read_count()` | 3 | read | `rs/store/peer.rs:518`, `rs/store/peer.rs:524`, `rs/store/peer.rs:1630` |
| Raft | `become_follower()` | 3 | mut-call | `rs/store/fsm/peer.rs:1928`, `rs/store/fsm/peer.rs:4478`, `rs/store/peer.rs:1305` |
| Raft | `msgs.push()` | 3 | mut-call | `rs/store/peer.rs:2020`, `rs/store/peer.rs:4090`, `rs/store/peer.rs:5002` |
| Raft | `promotable()` | 3 | read | `rs/store/fsm/peer.rs:1706`, `rs/store/fsm/peer.rs:1934`, `rs/store/peer.rs:2384` |
| Raft | `vote` | 3 | read | `rs/store/fsm/peer.rs:1066`, `rs/store/fsm/peer.rs:1072`, `rs/store/peer.rs:2483` |
| Raft | `pending_conf_index` | 3 | read | `rs/store/peer.rs:4126`, `rs/store/peer.rs:4131`, `rs/store/peer.rs:4144` |
| Raft | `has_pending_conf()` | 3 | read | `rs/store/fsm/peer.rs:1151`, `rs/store/peer.rs:4138`, `rs/store/peer.rs:5115` |
| Raft | `(whole `raft` borrowed: see alias rows)` | 3 |  | `rs/store/fsm/peer.rs:7597`, `rs/store/peer.rs:5335`, `rs/store/peer.rs:5409` |
| Raft | `pre_vote` | 3 | WRITE | `rs/store/fsm/peer.rs:1802`, `rs/store/fsm/peer.rs:1841`, `rs/store/fsm/peer.rs:1933` |
| Raft | `set_check_quorum()` | 3 | mut-call | `rs/store/fsm/peer.rs:1842`, `rs/store/fsm/peer.rs:1884`, `rs/store/fsm/peer.rs:1932` |
| Raft | `ready_read_count()` | 2 | read | `rs/store/peer.rs:519`, `rs/store/peer.rs:525` |
| Raft | `clear_commit_group()` | 2 | mut-call | `rs/store/fsm/peer.rs:5452`, `rs/store/peer.rs:1172` |
| Raft | `set_max_apply_unpersisted_log_limit()` | 2 | mut-call | `rs/store/peer.rs:1224`, `rs/store/peer.rs:1242` |
| Raft | `apply_to_current_term()` | 1 | read | `rs/store/peer.rs:5807` |
| Raft | `group_commit()` | 1 | read | `rs/store/peer.rs:5810` |
| Raft | `in_lease()` | 1 | read | `rs/store/peer.rs:6259` |
| Raft | `maybe_free_inflight_buffers()` | 1 | mut-call | `rs/store/fsm/peer.rs:405` |
| Raft | `election_timeout()` | 1 | read | `rs/store/fsm/peer.rs:1700` |
| Raft | `randomized_election_timeout()` | 1 | read | `rs/store/fsm/peer.rs:1721` |
| Raft | `ping()` | 1 | mut-call | `rs/store/fsm/peer.rs:3159` |
| Raft | `inflight_buffers_size()` | 1 | read | `rs/store/fsm/peer.rs:7610` |
| Raft | `read_states` | 1 | read | `rs/store/fsm/peer.rs:7600` |
| Raft | `read_only.read_index_queue` | 1 | read | `rs/store/fsm/peer.rs:7601` |
| Raft | `read_only.pending_read_index` | 1 | read | `rs/store/fsm/peer.rs:7604` |
| Raft (.r) | `max_msg_size` | 1 | WRITE | `rs/store/peer.rs:6130` |
| Raft (.r) | `term` | 1 | read | `rs/store/fsm/peer.rs:1763` |
| RaftLog | `committed` | 20 | WRITE/read | `rs/store/fsm/peer.rs:991`, `rs/store/fsm/peer.rs:5665`, `rs/store/peer.rs:1261` |
| RaftLog | `persisted` | 16 | WRITE/read | `rs/store/fsm/peer.rs:1267`, `rs/store/fsm/peer.rs:5666`, `rs/store/fsm/peer.rs:6232` |
| RaftLog | `last_index()` | 16 | read | `rs/store/fsm/peer.rs:894`, `rs/store/fsm/peer.rs:935`, `rs/store/fsm/peer.rs:989` |
| RaftLog | `applied` | 14 | read | `rs/store/fsm/peer.rs:994`, `rs/store/fsm/peer.rs:1000`, `rs/store/fsm/peer.rs:1028` |
| RaftLog | `max_apply_unpersisted_log_limit` | 3 | read | `rs/store/peer.rs:1215`, `rs/store/peer.rs:1236`, `rs/store/peer.rs:6133` |
| RaftLog | `first_index()` | 3 | read | `rs/store/fsm/peer.rs:4341`, `rs/store/fsm/peer.rs:5628`, `rs/store/util.rs:1102` |
| RaftLog | `term()` | 1 | read | `rs/store/peer.rs:1202` |
| RaftLog | `commit_to()` | 1 | mut-call | `rs/store/peer.rs:1262` |
| RaftLog | `maybe_append()` | 1 | mut-call | `rs/store/peer.rs:1310` |
| RaftLog | `last_term()` | 1 | read | `rs/store/peer.rs:1680` |
| RaftLog | `entries()` | 1 | read | `rs/store/peer.rs:4479` |
| RaftLog.unstable | `release_entry_buffer()` | 1 | mut-call | `rs/store/fsm/peer.rs:409` |
| RaftLog.unstable | `entries` | 1 | read | `rs/store/fsm/peer.rs:5657` |
| RaftLog.unstable | `offset` | 1 | WRITE | `rs/store/fsm/peer.rs:5664` |

**Totals (v1):** 55 table rows (internal members), 187 sites (vs 69 RawNode-method sites). Of them,
**8 field writes and 34 mutating method calls**:

| Mutation from TiKV | Sites | Where | Why |
|---|---:|---|---|
| `raft.raft_log.committed = …` | 2 | `rs/store/peer.rs:2345` (force leader forwards commit to the min matched index of live voters), `rs/store/fsm/peer.rs:5665` (unsafe force compact) | unsafe recovery |
| `raft.raft_log.persisted = …` | 1 | `rs/store/fsm/peer.rs:5666` | unsafe force compact |
| `raft.raft_log.unstable.offset = …` | 1 | `rs/store/fsm/peer.rs:5664` (after asserting `unstable.entries.is_empty()`, `:5652-5662`) | unsafe force compact |
| `raft.pre_vote = false/true` | 3 | `rs/store/fsm/peer.rs:1802`, `:1841`, `:1933` | force leader (pre-vote off so the campaign sets `vote` to self) |
| `raft.r.max_msg_size = …` | 1 | `rs/store/peer.rs:6130` | online config change of `raft_max_size_per_msg` |
| `raft.set_check_quorum(bool)` | 3 | `rs/store/fsm/peer.rs:1842`, `:1884`, `:1932` | force leader on/off |
| `raft.become_follower(term, INVALID_ID)` | 3 | `rs/store/peer.rs:1305` (commit merge adopts a newer term), `rs/store/fsm/peer.rs:1928` (exit force leader), `:4478` (leader removed/demoted itself) | |
| `raft.raft_log.maybe_append(idx, term, commit, entries)` | 1 | `rs/store/peer.rs:1308-1312` | commit merge: source peer appends the entries carried in `CommitMergeRequest` without raft |
| `raft.raft_log.commit_to(idx)` | 1 | `rs/store/peer.rs:1262` | commit merge with empty entries |
| `raft.msgs.push(msg)` | 3 | `rs/store/peer.rs:2020` (leader answers a follower's `MsgReadIndex` itself when its lease is valid), `:4090` (leader sends its own `MsgTransferLeader`), `:5002` (follower acks `MsgTransferLeader`) | inject hand-built messages into raft's outbox, delivered by the next `Ready` |
| `raft.adjust_max_inflight_msgs(peer, cap)` | 6 | `rs/store/fsm/peer.rs:4392`, `rs/store/peer.rs:4766`, `:5337`, `:5417`, `:5424`, `:6123` | disk-full flow control (cap 0 pauses a peer), online config |
| `raft.assign_commit_groups(..)` / `clear_commit_group()` / `enable_group_commit(bool)` | 5 / 2 / 5 | `rs/store/fsm/peer.rs:1611`, `:4380`, `:5452-5453`; `rs/store/peer.rs:1115-1129`, `:1172-1175`, `:5810-5825` | DR auto-sync replication mode (group commit) |
| `raft.set_max_apply_unpersisted_log_limit(n)` | 2 | `rs/store/peer.rs:1224`, `:1242` | enable/disable applying committed-but-unpersisted entries |
| `raft.ping()` | 1 | `rs/store/fsm/peer.rs:3159` | wake-up of hibernated region (`MsgRegionWakeUp`) |
| `raft.maybe_free_inflight_buffers()`, `raft.r.raft_log.unstable.release_entry_buffer()` | 1 + 1 | `rs/store/fsm/peer.rs:405`, `:409-414` | memory release on hibernation |
| `raft.mut_prs().maximal_committed_index()` | 1 | `rs/store/peer.rs:5819` | `&mut` borrow, used as a read (group-commit consistency check, with group commit forced on around it, `:5810-5825`) |

Further places where TiKV steers raft with messages it builds itself or infers raft decisions from its state:
- force leader steps **fake `MsgRequestVoteResponse`s** from the failed stores into the candidate
  (`rs/store/fsm/peer.rs:1872-1879`), then reads `raft.prs().votes()` (`:1817-1828`, `:2014-2029`);
- `CasualMessage::RejectRaftAppend` sends a hand-built `MsgUnreachable` (a raft-rs *local* message type) to the
  leader over the wire (`rs/store/fsm/peer.rs:1307-1313`). No non-test code special-cases it on receipt, so it
  reaches `RawNode::step`, which rejects local types with `Error::StepLocalMsg` (`raft-rs:src/raw_node.rs:413-415`).
- `MsgTransferLeader` from the network is **never stepped**: the peer FSM intercepts it
  (`rs/store/fsm/peer.rs:2892-2894` → `on_transfer_leader_msg`, `:3807`); TiKV runs its own handshake (leader pushes
  `MsgTransferLeader` into `raft.msgs`, follower checks and acks the same way, leader then calls
  `RawNode::transfer_leader`, `rs/store/peer.rs:4054-4092`, `:4990-5003`).
- After stepping a `MsgSnapshot`, TiKV decides whether raft-rs accepted it by checking `RawNode::snap().is_some()`
  (`rs/store/fsm/peer.rs:2911-2925`, via `has_pending_snapshot`, `rs/store/peer.rs:1834-1841`).

Progress fields read (through `raft.prs().get/iter()` or `status().progress`; pattern
`\b(p|pr|progress)\.<field>\b`): `matched` 24 sites (e.g. `rs/store/fsm/peer.rs:3080`, `rs/store/peer.rs:1617`),
`next_idx` 4 (`rs/store/peer.rs:5375`), `state` vs `ProgressState::{Probe,Snapshot}` 3 (`rs/store/peer.rs:1579`,
`:4110`, `:4403`), `pending_request_snapshot` 2 (`rs/store/peer.rs:4404`), `commit_group_id` 2 (`rs/store/peer.rs:3314`,
`:5771`), `committed_index` 2 (`rs/store/peer.rs:4415-4416`), and in the debug dump `rs/store/region_meta.rs:33-41`
also `paused`, `pending_snapshot`, `recent_active`. `ProgressTracker` methods: `get`, `iter`, `votes`, `has_quorum`,
`conf().voters().ids()/contains()`, plus on a **clone** in `check_conf_change`: `apply_conf`,
`maximal_committed_index`, `is_singleton` (`rs/store/util.rs:1011-1104`). `raft::util::Union` is returned by
`Peer::voters()` (`rs/store/peer.rs:5304-5306`).

### 2.5 The `Storage` trait implementation

raft-rs trait (`raft-rs:src/storage.rs:106-160`): `initial_state`, `entries(low, high, max_size: impl Into<Option<u64>>,
context: GetEntriesContext)`, `term`, `first_index`, `last_index`, `snapshot(request_index, to)`. v1 implements all six,
each delegating to an inherent method (`rs/store/peer_storage.rs:263-298`):

```rust
impl<EK, ER> Storage for PeerStorage<EK, ER> where EK: KvEngine, ER: RaftEngine {
    fn initial_state(&self) -> raft::Result<RaftState>;                       // -> PeerStorage::initial_state, :365-382
    fn entries(&self, low: u64, high: u64, max_size: impl Into<Option<u64>>,
               context: GetEntriesContext) -> raft::Result<Vec<Entry>>;        // -> EntryStorage::entries(.., max_size.unwrap_or(u64::MAX), context)
    fn term(&self, idx: u64) -> raft::Result<u64>;                            // -> EntryStorage::term, rs/store/entry_storage.rs:973-998
    fn first_index(&self) -> raft::Result<u64>;                               // Ok(EntryStorage::first_index()) = truncated_index + 1
    fn last_index(&self) -> raft::Result<u64>;                                // Ok(EntryStorage::last_index())
    fn snapshot(&self, request_index: u64, to: u64) -> raft::Result<Snapshot>; // -> PeerStorage::snapshot, :476-612
}
```

- `initial_state`: `HardState` from `RaftLocalState`; `ConfState` built from the region's peer roles by
  `util::conf_state_from_region` (`rs/store/util.rs:846-871`, joint state encoded with `voters_outgoing` /
  `learners_next`); an uninitialized peer returns `RaftState::new(HardState::default(), ConfState::default())`
  (`rs/store/peer_storage.rs:367-377`).
- `entries` errors (`rs/store/entry_storage.rs`): `Compacted` if `low <= truncated_index` (`:707`), `Other` for bad
  ranges (`:701-712`), **`LogTemporarilyUnavailable`** when the range misses the entry cache and
  `context.can_async()` holds — the read is scheduled on the raftlog-fetch worker (`ReadTask::FetchLogs`) and the
  error returned (`:772-906`, `:924-956`), also while a fetch for the same `low` is in flight (`:781-785`);
  `Unavailable` if the synchronous fallback finds a hole (`:833`); engine errors map
  `EntriesUnavailable → Unavailable`, `EntriesCompacted → Compacted`, others `→ Other`
  (`components/engine_traits/src/errors.rs:175-186`). After a fetch completes the peer FSM calls
  `RawNode::on_entries_fetched(context)` (`rs/store/fsm/peer.rs:2079-2111`). TiKV itself fetches entries with
  `GetEntriesContext::empty(false)` (synchronous) through `RaftLog::entries` (`rs/store/peer.rs:4479-4484`) and through
  PeerStorage (`rs/store/fsm/peer.rs:1111-1115`, `:4966-4970`), and with `empty(true)` for its own entry-cache warm-up
  (`rs/store/entry_storage.rs:1138-1146`).
  `max_size` is enforced with `raft::util::limit_size` (`rs/store/entry_storage.rs:801`, `:810`, `:820`).
- `term`: `truncated_term` at `truncated_index`, cache, else raft engine; **panics** if the entry is missing
  (`rs/store/entry_storage.rs:984-996`).
- `snapshot` (`rs/store/peer_storage.rs:476-612`) returns **`SnapshotTemporarilyUnavailable`** (5 sites:
  `:478` failpoint, `:484` self is a witness, `:498` witness target not applied far enough, `:524` generation still
  running, `:609` generation just scheduled), `Other("failed to get snapshot after N times")` after
  `MAX_SNAP_TRY_CNT` (`:563-567`), and for a **witness target** an empty snapshot built on the spot (`:489-505`).
  `request_index` is used to validate the generated snapshot (`validate_snap`, `:430`, called at `:531`).

### 2.6 `raft::Config` as set by TiKV

v1 (`rs/store/peer.rs:979-996`), defaults from `rs/store/config.rs`:

| Field | Value | Source / default |
|---|---|---|
| `id` | peer id | |
| `election_tick` | `raft_election_timeout_ticks` | 10 (`config.rs:532`); base tick `raft_base_tick_interval` 1 s (`:530`) |
| `heartbeat_tick` | `raft_heartbeat_ticks` | 2 (`:531`) |
| `min_election_tick` / `max_election_tick` | `raft_{min,max}_election_timeout_ticks` | 0 ⇒ validated to `election_tick` / `2 × election_tick` (`:533-534`, `:807-813`) |
| `max_size_per_msg` | `raft_max_size_per_msg` | 1 MiB (`:535`); changed online by writing `raft.r.max_msg_size` (`rs/store/peer.rs:6130`) |
| `max_inflight_msgs` | `raft_max_inflight_msgs` | 256 (`:536`); changed online per peer by `adjust_max_inflight_msgs` |
| `applied` | `PeerStorage::applied_index()` | |
| `check_quorum` | `!unsafe_disable_check_quorum` | `false` ⇒ `true` (`:664`) |
| `skip_bcast_commit` | `true` | toggled at run time by `RawNode::skip_bcast_commit` |
| `pre_vote` | `prevote` | `true` (`:527`) |
| `max_committed_size_per_ready` | `MAX_COMMITTED_SIZE_PER_READY` | 16 MiB (`rs/store/peer.rs:130`) |
| `priority` | `-1` if witness else `0` | |
| `max_apply_unpersisted_log_limit` | `0` at creation | raised later to `max_apply_unpersisted_log_limit` = 1024 (`config.rs:544`) via `set_max_apply_unpersisted_log_limit` |
| `read_only_option`, `batch_append`, `max_uncommitted_size`, `disable_proposal_forwarding` | not set ⇒ raft-rs defaults `Safe`, `false`, `NO_LIMIT`, `false` (`raft-rs:src/config.rs:110-133`) | |

v2 uses `Config::new_raft_config` (`rs/store/config.rs:678-694`): same fields except `check_quorum: true` (hard-coded),
`max_committed_size_per_ready` 16 MiB, and no `priority` / `max_apply_unpersisted_log_limit`. The debug service
builds a throw-away `RawNode` to validate region state with a fixed config (`election_tick 10, heartbeat_tick 2,
max_size_per_msg 1 MiB, max_inflight_msgs 256, check_quorum, skip_bcast_commit`; `src/server/debug.rs:493-508`,
`src/server/debug2.rs:404-416`).

### 2.7 Configuration change

- Both forms are proposed. `ChangePeerRequest` (legacy) → `eraftpb::ConfChange` (v1 type); `ChangePeerV2Request` →
  `eraftpb::ConfChangeV2` with `ConfChangeSingle`s; **transition `Auto` for ≤ 1 change (simple change or leave-joint),
  `Explicit` for > 1 change (enter joint, explicit leave)** (`rs/store/util.rs:930-990`). Both go through
  `RawNode::propose_conf_change(ProposalContext::SYNC_LOG, cc)` (`rs/store/peer.rs:5212-5213`), generic over
  `raft_proto::ConfChangeI`. The entry context (`ConfChange.context`) carries the serialized `RaftCmdRequest`.
- Leave-joint is an empty `ChangePeerV2` (normally sent by PD; in unsafe recovery TiKV builds it,
  `rs/store/unsafe_recovery.rs:426-432`). raftstore never relies on raft-rs `auto_leave`.
- Pre-check: `util::check_conf_change` clones `status().progress`, runs `raft::Changer::{leave_joint, enter_joint,
  simple}` and `ProgressTracker::apply_conf` on the clone, checks quorum safety with `maximal_committed_index()`
  (`rs/store/util.rs:1001-1110`). v2 calls the same function.
- Apply: the apply FSM decodes `EntryConfChange` (then `ConfChange::into_v2()`) or `EntryConfChangeV2`
  (`rs/store/fsm/apply.rs:1351-1360`), updates the region, and the peer FSM calls
  `RawNode::apply_conf_change(&ConfChangeV2)` only if `index >= raft_log.first_index()`, ignoring
  `Error::Exists/NotExists` (`rs/store/fsm/peer.rs:4341-4346`). The returned `ConfState` is ignored: TiKV's
  persisted membership is the region (`metapb::Region`), and `ConfState` is recomputed from it
  (`conf_state_from_region`) for `initial_state` and snapshot metadata.

### 2.8 Snapshots

- **Generate (leader):** raft-rs calls `Storage::snapshot(request_index, to)`; PeerStorage starts a `GenSnapTask`
  and returns `SnapshotTemporarilyUnavailable` until the region/apply worker delivers it (§2.5). Metadata: `index`,
  `term`, `conf_state` from the region (`rs/store/peer_storage.rs:1184-1188`, `rs/store/util.rs:144-157`); `data` =
  serialized kvproto `RaftSnapshotData` (region, file list, meta), the SST files themselves are streamed out of band
  by the snap worker (`src/server/snap.rs:163-170`, `:309-315`).
- **Report:** `raft_client` reports `SnapshotStatus::{Finish, Failure}` (`src/server/raft_client.rs:392-503`) through
  `RaftExtension::report_snapshot_status` (`components/tikv_kv/src/raft_extension.rs:39`,
  `src/server/raftkv/raft_extension.rs:93`) → `SignificantMsg::SnapshotStatus` → `RawNode::report_snapshot`
  (`rs/store/fsm/peer.rs:1559-1562`, `:2156-2179`); a failed send also reports `Failure` and `report_unreachable`
  (`rs/store/peer.rs:1950-1953`).
- **Apply (follower):** `Ready::snapshot()` non-empty ⇒ `PeerStorage::apply_snapshot` writes region/raft/apply state
  into the write task (`rs/store/peer_storage.rs:989-1031`); after persistence the region worker ingests the data
  asynchronously; `advance_apply_to(last_applying_idx)` once applied (`rs/store/peer.rs:2735`).
- **Witness:** an empty snapshot for a witness target; switching witness → voter sets `wait_data` and calls
  `RawNode::request_snapshot()` (`rs/store/fsm/peer.rs:6305-6331`).

### 2.9 Read paths

- **ReadIndex (leader and follower read):** `RawNode::read_index(ReadIndexContext bytes)` (uuid + optional
  `ReadIndexRequest` + lock info), results via `Ready::read_states()` (`ReadState { index, request_ctx }`,
  `rs/store/peer.rs:3712-3737`). `ReadOnlyOption` is never set ⇒ `Safe`.
- **Leader lease shortcut:** a leader with a valid TiKV lease answers a follower's `MsgReadIndex` itself by pushing a
  `MsgReadIndexResp` (index = PeerStorage commit index if its term is the current term) into `raft.msgs`
  (`rs/store/peer.rs:1993-2022`); the coprocessor hook `on_step_read_index` may rewrite the `MsgReadIndex` entry first
  (`:1994-1995`, `src/server/raftkv/mod.rs:854-870`).
- **Lease read (local reader):** TiKV's own lease (`Lease`, renewed from heartbeats / role change); raft is consulted
  only through `raft.in_lease()` (= leader && check_quorum, `rs/store/peer.rs:6259`; `raft-rs:src/raft.rs:466-468`) and
  `Ready::ss()` role changes. `apply_to_current_term()` is read once (`rs/store/peer.rs:5807`).
- **Memory accounting** reads `raft.read_states.len()`, `raft.read_only.read_index_queue.len()`,
  `raft.read_only.pending_read_index.len()`, `raft.inflight_buffers_size()` (`rs/store/fsm/peer.rs:7595-7611`).

### 2.10 Errors, constants, enums

- `raft::Error` matched: `Store(StorageError::*)` (constructed, §2.5), `Exists{..}` / `NotExists{..}`
  (`rs/store/fsm/peer.rs:4345`); raftstore wraps it as `Error::Raft(#[from] raft::Error)` (`rs/errors.rs:109`);
  `error_code` maps all eleven variants (`components/error_code/src/raft.rs:22-36`, `RequestSnapshotDropped =>
  unreachable!()`).
- `StorageError` constructed: `Compacted`, `Unavailable`, `LogTemporarilyUnavailable`, `SnapshotTemporarilyUnavailable`,
  `Other`. Never: `SnapshotOutOfDate`.
- `INVALID_ID` 13 sites, `INVALID_INDEX` 5, `NO_LIMIT` 3 (§2.1). `StateRole::{Leader 11, Candidate 5, Follower 5,
  PreCandidate 2}`. `ProgressState::{Probe, Replicate, Snapshot}`. `SnapshotStatus::{Finish, Failure}`.
  `EntryType::{EntryNormal, EntryConfChange, EntryConfChangeV2}`. `ConfChangeType::{AddNode, AddLearnerNode,
  RemoveNode}`. `ConfChangeTransition::{Auto, Explicit}`.
- Bootstrap constants (TiKV's, not raft-rs's): `RAFT_INIT_LOG_TERM = 5`, `RAFT_INIT_LOG_INDEX = 5`
  (`rs/store/peer_storage.rs:59-60`), see §6.

## 3. raftstore-v2 (`components/raftstore-v2`) in summary

`Peer::raft_group: RawNode<Storage<EK, ER>>` (private, accessors `raft_group()`, `raft_group_mut()`,
`rs2/raft/peer.rs:51`, `:440-452`; `set_raft_group` has no non-test caller). Same API set as v1 minus
`set_priority` and `request_snapshot` (v2 has no witness handling: its 3 non-test mentions of witness only skip witness peers); RawNode-method counts are in §2.2.

Named items (non-test sites):

| Item | Sites | Files | Examples |
|---|---:|---:|---|
| `eraftpb::ConfChangeType` | 20 | 2 | `rs2/operation/command/admin/conf_change.rs:178`, `rs2/operation/command/admin/conf_change.rs:178`, `rs2/operation/command/admin/conf_change.rs:184` |
| `eraftpb::MessageType` | 17 | 6 | `rs2/operation/life.rs:457`, `rs2/operation/command/admin/transfer_leader.rs:136`, `rs2/operation/command/admin/transfer_leader.rs:300` |
| `raft::INVALID_ID` | 14 | 10 | `rs2/bootstrap.rs:76`, `rs2/operation/command/admin/split.rs:926`, `rs2/operation/command/admin/merge/commit.rs:697` |
| `raft::StateRole` | 11 | 6 | `rs2/operation/ready/snapshot.rs:257`, `rs2/operation/ready/mod.rs:1051`, `rs2/operation/ready/mod.rs:1108` |
| `eraftpb::Message` | 10 | 6 | `rs2/operation/txn_ext.rs:201`, `rs2/operation/command/admin/transfer_leader.rs:134`, `rs2/operation/command/admin/transfer_leader.rs:150` |
| `eraftpb::Entry` | 7 | 3 | `rs2/operation/command/mod.rs:105`, `rs2/operation/command/mod.rs:334`, `rs2/operation/command/mod.rs:380` |
| `eraftpb::Snapshot` | 7 | 3 | `rs2/operation/ready/snapshot.rs:71`, `rs2/operation/ready/snapshot.rs:72`, `rs2/operation/ready/snapshot.rs:421` |
| `raft::Result` | 7 | 2 | `rs2/operation/ready/snapshot.rs:421`, `rs2/raft/storage.rs:280`, `rs2/raft/storage.rs:311` |
| `eraftpb::ConfChangeV2` | 6 | 2 | `rs2/operation/command/mod.rs:714`, `rs2/operation/command/admin/conf_change.rs:45`, `rs2/operation/command/admin/conf_change.rs:238` |
| `eraftpb::EntryType` | 5 | 2 | `rs2/operation/command/mod.rs:651`, `rs2/operation/command/mod.rs:705`, `rs2/operation/command/mod.rs:713` |
| `raft::SnapshotStatus` | 5 | 3 | `rs2/operation/ready/mod.rs:623`, `rs2/router/message.rs:210`, `rs2/operation/ready/snapshot.rs:229` |
| `raft::RawNode` | 5 | 1 | `rs2/raft/peer.rs:51`, `rs2/raft/peer.rs:171`, `rs2/raft/peer.rs:440` |
| `raft::Error` | 5 | 2 | `rs2/operation/command/admin/conf_change.rs:150`, `rs2/operation/command/admin/conf_change.rs:150`, `rs2/operation/ready/snapshot.rs:435` |
| `raft::GetEntriesContext` | 4 | 4 | `rs2/operation/command/admin/merge/prepare.rs:308`, `rs2/operation/command/admin/merge/commit.rs:202`, `rs2/operation/unsafe_recovery/report.rs:99` |
| `raft::NO_LIMIT` | 3 | 3 | `rs2/operation/command/admin/merge/prepare.rs:307`, `rs2/operation/command/admin/merge/commit.rs:201`, `rs2/operation/unsafe_recovery/report.rs:98` |
| `raft::Ready` | 3 | 2 | `rs2/operation/ready/mod.rs:1046`, `rs2/operation/ready/mod.rs:1294`, `rs2/operation/query/mod.rs:217` |
| `raft::RaftState` | 3 | 1 | `rs2/raft/storage.rs:280`, `rs2/raft/storage.rs:296`, `rs2/raft/storage.rs:298` |
| `raft::StorageError` | 3 | 1 | `rs2/operation/ready/snapshot.rs:436`, `rs2/operation/ready/snapshot.rs:465`, `rs2/operation/ready/snapshot.rs:490` |
| `raft::ProgressState` | 2 | 2 | `rs2/operation/command/admin/transfer_leader.rs:439`, `rs2/operation/command/admin/merge/mod.rs:110` |
| `eraftpb::ConfChange` | 1 | 1 | `rs2/operation/command/mod.rs:706` |
| `raft::INVALID_INDEX` | 1 | 1 | `rs2/operation/command/admin/merge/mod.rs:111` |
| `eraftpb::ConfState` | 1 | 1 | `rs2/raft/storage.rs:296` |
| `raft::Storage` | 1 | 1 | `rs2/raft/storage.rs:279` |
| `raft::util` | 1 | 1 | `rs2/raft/peer.rs:680` |

Raft internals (same counting rules as §2.4):

| Object | Member | Sites | Kind | Examples (file:line) |
|---|---|---:|---|---|
| ProgressTracker via prs() | `has_quorum()` | 3 | read | `rs2/operation/life.rs:1062`, `rs2/operation/life.rs:1116`, `rs2/operation/unsafe_recovery/force_leader.rs:91` |
| ProgressTracker via prs() | `get()` | 2 | read | `rs2/operation/life.rs:1014`, `rs2/raft/peer.rs:992` |
| ProgressTracker via prs() | `iter()` | 2 | read | `rs2/operation/command/admin/compact_log.rs:177`, `rs2/operation/unsafe_recovery/force_leader.rs:340` |
| ProgressTracker via prs() | `(handle bound to a local)` | 2 | read | `rs2/operation/command/admin/transfer_leader.rs:78`, `rs2/operation/query/mod.rs:416` |
| ProgressTracker via prs() | `votes()` | 2 | read | `rs2/operation/unsafe_recovery/force_leader.rs:118`, `rs2/operation/unsafe_recovery/force_leader.rs:289` |
| ProgressTracker via prs() | `conf()` | 1 | read | `rs2/raft/peer.rs:681` |
| Raft | `state` | 8 | read | `rs2/operation/command/admin/conf_change.rs:208`, `rs2/operation/ready/mod.rs:847`, `rs2/operation/unsafe_recovery/force_leader.rs:116` |
| Raft | `election_elapsed` | 5 | read | `rs2/operation/query/mod.rs:440`, `rs2/operation/unsafe_recovery/force_leader.rs:52`, `rs2/operation/unsafe_recovery/force_leader.rs:59` |
| Raft | `adjust_max_inflight_msgs()` | 4 | mut-call | `rs2/operation/life.rs:895`, `rs2/operation/life.rs:988`, `rs2/operation/life.rs:1074` |
| Raft | `has_pending_conf()` | 3 | read | `rs2/operation/command/admin/conf_change.rs:66`, `rs2/operation/command/admin/transfer_leader.rs:121`, `rs2/operation/command/admin/transfer_leader.rs:451` |
| Raft | `msgs.push()` | 3 | mut-call | `rs2/operation/command/admin/transfer_leader.rs:143`, `rs2/operation/command/admin/transfer_leader.rs:422`, `rs2/operation/query/lease.rs:64` |
| Raft | `become_follower()` | 3 | mut-call | `rs2/operation/command/admin/conf_change.rs:170`, `rs2/operation/command/admin/merge/commit.rs:695`, `rs2/operation/unsafe_recovery/force_leader.rs:208` |
| Raft | `pre_vote` | 3 | WRITE | `rs2/operation/unsafe_recovery/force_leader.rs:110`, `rs2/operation/unsafe_recovery/force_leader.rs:140`, `rs2/operation/unsafe_recovery/force_leader.rs:213` |
| Raft | `set_check_quorum()` | 3 | mut-call | `rs2/operation/unsafe_recovery/force_leader.rs:141`, `rs2/operation/unsafe_recovery/force_leader.rs:179`, `rs2/operation/unsafe_recovery/force_leader.rs:212` |
| Raft | `lead_transferee` | 2 | read | `rs2/operation/txn_ext.rs:169`, `rs2/raft/peer.rs:881` |
| Raft | `randomized_election_timeout()` | 2 | read | `rs2/operation/query/mod.rs:441`, `rs2/operation/unsafe_recovery/force_leader.rs:67` |
| Raft | `promotable()` | 2 | read | `rs2/operation/unsafe_recovery/force_leader.rs:57`, `rs2/operation/unsafe_recovery/force_leader.rs:214` |
| Raft | `(whole `raft` borrowed: see alias rows)` | 1 |  | `rs2/operation/life.rs:986` |
| Raft | `pending_conf_index` | 1 | read | `rs2/operation/command/admin/transfer_leader.rs:452` |
| Raft | `vote` | 1 | read | `rs2/operation/ready/mod.rs:1136` |
| Raft | `in_lease()` | 1 | read | `rs2/operation/query/lease.rs:292` |
| Raft | `election_timeout()` | 1 | read | `rs2/operation/unsafe_recovery/force_leader.rs:51` |
| Raft | `id` | 1 | read | `rs2/raft/peer.rs:200` |
| Raft | `leader_id` | 1 | read | `rs2/raft/peer.rs:658` |
| Raft | `term` | 1 | read | `rs2/raft/peer.rs:677` |
| RaftLog | `committed` | 17 | WRITE/read | `rs2/operation/command/admin/compact_log.rs:615`, `rs2/operation/command/admin/compact_log.rs:619`, `rs2/operation/command/admin/merge/commit.rs:651` |
| RaftLog | `last_index()` | 13 | read | `rs2/operation/command/admin/conf_change.rs:124`, `rs2/operation/command/admin/conf_change.rs:127`, `rs2/operation/command/admin/merge/prepare.rs:289` |
| RaftLog | `applied` | 5 | read | `rs2/operation/unsafe_recovery/demote.rs:113`, `rs2/operation/unsafe_recovery/report.rs:49`, `rs2/operation/unsafe_recovery/report.rs:54` |
| RaftLog | `persisted` | 3 | read | `rs2/operation/query/mod.rs:423`, `rs2/operation/unsafe_recovery/force_leader.rs:339`, `rs2/raft/peer.rs:456` |
| RaftLog | `term()` | 2 | read | `rs2/operation/query/mod.rs:431`, `rs2/raft/peer.rs:953` |
| RaftLog | `first_index()` | 1 | read | `rs2/operation/command/admin/conf_change.rs:146` |
| RaftLog | `entries()` | 1 | read | `rs2/operation/command/admin/merge/prepare.rs:305` |
| RaftLog | `commit_to()` | 1 | mut-call | `rs2/operation/command/admin/merge/commit.rs:652` |
| RaftLog | `maybe_append()` | 1 | mut-call | `rs2/operation/command/admin/merge/commit.rs:700` |

**Totals (v2):** 34 table rows (internal members), 102 sites; **4 field writes** (`raft.pre_vote` ×3,
`rs2/operation/unsafe_recovery/force_leader.rs:110`, `:140`, `:213`; `raft.raft_log.committed` ×1, `:361`) and
**15 mutating calls** (`adjust_max_inflight_msgs` ×4, `msgs.push` ×3 — transfer leader `rs2/operation/command/admin/transfer_leader.rs:143`, `:422`
and lease read `rs2/operation/query/lease.rs:64` —, `become_follower` ×3, `set_check_quorum` ×3, `raft_log.commit_to` ×1,
`raft_log.maybe_append` ×1). No group commit, no `max_msg_size` write, no `max_apply_unpersisted_log_limit`.

v2 `Storage` impl (`rs2/raft/storage.rs:279-333`): identical signatures; `initial_state` asserts `hard_state.commit == 0
⇔ uninitialized` and returns `ConfState::default()` then (`:280-299`) — v2 persists the HardState even for
uninitialized peers; `entries`/`term` go to the shared v1 `EntryStorage` (so `LogTemporarilyUnavailable` as in v1);
`snapshot` → `rs2/operation/ready/snapshot.rs:421-492` (tablet snapshot generated by the read worker,
`rs/store/async_io/read.rs:215-220`; `SnapshotTemporarilyUnavailable` ×3, `:435`, `:464`, `:489`). Same ready loop
contract as v1: leader messages sent before the write (`rs2/operation/ready/mod.rs:792-805`), persisted messages
attached to the write task (`:824-838`), `advance_append_async` (`:875`), `on_persist_ready` (`:906`).

## 4. Other crates (summary)

| Crate | Item | Sites | Files | Examples |
|---|---|---:|---:|---|
| backup | `raft::StateRole` | 2 | 1 | `components/backup/src/endpoint.rs:872`, `components/backup/src/endpoint.rs:883` |
| backup-stream | `raft::StateRole` | 7 | 3 | `components/backup-stream/src/subscription_manager.rs:691`, `components/backup-stream/src/observer.rs:125`, `components/backup-stream/src/observer.rs:126` |
| cdc | `raft::StateRole` | 3 | 1 | `components/cdc/src/observer.rs:142`, `components/cdc/src/observer.rs:147`, `components/cdc/src/observer.rs:181` |
| cdc | `raft::INVALID_ID` | 1 | 1 | `components/cdc/src/observer.rs:150` |
| engine_panic | `eraftpb::Entry` | 4 | 1 | `components/engine_panic/src/raft_engine.rs:19`, `components/engine_panic/src/raft_engine.rs:29`, `components/engine_panic/src/raft_engine.rs:78` |
| engine_rocks | `eraftpb::Entry` | 6 | 1 | `components/engine_rocks/src/raft_engine.rs:27`, `components/engine_rocks/src/raft_engine.rs:38`, `components/engine_rocks/src/raft_engine.rs:53` |
| engine_traits | `eraftpb::Entry` | 5 | 1 | `components/engine_traits/src/raft_engine.rs:39`, `components/engine_traits/src/raft_engine.rs:48`, `components/engine_traits/src/raft_engine.rs:56` |
| engine_traits | `raft::Error` | 5 | 1 | `components/engine_traits/src/errors.rs:175`, `components/engine_traits/src/errors.rs:176`, `components/engine_traits/src/errors.rs:178` |
| engine_traits | `raft::StorageError` | 3 | 1 | `components/engine_traits/src/errors.rs:178`, `components/engine_traits/src/errors.rs:179`, `components/engine_traits/src/errors.rs:182` |
| error_code | `raft::Error` | 12 | 1 | `components/error_code/src/raft.rs:22`, `components/error_code/src/raft.rs:25`, `components/error_code/src/raft.rs:26` |
| hybrid_engine | `raft::StateRole` | 2 | 1 | `components/hybrid_engine/src/observer/load_eviction.rs:366`, `components/hybrid_engine/src/observer/load_eviction.rs:374` |
| hybrid_engine | `eraftpb::Message` | 1 | 1 | `components/hybrid_engine/src/observer/load_eviction.rs:284` |
| into_other | `raft::Error` | 3 | 1 | `components/into_other/src/lib.rs:37`, `components/into_other/src/lib.rs:38`, `components/into_other/src/lib.rs:39` |
| into_other | `raft::StorageError` | 1 | 1 | `components/into_other/src/lib.rs:39` |
| raft_log_engine | `eraftpb::Entry` | 7 | 1 | `components/raft_log_engine/src/engine.rs:41`, `components/raft_log_engine/src/engine.rs:41`, `components/raft_log_engine/src/engine.rs:43` |
| resolved_ts | `raft::StateRole` | 5 | 1 | `components/resolved_ts/src/observer.rs:81`, `components/resolved_ts/src/observer.rs:83`, `components/resolved_ts/src/observer.rs:98` |
| server | `eraftpb::Entry` | 1 | 1 | `components/server/src/raft_engine_switch.rs:153` |
| tidb_query_common | `raft::StateRole` | 1 | 1 | `components/tidb_query_common/src/storage/mod.rs:108` |
| tikv(src) | `raft::SnapshotStatus` | 8 | 3 | `src/server/raft_client.rs:392`, `src/server/raft_client.rs:400`, `src/server/raft_client.rs:419` |
| tikv(src) | `raft::StateRole` | 6 | 2 | `src/server/raftkv/mod.rs:855`, `src/server/raftkv/mod.rs:859`, `src/server/lock_manager/deadlock.rs:373` |
| tikv(src) | `eraftpb::Entry` | 3 | 2 | `src/server/debug.rs:149`, `src/server/debug.rs:820`, `src/server/debug2.rs:644` |
| tikv(src) | `eraftpb::MessageType` | 3 | 3 | `src/server/raftkv/mod.rs:859`, `src/server/service/kv.rs:194`, `src/server/raft_client.rs:1234` |
| tikv(src) | `raft::RawNode` | 2 | 2 | `src/server/debug.rs:504`, `src/server/debug2.rs:415` |
| tikv(src) | `raft::Config` | 2 | 2 | `src/server/debug.rs:493`, `src/server/debug2.rs:404` |
| tikv(src) | `eraftpb::Message` | 1 | 1 | `src/server/raftkv/mod.rs:855` |
| tikv-ctl | `eraftpb::Entry` | 4 | 1 | `cmd/tikv-ctl/src/executor.rs:687`, `cmd/tikv-ctl/src/executor.rs:792`, `cmd/tikv-ctl/src/executor.rs:1095` |
| tikv-ctl | `eraftpb::EntryType` | 3 | 1 | `cmd/tikv-ctl/src/executor.rs:325`, `cmd/tikv-ctl/src/executor.rs:330`, `cmd/tikv-ctl/src/executor.rs:339` |
| tikv-ctl | `eraftpb::ConfChangeV2` | 3 | 1 | `cmd/tikv-ctl/src/executor.rs:340`, `cmd/tikv-ctl/src/executor.rs:343`, `cmd/tikv-ctl/src/executor.rs:346` |
| tikv-ctl | `eraftpb::ConfChange` | 3 | 1 | `cmd/tikv-ctl/src/executor.rs:331`, `cmd/tikv-ctl/src/executor.rs:334`, `cmd/tikv-ctl/src/executor.rs:337` |
| tikv_kv | `raft::SnapshotStatus` | 1 | 1 | `components/tikv_kv/src/raft_extension.rs:39` |

Raft types also cross into other crates through raftstore's coprocessor observer interfaces
(`rs/coprocessor/mod.rs`, `rs/coprocessor/dispatcher.rs`): `RoleChange { state: StateRole, leader_id,
prev_lead_transferee, vote, … }` (`rs/coprocessor/mod.rs:279-297`, consumed by cdc, resolved_ts, backup,
backup-stream, deadlock detector), `ReadIndexObserver::on_step(&mut eraftpb::Message, StateRole)` (`:606`, used by
`ReplicaReadLockChecker`, `src/server/raftkv/mod.rs:854`), `pre_ack_transfer_leader(&eraftpb::Message)` (`:654`,
used by hybrid_engine `components/hybrid_engine/src/observer/load_eviction.rs:281-284`),
`on_applied_current_term(StateRole, …)` (`:601`). These need only `StateRole` and eraftpb, not a RawNode.

## 5. eraftpb (raft-proto)

### 5.1 Codec and generated types

- **Codec: `protobuf-codec` (rust-protobuf 2.8, pingcap fork)**. The workspace `raft` dependency enables
  `protobuf-codec` (`Cargo.toml:424-426`), raftstore-v2 takes raft-proto's default (`protobuf-codec`), kvproto's
  default feature is `protobuf-codec` = `raft-proto/protobuf-codec` (kvproto `Cargo.toml` `[features]`); no TiKV
  `Cargo.toml` mentions `prost-codec`; `Cargo.lock:6085-6092` shows raft-proto depending on `protobuf 2.8.0` and
  `bytes`, not `prost`. raft-proto refuses both codecs at once (`raft-rs:proto/src/lib.rs:49-53`).
- raft-proto's `protobuf-codec` feature turns on `protobuf/bytes` and protobuf-build's bytes option, so every proto
  `bytes` field is **`bytes::Bytes`**. From the generated `eraftpb.rs` of a local TiKV build of this raft-proto commit
  (`/dev/shm/tikv-fixcheck/target/debug/build/raft-proto-38f8115cc6965011/out/protos/eraftpb.rs`, whose fingerprint
  names `ad13f3d`):

| Message | Field types (rust-protobuf 2.8, all fields `pub`) |
|---|---|
| `Entry` | `entry_type: EntryType, term: u64, index: u64, data: bytes::Bytes, context: bytes::Bytes, sync_log: bool` (`:30-40`) |
| `SnapshotMetadata` | `conf_state: SingularPtrField<ConfState>, index: u64, term: u64` (`:402-409`) |
| `Snapshot` | `data: bytes::Bytes, metadata: SingularPtrField<SnapshotMetadata>` (`:675-681`) |
| `Message` | `msg_type, to, from, term, log_term, index, entries: RepeatedField<Entry>, commit, commit_term, snapshot: SingularPtrField<Snapshot>, request_snapshot, reject, reject_hint, context: bytes::Bytes, deprecated_priority: u64, priority: i64` (`:918-938`) |
| `HardState` | `term, vote, commit` (`:1689-1696`) |
| `ConfState` | `voters, learners, voters_outgoing, learners_next: Vec<u64>, auto_leave: bool` (`:1940-1949`) |
| `ConfChange` | `change_type, node_id, context: bytes::Bytes, id` (`:2289-2297`) |
| `ConfChangeSingle` | `change_type, node_id` (`:2580-2586`) |
| `ConfChangeV2` | `transition, changes: RepeatedField<ConfChangeSingle>, context: bytes::Bytes` (`:2790-2797`) |

  Accessors generated: `get_x() -> &[u8]` for bytes, `set_x(Bytes)`, `mut_x() -> &mut Bytes`, `take_x() -> Bytes`;
  `get_entries() -> &[Entry]`, `set_entries(RepeatedField<Entry>)`, `mut_entries()`, `take_entries() ->
  RepeatedField<Entry>`; `get_snapshot()/mut_snapshot()/take_snapshot()/has_snapshot()` for singular messages.
  TiKV depends on the `Bytes` type directly: `raftstore::bytes_capacity(b: &bytes::Bytes)` is applied to
  `&e.data` / `&e.context` on 10 lines (`rs/lib.rs:30`; e.g. `rs/store/entry_storage.rs:175`,
  `rs/store/fsm/apply.rs:3565`).

### 5.2 Access style used by TiKV

Both styles, mixed freely. Counts over the whole non-test tree (pattern in the left column; names that are
eraftpb-specific are attributable, generic ones like `get_term()` are shared with kvproto and not counted):

| Pattern | Sites | Examples |
|---|---:|---|
| getter `get_msg_type()` | 30 | `rs/store/util.rs:85`, `rs/store/msg.rs:829`, `src/server/service/kv.rs:194` |
| setter `set_msg_type(..)` | 8 | `rs/store/peer.rs:2013`, `:4073` |
| field writes `(msg|m|resp).(msg_type|to|from|term|index|commit|reject|log_term) = …` on eraftpb `Message` | 19 lines | `rs/store/fsm/peer.rs:1308-1310`, `:1874-1878`, `rs/store/peer.rs:2014-2017`, `rs2/operation/unsafe_recovery/force_leader.rs:169-173`, `rs2/operation/query/lease.rs:58-61` |
| field reads `entry.index`, `entry.term`, `entry.data`, `&entry.context` | common (not counted) | `rs/store/util.rs:104-105`, `rs/store/peer.rs:1290`, `:2953`, `:3006`, `:3219` |
| `get_entry_type()` | 10 | `rs/store/util.rs:763`, `rs/store/peer.rs:4490` |
| `get_log_term()` / `set_log_term()` | 5 / 4 | `rs/store/peer.rs:4841`, `:4079` |
| `get_metadata()` / `mut_metadata()` (Snapshot) | ≤ 22 / ≤ 16 (some are encryption's) | `rs/store/peer.rs:1885`, `rs/store/util.rs:146-150` |
| `mut_voters/learners/voters_outgoing/learners_next()` | 2/1/3/1 | `rs/store/util.rs:852-862` |
| `set_node_id`, `set_transition`, `set_changes`, `set_change_type` | 2, 2, …, … | `rs/store/util.rs:950-987` |
| `take_entries()` / `set_entries(..)` / `get_entries()` | 7 / 8 / 14 | `rs/store/peer.rs:2018`, `rs/store/fsm/store.rs:416` |
| `mut_hard_state()` / `get_hard_state()` / `set_hard_state()` (via kvproto `RaftLocalState`) | 13 / 9 / 2 | `rs/store/peer_storage.rs:192`, `:366`, `:1016` |
| constructors `Message::new()` / `::default()` | 8 / (≤ 45 incl. kvproto) | `rs/store/peer.rs:4071`, `:2012` |
| `Entry::default()` + `merge_from_bytes` (raft engine decode) | 10 | `components/engine_rocks/src/raft_engine.rs:53-54` |
| protobuf trait `write_to_bytes()`, `merge_from_bytes()`, `compute_size()` on eraftpb values | (shared names) | `rs/store/peer.rs:1908` (`Message::compute_size`), `rs/store/entry_storage.rs:818`, `:836` (`Entry::compute_size`) |
| `ConfChangeI::{as_v2, into_v2}`, `ConfChangeV2::{leave_joint, enter_joint}` (raft-proto helpers) | 3 + 2 | `rs/store/util.rs:1013-1017`, `rs/store/fsm/apply.rs:1355`, `rs2/operation/command/mod.rs:710` |

An adapter that changed the eraftpb types (field types, `RepeatedField`, `SingularPtrField`, getters/setters, the
`protobuf::Message` trait) would touch hundreds of sites; keeping raft-proto as is costs nothing.

### 5.3 Where eraftpb values cross crate boundaries (wire and disk formats)

| Boundary | eraftpb type | Reference |
|---|---|---|
| Raft wire (gRPC `Raft`/`BatchRaft` streams) | `raft_serverpb.RaftMessage.message: eraftpb.Message` | kvproto `proto/raft_serverpb.proto:15-32`; built in `rs/store/peer.rs` `build_raft_message`, read e.g. `rs/store/fsm/peer.rs:2734`, `src/server/service/kv.rs:194-197` |
| Snapshot transfer | `RaftMessage` with `MsgSnapshot` as the head of the snapshot stream; `Snapshot.data` = kvproto `RaftSnapshotData` | `src/server/snap.rs:163-170`, `:309-315`, `src/server/tablet_snap.rs:196-227` |
| Raft state on disk | `raft_serverpb.RaftLocalState.hard_state: eraftpb.HardState` (+ `last_index`) | kvproto `proto/raft_serverpb.proto:159-162`; `RaftLogBatch::put_raft_state` (`components/engine_traits/src/raft_engine.rs:178`) |
| Raft log on disk | `eraftpb.Entry`, protobuf-encoded | `RaftEngine::{get_entry, fetch_entries_to, scan_entries}`, `RaftLogBatch::append(.., Vec<Entry>)` (`components/engine_traits/src/raft_engine.rs:39-56`, `:166-170`); raft-engine `MessageExt { type Entry: protobuf::Message }` (raft-engine `src/log_batch.rs:39-43`, TiKV impl `components/raft_log_engine/src/engine.rs:38-45`); RocksDB variant `put_msg`/`merge_from_bytes` (`components/engine_rocks/src/raft_engine.rs:53-54`, `:373`). Default raft engine: raft-engine (`src/config/mod.rs:2000-2002`, `enable: true`) |
| Replicated data inside entries | `raft_cmdpb.CommitMergeRequest.entries: repeated eraftpb.Entry` (source-region log carried inside a target-region entry) | kvproto `proto/raft_cmdpb.proto:224-230`; used `rs/store/peer.rs:1252-1312` |
| Command/PD protocol | `raft_cmdpb.ChangePeerRequest.change_type`, `pdpb.ChangePeer.change_type: eraftpb.ConfChangeType` | kvproto `proto/raft_cmdpb.proto:117-121`, `proto/pdpb.proto:543-546` |
| Debug service | `debugpb.RaftLogResponse.entry: eraftpb.Entry` | kvproto `proto/debugpb.proto:125-127` |

Payload conventions TiKV puts into eraftpb fields: `Entry.data` = serialized `RaftCmdRequest` (v1,
`rs/store/peer.rs:4726`) or the simple-write encoding (v2; v1 apply decodes both, `rs/store/fsm/apply.rs:1273-1280`);
`Entry.context` = `ProposalContext` bytes (`rs/store/peer.rs:3219`); `ConfChange(V2).context` = `RaftCmdRequest`
(`rs/store/fsm/apply.rs:1360`); `MsgReadIndex.entries[0].data` = `ReadIndexContext`; `Message.context` =
`TransferLeaderContext` for `MsgTransferLeader` (`rs/store/fsm/peer.rs:3907`); the first append of a new split region
is an empty entry at index 6 (`rs/store/util.rs:97-108`).

## 6. Optional or TiKV-specific raft-rs behaviour that TiKV relies on

| Behaviour | Relied on? | Evidence |
|---|---|---|
| **Async Ready** (persist in a separate write thread; `advance_append_async` + `on_persist_ready(number)`; `Ready::number()`; `persisted_messages`) | **Yes, by default.** `store_io_pool_size = 1` (`rs/store/config.rs:605`) ⇒ async write workers; the synchronous path (pool size 0 ⇒ `sync_write_worker`, `rs/store/fsm/store.rs:1489-1500`) uses `advance_append` + `on_persist_ready` on the poll thread | `rs/store/peer.rs:3061`, `:3446`, `:3469-3530`; write worker syncs the raft engine (`consume_and_shrink(.., true, ..)`, `rs/store/async_io/write.rs:926-932`) and only then sends the task's messages (`:975-993`) |
| **Leader sends `Ready::messages()` before its own append is persisted** | **Yes.** `take_messages()` sent right away with `assert!(is_leader())` (`rs/store/peer.rs:2982-2986`; v2 `rs2/operation/ready/mod.rs:792-805`); followers' messages are `persisted_messages`, sent after the write | raft-rs sets `is_persisted_msg = state != Leader` (`raft-rs:src/raw_node.rs:555`) |
| **Async log fetch** (`LogTemporarilyUnavailable` + `on_entries_fetched`) | **Yes**, whenever `GetEntriesContext::can_async()` and the range is not cached | §2.5; `rs/store/fsm/peer.rs:2079-2111`, v2 `rs2/operation/ready/mod.rs:506` |
| **Apply before local persist** (`max_apply_unpersisted_log_limit`) | **Yes**, v1 only, enabled after the peer applied up to its last index (1024 by default) | `rs/store/peer.rs:1208-1245`, `:6131-6140` |
| `max_committed_size_per_ready` (committed entries paged across readies, also in `LightReady`) | Yes, 16 MiB | `rs/store/peer.rs:991`, `:3111-3115` |
| `request_snapshot` (witness → voter) | Yes, v1 | `rs/store/fsm/peer.rs:6324` |
| `priority` / `set_priority` (election priority) | Yes, witness = −1, v1 | `rs/store/peer.rs:992`, `:3392-3394`, `rs/store/fsm/peer.rs:7305` |
| `skip_bcast_commit` | Yes: config `true`; turned off on becoming leader and while urgent proposals are pending, back on after they apply | `rs/store/peer.rs:2426`, `:3231`, `:3993` |
| `commit_to_current_term` | **No** (not called) | grep: no non-test site |
| `apply_to_current_term` | Yes, once | `rs/store/peer.rs:5807` |
| `campaign` | v1: single-peer region at creation `rs/store/peer.rs:1100`; new split region `:3915`; force leader `rs/store/fsm/peer.rs:1335`, `:1805`. v2: `rs2/raft/peer.rs:259`, `:775`, `rs2/operation/command/admin/split.rs:929`, force leader `rs2/operation/unsafe_recovery/force_leader.rs:113`, `:225` | |
| Group commit (`assign_commit_groups`, `enable_group_commit`, `Progress.commit_group_id`) | Yes, v1 DR auto-sync | §2.4 |
| Hibernate regions (`tick() -> bool`, `ping()`, `election_elapsed`, `randomized_election_timeout()`) | Yes (`hibernate_regions = true`, `rs/store/config.rs:608`) | `rs/store/fsm/peer.rs:2417`, `:2426`, `:3159`, `:1697-1725`, `:1997`; `rs/store/peer.rs:1601`, `:1708` |
| `report_unreachable`, `report_snapshot` | Yes | §2.2, §2.8 |
| Follower read / lease read touching raft internals | Yes: `read_index` + `read_states`; dropped-read detection via `pending_read_count()`/`ready_read_count()`; lease-read shortcut pushes `MsgReadIndexResp` into `raft.msgs`; `raft.in_lease()` | §2.9 |
| Bootstrap at index 5 (`RAFT_INIT_LOG_INDEX = RAFT_INIT_LOG_TERM = 5`) | Yes. The first region (`write_initial_raft_state`, `rs/store/peer_storage.rs:1206-1229`, called from `rs/store/bootstrap.rs:81-86`) and every new split region (`init_raft_state`, `rs/store/peer_storage.rs:180-200`) start with `last_index = 5`, `HardState{term 5, commit 5}`, `truncated_state = (5, 5)`, `applied = 5`. raft-rs therefore starts on a log whose `first_index() = 6 > last_index() = 5` with `term(5) = 5` from the truncated state (`rs/store/entry_storage.rs:973-976`) and **no snapshot**; `Config.applied = 5`. First vote of a split region has term 6 and the first append is an empty entry at index 6 (`rs/store/util.rs:79-108`) | |
| New peer created by a message | Yes. `maybe_create_peer` (`rs/store/fsm/store.rs:2410`) accepts `MsgRequestVote`, `MsgRequestPreVote`, or `MsgHeartbeat` with `commit == INVALID_INDEX` (`is_initial_msg`, `rs/store/util.rs:131-138`); the peer's region has no peers, so `initial_state` gives empty `HardState` and **empty `ConfState`**, log empty (last_index 0); it waits for `MsgSnapshot`. v1 **does not persist the HardState of such a peer until a snapshot is applied** (`rs/store/peer_storage.rs:1012-1017`, "Last index is 0 means the peer is created from raft message …"); v2 does persist it (`rs2/raft/storage.rs:282-284`) | |
| Unsafe recovery / force leader mutating raft state | Yes: §2.4 (pre_vote, check_quorum, fake vote responses, become_follower, commit forwarding, `unstable.offset` / `committed` / `persisted` rewrite on force compact) | `rs/store/fsm/peer.rs:1760-1940`, `:5631-5674`; `rs/store/peer.rs:2314-2348`; v2 `rs2/operation/unsafe_recovery/force_leader.rs` |
| Witness | Yes, v1: priority −1, empty snapshot for witness targets, witness never generates snapshots, `request_snapshot` on switch back, `MsgVoterReplicatedIndex*` extra messages | §2.5, §2.8 |
| Merge appends entries behind raft's back | Yes: `raft_log.maybe_append`, `raft_log.commit_to`, `become_follower` | `rs/store/peer.rs:1252-1312`; v2 `rs2/operation/command/admin/merge/commit.rs:651-702` |
| Transfer leader handshake outside raft | Yes: `MsgTransferLeader` intercepted, re-injected through `raft.msgs`; `RawNode::transfer_leader` only after the ack | §2.4 |
| `batch_append`, `ReadOnlyOption::LeaseBased`, `max_uncommitted_size`, `disable_proposal_forwarding`, `auto_leave` | **Not used** | §2.6, §2.7 |

## 7. Test-only use (excluded above)

- `raft::`/`raft_proto::` path occurrences: 276 in `components/`, `src/`, `cmd/` as checked in vs 207 in the
  non-test copy (so 69 are inside test-gated code), plus 59 in `tests/` and `components/test_raftstore*`.
- No RawNode member is used only by test code: running the same chain extraction over the unstripped `components/`
  and `tests/` gives the same set of 77 distinct members as the non-test tree (403 vs 402 chain sites).
- `testexport`-only: `RaftStatus.unstable_entries_*` in the debug dump (`rs/store/region_meta.rs:98-103`, `:139-143`)
  read `raft_log.unstable` sizes; `DebuggerImplV2::new_debugger` (`src/server/debug2.rs:1203`);
  v2 `AsyncWriter::subscribe_flush` (`rs2/operation/ready/async_writer.rs:178`).
- `test_pd_client` (linked into tikv-server through `causal_ts`, §1.1) uses only `eraftpb::ConfChangeType`.

## 8. What this means for an adapter (sizing notes)

1. **API surface to provide** (v1 ∪ v2, non-test): `RawNode::new` + 25 RawNode methods (§2.2); `Ready` with 14
   accessors and `LightReady` with 5 (§2.3); the `Storage` trait exactly as in raft-rs, including
   `GetEntriesContext` (`empty`, `can_async`, opaque pass-through to `on_entries_fetched`) and the five
   `StorageError` variants (§2.5); `Config` with 14 fields set (§2.6); `Status` (`id`, `hs`, `ss`, `applied`,
   `progress: Option<&ProgressTracker>`), `SoftState` fields, `ReadState`, `SnapshotStatus`, `StateRole`,
   `ProgressState`, `INVALID_ID`/`INVALID_INDEX`/`NO_LIMIT`, `util::limit_size`, `util::Union`,
   `raft::Error`/`Result`, `Changer` + `ProgressTracker::{clone, apply_conf, maximal_committed_index, is_singleton,
   conf, get, iter, votes, has_quorum}`.
2. **The hard part is not the RawNode API but the public `raft` field**: 55 internal-member rows / 187 sites in v1,
   34 / 102 in v2 (§2.4, §3), including 12 field writes and 49 mutating calls across both. An adapter must either
   expose a `raft: Raft<T>`-shaped object with these fields and methods (`raft_log.{committed, persisted, applied,
   last_index, first_index, term, last_term, entries, maybe_append, commit_to, unstable.{offset, entries,
   release_entry_buffer}, max_apply_unpersisted_log_limit}`, `prs()`, `msgs`, `pre_vote`, `term`, `vote`, `state`,
   `leader_id`, `lead_transferee`, `pending_conf_index`, `election_elapsed`, `read_states`, `read_only.*`,
   `r.max_msg_size`, …), or TiKV's ~290 sites get rewritten against a narrower interface.
3. **eraftpb stays**: it is TiKV's wire format (kvproto `RaftMessage` embeds it), its on-disk raft log and raft state
   format (raft-engine stores protobuf `Entry`; `RaftLocalState` embeds `HardState`), and it is nested inside
   replicated data (`CommitMergeRequest.entries`). The replacement must consume and produce
   `raft_proto::eraftpb` types built with `protobuf-codec` (`bytes::Bytes` payloads, `RepeatedField`,
   `SingularPtrField`).
4. **Behavioural contracts that must hold** (beyond the Raft paper): async ready numbering and
   `on_persist_ready`; leader messages released before the leader's own persist, follower messages only after;
   async entry fetch; apply-before-persist up to a limit; a log that starts at index 6 with no snapshot; peers
   created with empty `ConfState` that learn membership only from a snapshot; local-only messages rejected by
   `step` (`StepLocalMsg`); `propose` and `read_index` drops observable from `last_index` and read counters;
   `snap()` exposing an accepted-but-unpersisted snapshot; `tick()` returning whether a ready is pending.

## The scripts (`scripts/bench/tikv/perf/b2survey/`; the data files were scratch)

`strip_tests.py`, `check_strip.py` (non-test copy and its check), `nt/` (the non-test copy), `raft_imports.py` →
`raft_refs.tsv`, `item_sites.py` → `item_sites.tsv`, `chains.py` → `v1_chains.tsv`, `v2_chains.tsv` (paths relative
to the component), `v1_chains_full.tsv`, `v2_chains_full.tsv`, `v1_alias.tsv`, `v2_alias.tsv`, `group_chains.py`,
`closure.py`.

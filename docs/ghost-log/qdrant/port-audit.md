# Qdrant CSM: port boundary and audit

The port boundary (QD1-2, 2026-11-08), read at the pin `0dc965af`. The T ledger (transformations the port makes,
as in the earlier cases) starts in §4 with QD1-4.

## 1. The core: `lib/storage/src/content_manager/consensus_state_machine/`

| File | Lines | What | Port |
|---|---|---|---|
| `mod.rs` | 420 | `ConsensusStateMachine { state, context }`: `new`, `state`, `context`, `resync_collection`, `apply_actions`, `plan`, `plan_collection_meta`; `NodeContext` (node-local config, `shard_distribution`, `collection_config`); `Plan { actions, result }` | core |
| `action.rs` | 422 | `Action` (33 variants, plus 5 behind `staging`), `CollectionConfigDiff`, `apply_collection_config_diffs`, `LocalShardInitMode`, `TransferOutcome` | core |
| `state/mod.rs` | 70 | `ClusterState { collections, aliases, peer_address_by_id, peer_metadata_by_id, cluster_metadata, quota_config }` and its lookups (`collection`, `has_collection`, `resolve_collection`) | core |
| `state/apply.rs` | 362 | `ClusterState::apply_action`: total, map updates only | core, first (QD1-4) |
| `state/plan.rs` | 2,085 | 18 `plan_*` entry functions and their helpers (abort transfer, abort resharding, replica changes, remove peer) | core |
| `tests/` | 5,577 | proptests (`replay.rs`, `prop.rs`) and per-operation tests | not ported; run against the original, and their properties restated as theorems |

**The operations** (`ConsensusOperations`, `content_manager/mod.rs`): `CollectionMeta` (16 kinds:
`CreateCollection`, `UpdateCollection`, `DeleteCollection`, `ChangeAliases`, `Resharding`, `TransferShard`,
`SetShardReplicaState`, `CreateShardKey`, `DropShardKey`, `CreateNamedVector`, `DeleteNamedVector`,
`CreatePayloadIndex`, `DropPayloadIndex`, `Nop`, and two `staging` tests), `AddPeer`, `RemovePeer`,
`UpdatePeerMetadata`, `UpdateClusterMetadata`, `SetQuotaConfig`. `RequestSnapshot` and `ReportSnapshot` are
consensus-thread signals: `plan` refuses them.

## 2. Types the core reads from other crates

| Type | Crate | Shape | Treatment (R2, R4) |
|---|---|---|---|
| `collection_state::State` | collection | `config`, `shards: AHashMap<ShardId, ShardInfo { replicas: HashMap<PeerId, ReplicaState> }>`, `resharding: Option<ReshardState>`, `transfers: HashSet<ShardTransfer>`, `shards_key_mapping`, `payload_index_schema` | ported as a data type, maps specified |
| `ReplicaState` | collection | 11 variants | ported |
| `ShardTransfer`, `ShardTransferKey`, `ShardTransferMethod`, `ShardTransferRestart` | collection | ids, peers, `sync`, `method`, `filter` | ported; `filter` opaque |
| `ReshardState`, `ReshardKey`, `ReshardingStage`, `ReshardingDirection` | collection | small | ported |
| `CollectionConfigInternal` and its diffs | collection | large nested parameter structs | abstracted: the fields plans read (shard number, replication factor, sharding method, named vectors), the rest opaque; diffs as trusted functions with a contract (`DiffConfig`) |
| `ShardKey`, `PayloadFieldSchema`, `PayloadKeyType` | segment | keys and schemas | opaque, with equality |
| `PeerMetadata` (peer versions) | collection | `semver::Version` | opaque, with the version order `all_peers_at_version` reads |
| `AliasMapping`, `PeerAddressById`, `PeerMetadataById`, `QuotaConfig` | storage | maps | ported |
| `serde_json::Value` (cluster metadata) | serde_json | values | opaque, with `is_null` |
| `Uri` | tonic | addresses | opaque |

## 3. The host and its contracts

| Entry point | File | Role | Contract |
|---|---|---|---|
| `apply_entries` / `apply_entries_impl` | `consensus_manager.rs:378-490` | the committed-entry loop: reads the next unapplied index from `persistent`, the entry from the WAL, applies it, then `entry_applied()` | L3: in log order; a crash between the apply and `entry_applied` re-applies the entry (P1) |
| `apply_normal_entry` | `:603-618` | decode, refuse peer changes outside configuration entries, `apply_with_state_machine`, `notify_operation` | P4 |
| `apply_with_state_machine` and the cache | `consensus_manager/state_machine.rs` | `prepare_state_machine` (resync dirty collections), plan, execute each action (`apply_action` → `TableOfContent::apply_action_sync`), `finish_state_machine`; on an action error: invalidate and return the error | C1 (the executor matches `ClusterState::apply_action`); the cache coupling (roadmap §4) |
| service errors | `:438-442` | an action's service error stops consensus; the entry stays unapplied and is retried after a restart | C1 |
| user errors | `:444-451` | a rejected plan counts as applied | P1 |
| `apply_conf_change_entry` | `:494-` | peer add and remove through configuration entries, with the CSM's `AddPeer` / `RemovePeer` plans | R1 |
| `Storage` for `ConsensusManager` | `consensus_manager.rs` | raft-rs's `initial_state`, `entries`, `term`, `first_index`, `last_index`, `snapshot` | C2; lead L1 at `snapshot` |
| the Ready loop | `src/consensus.rs` (`on_ready`: `:1016`) | persist, send, apply, advance | C2 (B45: send after persist) |
| WAL, persistent state | `consensus/consensus_wal.rs`, `consensus/persistent.rs` | files | C3 (category 1a) |

## 4. T ledger

Empty until QD1-4.

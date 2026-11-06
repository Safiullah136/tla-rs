# B2: the raft-rs port inside TiKV, interface survey

> 2026-11-04, branch `tikv-perf`. The survey that `perf.md` §4 and `../raftrs/roadmap.md` §4 call for before any
> B2 code: what TiKV v8.5.8 uses of raft-rs, what the port offers in its place, and what the gate covers once TiKV
> drives the port. Nothing is built yet. The full inventories, with file:line for every row, are
> [`b2-survey/tikv-usage.md`](b2-survey/tikv-usage.md) (TiKV's side) and
> [`b2-survey/port-api.md`](b2-survey/port-api.md) (the port against raft-rs). Both come from scripts over the
> sources, listed in their last sections; non-test code only (`cfg(test)`, `testexport`, `tests/`, `benches/` and
> `components/test_*` excluded). The findings below were spot-checked against the sources.

## 1. In short

1. **No version gap.** TiKV v8.5.8 pins raft-rs at `ad13f3d` (its `Cargo.lock`, through `[patch.crates-io]`), the
   commit the port is measured against (`third_party/raft-rs.lock`).
2. **The method API carries over; the message types do not.** Of 341 public exec items of raft-rs, 277 have the
   same signature in the port once types are mapped, 15 differ, 2 are removed, and 47 are port-only. All 26
   `RawNode` methods TiKV calls exist. But every eraftpb type is the port's own plain struct. TiKV's wire format,
   its disk format and some replicated data are raft-proto's protobuf types (§4).
3. **TiKV reaches into raft's state at about 290 sites**, past the `RawNode` API, through the public `raft` field.
   In raftstore v1 that is 187 sites over 55 members, with 8 field writes and 34 mutating calls; raftstore-v2 adds
   102 sites. These sites, not the method API, are the adapter's main cost (§2.3).
4. **Four port behaviours stop TiKV as it is** (§5). The port refuses an empty `ConfState` at construction, which
   every peer TiKV creates for a new replica has. `DerefMut` for `Raft` is gone, and TiKV writes through it. The
   port encodes a `ConfChange` in its own layout, which TiKV's apply path does not decode. The port's `HashSet`
   alias has its own hasher.
5. **No TiKV raft group stays inside the gate** (§6). Every region starts outside the gated constructors and leaves
   the static universe at its first membership change. The leader sends before it persists (B45). Entry reads
   are asynchronous whenever the cache misses. So B2 would measure the port's code under TiKV's workload, and show
   that TiKV's tests pass on it. It would not put a TiKV raft group under the certificate.
6. **Estimate: 6-9 working days to a measured B2, B3 nearly free after it** (§7). Built like B1: the port mounted
   as TiKV's `raft` crate over raft-proto's types, the shim reversed.

## 2. What TiKV uses

### 2.1 Crates and engine

Seventeen workspace crates depend on `raft`, all linked into `tikv-server`. Only `raftstore` and `raftstore-v2`
use `raft-proto` directly. The default engine is raftstore v1 (`storage.engine = RaftKv`,
`src/storage/config.rs:128`). raftstore-v2 (partitioned-raft-kv) is a non-optional dependency and is always
compiled; the binary picks the engine at run time (`cmd/tikv-server/src/main.rs:248-253`). A fork must therefore
compile v2's raft use too, or cut v2 out of the binary.

### 2.2 The method API

| | Used by TiKV (v1 and v2) | Not used |
|---|---|---|
| `RawNode` (26 of 30) | `new`, `tick`, `step`, `propose`, `propose_conf_change`, `apply_conf_change`, `campaign`, `read_index`, `transfer_leader`, `ping`, `has_ready`, `ready`, `advance_append`, `advance_append_async`, `on_persist_ready`, `advance_apply_to`, `on_entries_fetched`, `report_unreachable`, `report_snapshot`, `request_snapshot` (v1, witness), `set_priority` (v1), `skip_bcast_commit`, `snap`, `status`, `store`, `mut_store` | `advance`, `advance_apply`, `set_batch_append`, `with_default_logger` |
| `Ready` | `number`, `ss`, `hs`, `read_states`, `entries`, `take_entries`, `snapshot`, `committed_entries`, `take_committed_entries`, `messages`, `take_messages`, `persisted_messages` (v2), `take_persisted_messages`, `must_sync` (v1) | |
| `LightReady` | `commit_index`, `committed_entries`, `take_committed_entries`, `messages`, `take_messages` | |

69 call sites in v1, 57 in v2.

### 2.3 Past the API: the public `raft` field

TiKV reads raft's state through `raft_group.raft` at 187 sites in v1 and 102 in v2 (`tikv-usage.md` §2.4, §3).
Most are reads: `raft_log.{committed, persisted, applied, last_index()}`, `state`, `term`, `leader_id`,
`election_elapsed`, `prs()` (`get`, `iter`, `votes`, `has_quorum`, `conf`), the read counters. A dropped
proposal or read is detected by comparing `last_index` and the read counters before and after the call. The writes
and mutating calls in v1:

| From TiKV | Sites | Path | How often |
|---|---:|---|---|
| `raft_log.{committed, persisted, unstable.offset} = …` | 4 | force leader, unsafe force compact (`peer.rs:2345`, `fsm/peer.rs:5664-5666`) | unsafe recovery only |
| `pre_vote = …`, `set_check_quorum`, fake `MsgRequestVoteResponse`s stepped in | 6 + | force leader | unsafe recovery only |
| `raft_log.maybe_append`, `raft_log.commit_to`, `become_follower` | 3 | commit merge (`peer.rs:1262-1312`), leaving force leader, self-removal | region merge |
| `msgs.push(hand-built message)` | 3 | the leader answers a follower's `MsgReadIndex` itself under a valid lease (`peer.rs:2020`); TiKV's own transfer-leader handshake (`:4090`, `:5002`) | forwarded reads; every leader transfer |
| `r.max_msg_size = …`, `adjust_max_inflight_msgs` | 7 | online config, disk-full flow control | rare |
| `assign_commit_groups`, `clear_commit_group`, `enable_group_commit` | 12 | DR auto-sync replication mode | off by default |
| `set_max_apply_unpersisted_log_limit` | 2 | apply before persist (limit 1,024) | on by default |
| `ping`, `maybe_free_inflight_buffers`, `unstable.release_entry_buffer` | 3 | hibernation | idle regions |

An incoming `MsgTransferLeader` is never stepped: the peer FSM runs its own handshake and then calls
`RawNode::transfer_leader`.

### 2.4 `Storage`, `Config`, optional behaviours

- **`Storage`** (`PeerStorage`, `components/raftstore/src/store/peer_storage.rs:263-298`; v2 shares
  `EntryStorage`): the six raft-rs methods with raft-rs's signatures. `entries` returns
  `LogTemporarilyUnavailable` on a cache miss (the fetch worker, then `on_entries_fetched`); `snapshot` returns
  `SnapshotTemporarilyUnavailable` while a snapshot is generated.
- **`Config`**: election 10 ticks of 1 s, heartbeat 2, 1 MiB per message, 256 inflight, `check_quorum`,
  `pre_vote`, `skip_bcast_commit` on, `max_committed_size_per_ready` 16 MiB, `priority` −1 for a witness.
  `read_only_option` stays `Safe` and `batch_append` stays off (`tikv-usage.md` §2.6).
- **Relied on**:
  - the asynchronous Ready (`store_io_pool_size = 1`);
  - the leader's messages sent before its own write is persisted (`peer.rs:2982-2986` asserts `is_leader`), a
    follower's only after;
  - the asynchronous entry fetch;
  - apply before persist;
  - regions that start at index 5 (bootstrap and split: first index 6, last index 5, term 5, no snapshot);
  - peers created from a message with an empty `ConfState`, waiting for a snapshot;
  - joint consensus with the `Explicit` transition (PD sends the leave);
  - `snap().is_some()` as the sign that a snapshot was accepted.

  Not used: `commit_to_current_term`, `batch_append`, `LeaseBased` reads, `auto_leave`.

## 3. The port against raft-rs

`port-api.md` compares every public exec item after erasure.
- **Crate root.** Every `pub use` of raft-rs's `lib.rs` exists at the same path, except `default_logger` and
  `protocompat::{pbcrate, ProtobufEnum}`.
- **`RawNode`, `Ready`, `LightReady`, `Config`, `Storage`.** Same methods and signatures (with the types mapped).
  The exceptions:
  - `read_index` takes `Vec<u8>`, not `impl Into<Bytes>`; `propose` and `propose_conf_change` take
    `impl Into<Arc<Vec<u8>>>` (T2);
  - the port-only entry points (`new_gated`, `new_from_store`, `step_checked`, `advance_checked`,
    `apply_conf_change_v2`) carry `Ghost` / `Tracked` arguments that a plain caller passes as `assume_new()`, as the
    B1 glue does.
- **`Raft`, `RaftLog`, the tracker.** The fields TiKV reads exist and are `pub`. `DerefMut` is removed (T4-a,
  `src/ports/raftrs/raft.rs:354`). `Raft::restore`, `RaftLog::snapshot` and `vote_result` gain a `Ghost` argument;
  TiKV calls none of them.
- **Logging.** `Logger` is a unit struct and raft-rs's logging is a no-op in the port. B0 logs through slog into
  TiKV's logger, so B2 is spared that cost.
- **Errors.** String payloads (`Io(String)`, `StorageError::Other(String)`, `CodecError(PbError(String))`) and six
  added variants (`StepInvalid` … `PersistContractViolated`).
- **`read_only`.** `ReadState`, `ReadOnly` and `ReadIndexStatus` lost their derived `Default` (since `8258d590`, A2).
  `port-audit.md` has no row for it: a small ledger gap.
- **Nothing is stubbed.** Every `external_body` keeps upstream's body, and exec code has no `unimplemented!` and no
  `assume`. `on_entries_fetched`, `request_snapshot` and `set_batch_append` keep upstream's bodies behind a
  precondition no verified caller meets: callable in a plain build, unverified.
- **No cargo build exists.** The raft-rs perf study compiled the port with `verus --compile --no-verify`. A cargo
  crate must keep the `crate::ports::raftrs` / `crate::protocol::Raft` module layout, compile the spec (about 32K
  lines of `src/protocol/Raft`, the `ghost_log_*` files and `common/collections/sets.rs`: the ghost fields' types
  come from it), and guard the imports of erased items. A dry run of the guard counts 612 imported names; nothing
  was compiled. B1's `ghost_imports.py`, the vstd git dependency (rev `7d82994`) and rustc 1.99.1 carry over.

## 4. Why raft-proto stays

TiKV's formats are raft-proto's types built with `protobuf-codec` (rust-protobuf 2.8; `prost` is not in the lock):
- **wire**: kvproto's `RaftMessage.message` is an `eraftpb::Message`;
- **disk**: raft-engine stores protobuf-encoded `Entry`s, and `RaftLocalState.hard_state` is an `eraftpb::HardState`;
- **replicated data**: `CommitMergeRequest.entries` carries `eraftpb::Entry`s, and PD's `ChangePeer` uses
  `ConfChangeType`.

raft-proto's payloads are `bytes::Bytes`, its repeated fields `RepeatedField`, its optional messages
`SingularPtrField`; TiKV mixes the getters and setters (`get_msg_type()` at 30 sites) with direct field writes.
The port's `eraftpb.rs` has the same messages, fields and enum numbers, as plain structs with `Vec`, `Option` and
`Arc<Vec<u8>>` and no protobuf codec. So either:

- **(a) convert at the boundary.** A facade over the port converts every message, entry, hard state, snapshot and
  conf state that crosses. Port to proto can share a payload (`Bytes::from_owner`); proto to port copies one unless
  the `Bytes` handle is unique: every inbound append and every `Storage::entries` read. TiKV's 290 internal sites
  see the port's types, so those that pass an eraftpb value (`msgs.push`, `maybe_append`, `to_conf_state`,
  `read_states`) need conversions.
- **(b) reverse the shim, as B1 did.** The port's `eraftpb.rs` is a shim of raft-proto (ledger T2, T7). The fork
  compiles the port's code over raft-proto itself and edits the port's exec code where it relies on the shim's
  plain-struct API (`Vec` versus `RepeatedField`, `Option` versus `SingularPtrField`, `Arc<Vec<u8>>` versus `Bytes`).
  B1's merge does the same for TiKV's types (`perf.md` §3.2). Nothing is copied, TiKV's sites compile against the
  types they expect, and the `ConfChange` codec becomes protobuf's. The edits are trusted, like the rest of the
  fork's edits, and are recorded the same way.

**Recommended: (b).** It keeps the measurement about the verified code rather than about a converter. (a) would
charge the port with a copy of every inbound payload, a cost of the boundary, not of the code. The number of
port sites (b) touches is not counted yet. It is the first thing the build step measures.

## 5. Port behaviours TiKV meets

| Behaviour | Where | Effect under TiKV | B2's way |
|---|---|---|---|
| An empty `ConfState` refused at construction (`cs_shape_check`, `StoreInvalid`) | `src/ports/raftrs/raft.rs:847`, ledgered (`port-audit.md`, the `Raft::new` row) | every new replica starts as an uninitialized peer with an empty `ConfState`: none could be created, and a three-node cluster would never get past its first region's one replica | the fork lets `Raft::new` accept it, as raft-rs does (outside the gate anyway, §6) |
| `DerefMut for Raft` removed (T4-a) | `raft.rs:354` | TiKV's field writes (`pre_vote`, `raft_log.committed`, …) do not compile | restored in the fork (the orphan rule keeps it inside the crate) |
| `ConfChange` encoded in the port's little-endian layout | `eraftpb.rs:1219-1309`; the proof treats the codec as uninterpreted plus one axiom | TiKV decodes conf-change entries with protobuf: membership changes would fail to apply | protobuf's codec, by (b) |
| `HashMap`/`HashSet` aliases with the port's hasher | `port-api.md` §1 | `has_quorum(&HashSet)` calls from TiKV do not type-check | the fork maps the alias to raft-rs's |
| Fixes F1-F9 change behaviour on purpose | `../raftrs/fixes.md` | F9 puts an 8-byte read id into the heartbeat context and answers by id; F1 changes restarts whose applied index is above the stored commit (raft-rs aborts on them; TiKV #19421) | TiKV's own tests decide; TiKV builds its own `MsgReadIndexResp` under a lease (`peer.rs:2020`), to check against F9 |

## 6. The gate under TiKV

The gate (`../raftrs/gate.md`) covers more of what TiKV uses than `perf.md` §4 said: snapshots (A10), joint
consensus (A9-2), learners, the asynchronous Ready with `on_persist_ready` (A11), `skip_bcast_commit`, priority
and pre-vote (A7-2), group commit (A7-3), leader transfer and check-quorum (A7-4), Safe ReadIndex (A8), and apply
before persist (A12). What TiKV does that it leaves outside:

| Outside the gate | Gate clause or row | In TiKV |
|---|---|---|
| a start other than `new_gated` / `new_from_store` with a restart certificate | the constructors | every region: bootstrap and split preset index 5 with no snapshot; new replicas start empty |
| a voter or learner outside the initial configuration (the static universe) | `voters-in-universe`, B34 | PD adds every replica after the first: each multi-replica region leaves at its first membership change |
| a store that defers entry reads | `sync-store` (0b-0) | whenever the entry cache misses |
| messages sent before their Ready is persisted | B45 | every leader write |
| raft state written from outside, hand-built messages in the outbox | the host contract (`roadmap.md` §4.1 layer 1) | §2.3: lease answers to forwarded reads, the transfer handshake, merge, unsafe recovery |
| `request_snapshot` | `no-request-snapshot` | witness only, off by default |

The first two hold for every region from its first moments. B2 as planned therefore runs the port's code, which
is verified inside its gate, under a workload that is outside the gate from the start. What it can show is the
port's cost inside TiKV and that TiKV's own tests pass on the port. It certifies no TiKV raft group. Closing the
first three is the work the 2026-09-29 triage listed: a dynamic universe with an empty-config join (a few days),
the preset start, and the asynchronous fetch (1-2 days). B45 needs a spec that lets a leader lose an unpersisted
log tail it already sent. The last row is the host-side proof of `roadmap.md` §4.1, layer 1.

## 7. Plan and estimate

| Step | Content | Estimate |
|---|---|---|
| 1. The port as a cargo crate | `raft` from `src/ports/raftrs` with the spec compiled and the erased imports guarded (B1's `ghost_imports.py`), vstd as a git dependency; checked by compiling (behaviour by step 4) | 1.5-2 days |
| 2. The shim reversed (§4 b) | raft-proto's eraftpb in place of the port's; the port's exec code adjusted; protobuf's `ConfChange` codec | 1-2 days |
| 3. Compatibility | `DerefMut`, the `Default`s, `default_logger`, `protocompat`, the hash aliases, the empty `ConfState` (§5); TiKV's `[patch]` pointing at the crate; v1 and v2 compile | 1 day |
| 4. Tests | TiKV's raftstore unit tests; `test_raftstore` cases for membership change, snapshot, split, merge, transfer and read index; a playground smoke | 1-2 days |
| 5. Measure | release builds B2 and B3 (B1 + B2: different crates, no overlap), the cluster run with B0, B1, B2, B3 in a Latin square (about 5.5 hours for three repetitions) | 1 day |

6-9 working days in all. Lifting the gate rows of §6 is separate work on the raft-rs line, not in this estimate.

## 8. Corrections to earlier text

- `perf.md` §4 listed snapshots, joint consensus, the asynchronous Ready, `skip_bcast_commit` and priorities as
  "features outside the gate that TiKV uses". All five are inside (§6). It also said the `Storage` trait differs:
  the methods are the same, and only the types differ. §4 now points here.
- `../raftrs/gate.md` §1 says of `MsgTransferLeader` / `MsgTimeoutNow` that "leader transfer is outside the gate".
  Since A7-4 it is inside (`../raftrs/roadmap.md`, row 4 of the A7 table; B28, B29); what is outside is modelling
  the two messages, which carry nothing the spec reads. The sentence comes from `surface/gate_schema.json`, to be
  reworded there and regenerated.

# raft-rs port audit (diff-1 ledger + diff-2 pure-addition ledger)

> Started in stage 2 at A1, 2026-09-07. Subject: tikv/raft-rs @
> `ad13f3d90780f53aea2488c6a4b76c0d334bf136` (v0.7.0-29-gad13f3d, 2026-05-13),
> pinned in `third_party/raft-rs.lock`; `scripts/fetch_raftrs.sh` fetches the reference copy, and
> `scripts/port_diff.sh` measures every entry of this ledger module by module.
> Sections: §1 discipline · §2 allowed transformations (with the pre-port probe's measurements) ·
> §3 trimming and the configuration gate · §4 diff-1 item-by-item ledger · §5 A2 contracts ·
> §6 A5 contract ledger · §7 diff-2 rules · §8 differential testing · §9 performance · §10 burden ·
> §11 runnable host. The "§4" cited in code file headers is this §4.

This document is the static chain of evidence for the claim "the port = the original". The two
diffs are recorded in separate ledgers:

- **diff-1 (the port diff)**: original source → compilable version. No ghost code. Every
  transformation falls into one category of the §2 allowed list and is recorded item by item in §4.
- **diff-2 (the instrumentation diff)**: compilable version → instrumented version. **Pure
  additions**: every added line is a ghost/proof line, and a lint can check this (§7).

---

## 1. Porting discipline

1. **Porting ≠ rewriting**. Structure, decomposition, call graph and statement order are kept as
   they are. Functions are not merged, split or reordered; control flow is not rewritten.
2. **Transform only where the Verus subset rejects the code**, and only with a transformation from
   the §2 list. A need the list does not cover means extending the list first (with the reason
   recorded), and only then touching the code.
3. **Every category of transformation must be "performance-equivalent or demonstrably better"**
   (the rider attached to decision 2 in probe §4).
4. **Module layout and public type shapes follow raft-rs closely**: files correspond one to one
   (`src/ports/raftrs/` mirrors `raft-rs/src/`), and the public API keeps the same names and
   shapes, preserving compatibility as a drop-in for tikv (roadmap §4).
5. **Gate with configuration or degenerate constants, not with code changes** (§3). If a gated path
   is entangled with a retained path, pin a degenerate constant so that it becomes a dead branch,
   and leave the code as it is.
6. **Payloads are opaque**: entry data is stored as `Vec<u8>` and passed through; the protocol layer
   does not interpret it.
7. **License and attribution**: raft-rs is Apache-2.0 (of etcd lineage). Every ported file keeps
   the original copyright header, with the `//!` port header placed after it; the NOTICE next to
   this repository's LICENSE is to be added when A1 wraps up.

## 2. Allowed transformations (diff-1 categories, with measurements)

| Category | No. | Transformation | Measured | Performance argument |
|---|---|---|---|---|
| slog logging | T1 | delete each macro call in its entirety | 87 calls / 501 lines | zero cost: logging is already off the hot path or gated by log level |
| protobuf accessors | T2 | `get_x()` / `set_x()` / `mut_x()` → field access; types replaced by the port's own structs in `eraftpb.rs` | 366 sites | equivalent or better (removes the accessor indirection) |
| combinators | T3 | iterator chains → explicit loops; closures inlined | 148 chains / 103 closures | equivalent (rustc generates equivalent code for both) |
| generic monomorphization | T4 | `T: Storage` → `PortStorage`; drop the type parameter from `Raft<T>`/`RaftCore<T>` and unfold the nested Deref into explicit `self.r.x`; argument-position impl-Trait → concrete type | 31 signature sites | equivalent (monomorphization is what rustc produces anyway) |
| unsafe removal | T5 | the MaybeUninit stack array in `MajorityConfig::committed_index` → a `Vec` for every n (the probe had planned a fixed-size array + length; A2 used a `Vec` instead, 2026-09-07). The same label covers the `&mut [T]` parameters that become `&mut Vec<T>` (`append_entry`, the `msgs` argument in raft.rs; §5), which Verus cannot coerce | 2 sites (same function) + 2 signatures | one small allocation per call for n ≤ 7, tens of nanoseconds, measured in §9.3 |
| sorting | T6 | `sort_unstable_by` → insertion sort with a specification | 4 sites | equivalent (for n ≤ 7, std already falls back to insertion sort internally) |
| collection types | T7 | `VecDeque` → `Vec`; `HashMap`/`HashSet` kept (covered by vstd) | 3 sites (raw_node ReadState queue) | queue length is bounded by a constant; equivalent |
| strings/formatting | T8 | move `format!`/`String`/Display out into an external module | 19 sites (errors/Display) | not on the hot path |
| other | T9 | local rewrites for scattered subset issues such as the `mem::take` family and `Option` combinators | ~6 sites | recorded item by item |
| public surface | T10 | [A26-2, 2026-11-29; a deliberate change of the API, outside the "only what Verus rejects" rule, by the user's decision of 2026-11-28] `RawNode` and its module are `pub(crate)`; a host outside the crate holds `Node` (`node.rs`, generated by `scripts/raftrs_node_gen.py`), which forwards the node's functions and has a private field. Upstream leaves `RawNode::raft` public | 1 module, 2 re-exports; 33 forwarding functions, 3 queries | a forwarding call per API call, inlined by rustc; not measured |


**Pre-port probe (2026-09-06, `scripts/raftrs_compat_probe.py`, excluding `#[cfg(test)]`)**: the
non-test code is 7,265 lines. The incompatible constructs are embedded at statement granularity in
the bodies of the core protocol functions (the 40-line term cascade at the start of `step()` is
entirely within the subset, yet a 15-line `info!` macro is embedded in the middle of it), so
"mark it external wholesale to avoid porting it" is not viable, and the only option is to transform
statement by statement. Measurements: 148 combinator chains, 87 slog macro calls / 501 lines, 366
protobuf accessors, 31 generic / trait signature sites, 259 unwraps / assertions, 103 closures, 7
sorts, 2 unsafe (same function), 0 floating point; raft_log.rs alone accounts for 116 unwraps,
which makes it A2's main battleground. The probe forced three decisions: monomorphization (later
changed in A2 to keeping the generics and removing only DerefMut, see §5); sort-based quorum via
an insertion sort with a specification plus the bridge lemma
`sorted_desc(m) ∧ v == m[quorum-1] ⟹ |{i: input[i] ≥ v}| ≥ quorum` (decision 2); and entry data
passed through as opaque bytes (decision 3).

Every §4 entry must cite a T number. There are two additional ledger classes: **T9-import**
(re-anchoring import paths: the port lives inside a larger crate, so `crate::` and external crate
names must be redirected to `crate::ports::raftrs::{,shims::}`; `scripts/port_seed.py` does this
mechanically and counts it per file) and **T9-lib** (`mod.rs`, the mirror of raft-rs's `lib.rs`).

**A1 measurements (2026-09-07)**: getting the port to compile needed only T1, T2, T7, T8 and T9.
**T3 (combinators), T4 (monomorphization), T5 (unsafe) and T6 (sorting) did not touch a single
line in A1**: they are subset restrictions of the Verus verified region, and rustc itself accepts
the code as is. Following the principle that "each category of transformation must be measurable
on its own", they were deferred to step 0 of A2. T1 was also applied more conservatively than the
list says: the slog macro calls are not deleted; instead a shim (`shims.rs`) defines the macros as
empty macros that expand to `()`, so the 87 calls / 501 lines stay in the source unchanged (as dead code), and
only the KV formatting functions in util.rs (29 lines) were actually deleted.

## 3. Trimming list and configuration gate (first-submission scope: leader election + replication + commit)

### 3.1 File-level disposition

**Revised ruling (A1 day 1, 2026-09-07)**: confchange/* and read_only.rs **are ported too**; they
are not deleted at file level. Reason: raft.rs / raw_node.rs / tracker.rs are entangled with them
(the `read_only` field, `Changer`, `ConfChangeI`, joint quorum), so a file-level deletion would
take dozens of surgical edits in the retained files and directly undermine the claim of "100%
structural fidelity"; besides, a gate means "unreachable", not "absent", in the first place
(§3.2). In A2 these two parts stay external (outside the verified region), and A3 does not
instrument them.

| raft-rs file | Lines | Disposition |
|---|---|---|
| `confchange/{changer,restore}.rs`, `confchange.rs` | 472 | ported; membership-change paths pinned per §3.2; stays external in A2 |
| `read_only.rs` | 136 | ported; ReadIndex paths pinned per §3.2; stays external in A2 |
| `*/datadriven_test.rs` | 406 | not ported (`cfg(test)` harness) |
| `lib.rs` | 599 | `mod.rs` mirrors its non-documentation parts (macros, aliases, module tree, re-exports); doc examples are not carried over |
| (raft-proto crate) `eraftpb.proto` + helpers | — | the port's own structs in `eraftpb.rs` + accessors + an exact `compute_size` (T2) |

### 3.2 Path-level gates (file kept, path pinned)

| Path | How it is pinned | Effect |
|---|---|---|
| snapshot: `handle_snapshot`, `restore`, `prepare_send_snapshot`, `request_snapshot`, `on_persist_snap`, the snapshot half of Unstable | PortStorage never compacts ⟹ `first_index() ≡ 1` and `snapshot()` is always Unavailable; Progress never enters the Snapshot state | the branches exist but are unreachable (A2 proves Compacted/Unavailable unreachable) |
| membership change: `apply_conf_change`, the ConfChange entry type, `JointConfig.outgoing` | fixed membership = degenerate conf (outgoing always empty, learners always empty) | joint quorum degenerates to a single majority |
| ~~prevote: `become_pre_candidate`, `MsgRequestPreVote*`~~ | **inside the gate since A7-2** (`pre_vote` arbitrary; B24–B26) | differential-test cfg 1 has had pre_vote on all along |
| ~~check_quorum / lease: the quorum check in `tick_heartbeat`, `MsgCheckQuorum`~~ | **inside the gate since A7-4**: stepping down closes `LAbdicate` (a new spec action), ignoring a vote under a lease is a group that rolls back, and the reply to a stale leader is covered under A7-2 | the clock semantics themselves are not proved (deciding what counts as "active" is bookkeeping) |
| ReadIndex: `MsgReadIndex*` in `step`, `handle_ready_read_index` | depends on read_only.rs and is gated out along with that file | |
| ~~leader transfer: `handle_transfer_leader`, `MsgTransferLeader`, `MsgTimeoutNow`~~ | **inside the gate since A7-4**: both messages are zero-semantics wire messages (E1); on the leader side, a stutter plus one `LSendAppendEntries`; on the target side, `LTimeout` (`CAMPAIGN_TRANSFER`); boundary conditions B28 / B29 | differential-test cfg 3 initiates transfers at random |
| learner / priority: `Progress.is_learner`, ~~`Config.priority`~~ | learners always empty; **priority arbitrary since A7-2** (it can only cause more vote rejections, covered by B1; for #511 see B25) | |
| ~~group commit: `use_group_commit`, the group branch of `committed_index`~~ | **inside the gate since A7-3**: the group branch's answer is no higher than the quorum position, so the same witness holds (§6.3) | the tikv extension is proved safe; differential-test cfg 2 has group commit on |
| ~~batched entries: `prepare_send_entries` sending several at once~~ | **inside the gate since A7-5** (`max_size_per_msg` arbitrary): BR1 bundle view + BR2 ghost decomposition, `coupling.md` §2.2 | differential-test cfg 1 / 3 use 1024 bytes |
| ~~proposal forwarding: `disable_proposal_forwarding`~~ | **inside the gate since A7-4**: follower forwarding is a zero-semantics wire message (E1), and the leader handles it on receipt through the existing `LClientRequest` | every differential-test configuration has had forwarding on all along (the raft-rs default) |
| batch_append / ~~skip_bcast_commit~~ | default false | batch_append stays outside the gate (B30, analysis in §6.5); **skip_bcast_commit inside the gate since 2026-09-24** (§6.9) |

### 3.3 Configuration gate summary (both sides of the differential test use the same configuration)

| Setting | Value | Reason |
|---|---|---|
| `max_size_per_msg` | arbitrary (since A7-5) | one wire message = k spec steps (BR1 / BR2) |
| `pre_vote` | arbitrary (since A7-2) | since 2026-09-24, pre-vote messages are read as `CommitInfo` (`LShareCommit` / `LLearnCommit`), and granting replies are not modeled; boundary conditions B24–B26 |
| `check_quorum` | arbitrary (since A7-4) | stepping down = `LStepAside` (called `LAbdicate` before 2026-09-25); ignoring a vote under a lease = roll back |
| `read_only_option` | Safe (path unreachable) | ReadIndex gate |
| `batch_append` | false | one response per AE |
| `skip_bcast_commit` | arbitrary (since 2026-09-24) | one fewer broadcast round = a few fewer spec steps (§6.9) |
| `priority` | arbitrary (since A7-2) | the vote-rejection guard has been relaxed (B1); the #511 path at term 0 is blocked at the boundary by B25 |
| `disable_proposal_forwarding` | arbitrary (since A7-4) | forwarding is a zero-semantics message |
| `max_inflight_msgs` | arbitrary (the runtime `adjust_max_inflight_msgs` / `maybe_free_inflight_buffers` are inside the gate too, 2026-09-24) | flow control is bookkeeping; next_index is a ghost shadow, and the spec does not constrain how it advances on send |

(The first version lived in the spec mapping-table document and moved here on 2026-09-07. Every item
brought inside the gate removes a row: this table is the progress bar for coverage.)

## 4. diff-1 ledger (one row per transformation)

This table accounts, entry by entry, for the added/removed counts reported by `scripts/port_diff.sh`
(the 4-line `//!` header of each port file is not counted). **A1 wrap-up (2026-09-07)**: 20
modules, 10,001 lines in the original → removed 171, added 183, **98%** kept verbatim;
`verus --crate-type=dylib --compile src/lib.rs` produces `liblib.so`, and the whole-crate gate is
unchanged at 1256 items, 0 errors, 0 trigger notes (the port lies entirely outside verus!, which
Verus treats as external by default, so A1 needed no annotations at all).

### 4.0 The port's own files (no counterpart in the original)

| File | Class | Contents |
|---|---|---|
| `mod.rs` | T9-lib, T1, T7 | mirror of raft-rs `lib.rs`: module tree, `pub use`, `prelude`; `fatal!` becomes a direct `panic!` (the original first logs at crit level through slog and then panics; the message is kept); the `HashMap`/`HashSet` aliases switch from fxhash to std `RandomState` (T7; the keys are peer ids, and there are fewer than ten entries) |
| `shims.rs` | T1, T9 | `slog`: a `Logger` unit type + six empty macros that expand to `()` (`warn` is not among them: it shares its name with the built-in `#[warn]` attribute and cannot be re-exported through `use`, so it is defined textually in `mod.rs` ahead of the module declarations; see the raft.rs row in §4.1); `rand`: `rng().random_range(a..b)` is a process-wide xorshift64* (used for election-timeout jitter, where any value in the range is valid); `fail`: an empty `fail_point!` macro; `raft_proto`: re-exports eraftpb and its helpers, `protocompat`, `prelude` |
| `eraftpb.rs` | T2 | proto messages → structs with `pub` fields; payload fields are `Bytes = Arc<Vec<u8>>` (the original's default build uses `bytes::Bytes`, §9.2); singular message fields use `Option<_>` (prost/rust-protobuf "present" semantics, with the getter returning a static default when the field is absent); provides every `get_/set_/mut_/take_/has_` accessor that the source calls; `compute_size` computes the exact protobuf3 wire-format size (varint tag/len, defaults omitted, two-byte tag for field 16), which guarantees that `limit_size` batches exactly as the original does, byte for byte; `PbMessage`/`PbMessageExt`/`PbError`; ConfChange encoding and decoding use a fixed-size little-endian layout (reachable only on gated paths) |

**A3 entry points (2026-09-08, minimizing the trusted base, `coupling.md` §7)**: verified entry
points owned by the port; the original functions are kept unchanged. `raft.rs`: `valid_incoming`
(`ensures r ==> step_pre(m)`), `step_checked`, and the free function `append_msg_ok`; `step_pre`
gains three network boundary conditions (B4: a success response has `index <= last_index`; B6:
`entries.len() <= 1`; B10: `index > 0 ==> log_term > 0`); the trusted contract of `Raft::new` now
also records the empty-storage initial state. `raw_node.rs`: `config_in_gate`/`new_gated`,
`gated_msg_type`/`step_checked`, `persist_records_check`/`advance_checked`, and `persist_contract`
is split into `persist_records_ok` + `persist_storage_ok`. `storage.rs`: the trait gains
`spec fn spec_hard_state`, and the ensures clause of `initial_state` is tied to it; the `clone()` in
`MemStorage::initial_state` becomes field-by-field (T3). `errors.rs`: adds
`StepInvalid`/`StepOutsideGate`/`ConfigOutsideGate`/`StoreNotEmpty`/`PersistContractViolated` (T9,
with Display/PartialEq updated to match).

**A4 entry points (2026-09-08, `coupling.md` §6 / `composition.md`)**: `new_gated` in `raw_node.rs`
gains a "this node is a voter" check (otherwise `ConfigOutsideGate`), and `c` is bound to
`{servers: range(0, |voters|), my_id: rank(voters, id)}`; `step_pre` / `valid_incoming` in
`raft.rs` gain B20 (modeled type ⟹ `from` is configured). New port-owned file `compose_bridge.rs`
(`Raft::lemma_node_cert`, declared in `ports/mod.rs`; the bench's module mapping does not include
it).

### 4.1 Per-module entries

| Module | Original lines | T | Transformation | Notes |
|---|---|---|---|---|
| all 20 modules | use lines and inline paths | T9-import | `crate::` → `crate::ports::raftrs::`; `slog::`/`raft_proto::`/`rand::`/`fail::` → `crate::ports::raftrs::shims::…` | `port_seed.py` output, in lines: raft 17, raft_log 18, log_unstable 13, raw_node 11, storage 6, tracker 5, progress 1, majority 3, joint 3, errors 1, status 4, util 8, read_only 3, confchange 1, changer 3, restore 8 |
| raft.rs | 31, 157 | T9 | delete `use getset::Getters;` and `#[derive(Getters)]` | RaftCore has no `#[get]` fields, so the derive did nothing anyway |
| raft.rs | 32 | T1 | drop `warn` from the slog import list (the macro now comes from the textual scope of mod.rs: `warn` shares its name with a built-in attribute and cannot be re-exported through `use`, while Verus's rustc rejects a `#[macro_export]` alias) | a `port_seed.py` rule |
| raft_log.rs | 22 | T1 | delete `use …slog::warn;` (as above, `warn` comes from the textual scope of mod.rs) | |
| log_unstable.rs | — | — | T9-import only | |
| raw_node.rs | 38–40 | — | T9-import only; `#[cfg(feature = "bytes")]` is false, so the `Bytes = Vec<u8>` branch applies (probe decision 3, no changes) | |
| storage.rs | 31, 35 | T9 | delete `use getset::{Getters, Setters};` and the `Getters, Setters` in the derive | RaftState has no field attributes |
| tracker.rs | 29, 33–94, 191–210 | T9 | delete `use getset::Getters;`, the `Getters` in two derives and 7 `#[get = …]` lines; add two `impl` blocks of hand-written getters with the same names (`voters/learners/learners_next/auto_leave`, `conf/votes/max_inflight`, returning `&T` as getset does) | +16 lines |
| tracker/{progress,inflights,state}.rs | — | — | T9-import only (inflights/state unchanged) | |
| quorum.rs, quorum/{majority,joint}.rs | — | — | T9-import only (quorum.rs unchanged) | T5/T6 left for A2 |
| config.rs | — | — | unchanged | |
| errors.rs | 7, 5–50, 69–85 | T8 | delete `use thiserror::Error;`, the `Error` in two derives, 17 `#[error(…)]` lines and 4 inline `#[from]`s; hand-write `Display` (messages verbatim from the original `#[error]` strings), `std::error::Error` and 4 `From` impls | +55 lines |
| status.rs | — | — | T9-import only | |
| util.rs | 9, 16, 91–119 | T1 | delete the 2 slog KV import lines and `FormatKeyValueList`/`format_kv_list` (29 lines, used only by `fatal!` to render KVs) | 2 comment lines left as markers |
| read_only.rs, confchange.rs, confchange/{changer,restore}.rs | — | — | T9-import only | gated modules; stay external in A2 |
| raft.rs (A3) | `Raft` struct | ghost | add 5 ghost fields `log`/`c`/`votes_g`/`match_g`/`next_g` (erased at compile time) | the α view in coupling.rs and the ghost log |
| raft.rs (A3) | `poll`, `step_leader`; `vote_result` in quorum/{majority,joint}.rs | ghost | each gains one `Ghost(..)` parameter (the campaign flag / the log before the group opens / a spec mirror of the vote-counting function), erased at run time | see `coupling.md` §6 (the `poll` ghost parameter); the A3 pre-audit that first recorded this was folded into `coupling.md` on 2026-09-22 |
| raft.rs (A3) | `maybe_send_append` | T3 | `raft_log.entries(next, self.max_msg_size, ..)` → `entries_opt(next, Some(self.max_msg_size), ..)`: a twin function taking an `Option` parameter, which is what lets the contract say "at most one entry when `max_size_per_msg == 0`" | `entries` itself now calls `entries_opt` |
| raft.rs (A3) | `send_append_aggressively` | T3 | `while cond {}` → `loop { …; if !cond { break } }` (so that ghost bookkeeping can sit between the call and the test) | same semantics |
| raft_log.rs (A3) | the early-return store branch of `slice` | T3 | call `limit_size` once more before returning: for a store that follows the `limit_size` rule this is the identity, and it makes "at most one entry" checkable for any store | |
| tracker.rs (A3) | `record_vote` | T3 | `votes.entry(id).or_insert(v)` → `if !contains_key { insert }` (the Entry API has no vstd specification) | same semantics |
| tracker.rs, quorum.rs (A3) | the `vote_result` closure, `AckIndexer::acked_index` | T3 | `get(&id).cloned()` → `match get(&id) { Some(v) => Some(*v), None => None }` | `Option::cloned` has no precise specification for borrowed values |
| shims.rs (A3) | `sort_index_desc` | trusted ensures | one more permutation witness (`is_perm`), used by the quorum proof for the commit index | external_body |
| eraftpb.rs (A3) | `PbMessage` | spec | add a `size_positive` spec method; `Entry::compute_size` ensures `index > 0 ⟹ r > 0` | a bound needed by `limit_size` |
| storage.rs (A3) | `Storage::entries` | trusted ensures | an in-range read does not return Compacted/Unavailable (it may return LogTemporarilyUnavailable); the result is non-empty | contract documented by raft-rs |

### 4.2 Module progress

| Module | Original lines | Status | Kept verbatim | Notes |
|---|---|---|---|---|
| eraftpb.rs / shims.rs / mod.rs | (port-owned) | compiles | n/a | |
| errors.rs | 174 | compiles | 86% | thiserror replaced by hand-written code |
| config.rs | 218 | compiles | 100% | |
| util.rs | 178 | compiles | 80% | KV formatting deleted |
| status.rs | 53 | compiles | 92% | |
| storage.rs | 812 | compiles | 99% | PortStorage monomorphization left for A2 |
| log_unstable.rs | 556 | compiles | 97% | |
| raft_log.rs | 1904 | compiles | 99% | carries the bulk of A2's obligations |
| quorum.rs + joint + majority | 74+98+255 | compiles | 100/96/98% | T5/T6 left for A2 |
| tracker.rs + progress/inflights/state | 388+411+426+40 | compiles | 96/99/100/100% | |
| raft.rs | 2966 | compiles | 99% | |
| raw_node.rs | 840 | compiles | 98% | |
| read_only.rs, confchange/* | 136+472 | compiles | see port_diff | gated |

A1 acceptance = every module compiles under `verus --compile` + this table covers every removed
line. **Achieved (2026-09-07).**

## 5. A2: exec-layer contracts (modules move into `verus!`, 2026-09-07)

A2 = move the modules into `verus!` one by one and discharge the exec obligations (overflow /
out-of-bounds / unwrap / panic), with no protocol ghost code. Wrapped up at **1742 items, 0 errors,
0 notes** (A1 wrapped up at 1256); **91%** kept verbatim (`scripts/port_diff.sh`), and the added
lines are almost all specifications and proofs. Every function still marked `external_body` is
either on a path outside the gate or a trusted construct: 24 in raft.rs (6 snapshot, 1 ReadIndex,
3 confchange, 3 group commit, 1 transfer, 1 batch, 3 inflight memory tuning, `new` /
`with_default_logger`, the final-style models of `mut_prs` / `mut_store`, the `campaign(&[u8])`
wrapper, `campaign_transfer_context`); in raw_node.rs only `new` remains; 6 methods in
read_only.rs; and the whole confchange/ module (roadmap §2 classifies them by the cost of bringing
them inside the gate).

**Mechanism decisions** (each backed by a probe):

- **Verus accepts trait generics and Deref reads**: `T: Storage` is kept, and so are the 388 places
  where `Raft<T>` reads RaftCore fields through Deref. Only DerefMut writes cannot be modeled: after
  `impl DerefMut` is removed (T4-a), rustc pinpoints the 73 write sites, which become `self.r.x`
  (T4-b, `scripts/port_deref_writes.py`). The wholesale monomorphization and Deref flattening that
  the probe originally planned are **not done**.
- **The panic family**: `fatal!/assert!/assert_eq!/debug_assert*/unreachable!/panic!` are shadowed
  in the textual scope of mod.rs by definitions that call `shims::abort(msg) -> !`. In A2, abort had
  no requires (trusted, B7); A5 changed it to `requires false` (§6).
- **Gaps in vstd are filled by shims with specifications** (the verus! block in `shims.rs`):
  `Vec::capacity` (`len <= r`), `HashMap::get_mut` (modeled in the `final()` style of vstd's
  `vec_index_mut`), `keys_of/set_to_vec` (key snapshots), `sort_u64_asc / sort_index_desc` (T6,
  sorting + permutation witness), `cmp::min/max` (exec functions with contracts).
- **Unsupported by the Verus subset, as found by testing** (the T3 rewrite sites): `iter().map/collect/enumerate`,
  `mem::take`, `cmp::min/max`, `is_ok_and/is_some_and`, `Option::map(closure)`, `sort_*`,
  `to_vec/drain/retain`, `[a..]/[..b]` slices, `continue` inside a for loop, tuple patterns in a for
  header, `'_` in return types, `Box<dyn A+B>`, `std::io::Error`, `String::len`, derived
  `Default/Clone` (must be written by hand), and, for structs with private fields, field access in
  an open spec.
- **Invariant style**: `type_invariant` does not work (vstd's mutating Vec methods are not marked
  no_unwind), so invariants are passed along through explicit `wf()` requires/ensures.

**How obligations were handled, per module**:

| Module | Key points |
|---|---|
| eraftpb.rs | hand-written Default; take_*/mut_* are external_body + ensures; compute_size is external_body (the original does not check for overflow either) |
| tracker/{state,inflights,progress}.rs | ring-buffer `wf` (window inside the buffer, cap ≤ usize::MAX/2); precondition n < u64::MAX at `+1` sites |
| quorum.rs / joint.rs / majority.rs | T5 removes the unsafe stack array (now a Vec, n ≤ 7); T6 sorting shim; closure parameters get `requires forall id. check.requires((id,))` |
| util.rs / tracker.rs / config.rs / errors.rs | the take_while in limit_size becomes a loop; `iter_mut` becomes a key snapshot + get_mut; `validate` is external_body with the validation result as its ensures (precondition for `2 * election_tick`); the `Io/Other` payloads become String |
| storage.rs | the Storage trait carries `spec fn wf / spec_first_index / spec_last_index` and method contracts; MemStorage drops Arc/RwLock (T7, single-threaded); snapshot / compaction (gated) are external_body; contiguity proof for `append` |
| log_unstable.rs / raft_log.rs | `wf`: offsets are contiguous, and with a snapshot, offset = snapshot index + 1; the chain of facts showing that `term(0)` must be 0; `scan` (FnMut callback) and `all_entries` stay outside the block. Fix from a re-check (2026-09-08): the `is_ok_and` rewrite in `maybe_commit / maybe_persist` had hoisted `term()` in front of the `&&` and evaluated it unconditionally (one extra storage read, and an abort on errors other than Compacted/Unavailable); it was changed back to nested ifs, restoring the original short-circuit order; `shims::rand` is now seeded from OS entropy |
| raft.rs | `RaftCore::wf / Raft::wf`, `headroom / index_headroom`, `step_pre(m)`; `iter_mut` loops become a key snapshot + `lemma_wf_insert`; the byte-string label of `campaign` becomes the `CampaignType` enum (an external wrapper keeps the signature); the `poll ↔ campaign` mutual recursion and the loop in `send_append_aggressively` are marked `exec_allows_no_decreases_clause` (termination is not proved; recorded in the ledger); `append_entry(&mut [Entry])` becomes `&mut Vec<Entry>` (T5); `Structural` derive (T9); the proposal loop of `step_leader` (including the confchange parsing) moves verbatim into the gated helper `check_conf_change_proposals` (external_body + frame contract); `has_unapplied_conf_changes` writes out the paging loop of `scan` inline (T3) |
| raw_node.rs | entirely inside the verified region (except `new`). `RawNode::wf`; API preconditions: `tick / campaign` need `headroom`, `propose` needs `index_headroom`, `step(m)` needs `step_pre(m)`, `advance*` need non-empty `records` and `!auto_leave`; `mem::take → take_vec`; `drain / while let front()` become pop_front loops; hand-written Default for Ready/ReadyRecord/LightReady |
| status.rs / read_only.rs / confchange | outside the block / types inside the block with external methods / permanently external (outside the gate) |

**Contracts exposed at the API** (taken over by A3; A5 adds another batch):
`headroom / index_headroom` (raft-rs wraps around after 2^64 elections / entries, so this is exposed as a
precondition); `step_pre(m)` (message validity at the network boundary: `m.term < MAX`, MsgHup
needs `promotable`, MsgAppend needs `append_msg_wf`, MsgReadIndex must carry an entry, ..., all
decided by `valid_incoming`); non-empty `records` for `advance*` ("advance must follow ready"); the
trusted assumptions of `Raft::new` (`hard_state.term < MAX`, `confchange::restore` preserves wf,
the initial state); `config.applied < MAX` for `RawNode::new`; saturating arithmetic for
`election_elapsed / heartbeat_elapsed += 1`, the byte sum in `UncommittedState`, and
`max_number += 1`.

**Potential panics / overflows that A2 ran into, by reachability** (three questions decide it: is
the entry point public, can the violating input come from the network or from a single legal API
call, and has the project documented the obligation; details and witnesses are in `findings.md`):
`n + 1`, `start + count`, the `entries_size` accumulation and the tick counters need 2^64 events,
so they do not count; `2 * election_tick` needs `election_tick > usize::MAX/2`: a missing
configuration check, of low value; `advance` not following `ready` is covered by a documented contract,
so it does not count; `send_append(to)` requires `to` to be in the progress tracker, an API contract
defect; `MsgReadIndex` without an entry crashes the leader, **witnessed in A5** (findings #2); the
`get_mut(self_id).unwrap()` in `maybe_commit` chains with Specula #3 (a leader that removes itself
does not step down), is assumed away inside the gate via `voters ∋ self.id`, and is **left for
A9**, where the verifier will flag it under the real semantics; a non-voter receiving `MsgHup`
(`hup()` does not check `promotable`) is undecided. Upstream `step()` does no input validation at
all; `valid_incoming` is this port's own addition, and any external description must keep the two
apart.

## 6. A5: closing out panic-freedom (2026-09-22)

**What was done.** `shims::abort` (the single exit for `fatal!` / `panic!` / `assert!`, formerly B7 "trusted abort") now
has `requires false`: every abort becomes a proof obligation, and either the verifier must prove it unreachable or we
write the precondition it needs. The whole crate (pinned 0.2026.08.02) is at **1833 verified / 0 errors**; the port gained 136
lines tagged `[0b-0]` (= A5), all of them contracts (requires / ensures / loop invariants) and proof blocks, with no logic
rewritten. **Only two trusted residues remain**: the two `debug_assert!` capacity assertions in `inflights.rs`
(`incoming_cap.is_none()`, `buffer.capacity() == 0`) go through `abort_alloc` (`external_body`). vstd models `Vec`
capacity only as `len <= cap`, so these two cannot be stated, and they take effect only in debug builds.

**Assumptions made explicit (formerly hidden inside the "trusted abort", now contracts)**, grouped by entry point:

| Assumption | Content | Site |
|---|---|---|
| Storage synchrony | **Storage synchrony**: `Storage::synchronous()` (`MemStorage` = `!trigger_log_unavailable`), under which `entries()` must return `Ok` for any range inside the log; the `fatal!` in `next_entries*` / `has_unapplied_conf_changes` relies on it | required by `gate_base` and `new_gated`; new spec fn on the trait |
| B22 | A heartbeat's `commit <= last_index` (`commit_to` aborts when out of range; a correct leader sends `min(matched, committed)`) | `step_pre` + `valid_incoming` |
| B23 | **The log is persisted when a vote is won** (`become_leader`'s `assert_eq!(last_index, persisted)`): a Candidate receiving a VoteResponse ⟹ `persisted == last`; a single-voter node receiving MsgHup / MsgTimeoutNow (or whose tick expires) ⟹ the same | `step_pre` + `valid_incoming` (`incoming_len() != 1 ∨ persisted == last`); `RawNode::tick` / `campaign` require `singleton_persisted` |
| ready/advance pairing | **`ready_matches(rd)`**: what `advance*` receives is exactly what the previous `ready()` handed out, with no step in between: its number equals the last record's, `rd.hs` equals what `ready()` computed, and a non-leader's outbox is empty | `advance` / `advance_append` / `advance_append_async` / `advance_checked`, `commit_ready` |
| No unpersisted record at election | `ready()`: a node that has just become leader has no entry record still waiting to be persisted (raft-rs comment: "vote messages are sent only after persisting") | precondition of `ready()` |
| apply cursor | **apply cursor**: `raft_log.applied <= commit_since_index <= committed` goes into `RawNode::wf`; `advance_apply_to(idx)` requires `applied <= idx <= commit_since_index` | `wf` + precondition; the ensures of 25 functions such as `Raft::step/tick/ping` gain "applied unchanged, committed monotone" |
| persist records include the term | `persist_records_ok` gains a term clause (`stable_entries` also checks the term), with `persist_records_check` updated to match | raw_node.rs |
| Non-Follower term ≥ 1 | non-Follower ⟹ `term >= 1` (`send`'s "vote-type messages must carry a term") | `gate_role` |

The rest are internal contracts that do not cross the `RawNode` boundary: the term rules of `send`, `vote_resp_msg_type`,
`update_state` / `is_paused` / `prepare_send_entries` (not in Snapshot state, window not full), `become_candidate` /
`become_pre_candidate` only from a non-Leader, `become_leader`'s empty entry never being rejected (the ensures of
`maybe_increase_uncommitted_size`), the commit range of `load_state`, the ranges of `commit_to` / `applied_to` /
`maybe_append` / `append` / `slice` / `entries` / `must_check_outofbounds`, `stable_entries` / `stable_snap` /
`maybe_persist_snap` / `restore`, the paging loop of `has_unapplied_conf_changes`, `find_conflict_by_term` always having
an answer in an uncompacted log, and the range of `set_randomized_election_timeout`.

**Sites flagged by the verifier, and witnesses**: the verifier flagged 7 sites. At 2 of them a panic was witnessed on
upstream ad13f3d (the first `advance()` after starting with `config.applied > hard_state.commit`; a `MsgReadIndex` with
empty entries); the other 5 are host contracts or test interfaces. How the first one was flagged is worth recording:
after relaxing the gate's `c.applied == 0` and making `Raft::new`'s trusted contract match its body exactly, verifying
`raw_node` produced exactly one error, namely that the constructor cannot prove `commit_since_index <= committed`. The
item-by-item verdicts, impact and fixes are in `findings.md` (in English, shareable externally); the witness tests are in
`scripts/bench/raftrs/origbench/tests/witness_0b1.rs`. The unwrap in `maybe_commit` is not among these; it is left for A9.

**Aborts proved unreachable (inside the gate)**, i.e. those that need no new external assumption: `maybe_append`'s
`conflict <= committed`, the out-of-range case in `truncate_and_append`, `find_conflict_by_term`'s `None`, the two in
`has_unapplied_conf_changes`, `become_candidate` from Leader, `vote_resp_msg_type`, `prepare_send_entries` in Snapshot
state or with a full window, forwarding of `MsgTransferLeader` / `MsgReadIndex` (gated-out types), `become_leader`'s
empty entry being rejected, a `stable_entries` / `stable_snap` mismatch (already covered by `persist_contract`), and a
storage failure in `next_entries` (storage synchrony).

**Limitations.** (1) Storage synchrony, B23, ready/advance pairing and no unpersisted record at election are all
host contracts. The port writes them as preconditions at the `RawNode` entry points and checks the decidable parts in
`valid_incoming`, but `RawNode::new` is still `external_body`, so the apply-cursor clause newly added to its `wf`
postcondition is **trusted**; this is exactly where findings #1 sits. (A13, §6.20: `RawNode::new` is verified now and promises no `wf`.) (2) Differential testing and benchmarks are
unaffected: every change is a contract, and not a single line of executable logic changed (diff-2 rule).

### 6.1 A7-1: relaxation for gated-out messages (2026-09-22)

E1 is relaxed from "every message in the queue is of a modeled type and has a Send in the log" to "only messages of a
modeled type need this" (`wire_msg_ok` in `coupling.rs`). The test `step` uses to open a Recv group changes from
`m.term != 0` to `modeled_msg_type` (inside the gate the two agree, and the proof asserts this). New lemma:
`lemma_wire_ok_unmodeled`. The method layer and the composition theorem are unchanged: the network is built only from
the Sends in the log, and unmodeled messages never enter the log. This is the shared prerequisite for three items:
pre-vote, proposal forwarding and leader transfer.

### 6.2 A7-2: pre-vote + priority (2026-09-22)

The configuration gate opens `pre_vote` and `priority` (the two rows in §3.3). For the spec side, see the correction
paragraph in §1 of `../spec/raft-spec.md`; for the sites in the coupling layer, see the A7-2 table in §3.1–§3.2 of
`coupling.md`. The verifier flagged three sites on the port side, all of them predicted when the work was scheduled:

| Site | The verifier's obligation | Resolution |
|---|---|---|
| The term assertion in `send()` after `step` rejects a PreVote | when `self.term == 0`, the reply carries term 0 | raft-rs #511 (reported in 2023, open; Specula lists it as known); **B25** host contract: `valid_incoming` drops the pre-votes that a term-0 node would reject; `findings.md` Finding 3 |
| `maybe_commit_by_vote` on the path that rejects a PreVote | `LCommitByVote` needs `vote_term <= current_term`, but `m.term` is the candidate's term + 1 | We tried relaxing the spec: the term bound of the commit witness `ServerCommitPrefix` is consumed by the stale-append branch of `log_induction_agree`, so relaxing it leaves the H4 shortcut without an argument (a `ResponsesAgree` counterexample can be built: a commit inherited across terms does not hold for the leader of an intermediate term). The spec is kept, and **B26** blocks this at the boundary; `findings.md` Finding 4 |
| Replying `MsgAppendResponse` to a lower-term leader under `(check_quorum ∨ pre_vote)` | A send of a modeled type needs a spec action; the packet of `LRejectAppendEntries` is `success:false`, but raft-rs sends a non-rejection with index 0 | View: `success = !reject ∧ index > 0` (index 0 claims no match); the spec's `LRejectAppendEntries` gains a fourth guard `prev == 0 ∧ !has_entry` (an empty AE with prev 0 may also be answered with a rejection at 0: `s_ == s`); the same view also lets `handle_append_entries`'s acceptance reply to an empty AE close to this action. The other route we tried (making the heartbeat reply `success:false`) cascaded in the safety proof into `accept_post` and the refinement oracle, and was abandoned |

Other changes: `term_prelude_msg` exempts PreVote and granting PreVoteResponses from "after the prelude,
`m.term == term`"; `reset` / `become_follower` write ghost state only when a modeled value changes (`vg_changes` /
`role_changes`), so that entering and leaving PreCandidate does not leave a stutter segment that cannot close; `role_inv`
gains Follower / PreCandidate ⟹ `votes_g == ∅`; after a PreCandidate wins, it runs `reopen_recv_if` on the current message
and then `settle` (the certificate does not rely on the vote-counting fact that "a rejection reply cannot win");
`reset` / `become_follower` gain the ensures "no modeled change ⟹ log unchanged"; `poll` gets `rlimit(60)`.
Result: pinned 1837 items, 0 errors, 0 auto triggers; the same on rolling; differential test 32/32 (§8, cfg 1 has pre_vote on).

### 6.3 A7-3: group commit (2026-09-22)

The prove-or-find outcome is **prove**: tikv's group commit is proved safe within the certificate, with no changes to
the spec, the method layer or the safety proof.

- **One lemma, as expected.** The A3 witness of `MajorityConfig::committed_index` used to give "a quorum has acked ≥ the
  return value" only for `!use_group_commit`. The three exits of the group branch (`min(m.index, quorum_index)`,
  `quorum_index` when there is a single group, and `matched.last()` when there are several, i.e. the smallest match after
  sorting) are all no higher than the quorum position `quorum_index`, so the witness carries over by
  `lemma_witness_weaken` (same w, lower bound). The ensures drop the `!use_group_commit` antecedent, and
  `JointConfig::committed_index` and `ProgressTracker::maximal_committed_index` follow suit; the proof that the
  leader's `maybe_commit` closes `LAdvanceCommitIndex` did not change by a single line.
- **Gate**: `gate_base` drops `!group_commit`; `enable_group_commit` goes from `outside_gate()` to a verified entry
  point (`inv` in and out), and the three R1 external_body functions `assign_commit_groups` / `clear_commit_group` /
  `check_group_commit_consistent` become verified (T3: `if let Some(pr) = get_mut(..)` becomes a key check + `get_mut`,
  and `iter_mut` becomes a loop over a key snapshot). `commit_group_id` feeds only the group comparison in
  `committed_index` and enters no view: `lemma_inv_after_group_change` proves that a single assignment preserves `inv`.
- **One API contract (B27)**: `assign_commit_groups` asserts `group > 0` for each `(peer, group)` pair (the upstream
  docs say the same); once `abort` carries `requires false`, this becomes a requires. It is not a defect but an input contract.
- **Differential test**: new cfg 2 = the default configuration + `enable_group_commit(true)` + three groups (1,2 | 3,4 | 5);
  the matrix in §8 becomes n ∈ {3, 5} × 3 configurations × 8 seeds.

### 6.4 A7-4: proposal forwarding / leader transfer / check_quorum (2026-09-22)

The configuration gate opens `check_quorum` and `disable_proposal_forwarding` (§3.3); `MsgTransferLeader` /
`MsgTimeoutNow` / `MsgCheckQuorum` are removed from `gated_msg_type`; `RawNode::transfer_leader` becomes a verified entry point.

- **The spec gains one action, `LAbdicate`** (`../spec/raft-spec.md` §1): a Leader steps down to Follower in the same
  term, clears its vote count and sends nothing; LNextAtomic goes from 21 to 22 branches. Safety proof: the
  branch-by-branch argument over LNextAtomic in `invariants.rs` goes through automatically; the kind layer gains an
  `Abdicate` arm of the same shape as LoseElection; two rlimit cliffs were handled (`lemma_commit_by_vote_facts` split
  out of `lemma_scp_commit_by_vote`; the rlimit of the port's `handle_append_entries` raised to match `step`'s).
- **check_quorum**: the `MsgCheckQuorum` that `tick_heartbeat` sends to itself is a local message; in `step_leader`,
  when `check_quorum_active` is false, the code opens a Tick group, calls `become_follower(term)` and closes `LAbdicate`.
  The activity scan `quorum_recently_active` touches only `recent_active` (which enters no view;
  `lemma_inv_after_recent_active`). The path that ignores votes under a lease (`in_lease`) used to be dead code; now
  `settle` rolls back that message's group.
- **Dispatch by modeled type rather than by term**: the precondition of `step_*` changes from
  `m.term != 0 ⟹ the Recv group is open` to `modeled ⟹ the Recv group is open, !modeled ⟹ the log is closed` (A7-1
  relaxed only E1; dispatch still relied on term and modeled happening to coincide). The two transfer messages carry a term but are not modeled,
  and they are what finally breaks the coincidence.
- **leader transfer**: `handle_transfer_leader` goes from R1 external_body to verified (T3: the read-only `get_mut`
  becomes `get`, and `RaftCore::send_append(to, pr, ..)` becomes `send_append(to)` with the same body);
  `send_timeout_now` is a semantically empty send; on the target node, `hup(true)` → `campaign_kind(Transfer)`, in the
  same segment as A3's `LTimeout`.
- **The verifier flagged two sites, both boundary conditions**: **B28**: the term of either transfer message is no
  higher than this node's (otherwise the prelude would step down without having received a modeled packet, a step the
  model does not have); **B29**: a forwarded `MsgTransferLeader` that carries a term and reaches a follower that knows a
  leader is forwarded again, and `send` asserts "term should not be set". Such a message only ever reaches the leader it
  names or a node whose term has already moved past it, so this is unreachable in a correct run; it is recorded as input
  validation (the non-defect table in `findings.md`).
- **Differential test**: cfg 3 = cfg 1 (pre_vote + check_quorum) + at each step, with probability 1/40,
  `transfer_leader(random target)` on a random node; the §8 matrix is n ∈ {3, 5} × 4 configurations × 8 seeds.

### 6.5 A7-5: batching, BR1 + BR2 (2026-09-22)

The configuration gate opens `max_size_per_msg` (§3.3). The spec, the method layer (`ghost_log.rs` / the composition
theorem) and the safety proof are unchanged; all of the work is in the coupling layer (the two paragraphs of §2.2 of
`coupling.md`). Key points:

- **E1 goes from a function to a relation, but stays quantifier-free**: `wire_recorded` used to be an `exists`; it
  becomes `comps_recorded_in`, recursive on the number of components. The first version used nested `forall`, and then
  `wire_ok` would not carry over between two equal `Raft` values (nested quantifier instantiation), which caused 16
  failures across the file; after the switch to recursion it carries over automatically by congruence.
- **The decomposition lemma is split into three**: `lemma_matched_entries` (the entries before the conflict match
  position by position), `lemma_comp_guards` (the guards of the j-th component) and `lemma_comp_after` (the log and
  commit after step j); the induction only chains them together. Written as one lemma, it hit the rlimit.
- **The receive-side hook `ghost_accept_append`** takes as precondition `inv_mid` without `coupled` (the exec write has
  happened, the log has not caught up) plus "the pre-write view = the log and commit of `rl0`, with everything else as now".
- **B6 is retired**; `append_msg_wf` keeps continuity, the index space and term > 0 (B10 / B16).
- Multi-entry appends in differential-test cfg 1 / 3 (`max_size_per_msg = 1024`) are now inside the certificate.

**BR3 (`batch_append` / `try_batching`): not done; `batch_append` stays outside the gate (B30)**. Reading `try_batching`
showed that it finds an existing message in the queue to merge into by `msg_type == MsgAppend ∧ to`, and checks
continuity only with `is_continuous_ents`, a check that is always true for an **empty** message. So an empty append
still in the queue and not yet taken by `ready` (prev = p, a commit carrier) gets entries from before p merged into it
once a rejection response has pushed `next_idx` back below p, and a MsgAppend with
`index = p, entries starting from q < p+1` appears on the wire. The upstream witness `witness_0b1.rs::batch_append_merges_into_empty_append_at_a_different_prev`
reproduces this shape on the leader side. **It is not a defect**: the upstream follower checks each entry against the
index the entry carries. A follower that matches at p already holds those entries (a no-op; commit does not go past p
either, because at merge time the leader's log ends at p), and one that does not match rejects at p; in the second half
of the witness neither kind of follower crashes. **But the spec has no packet of this shape** (the AppendEntries payload
immediately follows prev): E1 cannot record it, `append_msg_wf` would drop it at the boundary, and the differential test
would diverge. Bringing it into the certificate would take a view rule "an append whose payload does not go beyond prev
reads as an empty append" plus a proof that the follower's exec effect agrees with it (which needs the leader-side fact
`commit <= p`, something the follower has no way of knowing); that costs more than A7 can afford. `batch_append` is not
the default configuration, so it stays outside the gate. Separately, the "modify-is-resend" originally planned for BR3
is not hard in itself (`ghost_emit` would re-record messages that have "changed"); it is left until it is needed.

### 6.6 A8: ReadIndex, the strong tier (2026-09-23)

`MsgReadIndex` / `MsgReadIndexResp` are no longer gated out (the gate table in §3.2 shrinks accordingly); six methods of
`read_only.rs` enter the verified region (`new` / `add_request` / `recv_ack` / `advance` / `last_pending_request_ctx` /
`pending_read_count`), `handle_ready_read_index` enters the verified region, and `RawNode::read_index` is brought inside
the gate. For the spec side, see the end of §1 and §4 of `../spec/raft-spec.md` (four actions, three messages, theorem
`ReadsLinearizable`); for the coupling, see the three rows in §2.1, the five rows in §4, and B31–B33 in `coupling.md`.
Key points:

- **The data structures of `read_only.rs`**: `VecDeque<Vec<u8>>` uses vstd's specifications directly (`push_back` /
  `pop_front` / index; `back()` has no specification, so T3 replaces it with indexing the last position);
  `HashMap<Vec<u8>, ReadIndexStatus>` relies on one T7 axiom, `axiom_vec_u8_obeys_key_model` (the vstd documentation
  requires the user to declare this for non-primitive key types; `Vec<u8>`'s hash / `==` / clone all work bytewise,
  which are exactly the three conditions of the key model), and on its corollary `lemma_vec_u8_same_key` (identical bytes
  mean the same key). For lookups by slice key, vstd models only "owned keys", so T3 first does `to_vec` and then looks
  up (one allocation per lookup). `advance`'s `iter().position(closure)` becomes an index loop (the `fatal!` inside the
  closure is kept and proved unreachable under `wf`); `recv_ack` returns a copy of the acks rather than a reference (T3).
  The structural invariant `ReadOnly::wf`: the queue lists exactly the map's keys, each once, and each status's request
  payload is its key.
- **View V4**: `reads_view = queue.map(i ↦ {ctx_view(ctx_at(i)), status.index, origin ← req.from, acks ↦ rank})`;
  `served_ctxs` is the ghost shadow `served_g` (raft-rs does not record which contexts it has already answered); `reset`
  clears both and records a `Set` as needed. `ctx_view` is an injection from byte strings to int (base-256 encoding
  shifted by one, `lemma_ctx_view_injective`).
- **The bundle view used once more (BR1; removed on 2026-09-25, see §6.12)**: a heartbeat carrying a context =
  `[AppendEntries heartbeat, ReadProbe]`, and its response = `[AppendResponse, ReadAck]`; `msg_view_count` tells them
  apart by whether the context is non-empty. On the follower side, `handle_heartbeat` records one segment per component
  (`LFollowerHeartbeat`, `LReadAck`) and **then** does the wire push (`lemma_wire_ok_send2`: E1 only requires that
  "messages in the queue have been recorded", so recording before enqueuing is legal). On the leader side, in
  `handle_heartbeat_response`, the group for component 0 is still rolled back, and component 1 opens a Recv group (split
  out as `handle_read_ack` for rlimit reasons, like `step_leader_read_index`, the read arm of `step_leader`): if
  `recv_ack` finds nothing, the group is rolled back; if it finds the request, it records `[pending_reads]`, and if `has_quorum` is
  true, `advance` → `[pending_reads] [served_ctxs]` → one `MsgReadIndexResp` per read (`Send`), closing to `LReadRecvAck`.
- **Proof rework caused by the two fields**: once `LState` gained `pending_reads` / `served_ctxs`, every place in the port
  that writes out a state literal with all fields (the `replay` contracts of `become_*` / `reset` / `poll`, the
  decomposition shape `decomp_shape` of `append_state`, `lemma_comp_action`) had to add these two fields; action
  assertions at non-leader sites (`LLoseElection` / `LTimeout` / `LFollowerHeartbeat` / `LFollowerStaleAppend` /
  `LGrantVote`) get `=~= Seq::empty()` from `role_inv`'s "a non-leader's read state is empty". Three Verus behaviors are
  worth recording: a recursive spec unfolds with only 1 unit of fuel (`append_groups(0) == l` and
  `read_responses(term, [])` each need their own `assert` to unfold); inside a loop body only the invariant is available,
  so facts derived before the loop about ghost variables the loop does not modify (`pre_adv.voters() == voters`) must be
  written into the invariant; `send_heartbeat`'s `context.into()` (`Arc::from`) has no vstd specification, so it is
  replaced with `set_context` (T3).
- **The specification of `has_quorum` becomes an iff**: the spec's "no pop unless a quorum is reached" needs the other
  direction. The counting loop of `MajorityConfig::vote_result` changes from `for v in voters.iter()` to a snapshot loop
  (T3), which is what lets the count be related to the whole voter set after the loop; `JointConfig::vote_result` /
  `ProgressTracker::has_quorum` / `is_singleton` get exact specifications when outgoing is empty (inside the gate).
- **Routing in the composition theorem**: `ReadIndexResp` is routed by the `origin` the message carries (`pkt_dst`).
  The leader answers a third party's read while handling some follower's echo, so `dst_ok` does not pin the destination
  for `ReadRecvAck`; `LReadRequest` guards that origin is a server, and the pop guard of `read_settle_ok` requires it again.
- **Splitting the spec file**: the read actions go in `read_index.rs` (the transpiler parses the whole of `raft.rs`, and
  its parser does not recognize `#[trigger]` / `choose`); `raft.rs` only gains the two `LState` fields, and every action
  that lists all fields adds `pending_reads` / `served_ctxs` (cleared where the role changes, copied unchanged elsewhere).
  For the empty literals of `Seq<LReadReq>` fields, the transpiler now injects `lemma_empty_<field>_map` for each field
  (it used to inject one only for the lexicographically first struct-vec field).
- Differential test cfg 4 (`pre_vote + check_quorum + max_size_per_msg`, random `read_index`, with Ready printing
  `read_states`).

### 6.7 A9-1: single-node membership change, first cut: the port under a static configuration (2026-09-24)

The spec and the safety proof landed first (`../spec/raft-spec.md` §7). On the port side, this cut only wires
"configuration as state" into the coupling layer, and **the configuration itself is still static** (gate:
`enter_joint()` is None, and the voters are the full set); the membership-change actions, decoding of `EntryConfChange`
and `apply_conf_change` are left for the next cut. Changes:

- **Coupling layer** (coupling.rs): `config_view` = `range(0, N)`, and the `conf_index` shadow is always 0; `c_bound`
  adds `init_config == range(0, N)`; `RawNode::new` calls `load_config()`, which records a spontaneous closed segment
  `Tick, Set(Config), Close(LoadConfig)` right after construction (`LLoadConfig` is a refinement target action and is
  not transpiled), so the postcondition of `new` changes from "the ghost log is empty" to "fully_closed". Four new lemmas:
  `lemma_votes_view_in_config` (the votes view lies within the configuration), `lemma_my_id_in_config`,
  `lemma_log_view_no_conf` (inside the gate the log has no configuration entries) and `lemma_timeout_ok` (the hup guard
  `timeout_ok`); `lemma_quorum_on_view` and the single-node read lemmas are rewritten for the new form of
  `read_quorum_reached` (counting over the intersection with the configuration).
- **raft.rs**: `election_quorum_ok` (votes ∩ configuration = votes) is proved before `become_leader`; `timeout_ok` is
  proved before the Timeout segment of `poll` closes (the configuration and log at the start of the segment are this
  node's own). diff-2 lint: 0 unregistered rewrites.
- **Experimental host** (implementation/Raft/ghost_log_exp.rs): likewise records a LoadConfig segment in the
  constructor; `c_bound` adds `init_config == servers ∋ my_id`, inv adds "the vote count contains only peers", and
  `replicator_set` now filters by `s.config`.
- **Transpiled host** (host.rs): after `CInit` it calls the hand-written `CLoadConfig` (membership_helpers.rs);
  `config_members`, in the same file as `CLoadConfig`, is **one trusted residue** (`external_body`: HashSet iteration visits each key once;
  vstd has this specification, but verifying the for loop is not worth it), on a par with `hashsets::hashset_to_vec`.

### 6.8 A9-1: single-node membership change, second cut: the port path for dynamic changes (2026-09-24)

After the first cut the configuration was still static; this cut wires raft-rs's single-node change code into the ghost
log and proves refinement. The shape of the work, and the ledger:

- **α view** (alpha.rs, raft_log.rs, storage.rs): `Storage` gains a `spec_entry_type`, and each position of
  `RaftLog::log_view` reads (term, type, data). Configuration entries are decoded into `AddVoter/RemoveVoter{rank}` by
  the codec's abstract reading `spec_cc_v1/v2` (uninterp, tied to `parse_conf_change_v1/v2` in `eraftpb.rs`; **one
  trusted contract: the codec**), with the command value taken as 0 (`LProposeConfChange` writes 0); `RaftLog` gains a
  ghost field `universe` (bound to the node's universe at construction and kept equal by `gate_base`). Gated-out
  conf-type entries (joint, learner, ids outside the universe, undecodable bytes) read as NoChange in the view: raft-rs
  treats them as configuration entries and the spec treats them as commands, and the two only meet in the preconditions
  of apply / proposal (where they are unsatisfiable).
- **Coupling layer** (coupling.rs): the `conf_g` shadow = the spec's `conf_index`; `gate_base` adds
  `applied <= committed`, `0 <= conf_g <= committed`, `log_conf_free(log, conf_g, applied)` (no configuration entries in
  (conf_g, applied]: the host applies in order before it advances), `conf_g == 0 ⟹ voters == universe`, and 0 not in the
  universe; `gate_role` adds `log_conf_free(log, pending_conf_index, last)` for a leader (every configuration entry lies
  below pending) and `log_conf_free(log, applied, committed)` for a (pre-)candidate (the conclusion of hup's scan). All
  three read only the log (the first version was written over `state_view`, so every write had to re-prove it; that was
  changed). `votes ⊆ voters` and the read queue's `acks ⊆ voters` are relaxed to ⊆ universe (a node that has voted or
  responded may since have left the configuration; the count includes only voters: `lemma_votes_view_quorum` now gives
  `votes ∩ config ≥ majority`, and `lemma_quorum_on_view` goes through `lemma_idx_view_intersect`). New lemmas:
  `lemma_idx_view_remove/intersect`, `lemma_match_view_remove/add_fresh/same_progress`, `lemma_log_conf_free_*`,
  `lemma_timeout_ok` (now requires the scan's conclusion) and `lemma_confs_applied`.
- **raft.rs**: `check_conf_change_proposals` goes from external_body to verified (T3: the loop unrolled, since a proposal
  carries one entry, and the reason string replaced by a flag); `append_entry` closes `LProposeConfChange` for configuration
  entries (its guard `confs_applied` comes from `pending <= applied` + two gate clauses); `has_unapplied_conf_changes`
  carries an ensures (a negative answer ⟹ no conf-type entries in [lo, hi)), from which `hup` gets the candidate clause
  and hands it to `campaign_kind` / `become_*` (new requires); after committing, `maybe_commit_by_vote` either rescans
  to get the clause or calls `become_follower`; `commit_apply` requires `apply_ok(applied)` (a host contract);
  `apply_conf_change` goes from R1 external_body to verified: the Tick group closes `LApplyConfChange`, `simple_gated`
  is trusted, `enter/leave_joint_gated` have `requires false` (outside the gate), and `ProgressTracker::apply_conf`
  moves into `verus!` (T3 index loop, contract `applied_changes`); `post_conf_change` becomes verified (T3: the
  `iter_mut` probe loop becomes a key snapshot, and `is_some_and` becomes a match), while the read-queue wrap-up
  `settle_reads_after_conf_change` stays external_body + `requires false` (outside the gate in this cut: at apply time
  the leader has no pending reads; verified since 2026-09-25 and renamed `settle_reads`, see §6.11).
- **raw_node.rs**: `apply_conf_change_v2` (a verified entry point, `apply_pre`); `advance` / `advance_apply(_to)` /
  `advance_checked` require `apply_ok`; `step` / `step_checked` require `propose_in_universe` (B34).
- **Gate (new rows, coupling.md §5)**: B34: the node named by a configuration proposal belongs to the initial
  configuration (the universe is ghost, so this cannot be checked at run time; it is a caller contract); B35: what this
  cut does not cover: a node removing itself (narrowed in the third cut, §6.13: since 2026-09-27 a follower's own
  removal is inside the gate and only a leader's stays a host contract), removing the last voter (raft-rs rejects
  this), and pending reads at apply time (inside the gate since 2026-09-25, §6.11, once re-judging the read quorum
  became the spec action `LReadAnswer`).
- **Differential test**: cfg 5: random single-node additions and removals (half with v1 payloads, half with v2); the
  host applies in order and then advances; configuration entries are compared by decoded content (the two sides use
  different codecs, so the bytes are not comparable); the state line adds voters.
- diff-2 lint: 0 unregistered rewrites (T3 / T9 labels).

### 6.9 `skip_bcast_commit` and two flow-control interfaces brought inside the gate (2026-09-24)

None of the three changes protocol state, so the spec is untouched.

- **`skip_bcast_commit`**: after commit advances, there is no dedicated broadcast; the new commit rides along with the
  next log send or heartbeat. Sends in the spec are "allowed", not "required", so skipping one round just means taking a
  few fewer steps. Changes: `gate_base` drops `!skip_bcast_commit`, the configuration gate lets it through, the contract
  of `Raft::skip_bcast_commit` becomes "preserves `inv`", and `RawNode::skip_bcast_commit` drops `outside_gate`. No
  proof depends on "a broadcast always follows a commit advance". As a side effect, `handle_heartbeat_response` hit a
  resource limit once on the pinned Verus (logically unrelated to this item) and got `rlimit(20)`.
- **`adjust_max_inflight_msgs` / `maybe_free_inflight_buffers`**: formerly `[A2 R1]` external_body, now verified.
  T3: `mut_prs().iter_mut()` becomes taking a key snapshot and then calling `self.prs.get_mut`, and
  `mut_prs().get_mut` becomes `self.prs.get_mut` (as in `bcast_append`). New predicate `Raft::ins_only(pre, post)` (the
  two differ only in `Progress::ins`) and lemma `lemma_ins_only` (swapping just one progress's in-flight buffer preserves
  every invariant); the underlying `Inflights::set_cap` / `maybe_free_buffer` were already verified.
  `adjust_max_inflight_msgs` gains the precondition `cap <= usize::MAX / 2` (which `set_cap` already required).
- **Differential test cfg 6**: `skip_bcast_commit = true`, `max_inflight_msgs = 2`; during the run, randomly adjust some
  peer's in-flight limit (including to 0) or free its buffers; n = 3 / 5 with 4 seeds each, byte-for-byte identical.
- Also fixed along the way: three transpiler tests broken since A9 (exposed the first time PR CI ran on the branch).
  The `LNext` analysis now recognizes the "action && guard" form (`timeout_ok`), the parameter count of
  `LSendAppendEntriesStrict` becomes 10 to follow `entry_change`, and the constant in the model-checking fixture changes
  from the deleted `quorum_size` to `init_config`.
- Also restored the heading of §7 (accidentally deleted when §6.8 was written).

### 6.10 Spec simplification item 1: the pre-vote mechanism replaced by `CommitInfo` (2026-09-24)

On the spec side, the two messages `PreVote` / `PreVoteResponse`, the three actions `LPreVote` / `LGrantPreVote` /
`LRejectPreVote` and the commit field of `RequestVote` / `VoteResponse` are deleted, and a `CommitInfo` message is added
together with `LShareCommit` / `LLearnCommit` (for the design and trade-offs, see the end of §1 in
`../spec/raft-spec.md` and the A9 section of `roadmap.md`). On the port side, not one line of raft-rs code changes; only
the views and the ghost records do:

| Site | Change |
|---|---|
| `coupling.rs` views | `msg_view`: pre-vote request ↦ `CommitInfo{term − 1, …}`, pre-vote rejection ↦ `CommitInfo{term, …}`; `msg_view_count`: vote requests / replies have 2 components (component 1 is `ci_view`), a pre-vote grant has 0; new predicate `recv_modeled` (a zero-component message does not open a Recv group); `pv_view` → `share_view` / `share_label`; `lemma_reject_vote` drops the commit parameter; new `lemma_share_commit` |
| `campaign_kind` | after `poll` closes `LTimeout`, another Tick group is opened to record `LShareCommit` (`share_commit_seg`); the wire copies are checked against two components (a pre-vote copy against one) |
| `step` vote branch | grant and reject replies record an `LShareCommit` segment **before** the wire message is sent (a grant records 0/0), and the wire message is checked against two components with `lemma_wire_ok_send2`; a pre-vote grant reply has zero components (`lemma_wire_ok_copy`), and a pre-vote rejection reply is itself `LShareCommit`; the same goes for rejections in the `<` prelude |
| `maybe_commit_by_vote` | unified as "the message's group has closed → reopen a `Recv(CommitInfo)` group → if adopted, close `LLearnCommit`, otherwise `settle` rolls it back"; for a pre-vote request, `info_term = m.term − 1`; the vote-reply branch of `step_candidate` calls `settle` first and then this function |
| `step_pre` / `valid_incoming` | B26 becomes `MsgRequestPreVote ∧ m.term > term + 1 ⟹ !would_commit_by_vote(m)` |
| `step`'s vote branch | the whole arm moves into `handle_vote_request` (`[port, T3]`, rlimit 120): the two extra share records made `step` fail rlimit 200 on the rolling version |
| rlimit | `reset` 30 → 60 (two duplicate attributes merged into one). On the proof side, all three cliffs are lemmas that were not touched; after `StepKind` changed shape, z3's search took a different path: `lemma_term_records_extend` is split into three lemmas for election / same leader / non-leader (the non-leader branch would not converge in this module no matter what, so it moved to `log_induction_frame.rs` and is proved clause by clause), `lemma_leader_applied_point` no longer reveals the whole `election_inv` and instead unpacks only the six clauses it uses (`lemma_election_inv_conf_facts`), and `lemma_follower_commit_prefix_advanced_common` goes 60 → 150 |

`implementation/Raft` (the original tla-rs implementation) is regenerated to match: in `host.rs` / `ghost_log_support.rs` /
`ghost_log_exp.rs` the vote messages drop the commit field, and `RaftMessage` has 6 variants (`CommitInfo` is ignored in
the composite layer's `LHandleMessage`).

### 6.11 Spec simplification item 2: read requests are enqueued, counted and answered separately (2026-09-25)

The spec side adds `LReadAnswer`, leaving `LReadRequest` / `LReadRecvAck` with only the enqueuing / counting (end of the
A8 paragraph in `../spec/raft-spec.md`). The port:

| Site | Change |
|---|---|
| `answer_reads` (new, `[port, T3]`) | the `advance` loop that raft-rs writes out separately in three places, as one function: it closes `LReadAnswer` inside whichever group is open at the time (Tick or Recv both work) |
| `handle_read_ack` | closes `LReadRecvAck` right after `recv_ack`; calls `answer_reads` only if `has_quorum` is true |
| `step_leader_read_index` | `[port, T3]`: a single node also enqueues first with `add_request` (closing `LReadRequest`) and then goes through `settle_reads` (its own ack is a quorum); the old "a single node answers directly without enqueuing" is deleted. The external effect is the same: the same answer, with the queue empty afterwards |
| `settle_reads` (formerly `settle_reads_after_conf_change`; external_body + `requires false` → verified) | the leader's `recv_ack` for itself is a no-op (`reads_ok` gains a clause: the acks of every pending read include the leader itself, put there by `add_request`), so the view is unchanged and no ghost is recorded; it then checks `has_quorum` under the new configuration and, if true, calls `answer_reads` |
| `apply_pre` / `post_conf_change` | drop the precondition "the leader has no pending reads"; this clause of B35 is retired |

The new clause of `reads_ok` holds at each of three places: `add_request` (ack = {self}), `recv_ack` (acks only grow)
and `advance` (takes a suffix).

### 6.12 Spec simplification item 4: read probes ride on heartbeats (2026-09-25)

The spec side deletes the two messages `ReadProbe` / `ReadAck` and the two actions `LSendReadProbe` / `LReadAck`, and
adds a `read_ctx` field to `AppendEntries` / `AppendResponse` (end of the A8 paragraph in `../spec/raft-spec.md`). The
port changes only the ghost part; not one line of executable code changed:

| Site | Change |
|---|---|
| `msg_view` / `send_label` (`coupling.rs`) | the views of heartbeats and heartbeat responses carry `read_ctx`: `ctx_view(context)` when the context is non-empty, 0 otherwise; the `read_ctx` of every other append / response is 0 |
| `msg_view_count` / `msg_view_at` / `send_label_at` | component 1 of heartbeats and heartbeat responses is removed; with or without a context, they have only one component |
| `lemma_leader_send_action(_at)` | the heartbeat's `read_ctx` guard follows from an existing clause of `leader_send_ok`; the branch that used to close `LSendReadProbe` is deleted |
| `handle_heartbeat` | only one segment remains: the `LFollowerHeartbeat` response carries back `read_ctx`, followed by the wire push (`lemma_wire_ok_copy`); the old "record one segment per component, then `lemma_wire_ok_send2`" is deleted |
| `handle_read_ack` | the Recv group is opened on the response itself rather than on component 1; one extra fact is proved: context non-empty ⟹ `ctx_view` ≥ 1, i.e. the `read_ctx` that the `ReadRecvAck` label needs is nonzero |
| `step_leader_read_index` | likewise proves one extra fact, `ctx_view` ≥ 1, i.e. the `ctx != 0` newly added to `LReadRequest` |

B32 (read requests with an empty context are kept outside the gate) is still needed: the view of an empty context is 0,
and in the spec 0 means "no read attached".
In the original `implementation/Raft` ghost-log examples (`ghost_log_exp.rs` / `ghost_log_support.rs`), the appends and
responses gain `read_ctx: 0`.

### 6.13 A9-1: a node's own removal, third cut (2026-09-27)

The gate no longer requires every node to be a voter of its configuration; a follower that applies its own removal is
inside the gate, a leader that does so stays outside it as a host contract (B35, narrowed). The spec needed no change:
`LApplyConfChange` already applies at every role, and the election and commit quorums count only members of the
configuration (a removed node can neither campaign, `timeout_ok`, nor be counted). What changed is the port's
invariant and two preconditions; the executable code is untouched.

| Site | Change |
|---|---|
| `gate_base` (`coupling.rs`) | `voters ∋ id` replaced by `voters ≠ ∅` (raft-rs refuses to remove the last voter) and `universe ∋ id` (the node is in the initial configuration; what the read queue's own-ack clause needs) |
| `Raft::wf` | "a non-follower is promotable" narrowed to "a (pre-)candidate is promotable"; a leader need not be |
| `gate_role` | new clause: a leader is promotable, i.e. a voter of its configuration (B35) |
| `apply_pre` | the clause "the removed node is not this node" narrowed to "... not this node while it is leader" |
| `post_conf_change` | new requires: a non-follower is still a voter after the change (a leader by `apply_pre`, a (pre-)candidate because it applies nothing: `gate_role`'s scan clause contradicts a committed entry waiting) |
| `apply_conf_change` | proof of the two facts above at the call; `voters ≠ ∅` after a removal from "not the last voter" |
| `lemma_my_id_in_config` / `lemma_timeout_ok` | now take "this node is a voter" as a premise (from `promotable` at the campaign) |
| `maybe_commit`, `on_persist_entries` | the two `unwrap()`s of the leader's own progress: proved from `gate_role`'s new clause |
| `wf` / `inv_mid` / `inv` | split into `*_sans_promotable` plus `promotable_ok` (a promotable node has a progress of its own): inside `apply_conf_change`, between the table's update and `post_conf_change`, a removed follower is still marked promotable, so `post_conf_change` requires `inv_sans_promotable` and re-establishes `inv` once it sets the flag |

**What the verifier flagged.** With the gate relaxed and before `gate_role`'s new clause, exactly the two `unwrap()`s
above failed their preconditions (`raft.rs` `maybe_commit` and `on_persist_entries`), plus the two proofs that follow
from them (`apply_conf_change`'s match-view lemma for a leader's own removal; the read request's own-ack clause, cured
by `universe ∋ id`). The precondition that discharges them lands on `RawNode::apply_conf_change_v2`: findings.md 5
(already witnessed by the harness) and 6 (witnessed 2026-09-27, `witness_a9.rs`). The candidate "non-voter receiving
`MsgHup`" became reachable end to end (a removed follower asked to `campaign()`): Finding 7, witnessed the same day;
the port already refused such a `MsgHup` in `valid_incoming` (now gate row B36).

The differential harness needed no change: it already skips proposing and applying the current leader's own removal
(both builds alike) and lets followers apply theirs (cfg 5).
Verification: 2,129 items on pinned 0.2026.08.02 and rolling 0.2026.09.21, 0 auto-trigger notes; regeneration unchanged;
differential tests 112/112; diff-2 lint 0 (the lint now reads a removed `&&&` / `|||` clause as ghost: no executable Rust
starts that way); `witness_a9.rs` 2/2 on upstream.

### 6.14 A9-2: joint consensus, first cut: entering and leaving, the automatic leave (2026-09-27)

raft-rs's joint paths enter the verified region: `Changer::enter_joint` / `leave_joint` (through their trusted
contracts, like `simple` in §6.8), the two-halves quorum of `JointConfig`, and the automatic leave a leader
proposes in `commit_apply`. Learners stay outside the gate (the next cut). The spec side is `spec/raft-spec.md`
§8 (done the same day); what follows is the port.

| Site | Change |
|---|---|
| `alpha.rs` | the gated change shapes: `simple_shape` (as before), `leave_shape` (the Auto transition, no changes: `ConfChangeV2::leave_joint`), `enter_shape` (any other transition, or several changes, of at least one voter change of a non-zero node: `enter_joint()` is Some). A transition with no changes at all is outside the gate: raft-rs admits it as a leave while joint and then refuses to apply it. `gated_cc_view` reads a leave as `LeaveJoint` and a joint entry as `EnterJoint { adds, removes }`, where a node's last single in the batch decides (`last_change`, `adds_of`, `removes_of`; raft-rs's `apply` runs the singles in order) |
| `coupling.rs`: views and gate | `all_voters = incoming ∪ outgoing` (the spec's `voters_of`); `gate_base` drops "the outgoing half is empty" and "`!auto_leave`" for "a progress exactly for the voters of both halves", "`auto_leave` only in a joint configuration" (the changer sets it on entering and clears it on leaving; what makes the automatic leave legal) and "stable while no entry is applied" |
| `coupling.rs`: quorums | one lemma per half: `lemma_majority_of_view` (a majority of a half on the view is a majority of its index view: ranks are injective), `lemma_quorum_spec_view` (the tracker's two-halves test is the spec's `quorum_ok`), `lemma_replicators_majority_of` + `lemma_commit_quorum` (the two commit witnesses of `maximal_committed_index` give `commit_quorum_ok`), `lemma_votes_view_quorum` (a Won tally is `election_quorum_ok`), `lemma_quorum_on_view` (reads) |
| `quorum/joint.rs`, `tracker.rs` | `vote_result` / `has_quorum` / `tally_votes` say exactly "both halves won" (`joint_won_spec`, `quorum_spec`); `committed_index` / `maximal_committed_index` give a witness per non-empty half (`committed_witness`). `last_map_change` and `changes_shape` describe what a change log leaves in the progress map (a node's last change decides: a fresh entry, none, or as before), proved of `apply_conf` by `lemma_applied_changes_shape` |
| `confchange/changer.rs` | `enter_joint_gated` / `leave_joint_gated` get contracts (trusted, ledger T3 as `simple_gated`): accepted exactly when the spec's `change_applies` holds (stable and non-empty after, resp. joint); the configuration after, and the change log's shape (entering: only nodes without a progress, an Add for each fresh voter; leaving: a Remove for each node of the outgoing half not in the incoming one). `simple_gated` is now exact too: accepted iff stable and not the last voter |
| `apply_conf_change` | three cases, one proof: the view follows `config_after` / `outgoing_after` (`lemma_idx_view_difference` / `_union` / `_disjoint`), the progress table follows `changes_shape`, the leader's match view only shrinks (`lemma_match_view_shrunk_by_changes`, replacing the per-case lemmas). **A refused entry is the spec's no-op apply**: the `?` on the changer's answer becomes a match ([port, T3]) that records the entry as applied (`conf_index := i`, the configuration untouched) and returns raft-rs's error; the ensures says `Ok ⟺ change_applies`. Whether the changer accepts is therefore not a host promise (`apply_pre` no longer asks "not the last voter") |
| `apply_pre` (B35) | a leader does not apply its own single removal (as before) nor a leave of a joint configuration it is not in the incoming half of (the same abort: raft-rs keeps it leader without a progress); on entering joint a leader is always a voter of the outgoing half |
| `check_conf_change_proposals` | its ensures now says exactly when raft-rs admits a configuration entry: no change pending and legal against the applied configuration (`change_legal`: a leave only while joint, anything else only while stable); `append_entry` requires that legality for a configuration entry and closes `LProposeConfChange` with it |
| `commit_apply_internal` | the automatic leave is live: the empty `EntryConfChangeV2` decodes to a leave (`axiom_spec_cc_v2_empty`, [port, T7]: protobuf's empty payload is the default message), legal because `auto_leave` is only set in a joint configuration, with every configuration entry applied (`applied >= pending_conf_index`); `pending_conf_index` is set to the entry's index before the append ([port, T3]; raft-rs sets it after, same value). The headroom it needs is a precondition of `advance` / `advance_apply*` (B37) |
| `step_pre`, `conf_proposal_shape_ok` | a proposal may carry any gated shape (`gated_conf_payload`; B34's shape check at the boundary decides the three shapes); a read may be forwarded by a voter of either half |
| `RawNode` | `advance` / `advance_checked` drop `!auto_leave` for the headroom clause; `apply_conf_change_v2` ensures `Ok ⟺ change_applies`; `new_gated` still starts from a stable configuration |
| `poll`, `hup`, `reset`, `Raft::new` | `all_voters` where "this node is a voter" or "the progress table is the voters" was meant |
| `util.rs` `Union::iter` | the materialised union ([port, T3]) now follows `std`'s `HashSet::union` order: the larger set first, then the rest of the smaller one. In a stable configuration the two orders agree; in a joint one the outgoing half is the larger set and the original broadcasts its vote requests in that order. Found by the differential harness (cfg 7's first divergence: two `MsgRequestVote`s swapped) |
| `eraftpb.rs` codec | the port-owned fixed-layout codec reads an empty payload as the default message, as protobuf does (no field set): the automatic leave is an `EntryConfChangeV2` with no data, which the host hands back to `apply_conf_change` decoded. Found by the differential harness (the port build panicked on `merge_from_bytes` of that entry); what `axiom_spec_cc_v2_empty` states for the verified region |

**Differential test cfg 7**: two voter changes of the initial ids in one entry under a random transition (Auto and
Implicit leave automatically, Explicit waits), or an explicit leave proposed at a node that sees a joint
configuration; both builds skip applying a leave at a leader that is not in the incoming half (B35's leave clause,
like the single self-removal of cfg 5). Refused entries (a simple change while joint, a leave while stable, no
voters left) run the error path in both builds. The state dump prints the outgoing half while joint.

**What the harness flagged.** Two things the verifier could not see, both about the trusted edges: the port's
fixed-layout codec refused the empty payload of the automatic leave (protobuf reads it as the default message), and
the materialised union iterated the two halves in a fixed order where `std` puts the larger set first, which swaps
the vote requests of a candidate in a joint configuration. Both fixed the same day (rows above).
Verification: 2,156 items on pinned 0.2026.08.02 and rolling 0.2026.09.27, 0 auto-trigger notes; regeneration
unchanged (no spec change); differential tests 128/128 (cfg 7 added, 8 seeds × 2 cluster sizes); diff-2 lint 0;
transpiler tests, clippy, fmt and the model-check drift job green.

### 6.15 A9-2: learners, second cut (2026-09-28)

Learners enter the verified region, which completes A9: every kind of membership change raft-rs offers
(single voter changes, joint entries, leaves, learner additions, promotions and demotions) is inside the gate.
The spec needed no change: a learner takes part in no quorum, so the spec has no learner state; the port reads
`AddLearnerNode` as a removal from the voters (a demotion; adding a fresh learner changes nothing on the spec
side) and, inside a joint batch, as a member of `removes`. A learner's progress is a server's like any other
(the spec's `match_index` may record it; commits count voters only).

| Site | Change |
|---|---|
| `alpha.rs` | `simple_shape` admits any single change of a non-zero node (`AddLearnerNode` included); `gated_singles` replaces `voter_singles`; `removes_of` counts a node whose last change is `AddLearnerNode`; `learners_of` (the nodes a batch makes learners) for the port's own bookkeeping |
| `tracker.rs` | `tracked_ids = incoming ∪ outgoing ∪ learners`; `conf_shape_ok`: raft-rs's `check_invariants` as state (a progress exactly for the tracked nodes; learners are no voters; a staged learner (`learners_next`) is a voter of the outgoing half only, and not yet a learner; a stable configuration stages nothing and leaves nothing automatically) |
| `gate_base` | the three shape clauses of §6.14 become `conf_shape_ok` plus "learners and the progress table's keys lie in the universe" |
| `promotable_ok` (`Raft::wf`) | a promotable node is a voter of either half, not just a node with a progress (with learners inside, a progress alone no longer says "voter"); `post_conf_change` sets it from `voters.contains`, so nothing else changes |
| `confchange/changer.rs` | the three contracts carry learners: `simple` (an AddNode makes a voter, out of the learners; a RemoveNode drops the node from both; an AddLearnerNode of a non-learner demotes or adds it, of a learner changes nothing); `enter_joint` (the learners after are the old ones less those promoted or removed plus the nodes demoted or added as learners that are not old voters; an old voter demoted is staged until the leave; a Remove in the change log is only of a node outside the old voters, and every old learner removed gets one); `leave_joint` (the staged learners become learners; the outgoing nodes that are neither incoming voters nor learners lose their progress) |
| `apply_conf_change` | the three cases re-proved with learners: the progress table after is exactly the tracked nodes, by a case split on each node's last change in the batch (`lemma_last_change_in`), and the shape (`conf_shape_ok`) holds after each kind of change; the leader's match view still only shrinks |
| `apply_pre` (B35) | a leader does not apply its own demotion either (raft-rs keeps a demoted leader in office, `post_conf_change`'s "removed or demoted" branch, and `gate_role` wants a leader to be a voter) |
| `conf_proposal_shape_ok`, `step_pre` | the boundary admits learner changes; a read may be forwarded by any tracked node (a learner forwards reads like a follower; B32 narrowed to "a server") |
| `RawNode::new_gated` | still starts from voters only (learners come by changes) |

**Differential test cfg 8**: learner changes of the initial ids (a fresh learner, a demotion, a promotion, a
removal of a learner) as simple v1 / v2 changes, or two such changes in a joint entry under a random transition,
or a leave; a leader's own demotion is skipped at apply in both builds, like its removal. The apply line and the
state dump print the learners and the staged learners.

**What the verifier flagged.** With learners tracked, "a node with a progress" no longer meant "a voter": the
boundary's read-forwarder check (`progress ∋ from`) stopped implying the spec's premise until the premise was
narrowed to what the spec asks (a server: B32), and `promotable_ok` had to say "a voter" itself, since the
campaign guard (`timeout_ok`) reads it from `promotable` alone.
Verification: 2,157 items on pinned 0.2026.08.02 and rolling 0.2026.09.27, 0 auto-trigger notes; regeneration
unchanged; differential tests 144/144 (cfg 8 added); diff-2 lint 0; transpiler tests, clippy, fmt and the
model-check drift job green.

### 6.16 A10-2: snapshots and log compaction, the port (2026-09-28)

Compaction and snapshots enter the verified region. The spec's log stays one complete sequence (§9 of the
spec); the port makes the log view total and reads a snapshot as the committed prefix it stands for.

| Site | Change |
|---|---|
| `storage.rs` | As built at A10-2: a ghost `MemStorageCore.hist` held the entry at every position `1..=last_index` across `compact`, and `compact` / `apply_snapshot` / `snapshot` were trusted with contracts. **Neither is the case any more.** The ghost `hist` is gone since A14 H3 (§6.21): `spec_entry_*` answer only for the stored window (the term also at the snapshot position), and a compacted position is read from the replay of the node's ghost log. The three bodies are verified since 2026-10-17 (A16). `spec_snapshot_index` (the store's snapshot; `term` answers there and nowhere else below the window) and `spec_conf_state` are as introduced here. Since A23 `compact` also ensures `MemStorageCore::compacted` (its postcondition as one predicate), which `compact.rs` reads on the interface as `store_compacted` |
| `eraftpb.rs` | `Snapshot.prefix` (ghost; hand-written `Debug` / `PartialEq`, since `Ghost` derives neither), `prefix_ok`, `set_metadata_index`, `ConfState::same_as`, `conf_state_eq` with a contract |
| `log_unstable.rs` | a pending snapshot carries `prefix_ok`; `maybe_term` answers for the pending snapshot's position |
| `raft_log.rs` | `uncompacted` removed. `spec_term_at` / `spec_data_at` / `spec_type_at` read a pending snapshot's prefix below the window; `dummy_term_known` / `term_known` / `term_answered` / `match_exact` say which positions the code can look up (`term`, `match_term`, `find_conflict`, `find_conflict_by_term`, `maybe_append`, `maybe_commit`, `commit_info`, `last_term` re-contracted on them); `wf` keeps the dummy position known when nothing above it is committed; `stable_snap` takes the host's snapshot contract (`persisted_snapshot_matches`) and keeps the log view; `restore` functional (the log becomes the prefix); `snapshot` (the pending one, or the store's) verified; `spec_apply_upper`; every contract exposes the window's start and the persisted position where a write moves them |
| `coupling.rs` | `gate_base`: no `uncompacted`; `conf_applied_floor` (every configuration entry up to the applied cursor or a pending snapshot's end is applied); the candidate's election guard from `conf_g` (the spec's `committed_confs_applied`); `persisted < offset`; `store_hs_core_ok` (B42); a pending snapshot is `snapshot_ok` (B40); progress in the `Snapshot` state allowed (`pending_snapshot` at most the log's end). `msg_view` / `send_label` / `lemma_leader_send_action` for `MsgSnapshot` (`LSendSnapshot`); `install_reply_view`; `snapshot_ok` (wire / ghost halves), `conf_state_matches`, `cs_shape_ok`; `snap_kept` (what a step leaves of a pending snapshot, on every dispatcher's contract) |
| `raft.rs`, leader side | `prepare_send_snapshot` verified (`snapshot_payload_ok`); `maybe_send_append` sends an append or a snapshot (`snapshot_send_ok`), a failed read means the follower's next position was compacted away; `handle_snapshot_status` verified (progress-only); `on_persist_snap` against the invariant; `store_hs_core_ok` in `send_pre` |
| `raft.rs`, follower side | `handle_snapshot` and `restore` verified: the three outcomes of `LInstallSnapshot` closed inside `restore` with the reply recorded, the wire reply its copy (`lemma_wire_ok_copy`); `confchange::restore` through `restore_gated` (a trusted exact contract, as the Changer's); a candidate steps aside first (as for an append); `hup`'s scan from the floor (B39); the reject scan's abort discharged by B38 |
| `raw_node.rs` | a Ready may carry a snapshot: `persist_records_ok` / `persist_storage_ok` (the store applied it, with the prefix the Ready carried; the hard state is the host's, B42) and `persist_records_check`; `commit_ready` stabilizes the snapshot then the entries; `on_persist_ready` / `advance*` take `snap_records_ok` (B43, `advance_checked` decides it); `ready`'s two snapshot assertions discharged (`wf`: the apply cursor never runs past a pending snapshot; B44); `report_snapshot` inside; `config_in_gate`: `max_apply_unpersisted_log_limit == 0` (B44) |
| `tracker.rs`, `quorum/*.rs`, `confchange/restore.rs` | `clear` (trusted contract), `to_conf_state` and `raw_slice` with contracts, `restore_gated` |

**Two spec changes came out of the port** (`spec/raft-spec.md` §9.2): a follower may decline any snapshot
(raft-rs ignores one whose configuration does not contain it: outcome (i) is no longer tied to "below the
commit index"), and the install reply's `success` is `commit_index' > 0` (raft-rs replies with its commit
index, and the wire reads an index 0 as no match). The A10-1 proof was re-verified under both.

**Differential test cfg 9**: a node's store is compacted up to its applied index at random (raft-rs's
`compact` contract), and the partitions of every configuration then make followers fall behind a
compacted leader, which sends snapshots; the trace records the compaction, the snapshot a Ready carries and
the snapshot messages. The host applies a Ready's snapshot before its entries (raft-rs's order).

**What the verifier flagged.** Three sites turned into boundary rows, one into a finding: the reject scan
walks into compacted positions (B38: a correct leader's prev carries a term at least the committed entry's,
which the boundary decides), a campaign scans the log from an applied cursor that a persisted, unapplied
snapshot has compacted away (B39, Finding 8, witnessed upstream), a snapshot's position, term and
configuration (B40), and the two `ready` assertions on a pending snapshot (the apply cursor and the
applied-unpersisted limit, B44). `MemStorage` answers `term(first_index − 1)` only when that position is its
snapshot's, although the `Storage` trait's documentation promises the term of the entry before
`first_index`; the port states what `MemStorage` does (`spec_snapshot_index`) and shows the code never needs
more (a compaction stops at the applied index, so the commit index stays inside the window; `RaftLog::wf`).
Verification: 2,184 items on pinned 0.2026.08.02 and rolling 0.2026.09.27, 0 auto-trigger
notes; regeneration unchanged; differential tests 160/160 (cfg 9 added); diff-2 lint 0; transpiler tests,
clippy, fmt and the model-check drift job green.

### 6.17 A11: crash and restart, the persistence boundary (2026-09-28)

Restart enters the verified region without a spec change: raft-rs's restart reads as the guard-free
`LStepAside` (the term, the vote, the log, the commit index and the applied configuration come back from
storage; the role, the votes, the progress and the reads are gone). What the port adds is the
persistence boundary: which certificate a crash leaves, and how the next incarnation continues it.

| Site | Change |
|---|---|
| `certs.rs` (new) | `Cert`: a certificate handed to the host with a Ready (the ghost log at `ready()`, its replayed state, the hard state that state persists as, the Ready's number). `cert_ok_of` (closed, refining, well-formed, routed, replays to its state, whose term / vote / commit are the hard state's); `certs_ok_of` (opaque): the durable certificate, then the pending ones, each a prefix of the next, the log above the last. One broadcast lemma keeps it across a push (`lemma_certs_push_auto`); explicit lemmas for a rollback (`settle`), an emission, the accept rewrite, and the host's steps (a Ready handed out, a Ready persisted, a new leader's sweep) |
| `rankidx.rs` (new; [A16] folded into `surface/views.rs` 2026-10-17) | `rank` / `unrank` / `idx_view` moved out of `coupling.rs` (which broadcasts the chain lemma: Verus refuses a definition cycle through a module-level broadcast); `coupling.rs` re-exports them |
| `ghost_log.rs` | `log_grows` and its lemmas, `dangling_opener`, the closed-prefix lemmas (`lemma_last_boundary_ge_close`, `lemma_closed_prefix_le_last_boundary`, `lemma_log_grows_drop_opener`) moved in from the coupling (generic) |
| `raft.rs` | `Raft::durable`, `Raft::pending` (ghost); `certs_ok` in every invariant bundle (`inv_core`, `inv_mid_sans_promotable`, `inv_but_wire`) and in `ghost_frame` / `same_ghost`; `Raft::new`'s trusted contract for a non-empty store (term, vote and commit from the hard state, the configuration from the stored `ConfState` as `restore_gated` says, `promotable`, `persisted`); `handle_append_entries` at `rlimit(200)` (from 120: the chain clause's one trigger) |
| `raw_node.rs` | `ready()` hands out a certificate (`pending.push`) and ensures every message it carries has its `Send`s in it (B45); a new leader's sweep drops the pending certificates with the records (the durable one stays); `on_persist_ready` moves the durable certificate to the last record popped (the ghost queue mirrors the records by number). `new_from_store`: the restart constructor (`config_in_gate_restart`, `restart_store_ok` decided in exec, `restart_cert_ok` the caller's), the ghost log `prev` followed by the step-aside segment (`restart_log`), `prev` its durable certificate |
| `storage.rs` | `initial_state` reports the stored `ConfState` (`spec_conf_state`) |
| `errors.rs` | `StoreInvalid`: a restart from a store the node cannot have persisted |
| `diff_common.rs`, the preludes | configuration 10: at random points a node is rebuilt from its store alone (the port through `new_from_store`, upstream through `RawNode::new`); messages in flight still reach it. 16/16 identical, 40–50 restarts per run |

Not done, by design: raft-rs's leader-side early send (a leader's `Ready.messages` sent before the Ready is
persisted) stays outside the gate (B45); with a persist-before-send host every message has a surviving
certificate, which is what the composition needs (`composition.md` §6). Apply-unpersisted (B44) stays at 0;
now that restarts are modeled it is the natural next probe.

### 6.18 A11-2: the restart path's body (2026-09-28)

`Raft::new` had been trusted since A2; A11 verified the restart constructor around it, so no abort on the
path from a store to a running node had been examined. Now the body is verified and the trusted part is the
struct literal's callees with contracts. The obstacle was that the marked mutators the body calls require
`inv`, which a node under construction cannot have (its ghost log is bound afterwards, by `new_gated` or
`new_from_store`); each call at construction time is replaced by the init-time shape it has there.

| Site | Change |
|---|---|
| `raft.rs` `Raft::new` | `external_body` dropped. The two `?`s as matches; the literal's `Default::default()`s as their values and the unit logger's `clone()` as `Logger::default()` (a derived impl has no contract); a stored `ConfState` of the wrong shape refused up front (`cs_shape_check`, `StoreInvalid`) so that `restore_gated`'s contract applies; the restore at the interim next index `last_index + 1` (raft-rs hands `last_index`, a 0 on an empty store that `Progress::wf` forbids; `reset_at_start` sets `last_index + 1` regardless and nothing reads it before); `!= HardState::default()` spelled on the fields. The contract's `max_apply_unpersisted_log_limit` clause corrected to 0 (the closing `become_follower` zeroes it; the configured value is a leader's), `promotable` to either half |
| `raft.rs` `post_conf_change_at_start` | the constructor's `post_conf_change`: the `ConfState` and `promotable` at a fresh follower (the follow-ups are a leader's); `wf`-level contract |
| `raft.rs` `reset_at_start` | the constructor's `become_follower(term, INVALID_ID)`: `reset` at the node's own term on a fresh node (every marked write a no-op, as `reset`'s contract says) then the follower's writes, as their exec statements with a `wf`-level contract |
| `raft.rs` `load_state` | a frame contract (term, vote and commit from the hard state, nothing else) |
| `coupling.rs` | `cs_shape_check` / `vec_has`: `cs_shape_ok` decided in exec |
| `tracker.rs`, `quorum/*.rs` | the constructors (`ProgressTracker::with_capacity`, the tracker's `Configuration::with_capacity`, `JointConfig::with_capacity`, `MajorityConfig::with_capacity`) promise the empty configuration and table `restore_gated` starts from; the capacity hint `voters + learners` saturates (raft-rs's latent overflow); two derived `Default` calls replaced by the capacity constructors |
| `raw_node.rs` | the configuration gates require `election_tick <= usize::MAX / 2` (`max_election_tick` doubles it: raft-rs's latent overflow) |

| `confchange/restore.rs` | `to_conf_change_single` and `restore` verified (the four `for` loops as index loops, the `?`s as matches through the gated wrappers, `&[i]` as a one-element vector, raft-proto's `new_conf_change_single` as the two-field literal); `restore_gated` is now a plain call with the same contract plus `cs_ids_nonzero` (what each Changer step requires). The proof: the two slices as sequences (`outgoing_singles`, `incoming_singles`), the last change of an id in a concatenation of homogeneous runs (`lemma_last_change_add`, `lemma_last_change_singles`, `lemma_incoming_facts`), a prefix-fold invariant over the voters and the learners for the stable case and over the outgoing voters for the joint case (`lemma_shape_prefix`, `lemma_one_add`), and `enter_joint_gated`'s set expressions evaluated on `incoming` (the voters, the outgoing half, the learners, the staged learners; no progress removed). What stays trusted on the path is the Changer's own arithmetic (`simple_gated`, `enter_joint_gated`) |
| `coupling.rs` | `cs_ids_nonzero` (no id 0), `vec_nonzero`, `lemma_cs_ids_nonzero_of_universe` (a snapshot's configuration names nodes of a universe without node 0: the install path's obligation) |

### 6.19 A12: apply-unpersisted inside the gate (2026-09-28)

`max_apply_unpersisted_log_limit` lets a leader hand committed entries to its state machine before it
has persisted them itself (`applied_index_upper_bound = min(committed, persisted + limit)`); raft-rs zeroes
it on demotion. B44 had kept it at 0 since A10 because one A10 proof rested on it: `ready()` asserts that
a Ready carrying a snapshot hands out no committed entries, proved from "every entry handed out is below
`persisted`, which is below a pending snapshot's end". The feature is now free at a running leader; the
proof rests on B48 instead; the window it opens at a restart stays outside as B49. The spec does not
change (`applied` is not spec state).

| Site | Change |
|---|---|
| `raw_node.rs` gates | `config_in_gate`, `config_in_gate_restart`: the `max_apply_unpersisted_log_limit == 0` clause dropped (B44 lifted) |
| `coupling.rs` `gate_base` | `limit == 0` replaced by `limit > 0 ⟹ leader with no pending snapshot` (B48); `applied <= committed` stays (a restart keeps it, B49) |
| `raft.rs` `set_max_apply_unpersisted_log_limit` | was `outside_gate`; now `requires inv, state == Leader, unstable.snapshot is None`, ensures `inv` and a frame (B48: the host's obligation, stated where the port cannot derive it) |
| `raw_node.rs` `ready()` | the two proofs that used B44 (an entry handed out lies below a pending snapshot's end; the snapshot assertion) now case-split: with a snapshot pending the limit is 0 by `gate_base`, so the A10 argument applies |

**What the verifier flagged, and the witnesses (the A5 order).** With the setter unrestricted (the probe
before B48), `ready()`'s snapshot assertion is the site: the port cannot show that a follower holding a
pending snapshot has a zero limit. Upstream witness `limit_at_a_follower_with_a_pending_snapshot_aborts_ready`
(`origbench/tests/witness_a12.rs`): a follower installs a snapshot at 5 (unpersisted), the host sets the
limit, the leader's next append (6, 7; commit 7) is accepted, and `ready()` aborts with "has snapshot but
also has committed entries since 5". Not a defect: raft-rs's `become_follower` zeroes the limit with the
comment that applying unpersisted entries at a follower is not supported; recorded in `findings.md`'s table
of flagged non-defects (an API-doc note on the setter). The restart probe (the plan's item: `restart_store_ok` admitting `applied > start_commit`, the exec check
dropped): the verifier rejects `new_from_store` at `gate_base`'s `applied <= committed`, the node's own
invariant, one step before the 2026-09-22 probe's site (`RawNode::wf`'s `commit_since_index <= committed`),
since `Raft::new` sets `applied = c.applied` past `committed` on purpose. The site is Finding 1's.

**Why the restart window is not modeled (B49).** The plan (roadmap §3) had `restart_store_ok` admit
`applied > start_commit` and the local invariants relax to raft-rs's shape. That does not close: the
configuration a host applied and stored under the feature can come from an entry past the persisted commit
index, so the restarted node's applied configuration index would sit past its commit index, a state the
spec does not have (`conf_index <= commit_index`) and that `LStepAside`, which keeps both, cannot enter;
and the local invariant "every configuration entry up to the applied cursor is applied" cannot survive an
append that truncates below an applied cursor ahead of the commit index (locally, the entries there are
whatever the leader sends; only the global safety argument says they agree). The exec check stays; a host
that wants such a restart catches the commit index up first (tikv's loop advances the apply cursor itself).
Finding 1 is what the plain `advance` loop does there, now reached end to end through the feature
(upstream witness `restart_after_applying_unpersisted_entries_aborts_first_advance`; the update under
Finding 1 in `findings.md`).

**Two trusted bodies closed on the way.** `handle_snapshot` (the reply around the verified `restore`) and
`handle_snapshot_status` (a progress-only update) had kept the `external_body` attribute since A2 although A10
gave them contracts and proof blocks; both now verify. The status handler's proof moved after the last use of
the progress borrow (Verus keeps a `&mut` borrow alive until then), and its early return (the peer is not in
the Snapshot state) got the same argument with nothing changed.

**Differential configuration 11.** The split API at every node (`advance_append_async`, the Ready written
to the store at once and reported persisted later through `on_persist_ready`, a follower's messages waiting
for that report, a leader's going out at once), a leader that reports late (sixteen Readies behind, so its
persisted position lags what the followers commit for it) and hands out entries up to 4 past it (the traces
show hand-outs up to the full 4 past the leader's durable end), and cfg 10's restarts from the durable copy of the store
(what the host reported), skipped alike on both builds when the applied index is ahead of the durable commit
index (B49). The first harness configuration in which persistence lags at all.

### 6.20 A13: the audit fixes, F1 and F4 (2026-09-30)

The 2026-09-30 audit (`audit-2026-09-30.md`) found two trusted contracts that promised more than the code does.

**F1: `enter_joint_gated`.** The contract said a node's last map change is `Add` exactly when it had no
progress before and its last change adds it. raft-rs's Changer runs the singles in order, so an old learner
that one entry removes and then adds again (`RemoveNode(2), AddNode(2)`) gets `Remove(2), Add(2)` and a fresh
progress. The corrected clause: `Add` exactly when the node is no old voter, its last change adds it, and it
had no progress **or the entry removes it somewhere** (`removed_in`, `alpha.rs`). The roadmap's first step
also had a boundary row refusing repeated ids. It is not needed, and it would be wrong: `confchange::restore`
itself hands the Changer repeated ids (`RemoveNode(o), AddNode(o)` for an outgoing voter that stays), and
nothing in the proof needs an old learner's progress to survive. One proof step in `apply_conf_change` had
used the wrong clause (an old learner whose last change adds it has no map change). It now needs only "no
`Remove`": kept or fresh, the node is tracked.

**F4: `RawNode::new`.** It was `external_body` and promised `RawNode::wf()`, which includes the gate, the
coupling and the certificates. It establishes none of them (the audit's witness builds a node with
`batch_append = true`). `external_body` is dropped: the body verifies as it stands, with `Raft::new`'s
preconditions (plus `config.id != 0`, the body's `assert_ne!`). It now promises only `Raft::wf()`, the id,
and an empty record queue. The certificate's constructors stay `new_gated` and `new_from_store`.

**Conformance test** (`scripts/bench/raftrs/conformance/run.sh`, roadmap A13 item 5). It runs the real
Changer and checks the three gated contracts (`simple_gated`, `enter_joint_gated`, `leave_joint_gated`)
clause by clause in plain Rust. The inputs are every configuration reachable from the stable ones over nodes
1..=3 (node 4 starts unknown) within three accepted changes, and from each one every simple change, every
entry of up to three singles (repeated ids included) with both `auto_leave` values, and the leave. It also
checks `conf_shape_ok` on every configuration reached. Result: 1,383 configurations, 5,231,889 calls, 0
violations. With the old `Add` clause put back, it reports 9,456 violations, the first being the audit's
counterexample.

| Site | Change |
|---|---|
| `alpha.rs` | `removed_in(ccs, id)`: the entry removes the node at some position |
| `confchange/changer.rs` | `enter_joint_gated`: the `Add` clause corrected (above); the doc comment says why |
| `raft.rs` `apply_conf_change` | an old learner whose last change adds it: "no `Remove`" instead of "no map change" |
| `raw_node.rs` `RawNode::new` | `external_body` dropped; requires as `Raft::new` plus `config.id != 0`; ensures `Raft::wf()`, the id, no records |

**F2: the read outputs** (2026-09-30). Before, nothing tied a `ReadState` to the spec: the audit's mutation
(a local read's index set to 0) still verified. Now every invariant bundle carries `read_outs_ok`: each
`ReadState` waiting for the next `Ready` is witnessed in the ghost log (`outputs.rs`), in one of two ways.

- **A local read** is witnessed by the segment that answered it: the read was pending with this read index and
  no origin when the segment opened, and its context is served now (`local_read_at`).
- **A follower's read** is witnessed by the receipt of the leader's `ReadIndexResp` carrying this context and
  index (`taken_read`).

A receipt used to be rolled back when the follower did not adopt the answer's position. So the atomic spec
gains `LTakeReadAnswer`: a read answer is taken, with no state change and nothing sent. `settle` now closes a
dangling read-answer opener with it instead of dropping it. The safety proof needed only empty arms for the
new step kind.

`ready()` promises that the outputs it hands out are witnessed in the Ready's certificate log
(`read_outs_ok_of(rd.spec_read_states(), pending.last().log)`). The host's part, serving a read only once
applied reaches its index, is `coupling.md` §7.4 item 12.

Acceptance: `scripts/bench/raftrs/conformance/read_mutation.sh` applies the audit's patch to a copy and
passes only if `handle_ready_read_index` fails with "postcondition not satisfied".

**The link to the composition** (later the same day). The witness was restated so that the composition can
consume it: both forms name a *segment* of the node's log (`read_out_at(log, k0, ctx, index)`), which is a
fact about a prefix and so survives any growth of the log. A local read's segment is the closed one whose
start state is a leader holding the read with this index and whose end state serves the context; the answer
loop (`answer_reads`) carries `inv_mid_no_outs` while it pushes outputs and establishes the witnesses at its
close. A received answer's segment is the one whose trigger is that receipt; the port knows it at the push,
and a `Close` turns the open segment's witness into a closed one (`lemma_taken_read_seg_push`; an opener is
pushed only onto a closed log, W1, where no open witness exists). `compose_bridge.rs` then proves
`theorem_read_output`: under `theorem_compose`'s hypotheses, once the schedule has run the witness's segment,
the distributed state records a ready read with this context and index, and `ReadyReadsOk` gives
`snap <= index` (`ReadsLinearizable`). The local case goes through `ready_of` (the segment served a context a
leader held; `ReadsWellFormed` makes the context unique in the queue); the received case through `causal`
and `ReadRespsOk`. The received case needs the receiving segment to be a receive in the composition's
sense (its label not spontaneous). That is now W2 of the ghost log's `wf` (2026-10-01): every spontaneous
arm of `label_compatible` refuses a read answer's receipt as its trigger (`read_answer_trigger`), so
`lemma_read_answer_not_spontaneous` derives the fact from `node_cert`, and the theorem has no hypothesis
beyond `theorem_compose`'s. On the port's side only three functions needed the fact as a precondition
(`no_read_answer_trigger`: `become_leader`, `share_commit_seg`, and `poll` when it runs as a candidate,
whose callers hold a Tick or a vote response); every other spontaneous close had its trigger in scope. One
subtlety surfaced on the way: a group that pushes no opener (a pre-vote grant carries nothing the model
sees) closes under the *previous* group's trigger, so a spontaneous close there would need that trigger
to be no read answer, which the port cannot know; it is harmless because a pre-candidate's tally records
nothing (`poll` promises its log unchanged), hence the condition on the candidate state. rlimit:
`step_follower` 20, `poll` 60 → 120, `reset` 120 → 240 (a near miss perturbed by the larger
`label_compatible`; `reset` closes nothing itself).

| Site | Change |
|---|---|
| `outputs.rs` | `local_read_seg`, `taken_read_seg` (trigger form), `seg_upto`, `read_answer_msg`; `lemma_boundaries_prefix` / `_increasing`, `lemma_group_trigger_prefix`, the push lemma (an opener only onto a closed log), the growth lemma (under W1), `lemma_local_out_closed`, `lemma_read_outs_extend` |
| `coupling.rs` | `inv_mid_no_outs`, `lemma_inv_mid_split`; the two rewrites pass W1 to the growth lemma |
| `raft.rs` `answer_reads` | the loop carries `inv_mid_no_outs` and the outputs' `(ctx, index)` against `popped`; the close witnesses them |
| `ghost_log_compose.rs` | `lemma_count_scheduled`, `lemma_ds_step_ready_reads`, `lemma_ready_reads_monotone` |
| `compose_bridge.rs` | `theorem_read_output` and its four helpers |
| `raft.rs` `reset` | rlimit 60 → 120: the push lemma's precondition (an opener only onto a closed log) is one case split per ghost push, and `reset` pushes many; a split of `reset` would be a diff-2 change (→ 240 with W2, below) |
| `ghost_log.rs`, `ghost_log_compose.rs` | W2 (2026-10-01): `read_answer_trigger`; the twelve spontaneous arms of `label_compatible` refuse it; `lemma_read_answer_not_spontaneous` |
| `raft.rs` | `no_read_answer_trigger` preconditions on `become_leader`, `share_commit_seg`, `poll` (as a candidate); the callers' trigger facts in `campaign_kind` and `step_candidate` |

**The Changer fold, stage A** (2026-10-01). The pieces around the fold enter the verified region:
`IncrChangeMap::contains` (the `rfind` as a backward index loop; its result is `tracked_of`: the last map change
of the id decides, else the base map), `check_invariants` (the four `for`s as index loops over `raw_slice` /
`set_to_vec`; it decides `cfg_invariants_of`, raft-rs's four conditions), the configuration copy
(`clone_cfg`, field-wise through `clone_id_set`) and `check_and_copy`. The error texts are built by a coded
`external_body` helper, since `format!` lies outside what Verus compiles; the texts are the originals. What
stays trusted after stage A: `apply` with its three per-single steps and the three entry points, behind the
gated wrappers' contracts. Stage B verifies them: a prefix-fold invariant over the singles (the shape of
`restore.rs`'s proof), after which the wrappers become plain calls.

| Site | Change |
|---|---|
| `confchange/changer.rs` | `tracked_of`, `cfg_invariants_of`, `lemma_last_map_change_at` / `_absent`; verified `contains`, `check_invariants`, `clone_cfg`, `Changer::new`, `check_and_copy`; `cc_error` |
| `quorum/majority.rs` | `MajorityConfig::new` with its contract; `contains_id` on the view |
| `tracker.rs` | `progress()` with its contract |

**The Changer fold, stage B** (2026-10-01). The fold and the three entry points are verified; the gated
wrappers are plain calls with their contracts unchanged, so `restore.rs` and `raft.rs` are untouched. The
change arithmetic and the fold are no longer trusted; what stays trusted on this path is two wrappers,
`cc_error` (an error string by code, no protocol meaning) and `MajorityConfig::extend_from` (a container
operation with a set-union contract, kept for raft-rs's iteration order; see below), the class of §7.6's
low-level wrappers.

- **The fold.** `apply` runs the singles in order through the verified per-single steps (`make_voter`,
  `make_learner`, `remove`, `init_progress`, each with a contract on the views). Its invariant, `fold_ok`:
  after a prefix `p`, the incoming half is the start's less `removes_of(p)` plus `adds_of(p)`, the learners
  are the start's whose last change in `p` is neither an add nor a remove plus the nodes `p` last made
  learners outside the outgoing half, the staged learners are those inside it; and, per node, the change
  log is the run of a two-state automaton over `p` (`id_log`: the first add of an untracked node records
  an `Add`, a remove of a tracked node outside the outgoing half records a `Remove`, nothing else records
  anything). Three step lemmas (one per kind) and the push lemmas for the set formulas carry the invariant;
  `lemma_id_log_facts` turns the automaton into the wrappers' clauses (`Add` exactly when the node's last
  change adds it and it was untracked or removed earlier in the batch, which is F1's corrected clause).
- **The entry points.** `enter_joint` copies the incoming half into the outgoing one and folds;
  `leave_joint` merges the staged learners, records a `Remove` for every outgoing voter that is neither a
  voter nor a learner now, and clears the half; `simple` folds one single and runs raft-rs's "more than one
  voter changed" check, implemented as a witness-counting `sym_diff_gt1` (a `true` comes with two distinct
  ids in the symmetric difference; under the gate the difference is within one id, so the check passes).
  Each proves `check_invariants` succeeds after it (`lemma_fold_disjoint`, `lemma_shape_invariants`).
- **Sequence form.** `apply` also states, for a batch of one single, the change log as a sequence
  (`one_change`), since `raft.rs` and `restore.rs` consume `simple_gated`'s exact sequence.
- **Rewrites (T3).** The `for`s as index loops; `extend` / `drain` / `clear` as set copies and a fresh
  set; `rfind` as a backward loop; `symmetric_difference(..).count()` as two counts; the error texts by
  code; `simple` takes `&self` (raft-rs's `&mut self` mutates nothing). Verus does not model `DerefMut`,
  so `MajorityConfig` gains `insert_id` / `remove_id` / `contains_id` on the view. One message changed: raft-rs's
  "configuration is not joint: {cfg:?}" is unreachable (a joint configuration has a non-empty outgoing
  half) and the port's text drops the configuration.
- **One lesson from the differential test.** A first version copied the incoming half into the outgoing one
  (`clone`) where raft-rs *extends* the empty half; one scenario (3 nodes, configuration 7, seed 4) then
  swapped two `MsgRequestVote` sends: hashbrown's `extend` reserves before inserting, a clone keeps the
  source's table, and the table's layout is the iteration order the broadcasts follow. The port keeps
  raft-rs's call through `MajorityConfig::extend_from`, a trusted container wrapper with a view contract (the
  class of `clone_id_set` and `set_to_vec`, §7.6). Behaviour that the proof does not see can still decide
  fidelity.

| Site | Change |
|---|---|
| `confchange/changer.rs` | `id_log`, `fold_ok`, `one_change`, the push and step lemmas, `lemma_fold_disjoint`, `lemma_shape_invariants`; verified `apply`, the four steps, `enter_joint`, `leave_joint`, `simple`, `sym_diff_gt1` / `count_not_in`; the gated wrappers as plain calls |
| `quorum/majority.rs` | `insert_id`, `remove_id`; `extend_from` (trusted, a container wrapper) |
| `quorum/joint.rs` | `incoming_is_empty` |

| Site | Change |
|---|---|
| `protocol/Raft/read_index.rs`, `raft_refinement.rs`, `ghost_log.rs`, `ghost_log_compose.rs`, `refinement_proof/*` | `LTakeReadAnswer`: the action, its `LNextAtomic` disjunct, the `ReadIndexResp` dispatch, `StepKind::TakeReadAnswer`, the label `TakeReadAnswer` bound to a received `ReadIndexResp`; empty arms in the induction |
| `outputs.rs` (new, port-owned) | `ctx_view` (moved from `coupling.rs`: the broadcast lemma needs it outside the module that broadcasts it), `read_outs_ok_of` (opaque), the push, growth, drop-opener and witness lemmas |
| `coupling.rs` | `read_outs_ok` in `inv_core`, `inv_mid_sans_promotable` and `inv_but_wire`; `settle` closes a read-answer opener; the emit / accept rewrites carry the witnesses (`lemma_read_outs_grow`); `load_config` starts with none |
| `raft.rs` | `handle_ready_read_index` ensures the pushed `ReadState` is `(index, the request's context)`; the answer loop and the follower's `MsgReadIndexResp` arm establish the witness; `Raft::new` ensures no read outputs |
| `raw_node.rs` | `ready()`'s new postcondition; `Ready::default`, `read_states`, `take_read_states` with contracts; `new_from_store` starts with none |

**F3: the LightReady's certificate** (2026-09-30). `advance_append` persists a Ready and then runs
`on_persist_entries`, which can commit and broadcast. The LightReady hands out those messages and the new commit
index, but no certificate covered them: in the audit's witness the LightReady carries commit 2 against a
certificate with commit 1. We took the audit's option (a).

- **The certificate.** `advance_append` pushes a certificate for the LightReady: the log, the state and the hard
  state with the new commit index, under the persisted Ready's number. `advance`, `advance_append` and
  `advance_checked` promise `light_certified`: the LightReady's messages are recorded in that certificate, and
  its hard state is `prev_hs`.
- **The host's side.** The host stores the LightReady's commit index before sending its messages. This is
  this proof's contract (B45 extended; raft-rs's `LightReady` says the commit index need not be stored, so
  the requirement is ours), `coupling.md` §7.4 item 11. The runnable host did not store it at all and now
  does (`host_common.rs`; `host.sh 5 10` passes).
- **Retiring certificates.** `on_persist_ready` now retires every pending certificate numbered up to the
  reported one (`pop_upto`), so a Ready's and its LightReady's retire together.
- **Framing.** The apply path (`append_entry`, `commit_apply`, `advance_apply_to`) now states that it leaves the
  certificates alone.
- **rlimit.** `ready()` needs rlimit 20 (the F2 and F3 clauses).

Differential configuration 11 sends a leader's messages before persisting, which is outside B45. It is now
labelled a fidelity test only.

**The bridge to `restart_cert_ok`** (later the same day). `new_from_store` takes the certificate it resumes
from as a ghost precondition. `RawNode::lemma_restart_cert_of_store` now states what discharges it, in storage
terms: a certificate the node handed out (`cert_ok_of` for the cluster and this id), a store that passes
`restart_store_ok` and holds the certificate's hard state and log, a stored `ConfState` that is the
certificate's applied configuration (the initial one when no change was applied), and an applied index that
does not run past a configuration entry the certificate has not applied. Everything else `restart_cert_ok`
asks for follows from the certificate; the one step is the zero hard state, whose store starts at 1. The
hypotheses are B46 and B47 restated, so a host that keeps the durable certificate (ghost) beside its store
proves the precondition instead of assuming it. A host written in Verus that does so, with the certificate
carried across `on_persist_ready`, is the remaining step. The runnable host (`host_common.rs`, erased Rust)
never restarts; the differential harness's port side restarts through `new_from_store` with both ghost
arguments from `Ghost::assume_new()` (`vbench.rs`), so there the precondition is assumed, not discharged.

| Site | Change |
|---|---|
| `certs.rs` | `pop_upto`, `lemma_certs_pop_upto` |
| `raw_node.rs` | `advance_append` pushes the LightReady's certificate; `light_certified`; `advance` / `advance_checked` / `advance_append` ensure it; `on_persist_ready` retires with `pop_upto`; `commit_apply` / `advance_apply_to` frame the certificates; `ready()` at rlimit 20 |
| `raft.rs` | `append_entry`, `commit_apply`, `commit_apply_internal` frame `durable` / `pending` |
| `scripts/bench/raftrs/host_common.rs` | the host stores the LightReady's commit index before sending |
| `scripts/bench/raftrs/diff_common.rs` | configuration 11 labelled a fidelity test |

**Item 5, the storage contracts** (2026-09-30). `conformance.rs` now also walks `MemStorageCore` at random
(400 seeds, 80 steps each: appends, hard-state writes, compactions, snapshots applied and taken) and checks
the observable clauses of the three trusted bodies `compact`, `apply_snapshot` and `snapshot`; the ghost
history is erased and not checked. Result: 6,441 compactions, 6,272 snapshots applied, 5,925 taken, 0
violations, after one finding:

- **A missing precondition on `snapshot`.** raft-rs's `MemStorageCore::snapshot` reads the term of the
  commit's entry from the stored window (`entries[commit - offset]`), so on a store compacted past its
  commit it panics (an out-of-bounds index). The contract only required `snapshot_index <= commit <=
  last_index`, and the `compact` contract allows compacting past the commit. Not a raft-rs bug: its docs
  say to compact only up to the applied index, which never passes the persisted commit. The fix is on our
  side: `snapshot` (the core's and the trait's) and `RaftLog::snapshot` now require the commit's term to be
  at hand (the commit is the snapshot's position, or at or above `first_index`), and B42
  (`store_hs_core_ok`, a gate clause the host's persist contract carries) states the same of the persisted
  hard state. The verified leader's snapshot send discharges it from B42.

The remaining trusted bodies with non-trivial contracts are the codec (`parse_conf_change_v1/v2`, whose
spec is uninterpreted: no clause to test beyond `axiom_spec_cc_v2_empty`), `Config::validate` (its checks
are its postcondition) and the small wrappers of §7.6.

| Site | Change |
|---|---|
| `storage.rs` | `MemStorageCore::snapshot` and `Storage::snapshot` require the commit's term at hand |
| `raft_log.rs` | `RaftLog::snapshot` requires the same |
| `raft.rs` | `store_hs_core_ok` (B42) states it of the persisted hard state |
| `scripts/bench/raftrs/conformance/conformance.rs` | the storage walk |

### 6.21 A14: one history, templates and locality, the first steps (2026-10-13)

The port's proof is reorganized without touching diff-1 (`roadmap.md` §3 A14). The ledger of this day:

| Step | What changed in the port |
|---|---|
| H1 | The five ghost fields `votes_g`, `match_g`, `next_g`, `served_g`, `conf_g` are gone; `coupling.rs` defines them as open spec functions on `replay(self.log@)`. Their 15 assignment sites and the five clauses of `ghost_frame` went with them. Three proofs moved because `role_inv` reads the replay: `new_from_store` asserts it after the restart segment, `ghost_emit` runs `lemma_emit` before the log changes, `commit_ready` frames the log itself and states the window fact `stable_entries` needs. The five port modules verify in 650 s against 797 s before (verus 0.2026.10.04) |
| H4 | `scripts/ghost_fields_lint.py` lists the port's ghost fields with their kinds and fails on one outside them; in the lint job. Six remain: `log`, `c`, `universe` (twice), the storage's `hist`, `Snapshot::prefix` |
| L1 | `refines` is opaque in the log library; no port proof reveals it. Spec definitions visible behind a protocol-level contract: 68 → median 6 |
| T1 | `src/protocol/ghost_log_core.rs`: the protocol-independent core (`LogProtocol`, `Entry<P>`, replay, boundaries, `refines`, `log_inv`, the push, close, prefix and restrict lemmas). Raft's `Entry` is the core's at `RaftP`; ten of its segment predicates and fourteen lemmas forward to the core. The port verifies unchanged (815 s against 793 s, verus 0.2026.10.12) |
| H2 | The certificates are marks of the log. `LMark::Ready { number, term, vote, commit }` is recorded by `ghost_mark_ready` in `ready` and `advance_append`, `LMark::Persisted(n)` by `ghost_mark_persisted` in `on_persist_ready`; `Raft::durable` and `Raft::pending` are gone. `certs.rs`: `cert_at(log, p)` reads a certificate off a `Ready` mark; `certs_ok_of` (opaque) says every `Ready` mark's prefix is one, kept by every push but a `Ready` mark (`lemma_certs_push_auto`) and by growth that adds none (`lemma_certs_grow`, with `emit_log` and `append_groups` shown to add none); `durable_cert` is the last `Ready` mark a later `Persisted` mark covers; `last_cert` the last `Ready` mark's; `marks_kept` (the last certificate unchanged) joins `ghost_frame`, `same_ghost` and the apply path's contracts. `new_from_store` records `Ready(0), Persisted(0)` after `prev` and shows `durable_cert` is `prev`; `restart_cert_ok` asks the host for `certs_ok_of(prev)` too. In the library, marks on a fully closed log extend the closed prefix: `is_boundary` and `last_boundary` see through them, `boundaries` still counts Closes (its last entry is at or before the prefix's end), and `theorem_log_refines`, `lemma_boundaries_adjacent` and five witness lemmas of `outputs.rs` allow for the marks. The new leader's sweep of pending records leaves their marks uncovered; nothing reads them |
| H3 (2026-10-14) | The storage's ghost `hist` is gone. `RaftLog::log_view_over(base)` reads the compacted positions from `base` (the replay's log under the coupling); `Raft::base()`/`Raft::log_view()` in `coupling.rs`; `compacted_floor`, `entry_view_at`, and the lemmas `lemma_view_base`, `lemma_view_same`, `lemma_view_term`, `lemma_view_entry`, `lemma_view_idem` (broadcast), `lemma_stable_snap_view`. `Snapshot::prefix` is `Ghost<Seq<LLogEntry>>` (`eraftpb.rs`, T2 module). Port changes beyond ghost lines: `RaftLog::snapshot`, `RaftCore::prepare_send_snapshot`, `send_append`, `send_append_aggressively` and `maybe_send_append` take a `Ghost(base)` argument (as `Raft::restore` takes `Ghost(from)`); `RaftLog::snapshot` returns the store's result through a `match` so it can set the ghost prefix (`[A14 H3, port]`); the five `Raft`-level call sites bind `let ghost base`. `Storage::spec_entry_*` are partial (the window, the term also at the snapshot position); `MemStorageCore::append`'s proof is about its `entries`; `compact`/`apply_snapshot`/`snapshot` contracts say what is held. `persisted_snapshot_matches` is the snapshot's position and term. `RawNode::store_log_view` → `store_log_agrees`. `append_send_ok` carries `term_known(prev)` and `prev + 1 >= first_index`. Four coupling lemmas gained `self.r.raft_log.wf()`; `lemma_log_conf_free_of_types` asks for a held interval; `lemma_matched_entries` takes the base and `m.index >= committed` |

Also in this round: the `HashSet::with_capacity_and_hasher` shim is gone (vstd 0.2026.10.08 specifies it), so the
port verifies on 0.2026.10.08 and later only.

### 6.22 A16: the audit surface (2026-10-17)

The definitions a reviewer reads moved into `src/ports/raftrs/surface/` (`roadmap.md` §3 A16, step 2; no
diff-1 change, every path re-exported), and three trusted bodies became verified (step 6). The ledger:

| Step | What changed in the port |
|---|---|
| 2 | `surface/{views,scope,couple,bindings}.rs` hold the spec functions of the audit surface, moved verbatim from `coupling.rs`, `alpha.rs`, `rankidx.rs` (deleted) and `outputs.rs`; those files keep their proofs and `pub use` the names. Pure move: the index (`audit-surface.md`) is unchanged in every category |
| 6, T3 | `storage::compact`: `self.entries.drain(..offset)` through the trusted one-liner `shims::vec_drain_front` (`Vec::drain` has no vstd spec; contract `v@ == old(v)@.skip(n)`); the body is verified (was `external_body`) |
| 6, T5 | `storage::snapshot`: `let meta = snapshot.mut_metadata(); meta.index = ..` builds the metadata and `set_metadata`s it (a returned `&mut` is not modelled); `match meta.index.cmp(..)` as an if-chain (T3: `u64::cmp` has no vstd spec); the body is verified |
| 6 | `storage::apply_snapshot`: verified unchanged. `Snapshot::take_metadata`'s contract sharpened to the truth, `out == old(self).spec_metadata()` (`unwrap_or_default` *is* `spec_metadata`; before it said nothing when the field was absent) |
| 6 | `scripts/port_diff2_lint.py` skips the port's non-Rust files (`surface/trusted.txt`, the schemas): they carry no code; `scope_gen.rs` / `views_gen.rs` are port-own |
| 6, T3 | `Config::validate`: the eight `ConfigInvalid` messages (`format!`, `to_owned`, outside the subset) come from the trusted `config_error(code, a, b)`, texts unchanged by code, as `Changer::cc_error` ([A13]); the body is verified. It now requires `election_tick <= usize::MAX / 2`, which `max_election_tick`'s doubling needs and `Raft::new` already requires (A11-2): raft-rs's `validate` itself would overflow there |
| 4 | `surface/gate_schema.json` → `surface/scope_gen.rs` (`gate`, `gate_base`, `gate_role`, `modeled_msg_type`; `scripts/gate_gen.py`, `--check` in the lint job) and `gate.md`. The conjuncts are verbatim (the port re-verifies unchanged); each carries an id, a kind (feature gate or state invariant), one line of explanation and the row that explains it. `scope.rs` keeps the hand-written shapes (`gated_*`, `cs_shape_ok`) |
| 3 | `surface/view_schema.json` → `surface/views_gen.rs` (`msg_view`, `Raft::state_view`; `scripts/views_gen.py`, `--check` in the lint job) and `views.md`. The record literals are verbatim (the port re-verifies unchanged); each message type carries the spec message it reads as, its fields' expressions and a line of notes; each state field its expression, raft-rs site and view convention. `views.rs` keeps the views they call (`rank`, `log_view`, the codec, the read views) |
| 6 | `surface/trusted.txt`: every `external_body`, `assume_specification`, `uninterp` and `admit` of the port, one line each with its reason; `scripts/trusted_manifest_lint.py` (lint job) fails on an unlisted trusted item and on a stale line. `try_batching`, `request_snapshot`, `send_request_snapshot` stay trusted as paths outside the gate (`send_pre` requires `!batch_append`; the request_snapshot path is set aside): their contracts carry no obligation inside it |

## 7. diff-2 rules (in force from A3)

- Instrumentation only adds lines: every `+` line of `git diff <A2 baseline> -- src/ports/raftrs` must be
  `proof {`/`}`, `assert(`, `let ghost`, `Ghost(`, `#[verifier`, a `requires`/`ensures`/
  `invariant` block, or a call to a ghost-only method (open_recv/open_tick/send/close_seg);
  `-` lines are not allowed.
- State writes stay exactly as `self.field = v;`, followed by a ghost push and one lemma call
  (the ghost_log_exp.rs template).
- Lint script: `scripts/port_diff2_lint.py` (A6, 2026-09-23), run by the Lint job on every CI run. It
  classifies every `+` / `-` line of `git diff 36c7b17c -- src/ports/raftrs` (the end of A2 = the
  pre-instrumentation baseline) as one of: ghost (`proof {}` blocks, `assert`, `let ghost`, `Ghost(..)`
  arguments, `requires` / `ensures` / `invariant` clauses, `spec fn` / `proof fn` items, `#[verifier]`
  attributes, and method calls that only change ghost state; region membership is decided by scanning
  the whole file, so a block opened outside the hunk also counts); structural lines (`use`, braces);
  named return values `-> (r: T)`; or a line that is unchanged except for an added `Ghost(..)`
  argument. Every other executable line must carry a `[port, T<n>]` label (a transformation category
  from §2) on the same line or a few lines above, and the whole block at the same indentation after
  the label is registered with it. Every `-` line must pair with a registered rewrite. The port's own
  files (`coupling.rs`, `alpha.rs`, `compose_bridge.rs`, `shims.rs`, `mod.rs`, `outputs.rs`, `certs.rs`) and the two
  hand-written replacement modules (`eraftpb.rs` = T2, `errors.rs` = T8) are outside this rule. Any
  unclassified line is reported (exit code 1); nothing is let through silently. `--stats` /
  `--breakdown` produce the line counts in §10. When the script was introduced it found 7 rewrites
  with missing labels (result naming T9, `Bytes` T2, hasher T7); comment labels were added, and the
  count is now 0.
- [A19] (2026-11-05) Two structural forms join the ghost ones. `step_contract! {` and `} // step_contract!`
  wrap a `RawNode` method in the step template (`surface/step.rs`, port-own): the macro adds `requires` /
  `ensures` clauses and passes the signature and the body through unchanged, so the wrapper is structure,
  like `verus! {`. A continuation line of a `broadcast use` list (a lemma, a group or an axiom named by path)
  is ghost, like the `broadcast use` line that opens it (the lint had let the earlier ones through only
  when another rule happened to match them). The template's own file is port-own.

## 8. CI differential testing against the original

The port and the original are fed the same input sequence side by side and compared step by step; both
sides use the configuration from §3.3.

**Method** (2026-09-07, `scripts/bench/raftrs/diff.sh`; the harness `diff_common.rs` shares the two
compilation roots with the benchmarks): a built-in deterministic PRNG generates an event stream from a
seed: global clock ticks, random batched deliveries, ready/persist/advance on every node, proposals with
variable-length payloads, packet drops, duplicate deliveries, time-limited partitions (30–130 steps) and
random campaigns. (A13: the traces are formatted descriptions, field by field, not wire bytes; and the
harness drives the ungated entry points (`RawNode::new`, `step`, `advance`) on both sides. So the test checks
that the port behaves as raft-rs does. It checks neither the gate nor the trusted contracts; those are the
conformance tests' job, `scripts/bench/raftrs/conformance/`.) Every message sent and delivered is printed field by field (type, from/to, term,
index, log_term, commit, commit_term, reject, reject_hint, request_snapshot, snapshot index, context
hash, and (index, term, type, length, content hash) for each entry); each ready prints its
ss/hs/entries/committed/light parts; and every 200 steps the term/lead/role/vote/commit/applied/first/last
of every node is printed. The trace text from the two sides must be **byte-for-byte identical** (`cmp`).

**Removing the original's nondeterminism**: the only source of randomness in raft-rs is the election
timeout (`rand::random_range`). The configuration pins it with `min_election_tick = max_election_tick − 1`
and staggers it by node id (a single shared constant would make every node time out at once and split
the vote forever). Hash iteration order is aligned by the switch back to fxhash in §9.2 (before that,
the randomly seeded std SipHash changed the broadcast order on every run, so the traces could never
match byte for byte).

**Results** (as of A3): n ∈ {3, 5} × configuration {default; pre_vote + check_quorum +
max_size_per_msg=1024 + max_inflight_msgs=4} × 20 seeds × 6000 steps: **80/80 traces byte-for-byte
identical** (10,000–20,000 lines each). Coverage (a 4000-step sample with n=5, configuration 1, seed 1):
14 elections won, 1361 pre-vote requests, 186 vote requests, 1771 AppendEntries, of which 697 were
rejected (265 with a nonzero hint, i.e. real log-conflict backoff), 1827 heartbeats, 232
committed-entry batches + 58 from light readies (216 entries committed in the final state), 30 partitions, 75
drops, 55 duplicates, 279 ProposalDropped.

**Not covered** (gated paths, disabled in the configuration on both sides): snapshots/compaction,
ReadIndex, membership changes, leader transfer, batch append, learners. They are on the §3 trimming
list and are external_body in the port, so this section is not evidence of fidelity for them. Rerun
after A5: 32/32 (8 seeds × 3000 steps, configuration unchanged on both sides).

**What this shows**: the T1–T9 transformations (including the three performance changes in §9.2) do not
change observable behavior: on the same input, every message sent, every hard state persisted and
every committed entry is identical to the original's. It also provides a baseline for the regression
check after the A3 instrumentation (instrumentation adds only ghost lines, so the traces must stay
identical).

## 9. Performance comparison (port vs. original, 2026-09-07)

**Method**: a single benchmark program, `scripts/bench/raftrs/bench_common.rs`, is compiled twice: the
original through cargo (raft-rs pinned at ad13f3d9, default features = protobuf-codec, `Bytes`
payloads) and the port through `verus --compile --no-verify -C opt-level=3` (all ghost code erased,
leaving only exec code). The two builds differ only in the `use` lines of the prelude module (the port
has no `DerefMut`, so writes to `raft_log` go through the `log_mut` adapter). Both run on the same core
(`taskset -c 8`) of an EPYC 7702P; each is run twice and the second run is kept; glibc top-of-heap trim
is disabled on both sides (see below). Four benchmarks: `RawNode::new`; single-node leader `propose`
(the same range of payload sizes as the original's criterion suite); `RawNode::ready` (the same setup as the
original's suite); and **an in-process 3/5-node cluster** (a ready/persist/advance loop + in-memory
network delivery, counting entries committed by the leader). `scripts/bench/raftrs/run.sh` reproduces
the results.

### 9.1 First round (the port at the end of A2) and attribution

| Benchmark (ns/op) | Original | Port (end of A2) |
|---|---|---|
| Cluster n=3, batch 1, 64 B | 5880 | 5850 |
| Cluster n=3, batch 16, 64 B | 3463 | 4045 (**+17%**) |
| Cluster n=3, batch 16, 1 KiB | 3594 | 4286 (+19%) |
| Cluster n=5, batch 16, 64 B | 6374 | 7876 (+24%) |

callgrind (perf is disabled by `perf_event_paranoid`) reports 3.12 billion vs. 4.05 billion
instructions. The extra instructions come from:
- **SipHash, 18%**: 745 million instructions in `RandomState::hash_one`. The original uses fxhash;
  T7 had switched to the std hasher.
- **`Message::default`, 8.4%**: the hand-written Default does `Arc::new(Vec::new())` (before the switch
  to `Bytes` it was `Vec::new()`, which does not allocate but is memcpy'd on every clone), so every
  message allocates and then frees; `Arc::drop_slow` accounts for 350 million. The original's
  `Bytes::new()` is a static empty value. Overall, the port does 2.7 times as many allocs/frees as the
  original.
- majority `committed_index`, 8.8%, mostly the hash lookups inside it.

One artifact ruled out: under default glibc, the original's 16 KiB propose takes 14.5 µs (the port:
2.25 µs). This is not a difference in the raft logic: the original's allocation pattern makes glibc
thrash on top-of-heap trim (strace: 6353 vs. 1441 brk calls; 265k vs. 72k page faults, same RSS).
With trim off, the original drops to 1.66 µs. `run.sh` therefore disables trim on both sides.

### 9.2 Three local changes (structure untouched, all recorded in the ledger)

1. **Reference-counted payloads** (eraftpb.rs, T2): `Entry.data/context`, `Message.context` and
   `Snapshot.data` change from `Vec<u8>` to `Bytes = Arc<Vec<u8>>`, with the same semantics as
   `bytes::Bytes` in the original's default build; empty payloads share one static `Arc`
   (`empty_bytes()`, external_body, `ensures b@ == Seq::empty()`). The Verus view sees through `Arc`
   (`data@` is still a `Seq<u8>`), so the eraftpb contracts are kept unchanged.
2. **Hasher back to fxhash** (mod.rs/shims.rs, T7 reverted): a 20-line FxHasher in `shims::fx`;
   `DefaultHashBuilder = FxBuildHasher`, and the construction sites go back to the original
   `with_capacity_and_hasher(.., DefaultHashBuilder::default())`. **New trusted items**:
   `axiom_fx_builds_valid_hashers` (the counterpart of vstd's axiom for `RandomState`: a deterministic
   hasher satisfies `builds_valid_hashers`),
   pulled in by each module with `broadcast use`; and an assume_specification for
   `with_capacity_and_hasher` (vstd only provides the RandomState version).
3. **The `debug_assert*` shadow macros are gated on** `cfg!(debug_assertions)`, **as in std**:
   verification runs at opt-level 0, so the verifier still sees the checks; optimized builds drop
   them, matching the original's release build. Sanity check: the whole port also verifies under
   `-C debug-assertions=off`, so no proof depends on these checks.

### 9.3 Second-round results (ns/op; in parentheses: the port relative to the original)

| Benchmark | Original | Port |
|---|---|---|
| RawNode::new | 1826 | 1316 (−28%) |
| RawNode::ready | 374 | 299 (−20%) |
| propose 0 B / 512 B | 291 / 395 | 285 / 388 |
| propose 4 KiB / 16 KiB | 800 / 2009 | 818 / 1848 |
| Cluster n=3, batch 1, 64 B | 5913 | 4691 (**−21%**) |
| Cluster n=3, batch 16, 64 B | 3483 | 2920 (**−16%**) |
| Cluster n=3, batch 16, 1 KiB | 3628 | 3110 (−14%) |
| Cluster n=5, batch 16, 64 B | 6386 | 5351 (−16%) |

The port is 14–21% faster on the cluster paths, 20–28% faster on `RawNode::new` / `ready`, and on par on
`propose` (within ±3%, except 16 KiB at −8%). The gain comes from places where
the port was already cheaper: the slog macros are pure no-ops (the original's `Discard` still builds
the record), MemStorage has no RwLock (T7), and `Message::default` no longer allocates. The remaining
bookkeeping overhead (one extra small Vec from rewriting `iter_mut` as a key-snapshot loop, a Vec
instead of a stack array in majority) is on the order of tens of nanoseconds and no longer worth
touching. The A3 instrumentation will bring its own overhead; it will be remeasured then, with this
section as the baseline.

### 9.4 Throughput and latency (`BENCH_ONLY=tput scripts/bench/raftrs/run.sh`, 2026-09-07, optimized port)

In-process simulation. Throughput = entries committed by the leader per second (each round proposes
`batch` entries, then delivers all messages until quiescence). Latency = the full round trip of a
single proposal from `propose` to commit at the leader (append → follower persist → response →
commit): a pure CPU path, with no network or disk.

| Throughput (commits/s) | Original | Port |
|---|---|---|
| n=3, batch 1, 64 B | 154 k | 201 k (+30%) |
| n=3, batch 16, 64 B | 263 k | 340 k (+29%) |
| n=3, batch 64, 64 B | 296 k | 366 k (+24%) |
| n=3, batch 256, 64 B | 347 k | 422 k (+22%) |
| n=3, batch 16, 1 KiB | 212 k | 248 k (+17%) |
| n=5, batch 16, 64 B | 156 k | 190 k (+22%) |
| n=5, batch 64, 64 B | 169 k | 202 k (+19%) |

| Single-entry commit latency | Original p50 / p90 / p99 | Port p50 / p90 / p99 |
|---|---|---|
| n=3, 64 B | 5.85 / 5.94 / 7.31 µs | 4.59 / 4.64 / 5.54 µs |
| n=3, 1 KiB | 5.99 / 6.12 / 7.57 µs | 4.72 / 4.83 / 5.70 µs |
| n=5, 64 B | 10.40 / 10.55 / 16.02 µs | 8.08 / 8.15 / 11.56 µs |

### 9.5 Remeasurement after the A3 instrumentation (`scripts/bench/raftrs/run.sh`, 2026-09-08, second-run values; ns/op)

| Benchmark | Original | A2 port (§9.3) | A3 port (instrumented) |
|---|---|---|---|
| RawNode::new | 1807 | 1316 | 1289 |
| RawNode::ready | 387 | 299 | 338 |
| propose 0 B / 512 B | 297 / 406 | 285 / 388 | 296 / 367 |
| propose 4 KiB / 16 KiB | 777 / 1690 | 818 / 1848 | 792 / 1720 |
| Cluster n=3, batch 1, 64 B | 5940 | 4691 | 4545 (−23%) |
| Cluster n=3, batch 16, 64 B | 3450 | 2920 | 2812 (−18%) |
| Cluster n=3, batch 16, 1 KiB | 3574 | 3110 | 2993 (−16%) |
| Cluster n=5, batch 16, 64 B | 6335 | 5351 | 5141 (−19%) |

The instrumentation (ghost fields, ghost operations, ghost parameters) is erased entirely at compile
time. On the cluster paths the instrumented port is on par with the A2 port (differences within ±4%,
which is compilation/sampling noise rather than a systematic change) and still 16–23% faster than the
original. The few T3 rewrites made in A3 (contains+insert in `record_vote`, `entries_opt`, an extra
`limit_size` call on the store's early-return path, the loop form of `send_append_aggressively`) have
no measurable cost. The zero-overhead claim holds.

## 10. Measuring the burden (A6, 2026-09-23)

This answers the "conservation of burden" question: where the ghost-log method puts the proof burden,
how many lines each part takes, and which of it is mechanical work.

### 10.1 Lines per layer (`wc -l`, including comments and blank lines)

| Layer | Files | Lines | Nature |
|---|---|---|---|
| Atomic spec | `protocol/Raft/{raft,raft_composite,raft_refinement,types,read_index}.rs` | 2,323 | One per protocol, independent of the implementation (after A8; 1,827 at A6) |
| Safety proof | `protocol/Raft/refinement_proof/*.rs` | 12,582 | One per protocol; not redone for a different implementation (A8 added the read-safety theorem, 2,344 lines) |
| Method layer | `protocol/Raft/{ghost_log,ghost_log_compose}.rs` | 2,801 | Definition of the ghost log, segments, the composition theorem; reusable for other systems (its 46 lemmas are generic) |
| Coupling layer (the port's own) | `ports/raftrs/{coupling,alpha,compose_bridge}.rs` | 3,357 | Views, E1, per-path lemmas: **this is where the method actually meets raft-rs** |
| raft-rs modules (port) | the rest of `ports/raftrs/` | ≈16,500 | The original's 7,265 lines of non-test code (§2 probe) + porting and instrumentation |

Re-measured 2026-09-27 (after A9-1 and the four spec simplifications, same `wc -l`): atomic spec 2,345;
safety proof 16,129; method layer 2,779; coupling layer 4,028; the rest of `ports/raftrs/` 18,479. The
table keeps the A8 figures because §10.3 is computed from them.

### 10.2 Lines inserted into raft-rs (diff-2, `port_diff2_lint.py --stats --breakdown`)

Lines added to the raft-rs modules since the A2 baseline (`36c7b17c`):

| Category | Lines | Notes |
|---|---|---|
| Ghost lines | 3,319 | Of which: **recording** 292 (`ghost_set` / `ghost_send` / `open_*` / `close_seg` calls, `Ghost(..)` arguments, `let ghost`); **contracts** 1,211 (`requires` / `ensures` / loop `invariant`); **proofs** 1,797 (`proof {}` blocks, `assert`, lemma calls). The three heads are the lint's own split and not an exact partition of the total (they sum to 3,300 here; a few boundary lines fall differently in the two passes) |
| Registered executable rewrites | 500 | All carry a `[port, T<n>]` label: `if let` + `get_mut` rewritten as key checks, `iter_mut` rewritten as key-snapshot loops, result naming, hasher, A8's `read_only.rs`, etc. |
| Comments / blank lines | 487 | |
| `eraftpb.rs` / `errors.rs` | 116 / 22 | Hand-written replacement modules (T2 / T8), in the diff-1 ledger |

These are the A8 figures (2026-09-23; the proofs head had been left at its A6 value, 1,298, until
2026-09-27). Re-measured 2026-09-27 with the same command: ghost lines 3,972 (recording 358, contracts
1,353, proofs 2,262), registered rewrites 721, comments / blank lines 662, `eraftpb.rs` / `errors.rs`
161 / 22.

The ledger for the porting layer (A1–A2, diff-1) is in §4–§5: 91% kept verbatim.

### 10.3 Mechanical vs. core

Lines that have nothing to do with raft-rs's specific logic, and would be written the same way for any
other system, count as "mechanical"; lines that can only be written by understanding raft-rs count as
"core":

| | Lines | Content |
|---|---|---|
| Mechanical | ≈4,580 | 292 recording lines + 1,487 lines of view definitions and ghost writers in the coupling layer (`msg_view`, `state_view`, the `ghost_set` family, E1's emission machinery) + 2,801 in the method layer |
| Core | ≈4,820 | 1,211 lines of port contracts + 1,797 lines of port proofs + 1,815 lines for the 67 per-path lemmas in the coupling layer |
| Spec side | 14,905 | 2,323 atomic spec + 12,582 safety proof: once per protocol, independent of raft-rs |

The 4,820 core lines against the original's 7,265 lines of non-test code give a ratio of 0.66; with the mechanical part included, 1.29 (0.48 / 1.05 at the end of A6; A8 added the read-path proofs). The spec side is not
amortized into this: it is the cost of "verifying Raft", not of "verifying raft-rs", and carries over
unchanged to another Raft implementation. The same goes for the 2,801 lines of the method layer. So the
answer to "conservation of burden" is: **what each implementation pays for is the coupling layer plus
the contracts and proofs in the port, roughly equal to the original's line count; the spec and the
safety proof are paid for once**.

### 10.4 Verification time and person-hours

- Single-machine wall time for the full crate (1,970 items after A8, pinned Verus 0.2026.08.02) is in the table below; rolling 0.2026.09.21 is comparable. At the end of A6: 1,871 items / 136 s (user 540 s, 7.4 GB).
- Person-hours: all commits of the raft-rs track for A0–A7 fall within 6 working days (2026-09-06 to
  09-09 and 09-22 to 09-23; 60 commits, from the stage-2 roadmap `25ac2c46` to the A6 close-out
  `d60a5247`), done by one researcher with an AI assistant. There is no
  finer-grained time record, so no stronger claim is made.

| Metric | Value |
|---|---|
| Full-crate verification wall time | 291 s (user 748 s, peak memory 8.0 GB; AMD EPYC 7702P, Verus parallel verification; A8's read-path lemmas and `handle_read_ack` account for most of the increase) |
| Verified items | 1,970 |
| Auto-trigger notes | 0 (CI enforces zero) |

## 11. Runnable host (A6, 2026-09-23)

`scripts/bench/raftrs/host.rs` + `host_common.rs` + `host.sh`: one process per node, TCP transport.
`host.sh [n] [seconds] [config]` starts n processes and runs them for the given number of seconds; each
node writes its **applied** log to a file (`index term payload`), and the script checks that any two
files agree on their common prefix and that each file is gap-free from index 1.

The host calls only verified entry points: `RawNode::new_gated` (empty storage, a configuration inside
the gate), `step_checked` (the network boundary, where `valid_incoming` drops the messages that
`step_pre` excludes), `tick`, `propose`, and `ready` / `advance_checked` / `advance_apply`. What it
guarantees are the two environment assumptions of the composition theorem that fall to the host, the
transport and the configuration (`composition.md` §3, items 1 and 2; the other two there, the global
schedule and the per-node trusted base, are not the host's to provide), plus the two caller contracts on
persistence and apply order that the port's entry points require (`coupling.md` §7.4, items 1 and 3):

1. Every message handed to `step_checked` was sent by some peer from its own `Ready` and delivered
   unchanged over TCP (`causal`: only genuine packets are delivered). The encoding is a hand-written
   sequence of fixed-length fields (`encode` / `decode`); snapshots never go on the wire (gated out).
2. Each `Ready` is persisted first (hard state, then entries), and **only then** are its messages sent
   (B23: vote messages are sent only after their `Ready` is stable). `advance_checked` checks this in
   exec code and returns `PersistContractViolated` on a violation.
3. Committed entries are applied in order, with `advance_apply` after every `Ready`; the apply cursor
   stays within `[applied, committed]`.
4. The configuration is static and identical on every node.

**Result** (5 nodes, 20 seconds, configuration 1 = pre_vote + check_quorum + 1 KiB messages, one
proposal per node every 20 ms): each of the 5 nodes applied 4,836 entries, and the five logs are
byte-for-byte identical with no gaps; the leader received 43,337 messages, each follower about 9,900.

**Still assumed**: TCP's reliable in-order delivery is what implements `causal` (the composition theorem
does not need ordering, only "was sent at some point"); storage is `MemStorage` (in-process),
"persisting" is a call on the storage trait, and the storage implementation itself is in the trusted
base (`coupling.md` §7); the five processes run on one machine, with no multi-machine deployment. None
of this changes what the certificate says; it is only the current state of the host layer.

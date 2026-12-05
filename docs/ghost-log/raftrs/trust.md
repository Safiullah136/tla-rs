# raft-rs: what the theorem rests on

The trusted computing base and the external contracts of the raft-rs case, in one place, with sizes. The other
documents hold the detail and stay the authority for it: [`audit-surface.md`](audit-surface.md) (generated: every
definition, with its lines), [`coupling.md`](coupling.md) §5 and §7 (the gate rows and the usage conventions in
prose), [`gate.md`](gate.md) (the scope, one row per clause), [`composition.md`](composition.md) §3 (the
assumptions of the composition).

Counts are items / lines of definition, from the index regenerated on `c6641b57` (2026-12-05). The classification
of the trusted items and of the host's premises is `scripts/locality/audit_surface.py`'s; §5 says how to reproduce
each number and which statements here come from reading instead.

## 1. The claim and the three things under it

`theorem_exec_raftrs` (`src/ports/raftrs/exec_bridge.rs`): for every run of fresh nodes of one universe in which
each call is one of the wrapped entry points, the closed segments of the nodes' ghost logs have a schedule along
which the Raft safety invariant holds after every step. `theorem_crash_run` (`crash_induct.rs`) is the same for
runs with restarts. Safety only: nothing here says a step that started will finish, or that a leader is elected.

Three different things stand under that claim, and they are not the same kind of risk:

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the reading of the spec, the views, the contracts written for unverified code | us | the theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | premises about components outside the verified code: the host, its storage, the network | whoever owns the component | the theorem does not apply to that deployment; the verified code is not at fault |
| **Scope** (§4) | executions the theorem does not speak about | nobody: it is a limit, not an assumption | nothing is claimed there |

## 2. Trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The specification and the statement of safety (`src/protocol/Raft/`) | 185 / 2,149 hand-written, 20 / 740 generated accessors | read: its safety is proved, that it says what is wanted is not |
| T3 | The common library's visible definitions (contracts, log rules, the composition statement) | 102 / 483 | read once, shared by the cases |
| T4 | The views: how the code's values and messages read as the spec's | 93 / 371, and 2 / 109 generated (read as the table `views.md`) | read per case; this is the bridge from real I/O to the model |
| T5 | Platform contracts: std operations and generated protobuf accessors Verus has no contract for, and the codec's readings | 61 / 146 | each is one or two lines stating library behaviour; listed, read once |
| T6 | Functions of raft-rs whose body is not verified | 8 / 25 | read; none is reachable inside the scope with an effect on protocol state (below) |
| T7 | The port is raft-rs: the changes made to get it through Verus change no logic | the change ledger, `port-audit.md` | upstream's tests on the port, the conformance and performance runs; not a proof |

T5 and T6 are the 69 / 171 "trusted" items of the index: every function with an `external_body` and every axiom.

**T5 by kind.**

| Kind | Items / lines | Examples |
|---|---|---|
| generated protobuf accessors (`eraftpb.rs`) | 36 / 81 | `take_entries`, `mut_voters`, `get_snapshot`, `compute_size` |
| std operations without a Verus contract (`shims.rs`, and four reached elsewhere) | 19 / 55 | `vec_drain_front`, `take_vec`, the two sorts, `clone_id_set`, `random_range`, `abort` |
| error text built with `format!` | 2 / 2 | `cc_error`, `config_error` |
| codec readings (`surface/views.rs`) | 4 / 8 | `value_view`, `spec_cc_v1`, `spec_cc_v2` (uninterpreted), `axiom_spec_cc_v2_empty` |

The codec functions are uninterpreted: the proof holds for any one reading of a payload, used at both ends. The one
axiom says an empty payload decodes to the default message.

**T6, one by one.**

| Function | Lines | What it is | Why it does not carry the proof |
|---|---|---|---|
| `try_batching` | 9 | merges a new append into a queued one | called only under `batch_append`, which the gate excludes |
| `request_snapshot`, `send_request_snapshot` | 3, 3 | a follower asks its leader for a snapshot | outside the scope (§4); their contracts promise only `wf`, so no verified caller can continue from them |
| `mut_store`, `mut_prs` | 3, 2 | hand out mutable access to the store and the progress table | same: a caller that uses them leaves the proof |
| `campaign` | 3 | maps raft-rs's byte-string tag to `CampaignType` and calls the verified `campaign_kind` | a three-way dispatch on a constant |
| `campaign_transfer_context` | 1 | the constant `CAMPAIGN_TRANSFER` as bytes | a constant |
| `inflight_buffers_size` | 1 | sums buffer capacities for metrics | reads only, no contract |

The reasons in the last column are from reading the code and `coupling.md` §7.6, not from the verifier.

## 3. External contracts

Four contracts, by who owes them.

| # | Contract | Owed by | Formal statement | Size |
|---|---|---|---|---|
| E1 | The node is built by a gated constructor and driven only through the entry points, one call at a time | host | `rn_run_ok`, P1 (`timing_ok`) | premise of the theorem |
| E2 | Every message handed to a node is addressed to it and was handed out earlier by some node; loss, duplication and reordering are allowed | network | P2 and P3 (`net_ok`) | premise of the theorem |
| E3 | The premises of the entry points | host | 13 named premises (§3.1) | 13 / 87 themselves; 25 / 173 with the definitions they unfold to |
| E4 | The storage returns what it was given | host's storage | the `Storage` trait's contracts (§3.2) | 7 methods / 80 |

Two things that look like assumptions and are not:

- **`step_pre`** (110 lines: what a message may ask of a node). `step` requires it; `step_checked` decides it at
  run time and refuses the message, which the spec reads as a packet the network dropped. A host that calls
  `step_checked` assumes nothing here. The index's `obligations` category is 28 / 295 with it and its two helpers;
  25 / 173 is the part reached from the checked entry points.
- **`wf`**, required by every entry point. It is the node's invariant: the constructor establishes it and every
  entry point restores it. It becomes an assumption only if the host changes the node behind the entry points,
  which E1 excludes. raft-rs keeps `RawNode::raft` and `Raft::msgs` public, so the compiler does not enforce E1.

### 3.1 E3: the premises of the entry points

57 public entry points; 30 have a `requires`; three are outside the scope (`on_entries_fetched`,
`request_snapshot`, `set_batch_append`); three have a checked counterpart the host should call instead (`new`,
`step`, `advance`). What the rest ask:

| Premise | Lines | Asked at | What it asks | Whose requirement |
|---|---|---|---|---|
| `ready_matches` | 5 | `advance_checked`, `advance_append`, `advance_append_async` | the `Ready` handed back is the last one taken, and nothing was stepped since | raft-rs's documented usage |
| `persist_storage_ok` | 13 | `advance_checked` | what the host persisted reads back as the entries it was given | raft-rs's; not decidable in the node, the one clause of the persist contract that stays trusted |
| `persist_contract` | 4 | `advance_append`, `advance_append_async` | what the last `Ready` asked to persist is in the store (the unchecked form of the two above) | raft-rs's |
| `snap_records_ok` | 5 | `advance_append`, `on_persist_ready` | snapshot records not yet reported persisted lie at or below the commit index | true in every run; `advance_checked` decides it |
| `apply_ok` | 3 | `advance_checked`, `advance_apply`, `advance_apply_to` | every configuration entry up to the applied index has been applied, in order | raft-rs's |
| `apply_pre` | 9 | `apply_conf_change_v2` | the change is the next committed configuration entry's, of a gated shape, naming nodes of the universe | raft-rs's, plus the proof's universe (B34, B35) |
| `propose_in_universe` | 3 | `step_checked` | a configuration proposal names nodes of the universe | the proof's (B34): the universe is ghost, so the boundary cannot check it |
| `snapshot_ok_ghost` | 7 | `step_checked` | a snapshot message carries the snapshot its sender built (the ghost prefix describes it) | the proof's (B40): the sender's side, which E2 supplies when the sender is a verified node |
| `singleton_persisted` | 3 | `tick`, `campaign` | a sole voter's log is persisted before it elects itself | raft-rs's (it asserts it; B23) |
| `restart_cert_ok` | 27 | `new_from_store` | the store is what the previous incarnation persisted: its hard state, entries and configuration are a certificate's | the proof's (B46, B47); `lemma_restart_cert_of_store` gives it from a certificate the node handed out plus four facts about the store |
| `synchronous` | 1 | `new_gated`, `new_from_store` | the store serves in-range reads at once | raft-rs aborts otherwise; a property of the storage |
| `headroom`, `index_headroom` | 4, 3 | `tick`, `campaign`, `propose`, the `advance` family | the term and the indices have room below 2^64 | overflow guards; hold in practice |

`coupling.md` §7.4 is the same contract in prose, twelve items. Not every item there is a `requires` clause: the
order "persist, then send" (item 11), compaction only up to the applied index (item 9) and serving a read only
once it is applied (item 12) are premises of the crash-run and compaction theorems or usage rules for the host,
not preconditions of a call.

### 3.2 E4: the storage

The `Storage` trait is implemented by the host (in TiKV, on RocksDB). The node calls it through seven contracts;
their `ensures` are assumed of every implementation. `MemStorage`, in this tree, is verified against them.

| Method | Lines | Promises |
|---|---|---|
| `entries` | 27 | the entries of a range inside the window, as stored, synchronously |
| `snapshot` | 17 | a snapshot at or above the requested index, with its position, term and configuration |
| `term` | 16 | the term of an index in the window or just before it |
| `first_index`, `last_index` | 7, 3 | the window's bounds |
| `initial_state` | 4 | the stored hard state and configuration |
| `lemma_index_facts` | 6 | the bounds of a well-formed store, for proofs |

Ten more declarations are the specification functions the contracts are written in (`spec_first_index`,
`spec_entry_term`, ...): no contract of their own.

## 4. Scope

Not assumptions: places the theorem does not reach. 13 / 75 hand-written and 4 / 86 generated definitions;
[`gate.md`](gate.md) has one row per clause and `coupling.md` §7.5 the list with reasons. In short: configuration
within `new_gated`'s range (`Safe` reads, no `batch_append`, voters only at the start); membership changes within
the initial universe; no `request_snapshot`, asynchronous log reads or lease-based reads; no liveness.

## 5. Where the numbers come from

Generated, from `docs/ghost-log/raftrs/audit-surface.md` (regenerate with the two commands of
`theory/library-audit.md` §5):

- T2 to T5, T6's total, the scope: the category table and "The trusted items by kind".
- E3's 28 / 295: the `obligations` category (definitions the entry points' `requires` and `Storage`'s `ensures`
  unfold to). The remaining 21 / 114 of the former category are `promises`: proved, not assumed.
- E4: the "Host contracts" table; lines are the declarations' spans in the VIR.

Computed for this document from the same VIR dump, not yet part of the generated index:

- E3's 13 / 87 (the premises' own definitions) and 25 / 173 (the `obligations` items reached from the entry points
  other than `new`, `step`, `advance` and the three outside the gate).
- T5's split of the platform items into protobuf, std and error text (by file).

From reading, not from a tool: T6's last column, the "whose requirement" column of §3.1 (from the doc comments and
`coupling.md` §5), the one-line readings of the premises and of the storage contracts, and T7.

Not covered here: the composition's own premises beyond P1 to P3 (the shared universe and initial configuration,
`composition.md` §3 item 2), and the crash-run theorem's premises on the host's persistence order, which this
document names (§3.1, last paragraph) but does not count.

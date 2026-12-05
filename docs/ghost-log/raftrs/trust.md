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

An external contract is something the verified node cannot check and somebody else must keep.

### 3.0 The complete list

Fourteen duties. This table is the list; the rest of §3 is detail. It is complete in the following sense, checked
on 2026-12-05 by reading: every clause of every `requires` of a public `RawNode` entry point (other than `wf`,
`step_pre` and `outside_gate`, see below), every contract of the `Storage` trait, every premise of the three
end-to-end theorems, and every item of the host contract in prose (`coupling.md` §7.4, twelve items) falls under
exactly one row.

| # | Duty | Owed by | §7.4 item | Formal statement | Detail |
|---|---|---|---|---|---|
| D1 | Build the node with a gated constructor and change it only by calling entry points, one call at a time; never through `mut_store`, `mut_prs` or the public fields | host | 9 (end) | `rn_run_ok`: `rn_fresh`, `rn_call`, `timing_ok` (P1); `stamps_ok` | §3.3 |
| D2 | One cluster: every node gets the same set of node ids and the same initial configuration; proposals and configuration changes name only those ids; the node's id is not 0 | deployment, host | 4, 5 | `cfg0_ok`, `universe() == u`; `propose_in_universe`; `config.id != 0` | §3.1, §3.3, §3.4 |
| D3 | The storage returns what it was given, synchronously, and its window is well shaped | host's storage | 2 | the `Storage` trait (7 methods); `store.wf`, `synchronous`, `persist_storage_ok`; the two store-shape clauses of `new` / `new_from_store` | §3.1, §3.2, §3.4 |
| D4 | Before handing a Ready back, persist exactly what it carried: snapshot first, then entries, then hard state | host | 1, 9 | `ready_matches`, `persist_contract`, `snap_records_ok` | §3.1 |
| D5 | Persist before sending: a Ready's `persisted_messages` and a LightReady's messages leave only after it is persisted (a leader's early messages excepted) | host | 1, 11 | `cut_ok` (crash theorem); `singleton_persisted`; the fresh-leader clause of `ready` | §3.1, §3.3, §3.4 |
| D6 | Apply every committed configuration entry, in log order, before advancing; apply only changes that can be applied | host | 3, 4 | `apply_ok`, `apply_pre` | §3.1 |
| D7 | `advance_apply_to(idx)`: `applied <= idx <=` the last committed entry handed out | host | 7 | inline clause of `advance_apply_to` | §3.4 |
| D8 | A read request's context is not empty | host | 6 | inline clause of `read_index` | §3.4 |
| D9 | A snapshot message handed in carries the snapshot its sender built | host, network | 10 | `snapshot_ok_ghost` | §3.1 |
| D10 | Compact the store only up to the applied index and the persisted commit index | host | 9 | `compact_host_ok` (compaction theorem) | §3.3 |
| D11 | Restart from the store as it was persisted, with the applied index and configuration the host stored | host, storage | 11 | `restart_cert_ok`; `crash_ok` after `cut_ok` (crash theorem) | §3.1, §3.3 |
| D12 | Arithmetic room: terms, indexes, tick counts and read ids stay below the machine bounds | host | none | `headroom`, `index_headroom`; four bounds on `Config` and `term < u64::MAX` in `new`; `next_id < u64::MAX` in `read_index` | §3.1, §3.4 |
| D13 | The network hands a node only messages addressed to it that some node handed out before; loss, duplication, reordering allowed | network | none | `net_ok` (P2, P3); the causal clause of `crash_run_ok` | §3.3 |
| D14 | Serve a read at an index only once the application has applied up to it | host | 12 | none: no theorem here speaks about the application's state | none |

Two items of §7.4 are not rows. Item 8 (group ids greater than 0) is a `requires` of `Raft::assign_commit_groups`,
which is not a `RawNode` entry point: a host reaches it only through the public field `raft`, which D1 excludes.
The rest of item 11 (how a host obtains `restart_cert_ok`) is a lemma, not a duty.

The same contracts can be sorted by where the code states them. A duty is often stated in more than one place,
so the counts below are counts of statements, not of duties, and they do not add up to fourteen.

| Place | What it constrains | Count | Where |
|---|---|---|---|
| A. The `requires` of the entry points | what holds when the host makes a call | 13 named premises (§3.1) and 6 groups of inline clauses (§3.4) | §3.1, §3.4 |
| B. The contracts of the `Storage` trait | what the storage returns | 7 methods / 80 lines | §3.2 |
| C. The premises of the end-to-end theorems | what happens between calls and between nodes; no call sees it | 6 contracts | §3.3 |

The contracts, by number:

| # | Contract | Owed by | Place | Formal statement |
|---|---|---|---|---|
| E1 | The node is built by a gated constructor and driven only through the entry points, one call at a time | host | C | `rn_run_ok` (with P1, `timing_ok`) |
| E2 | Every message handed to a node is addressed to it and was handed out earlier by some node; loss, duplication and reordering are allowed | network | C | P2 and P3 (`net_ok`) |
| E3 | The premises of the entry points | host | A | thirteen premises, §3.1 |
| E4 | The storage returns what it was given | host's storage | B | the `Storage` trait's contracts, §3.2 |
| E5 | Persist before sending | host | C | `cut_ok` |
| E6 | A restarted node resumes from what the crashed one persisted | host, storage | C | `crash_ok`, the clauses after `cut_ok` |
| E7 | One cluster: every node is built with the same set of node ids and the same initial configuration | deployment | C | `cfg0_ok`, `universe() == u` |
| E8 | Compact only what is applied: the host compacts its store only up to the applied index, and only up to the persisted commit index | host | C | `compact_host_ok` |

E1, E2 and E7 are premises of every theorem. E5 and E6 are premises of `theorem_crash_run` only: a run without
crashes does not need them. E8 is a premise of `theorem_exec_raftrs_compact` only: a host that never compacts
does not need it.

Two things that look like assumptions and are not:

- **`step_pre`** (110 lines: what a message may ask of a node). `step` requires it; `step_checked` decides it at
  run time and refuses the message, which the spec reads as a packet the network dropped. A host that calls
  `step_checked` assumes nothing here, so it is not among the thirteen.
- **`wf`**, required by every entry point. It is the node's invariant: the constructor establishes it and every
  entry point restores it. It becomes an assumption only if the host changes the node behind the entry points,
  which E1 excludes. raft-rs keeps `RawNode::raft` and `Raft::msgs` public, so the compiler does not enforce E1.

### 3.1 E3: the thirteen premises of the entry points

What the host must make true before it calls an entry point. These are the names in the entry points' `requires`
clauses, apart from the node's own invariant (`wf`). The host is assumed to call `new_gated`, `step_checked` and
`advance_checked`, which check at run time what `new`, `step` and `advance` would require.

**Handing a `Ready` back** (the host took a `Ready`, persisted what it carried, and now reports it done)

1. **`ready_matches`** — the `Ready` handed back is the last one this node gave out, and no message was stepped in
   between. Asked by `advance_checked`, `advance_append`, `advance_append_async`. raft-rs's documented usage.
2. **`persist_storage_ok`** — the store now holds what that `Ready` asked to persist: its entries read back as
   handed out, a snapshot it carried has been applied to the store, and the persisted hard state is the one the
   node handed out. Asked by `advance_checked`. A property of the storage, so the node cannot check it: this is the
   clause of the persist contract that stays an assumption.
3. **`persist_contract`** — premise 2 together with its checkable half (the store ends where the `Ready`'s entries
   end, with the same term; a pending snapshot is the recorded one). Asked by `advance_append` and
   `advance_append_async`, the asynchronous interface, which has no checked form; `advance_checked` checks that
   half itself and asks only for premise 2.
4. **`snap_records_ok`** — every snapshot the node handed out and has not yet been told is persisted lies at or
   below the commit index and below the unstable entries. Asked by `advance_append` and `on_persist_ready`. True in
   every run in which the host reports each `Ready`; `advance_checked` decides it.

**Applying committed entries**

5. **`apply_ok`** — when the host moves the applied index forward, it has already applied every configuration
   entry up to that index, in log order, through `apply_conf_change_v2`. Asked by `advance_checked`,
   `advance_apply`, `advance_apply_to`. raft-rs's own contract ("the application must call this when it applies a
   configuration change").
6. **`apply_pre`** — the change passed to `apply_conf_change_v2` is the next committed configuration entry not yet
   applied, has a shape inside the scope (a voter change, a joint entry, a leave) and names nodes of the initial
   set. raft-rs's contract, plus the scope's limit to the initial node set.

**Messages handed in**

7. **`propose_in_universe`** — a configuration-change proposal handed to `step_checked` names nodes of the initial
   set. The initial set is ghost state, so the run-time check cannot see it. Introduced by the scope of the proof;
   raft-rs allows any node.
8. **`snapshot_ok_ghost`** — a snapshot message handed to `step_checked` carries the snapshot its sender built:
   beyond what the wire shows (position, term, a configuration), the log prefix it stands for and its
   configuration are the sender's. The node cannot check the sender's state; when the sender is a verified node
   and the network delivers only what was sent (E2), the sender's proof supplies it.

**Elections**

9. **`singleton_persisted`** — in a cluster whose only voter is this node, the log is fully persisted before `tick`
   or `campaign` can elect it. With one voter the node becomes leader on its own vote, with no `Ready` in between,
   and raft-rs asserts that a new leader's log is persisted.

**Starting and restarting**

10. **`synchronous`** — the store answers reads of entries it holds at once, never "temporarily unavailable". Asked
    by `new_gated` and `new_from_store`. raft-rs aborts on that answer when it gathers committed entries.
11. **`restart_cert_ok`** — the store a node restarts from is what its previous incarnation persisted: the hard
    state, the entries and the configuration are those of a `Ready` that node handed out, and the configured
    applied index is not past a configuration entry the host has not applied. Asked by `new_from_store`. The host
    meets it by persisting each `Ready` in order and storing the configuration it applied
    (`lemma_restart_cert_of_store`); `new_from_store` itself refuses a store no node can have written.

**Arithmetic room**

12. **`index_headroom`** — the last log index is at least two below 2^64. Asked by `propose` and the `advance`
    family.
13. **`headroom`** — premise 12, and the term is at least two below 2^64. Asked by `tick` and `campaign`. Both hold
    in any real run; raft-rs would wrap silently.

Where they come from: 1 to 5, 9 and 10 are raft-rs's own usage rules written down as preconditions; 6 is raft-rs's
rule narrowed by the scope; 7, 8 and 11 exist because of the proof (the initial node set, the sender's side of a
snapshot, the certificate a restart resumes from); 12 and 13 are overflow guards. 3 contains 2, and 13 contains
12.

`coupling.md` §7.4 is the host's contract in prose, twelve items. Three of them are not preconditions of a call
and so are not among the thirteen: persist before sending (items 1 and 11), which is E5 (§3.3); compact only up
to the applied index (item 9), which is E8 (§3.3); serve a read only once it is applied (item 12), a usage rule
no theorem here depends on.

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

### 3.3 The premises of the theorems (E1, E2, E5, E6, E7, E8)

These are the contracts no `requires` can carry, because they are about what the host and the network do between
calls. They are read off the `requires` of the two theorems; every clause of both is listed.

**`theorem_exec_raftrs`** (`exec_bridge.rs`), runs without crashes.

| Clause | Reading | Contract |
|---|---|---|
| `0 < u.len() <= u64::MAX`, `cfg0_ok` | the cluster is not empty and its initial configuration is a non-empty set of its nodes | E7 |
| `rn_run_ok`: `rn_fresh(st[0])`, `universe() == u`, `rank(..) == i` | node `i` starts as a freshly built node of the cluster `u` | E1, E7 |
| `rn_run_ok`: `rn_call(st[c], st[c + 1])` for every `c` | every change of the node is one call of an entry point | E1 |
| `rn_run_ok`: `timing_ok` (P1) | the calls of one node do not overlap | E1 |
| `net_ok` (P2, P3) | a message handed to node `i` is addressed to `i`, and some call had handed it out and returned before | E2 |
| the three `len` equalities | bookkeeping: one run per node | none |

**`theorem_crash_run`** (`crash_induct.rs`), runs with crashes and restarts. It is stated over histories: per node
a sequence of incarnations (the ghost log of each life of the node) and a cut for each crashed one (the last
Ready whose messages left the node).

| Clause | Reading | Contract |
|---|---|---|
| `hists_ok`: `0 < n <= u64::MAX`, `cfg0_ok` | as above | E7 |
| `hist_ok`: `inc_ok` of every incarnation | each life's log is one the verified node produces. Proved for the port's node at every handler boundary (`Raft::lemma_inc_ok`); that each life is a run of that node is E1 | E1 |
| `crash_ok`: `cut_ok` | the cut is the last persisted Ready, or a later Ready of a node that was a leader there and from which only early messages left | E5 |
| `crash_ok`: the next incarnation's log begins with the restart log of the persisted certificate (two clauses) | the restart reads back exactly what the crashed node last persisted | E6 |
| `crash_ok`: `p_of(h, j) >= rl_of(h, j - 1).len()`; `hists_ok`: `p_of(..) > 0` | a crashed incarnation had persisted a Ready of its own. One that had not sent nothing and is left out of the history: the next life starts from the same store | E6 (a convention of the history, not a duty) |
| `crash_run_ok`: `stamps_ok` | each node's events are ordered in time (P1 for events) | E1 |
| `crash_run_ok`: every consumed packet was emitted by an earlier event | P2 and P3 for events | E2 |

Two differences between the theorems matter for trust. First, `theorem_exec_raftrs` is stated over the nodes'
real states (`RawNode<T>`), so that the logs are the verified node's is part of the theorem. `theorem_crash_run`
is stated over logs; that the logs of a real run with restarts are such histories is by `lemma_inc_ok` per life
plus E5 and E6, and is not itself a theorem. Second, E6 at this level overlaps E3's `restart_cert_ok` (what the
host passes to `new_from_store`) and E4 (the storage returns what it was given): those two are what make E6 true
in a real host, but no theorem derives E6 from them.

**`theorem_exec_raftrs_compact`** (`compact.rs`), runs in which the host compacts its store between calls. Its
`requires` is `theorem_exec_raftrs`'s with `rn_call` replaced by `rn_call_h`: before a call the host has left the
node alone or compacted its store (`rn_host`). One clause is new.

| Clause | Reading | Contract |
|---|---|---|
| `rn_host`: `node_compacted` | a compaction changes nothing of the node but the stored window of its log | E1 |
| `rn_host`: `compact_host_ok` | if the window's start moved, the new start is at or below the applied index and at or below the commit index of the persisted hard state | E8 |

**E8, compact only what is applied.** raft-rs states it as the application's responsibility ("not attempt to
compact an index greater than `RaftLog.applied`"; `coupling.md` §7.4 item 9, B42). A compaction is the host's
write to its own store: the node is not called, so no `requires` can carry the condition and no event of the
ghost log records it. Under E8 a compaction keeps the node's invariant and view (`theorem_compact_keeps_wf`).
There is no theorem yet for a run with both compaction and crashes.

**E5, persist before sending.** The host writes a Ready's hard state, entries and snapshot to stable storage
before it sends the Ready's `persisted_messages`, and stores a LightReady's commit before it sends the
LightReady's messages. The messages of a leader in `Ready.messages` (`is_persisted_msg == false`) are the
exception: they may leave as soon as `ready()` returns them (`coupling.md` §7.4 items 1 and 11, row B45′;
`b45.md`). A host that sends a follower's vote or acknowledgement before persisting the Ready that carries it
produces a history whose cut is past the persisted position without being a leader's early one; `cut_ok` is
false for it and the theorem says nothing about that run.

### 3.4 The inline clauses of the entry points

The thirteen of §3.1 are the *named* predicates. Six entry points also carry clauses written inline, which the
count of names misses. All of them:

| Entry point | Clause | Reading | Duty |
|---|---|---|---|
| `new` | `config.id != 0` | the node has an id | D2 |
| `new` | `max_inflight_msgs <= usize::MAX / 2`, `election_tick <= usize::MAX / 2`, `applied < u64::MAX`, `hard_state.term < u64::MAX` | room for the counters | D12 |
| `new`, `new_from_store` | `first_index - 1 == snapshot_index`; a non-empty hard state's commit lies inside the stored window | the store is well shaped | D3 |
| `ready` | a node that has just become leader has no Ready with entries or a snapshot still unpersisted | raft-rs's own assertion on a fresh leader (B23); holds when the host persisted before sending the vote requests | D5 |
| `advance_apply_to` | `applied <= idx <= commit_since_index` | a monotone apply, at most up to what was handed out | D7 |
| `read_index` | the context is not empty; as a leader, `next_id < u64::MAX` | raft-rs's requirement; room for the id | D8, D12 |

## 4. Scope

Not assumptions: places the theorem does not reach. 13 / 75 hand-written and 4 / 86 generated definitions;
[`gate.md`](gate.md) has one row per clause and `coupling.md` §7.5 the list with reasons. In short: configuration
within `new_gated`'s range (`Safe` reads, no `batch_append`, voters only at the start); membership changes within
the initial universe; no `request_snapshot`, asynchronous log reads or lease-based reads; no liveness.

## 5. Where the numbers come from

Generated, from `docs/ghost-log/raftrs/audit-surface.md` (regenerate with the two commands of
`theory/library-audit.md` §5):

- T2 to T5, T6's total, the scope: the category table and "The trusted items by kind".
- E4: the "Host contracts" table; lines are the declarations' spans in the VIR.

Computed for this document from the same VIR dump, not yet part of the generated index:

- E3's thirteen: the names in the `requires` of the entry points other than `new`, `step`, `advance` and the
  three outside the gate, without `wf` and the four storage accessors `new_from_store` names.
- T5's split of the platform items into protobuf, std and error text (by file).

From reading, not from a tool: §3.3 (the clauses of the two theorems' `requires` and their unfoldings), T6's last column, the readings of the thirteen premises in §3.1 and where each comes from (from
their definitions, doc comments and `coupling.md` §5), the readings of the storage contracts, and T7.

Not covered here: the composition's own premises beyond P1 to P3 (the shared universe and initial configuration,
`composition.md` §3 item 2) where they go beyond E7, and the premises of `theorem_exec_raftrs_app` (the applications' form of `theorem_exec_raftrs`).

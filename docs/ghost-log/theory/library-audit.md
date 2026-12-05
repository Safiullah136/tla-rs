# The common library and its four instances: an audit by lines (2026-10-16)

What the shared ghost-log library is, what it does, and what each refactored case study pays on top of
it, split by the three obligations of the method: the log is **faithful** to the code (the framework's
`Couple`, with the output and input bindings), the log is a **valid trace** of the spec (`Segment` /
`Close` / `LogInv`), and the per-node certificates **compose** into a behavior of the distributed model.
Ordinary verification (panic and overflow freedom, data-structure contracts) is counted apart, and so
are the specs with their safety proofs.

Measured on 2026-10-16 at `main` `6bdea087`: after Timely's R7 (its log and composition instances moved to the
protocol side, `src/protocol/Timely/{worker,ghost_log,ghost_log_compose}.rs`, the action-level composition route
retired, so that the four instances have the same layout: protocol-side instance, implementation-side proof
modules, a bridge in the port), Timely's R8 (the progress-message output binding) and kad's K3-10 (the
application-event output binding): every instance's obligations 2 and 3 of `contract-framework.md` §1.2 are theorems. Sources: `scripts/locality/audit_refinement.py`
(the library, the instances, the action-discharge lines at the sites), and the four existing accounting
scripts (`glue_families.py` + `port_refinement_lines.py` for raft-rs, `mako_measure.py`,
`kad_measure.py`, `timely_measure.py`) over the VIR of the crate (and of Mako's crate). Lines are
physical lines; "in items" is the union of the VIR extents of the functions, so headers, comments and
`use` lines are not in it. The per-line classification of the exec files is by the names a line uses,
as in the earlier accountings: read it as a split, not a census.

## 1. The common library (`src/protocol/ghost_log_*.rs`)

| Module | Lines (in items) | Items (spec / proof / exec) | What it states once | Used by |
|---|---|---|---|---|
| `ghost_log_core` | 1,320 (1,018) | 116 (55 / 61 / 0), 3 traits | `LogProtocol` (state, field, value, label, message, mark, constants; `init`, `apply`, `enabled`, `action_holds`); `Entry<P>` (Recv/Tick/Set/Send/Close/Mark); `replay`, `valid`; `boundaries`, `last_boundary` (marks after a boundary extend the closed prefix); `refines` (opaque), `log_inv`, `fully_closed`; the push / close / prefix / restrict lemmas; the entry theorem; the swap (`Exchange`) module | all four |
| `ghost_log_local` | 739 (573) | 46 (16 / 30 / 0), 1 trait | `LocalInv` (`label_compatible`: what makes a label's parameters witnesses; `dst_ok`: where sends may go); `wf`, `routed`; the open segment as a handler sees it (`seg_state`, `seg_sends`, `seg_trigger`); the group lemmas `lemma_group_open/set/send/close_from` (one closed segment written in proof mode) | all four |
| `ghost_log_node` | (2026-11-16: reduced to 3 definitions) | `Perm`, `certified`, `next_send` | an open segment's permission and its certification; the operations moved to the log's handle (`ghost_log_handle`, `GLog`: open, set, mark, certify, send, close, extend, retract an opener, checkpoint and rollback) | raft-rs, smoltcp (handle); OpenRaft (`guarded_resource!`) |
| `ghost_log_certs` | 385 (258) | 39 (20 / 19 / 0), 1 trait | `CertProtocol`: `Ready` / `Persisted` marks, a certificate as the log before a `Ready`, `certs_ok`, `durable_cert`, survival under every kind of growth | raft-rs |
| `ghost_log_wire` | 264 (190) | 25 (13 / 12 / 0), 1 trait | `WireView`: a queued wire message is a copy of recorded sends (`comps_recorded`), one wire message standing for several spec messages; `emit_msg` / `emit_log` shapes | raft-rs |
| `ghost_log_outputs` | 440 (347) | 22 (7 / 15 / 0) | `Witness`, `outs_ok`: an output handed to the host is justified by a segment (its states or its trigger) | raft-rs |
| `ghost_log_segs` | 290 (204) | 28 (13 / 15 / 0), 1 trait | `SegProtocol`: the segment-list encoding (writes need not be atomic records), `flatten` to the entry stream | kad lookup log (branch `libp2p-kad-fixes` only) |
| `ghost_log_compose` | 970 (758) | 78 (48 / 30 / 0), 2 traits | `ComposeProtocol`: segments of a closed log (`seg_lo/hi`, `seg_pre/post_from`, `seg_label`, `seg_sent`, `lemma_seg_facts`), the schedule (`count`, `sched_ok`), the fold `ds_at` and its invariant, `causal`, `theorem_compose`; `ComposeProtocolEnv` (2026-10-16): environment marks as scheduled events (`events`, `segno`, `env_ok`, `estep` / `eadmits`, `theorem_compose_env`) | all four (Timely through `Env`) |
| `ghost_log_bind` (2026-10-17) | 176 (110) | 17 (6 / 11 / 0) | the output binding (obligation 2): an emitted output is *witnessed* by a record (`recorded`, `witnessed`; `bound` over a queue of outputs, each needing a witness or nothing, with the growth / extension / pop lemmas), or the transport's record equals the sends projection (`sends_of`, push and marks lemmas); monotone under growth by construction (`extends`) | kad (`sent_ok`, `queue_ok_seq`, `event_ok`), Timely (`sends_of`); raft-rs's `wire_ok` and read outputs are the earlier protocol-shaped forms |
| `ghost_log_defer` (2026-10-17) | 272 (194) | 17 (11 / 6 / 0) | deferred segments, the framework's `Exchange` at the segment level: a segment as what it records (`Seg`), `seg_holds`, `lemma_push_seg` (a holding segment extends a certified log, through the group lemmas), `commute` (neither segment reads what the other writes), `lemma_swap_segs`, `lemma_defer` (a segment logged after a chain it preceded gives the same certificate as the real order) | kad's routing-table maintenance (`Kademlia/defer.rs`, 184 lines: `table_free`, the two frame lemmas, `lemma_maint_commutes`, `theorem_deferred_maintenance`) |
| **total** | **5,036 (3,780)** | **400 (193 / 199 / 8), 52 trait methods in 11 traits** | | |

Beside it: `src/examples/ghost_log_toy/` (736 lines, 35 items, five negative mutants rejected) is the
library's own test, the framework's appending service with batching, snapshot and recovery
(`contract-framework.md` §6, §8).

What the library does *not* contain, by design: the coupling predicate (`Couple` is the
implementation's), the views (how concrete values read as the spec's), and the action proofs (that a
segment's start and end states are one spec step). Those are the instances' work and are measured below.
What an output *needs* of a record (a `Send` to this peer with this body; a write of the outputs field ending
in this result) is the instance's too; the shape of the binding and its monotonicity are the library's.

## 2. The four instances, side by side

The protocol-side instance is the protocol's `LogProtocol` / `LocalInv` / `ComposeProtocol` impl: its
labels and triggers, its `action_holds`, its distributed step; raft-rs and Mako share Raft's.

| | raft-rs | Mako | libp2p-kad (node port) | Timely |
|---|---|---|---|---|
| Spec (lines) | Raft 2,708 (`raft.rs`, `raft_composite.rs`, `raft_refinement.rs`, `read_index.rs`, `membership.rs`, `types.rs`) | same spec, exported at `6ae41008` | ≈1,100 (`types`, `node`, `lookup_defs`, `dist`) | ≈5,000 (`graph`, `order`, `zmset`, `finsum`, `image`, `propagate`, `exchange`, `combined*`, `exchange_ext`, `scope_out`) |
| Spec safety proof (lines) | 17,739 (`refinement_proof/`) | same | ≈3,400 (`lifetime`, `binding`, `lookup`, `global`, `routing`, `paths`, `node_inv`) | ≈3,300 (`*_safety`, `exchange_inv`, `exchange_mono`, `exchange_nl`, `justified`) |
| Protocol-side log instance (in items) | `Raft/ghost_log.rs` 1,056 + `ghost_log_fields.rs` 50 (generated) | same | `Kademlia/ghost_log.rs` 276 (+ `defer.rs` 132, K3-11: the deferral instance) | `Timely/ghost_log.rs` 437 + `worker.rs` 35 |
| Composition instance (in items) | `Raft/ghost_log_compose.rs` 742 + `raftrs/compose_bridge.rs` 146 | `Raft/ghost_log_compose.rs` 742 + 37 in `coupling.rs` | `Kademlia/compose.rs` 294 | `Timely/ghost_log_compose.rs` 583 |
| Implementation proof modules (in items) | 4,335 (`coupling`, `certs`, `outputs`, `alpha`, `rankidx`; since A16 the definitions sit in `surface/`) | 2,407 (`coupling.rs`) | 1,753 (`view`, `reply`, `table_log`, `query_log`, `outputs`) + 274 trusted (`transport.rs`) | 5,638 (`alpha`, `refine`, `outputs`, `outview`, `acyclic`, and the bridge `glog.rs` 102) |
| Ghost lines inside the exec files | 7,413 added over the A2 baseline, of which 2,273 refinement-related | 2,613, of which 494 | 12,635, of which 4,268 | 7,576, of which 1,703 |
| Covered exec code | 7,265 original lines (98% verbatim) | 3,297 exec lines (279 of 283 bodies verified) | 7,719 exec lines + 1,145 shims (261 of 332 bodies verified, 63 `external_body`) | 3,811 exec lines + 1,318 shims (279 of 309 bodies verified, 21 `external_body`) |

## 3. The implementation-side refinement proof by obligation

Per instance, the implementation's own proof modules by function role (VIR extents), mapped onto the
three obligations; then the refinement-related ghost lines at the sites in the exec files. The role
splits are those the four accounting scripts print; the mapping of roles onto obligations is this
document's and is stated in each table.

### 3.1 raft-rs

| Obligation | Role (glue_families) | Lines |
|---|---|---|
| Faithful: the coupling and its maintenance | views 265, view algebra 682, invariant bundles / send rule / certificates / labels (`other predicates`) 614, bookkeeping lemmas 675, gate predicates 140, exec helpers 143, ghost operations 500 | **3,019** |
| Valid trace: a closed segment is one action | action lemmas 384, batching decomposition 457, protocol reasoning 474 | **1,315** |
| Composition | `compose_bridge.rs` 146 (the port's invariant as the library's certificate); the Raft instance `ghost_log_compose.rs` 742 is protocol-side | **146** (+742 shared) |
| At the sites (exec files, refinement-related) | recording 294, contract 805, proof 1,174; of these, 45 lines name an action lemma or `close_seg` / `settle` (the action check sits inside the ghost operations) | **2,273** |
| Ordinary verification at the sites | 2,927 ordinary + 520 ambiguous (naming both sides) | 3,447 |

Implementation-side refinement: 3,019 + 1,315 + 146 + 2,273 ≈ **6,750** lines on 7,265 covered lines
(0.93 : 1). The ghost operations are counted as faithful because they write the log; the action
condition they check at `Close` is discharged by the action lemmas of the next row.

### 3.2 Mako

> A16 (2026-10-17): the definitions of the surface moved from `coupling.rs` (2,873 → 2,493 lines) into
> `core/src/surface/`; the counts below predate it and are unchanged in total (a pure move).

| Obligation | Role (mako_measure) | Lines |
|---|---|---|
| Faithful | views 184, view algebra 133, `ginv` and other predicates 104, the output binding `sends_recorded` / `payload_ok` family 251 | **672** |
| Valid trace | action lemmas 1,001, segment shapes 300 (what each call records), batching decomposition 279, protocol reasoning 118 | **1,698** |
| Composition | `lemma_node_cert`, `cluster_logs`, `theorem_mako_safety` | **37** (+742 shared) |
| At the sites | recording 66, contract 136, proof 289, items 3; 33 lines name an action / batching / protocol lemma | **494** |
| Ordinary verification at the sites | contract 959, proof 549, items 605 | 2,113 |

Implementation-side refinement: 672 + 1,698 + 37 + 494 ≈ **2,900** on 3,297 exec lines (0.88 : 1).
Mako writes each segment in proof mode at the end of the call (the library's group lemmas), so the
sites carry little and the action lemmas carry most.

### 3.3 libp2p-kad (node port)

| Obligation | Role (kad_measure) | Lines |
|---|---|---|
| Faithful | views 34 + 30 (the reply), view algebra 38 + 306 (the closest-peers reply), the application-event binding `outputs.rs` 158 (K3-10: `event_ok`, on the library's `ghost_log_bind`); the trusted inbound axioms `transport.rs` 274 (KG2 / KG3: what a delivered event means; `send_need`, `entry_need`) | **566** (+274 trusted) |
| Valid trace | segment shapes 275, segment lemmas 912 (`table_log.rs`: a one-bucket change as the segment that logs it; `query_log.rs`: a query start as its segments) | **1,187** |
| Composition | `Kademlia/compose.rs` 294 (protocol-side; the port's `inv` carries `log_inv` and `fully_closed`, so no bridge module) | **0** (+294 protocol-side) |
| At the sites | recording 117, contract 494, proof 2,255, inline spec/proof items 1,402 (the node's `inv`, `live_ok`, `catch_up`, the output bindings `queue_ok_seq` / `reports_event`, mostly in `behaviour.rs`); 238 lines name a segment lemma or the close vocabulary | **4,268** |
| Ordinary verification at the sites | contract 1,921, proof 1,533, items 4,892, recording 11 | 8,357 |

Implementation-side refinement: 566 + 1,187 + 4,268 ≈ **6,020** on 7,719 exec lines (0.78 : 1). kad
keeps its coupling and much of its segment work inline in `behaviour.rs` (the inline items), which is
why the sites row is large and the module rows small; the deferred catch-up of the routing table
(`contract-framework.md` §8.1, rule 2) is in that row.

### 3.4 Timely

| Obligation | Role (timely_measure) | Lines |
|---|---|---|
| Faithful | views (spec) 297, views: laws and algebra 1,154, the output tables `outputs.rs` / `outview.rs` ≈1,560 (the `Told` marks against the implications' frontiers, the scope-output report); the progress-message binding `spec_sent() == sends_of(log)` (R8, in `logs_core` and the sites) | **≈3,010** |
| Valid trace | action lemmas 1,534 and their definitions 151 (`refine.rs`: a worklist run is the spec's `propagate_all`, a drained batch is one `RecvUpd` per message, …), the bridge `glog.rs` 102 (the segments of a batch of received messages over the port's records) | **1,787** |
| Composition | none in the port: `Timely/ghost_log_compose.rs` 583 is protocol-side (the `ComposeProtocolEnv` instance, the two trusted hooks' premises, the discharge of the model's `init` guard, `theorem_frontier_output_t`) | **0** (+583 protocol-side) |
| Host contract | `acyclic.rs` ≈840 (G1: the zero-summary-cycle check at construction) | ≈840 |
| At the sites | recording 34, contract 171, proof 1,224, items 274; 192 lines name a `refine.rs` lemma or `local_step` / `action_seg` | **1,703** |
| Ordinary verification at the sites | contract 2,252, proof 1,848, items 1,762 | 5,863 |

Implementation-side refinement: 3,010 + 1,787 + 1,703 ≈ **6,500** on 3,811 exec lines (1.7 : 1; before R7
≈8,650 and 2.3 : 1, the difference being the instance and composition now protocol-side and the retired
action-level route; R8's output binding added about 60 lines). Timely still pays more per covered line than the Raft ports because its views carry
an algebra (the propagation configuration, `cm_all`) and its tracker's refinement sits in the sites of
`reachability.rs`; neither has a counterpart in the Raft ports.

### 3.5 Summary

| | raft-rs | Mako | kad | Timely |
|---|---|---|---|---|
| Faithful (modules) | 3,019 | 672 | 566 (+274 trusted) | ≈3,010 |
| Valid trace (modules) | 1,315 | 1,698 | 1,187 | 1,787 |
| Composition (own) | 146 | 37 | 0 | 0 |
| At the sites (refinement) | 2,273 | 494 | 4,268 | 1,703 |
| **Implementation-side refinement** | **≈6,750** | **≈2,900** | **≈6,020** | **≈6,500** |
| Ordinary verification at the sites | 3,447 | 2,113 | 8,357 | 5,863 |
| Protocol-side log instance | 1,106 | (shared) | 276 | 472 |
| Protocol-side composition instance | 742 | (shared) | 294 | 583 |
| Ratio, refinement : covered exec | 0.93 | 0.88 | 0.78 | 1.7 |

Three readings. (1) The library's 3,780 lines in items replace what each instance wrote for itself
before the refactor (Raft's library alone was 2,801 lines in 2026-09); the instances now hold the
protocol's labels and `action_holds` (276 to 1,106 lines) and nothing of the entry, replay, boundary
or composition machinery. (2) The faithful / valid-trace balance differs by how a port writes its log:
raft-rs records at every write site and discharges actions in `close_seg` (faithful 3,019 against
valid trace 1,315), Mako writes a segment at the end of a call and proves it with action lemmas
(672 against 1,698), kad does both inline. (3) With the same layout in all four, the implementation's
own composition work is a bridge or nothing (raft-rs 146, Mako 37, kad 0, Timely 0); what differs is the
protocol-side composition instance (Raft 742, Kademlia 294, Timely 583), and Timely's is the one that
needed the library's environment events.

## 4. What is trusted, per instance (outside the lines above)

| | Trusted statements | Where |
|---|---|---|
| raft-rs | the host boundary (`Ready` / `Persisted` marks, the storage walk), the transport (causal schedule as premise), the message codec view | `raftrs/coupling.md` §5 B-rows, `raftrs/composition.md` |
| Mako | the shell's event premises and message views (`host-contract.md`), the transport | `mako/host-contract.md` |
| kad | KG1 injective views, KG2 / KG3 inbound axioms (`transport.rs`, 264 lines), the handler and codec, the trusted maintenance handler of KAD-17 | `libp2p/coupling.md` §3, §6 |
| Timely | G1–G18 (`timely/roadmap.md` §3.2): the transport (G2), trait laws (G4), the operator contract's internals / produceds halves (G5), the two hooks' readings of the counts (§10.1), the parent's deliveries (G16), `initialize` before the first `step` (G15) | `timely/roadmap.md` §3.2, §10.1 |

### 4.1 The trust surface by case, in one table (2026-12-05)

The table above names what is trusted in four cases; this one counts it, from the generated indexes
(`<case>/audit-surface.md`, regenerated on `c6641b57` with `audit_surface.py`'s split of the same day). A count is
items / lines of definition.

What the columns are:

- **Platform.** Trusted contracts for std and generated code Verus has no contract for (shims, protobuf accessors),
  and the codec's uninterpreted readings and axioms. Statements about libraries, not about the protocol: part of
  the trusted computing base, listed, not audited per case.
- **Port, body not verified.** Functions of the ported system with an `external_body`, and (in the cases without a
  kind table, marked \*) every trusted item the default rules do not place. These are the ones to read.
- **External, as trusted items.** Assumptions about components outside the verified region written as
  uninterpreted predicates or axioms.
- **Host's side.** What is assumed of the host in contract form: the entry points with a `requires`, the methods of
  the traits the host implements (their `ensures` are assumed), and, where the index has the category, the
  definitions those clauses unfold to (`obligations`).
- **Views** and **Scope.** Not assumptions: the views are definitions a human audits (how the code's values read
  as the spec's), the scope says which executions the theorem covers.

| Case | Trusted, all | Platform | Port, body not verified | External, as trusted items | Host's side | Views | Scope |
|---|---|---|---|---|---|---|---|
| raft-rs | 69 / 171 | 61 / 146 | 8 / 25 | 0 | 30 of 57 entry points with premises; `Storage`: 17 declarations (7 methods with a contract); `obligations` 30 / 302 (`step_pre` alone 110) | 93 / 371 + generated 2 / 109 | 13 / 75 + generated 4 / 86 |
| Kademlia | 171 / 496 | 76 / 151 | 95 / 345 \* | not sorted | 18 of 31 entry points with premises; `RecordStore`: 11 declarations | 125 / 275 + generated 1 / 19 | 4 / 32 |
| Timely | 107 / 300 | 83 / 190 | 24 / 110 \* | not sorted | 1 of 4 entry points with premises; 20 trait declarations | 91 / 332 | 23 / 64 + generated 1 / 50 |
| TiKV | 213 / 508 | 25 / 37 | 184 / 463 \* | 4 / 8 | 28 of 75 entry points with premises; `Snapshot`, `Engine`: 39 declarations | 87 / 331 | 52 / 237 |

\* No kind table for the case yet: the column holds the unverified bodies of the port together with whatever the
default rules (`shims` = platform, `surface/codec.rs` = codec, `premise_*` = external) left unplaced. It is an upper
bound, not the count of unverified port functions.

Reading the table:

- The trusted counts are large because an item is one contract of two or three lines. In raft-rs 61 of 69 are
  platform statements; the eight port functions are `try_batching` (9 lines), `campaign`, `mut_store`,
  `request_snapshot`, `send_request_snapshot` (3 each), `mut_prs` (2), `campaign_transfer_context`,
  `inflight_buffers_size` (1 each).
- "Trusted" does not contain the external contracts of a case whose host premises are `requires` clauses and trait
  contracts (raft-rs: none of the 69); it contains some where they are written as uninterpreted predicates (TiKV's
  four `premise_*`, Kademlia's handler and transport readings in `surface/transport.rs`, not yet sorted out of the
  port column). The host's side has to be read from the three places named in the column.
- raft-rs's former `obligations` (49 / 409) is now `obligations` 30 / 302, assumed of the host, and `promises`
  21 / 114, proved for it. The other three indexes have no such category: their host premises sit in `scope`,
  `bindings` and `other`, not split yet.
- TiKV's `other` (251 / 1,354) is definitions its name table does not place; they are in the audit surface but in
  no column here.

The cases without a generated index record their trusted surface by hand:

| Case | Where |
|---|---|
| Mako | `mako/audit-surface.md` (generated from its own crate; not regenerated with the split), `mako/host-contract.md` §1, §3, §7 |
| OpenRaft | `openraft/contract-audit.md` (§3: the boundary rows the code still trusts), `openraft/port-audit.md`, `openraft/coupling.md` §2.27 (the storage's two reports) |
| smoltcp | `smoltcp/coupling.md` §7.6, §13.5, `smoltcp/port-audit.md` |
| quinn-proto | `quinn/coupling.md` §5 (scope and premises), `quinn/port-audit.md` |
| Qdrant | `qdrant/port-audit.md`, `qdrant/roadmap.md` (the premises of each step) |
| delta-rs | `delta-rs/port-audit.md` §4 (trusted surface) |

Not done: a kind table for Kademlia, Timely and TiKV (so that the port column is a count, not a bound); the
obligations / promises split outside raft-rs; a generated index for the five hand-recorded cases.

## 5. How to reproduce

```bash
# VIR of the main crate and of Mako's crate (no verification)
verus --crate-type=dylib src/lib.rs --no-verify --log vir --log vir-option=no_type
python3 scripts/locality/parse_vir.py .verus-log/crate.vir OUT/funcs.json
SPEC_EXPORT_DIR=OUT/mako-spec src/ports/mako/verify.sh --verus verus --no-verify --log vir --log vir-option=no_type --log-dir OUT/mako-vir
python3 scripts/locality/parse_vir.py OUT/mako-vir/crate.vir OUT/mako-funcs.json
# the tables of §1, §2 (instances) and the site lines of §3
S=OUT python3 scripts/locality/audit_refinement.py
# the role splits of §3 (kad_measure and timely_measure read kad-funcs.json / timely-funcs.json: copies of funcs.json)
python3 scripts/locality/glue_families.py OUT/funcs.json; python3 scripts/locality/port_refinement_lines.py OUT/funcs.json
S=OUT python3 scripts/locality/mako_measure.py; S=OUT python3 scripts/locality/kad_measure.py; S=OUT python3 scripts/locality/timely_measure.py
```

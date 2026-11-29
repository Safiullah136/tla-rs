# The Timely line: claims, correspondence, scope, schedule

> Started 2026-10-01 on branch `timely-1`. This is the plan for the second "verify a mature system" case
> study (`../case-studies/selection.md` §0, §4.1): the progress-tracking core of
> [TimelyDataflow/timely-dataflow](https://github.com/TimelyDataflow/timely-dataflow), proved to refine an
> abstract progress-tracking spec with the ghost-log method. Phases are the **D line** (D0–D8), boundary
> rows are **G1–Gn**, so that nothing clashes with the raft-rs numbering (`../README.md` §6–§7). Nothing
> below has been ported, specified or proved yet; the status table in §1 is the only record of progress.

## 0. Claims and the structure of the artifacts

**What the case study is for.** raft-rs answers "does the method work on a real consensus library". Timely
answers "does it work beyond consensus", on a protocol whose shape is unlike Raft's: worker-local
propagation and distributed exchange intertwined, signed multisets instead of logs and terms, a partial
order of timestamps instead of integers, and one `schedule()` call that performs many spec steps. If the
proof closes, the paper has a non-consensus case study with a production user (Materialize builds against
timely 0.31 unpatched). The target claim is a two-part one, as for raft-rs:

```
③c:     [the port of timely/src/progress] refines the abstract progress-tracking spec; N workers under a
        FIFO progress transport and any causal schedule satisfy frontier safety   ← full-strength proof
bridge: port fidelity (diff-1 ledger + differential testing on timely's own examples)
```

**Frontier safety** (the Isabelle `safe_combined`, Combined.thy): for every initialized worker `w`, every
pointstamp `(loc1, t)` present anywhere in the system (a capability held by any worker, or a data message in
flight), every location `loc2` and every path summary `s` from `loc1` to `loc2`, the frontier that `w`'s
propagation holds for `loc2` contains some `t' ≤ results_in(t, s)`. In words: no worker ever tells an
operator that a timestamp is done while a message or capability that could still produce it exists.

**What is ours and what is theirs.** The abstract protocol and its safety are already proved by Brun,
Decova, Lattuada and Traytel (ITP 2021; AFP entry `Progress_Tracking`, 7,966 lines of Isabelle). Our
contribution is (i) the same spec and proof in Verus, written by us (route A, `../case-studies/selection.md`
§1 criterion 3: an authors' proof is a source, never a substitute), (ii) the connection from the Rust code
as it is (its caches, lazy compaction, worklist heap, send conditions, connectivity summaries) to that spec,
and (iii) nested scopes, which the Isabelle model does not have and every iterative dataflow needs (§3.3).
We do not claim the first proof of progress safety or the first model of batching and cancellation.

**Sources, pinned.**

| Source | Version | Where |
|---|---|---|
| timely-dataflow | commit `9efd0107` (2026-09-22; `timely` 0.31.0, edition 2021, rust-version 1.86) | `third_party/timely.lock`, `scripts/fetch_timely.sh` |
| The Isabelle model and proof | AFP `Progress_Tracking` (Exchange 3,192 lines, Propagate 1,702, Combined 1,224, Graph/Antichain/Auxiliary 940, Exchange_Abadi 908) | https://www.isa-afp.org/entries/Progress_Tracking.html |
| The extended report | ITP 2021, `rep.pdf` in matthias-brun/progress-tracking-formalization | proof sketches of every invariant |
| Decova's thesis | ETH 2020 | §9.3 lists nesting as future work |

**Size of the target** (code lines, tests removed; `selection-evidence/additions-2026-09-30.json`):
`timely/src/progress/` is 2,141 (3,981 physical: `reachability.rs` 1,116, `frontier.rs` 869, `subgraph.rs`
825, `change_batch.rs` 321, `stamp.rs` 206, `operate.rs` 206, `timestamp.rs` 177, `broadcast.rs` 153,
`mod.rs` 108); with the capability discipline (`dataflow/operators/capability.rs` 617 physical,
`generic/builder_raw.rs` 250, `generic/builder_rc.rs` 359, `channels/{pushers,pullers}/counter.rs` 125) the
core is 2,932 code lines. `progress/` has no `unsafe`, no atomics, no `async`; the `Rc<RefCell<_>>` it uses
is worker-local.

## 0.1 Status: the line is closed (2026-10-08)

The Timely line stopped here by decision (user, 2026-10-08), after a probe for refinement-level
defects outside the gate came back clean: further widening (the D6 capability ledger, D7's route A,
the operator library, the transport) scores low on finding defects for its cost. What stands:

- **Verified.** timely's progress core (`progress/`, `order.rs`, 83.4% verbatim of 6,223 lines with the
  D6 files) refines the Verus formalisation of the Isabelle Combined model (D0, proved here): every
  `schedule()` of a root scope is a ghost-log segment of the model's actions (D3), and any number of
  workers' logs over FIFO channels and a causal schedule form a behavior of the model, so the frontier
  each operator is told is safe (D4). Nested scopes (D7, route B): a scope is safe under its parent's
  environment premise (G16), its report to the parent is safe on its own, and a parent with non-local
  children is safe under premise H (model level); the two premises are the interface, not discharged.
  The output-summary tables are complete and sound (`summarize_outputs`). The push counter and the
  stamp operations of PR #813 (D6 steps 1–3a). Local gate: 3406 items verified, 0 errors, 0
  trigger notes (rolling Verus 0.2026.09.27).
- **Trusted** (§3.2): the transport (G2), the operator contract for child operators (G5; D6 would have
  narrowed it), the timestamp laws (G4), the boundary rows G1–G18 (G18 excludes D6-1).
- **Findings.** D6-1 (`findings.md`): records sent under an empty capability set through an exchange
  are lost (PR #813, unreleased); witnessed (both paths, 2 and 4 workers) and confirmed by the
  verifier at the contract level; not a refinement or safety failure. Historical bugs: #654 (T-E1) and
  #383 (T-E2, synthetic analogue) fail the output-summary contract; #360 (T-E3) witnessed on the
  original, while the port verifies under route B (the defect sits in premise G16). Port-introduced:
  P-1 (quadratic `summarize_outputs`, fixed), P-2 (T10's allocation under several workers; addressed 2026-10-09 by a verified inline `SmallVec`: `barrier` from up to +36% to +4–10%, `port-audit.md` §6.4).
  No refinement-level defect was found in the progress core, and the probe (`port-audit.md` §6.4) saw
  none in the operator library or the transport.
- **Fidelity** (`port-audit.md` §6): the module harness (56/56 identical traces), and on a fork of
  timely whose progress tracking is the port: timely's test suite (32 tests), 15 examples with 1 / 2 / 4
  workers (51 runs, equal output), PR #813's stamp scenarios (15 runs, equal), the random probe (5,000
  runs per side, equal; 0 frontier and 0 progress-sequence violations), end-to-end throughput within a
  few percent, `barrier` (pure progress tracking) within 10% after the P-2 fix.
- **Not done, and why.** D6 step 4 (the capability ledger: a linear ghost token per capability, 2–3
  days, low odds of a defect: #813 changed only the stamp layer, which is covered); D7 route A (the
  joint behavior discharging G16 and H, 1–2 weeks; would catch T-E3 in the proof); D7 3c (the parent's
  gate admitting non-local children); T-E4 (#186, needs D6); D8's Differential / Materialize runs; the
  rest of P-2 (a stored length, blocked by Verus's type-invariant rule, or `unsafe` inline storage).

## 0.2 A18-6: the progress channels on the run theorem (2026-10-30, branch `run-theorem`)

`causal_t` asks every scheduled event to be admitted by the state it runs from. Its transport part, a
receive of a progress update taking the head of its FIFO queue (G2), is now derived from a run
(`src/protocol/Timely/run.rs`, `../raftrs/roadmap.md` §3 A18). The schedule is the run's events in the
order they began (the library's `stamp_sched`; a stamp is the real time at which the call that recorded
the event began). G2 becomes a contract about one channel and one update, `fifo_ok`: the `r`-th update a
worker receives from `from` is the `r`-th update `from` sent, and the sending event began earlier. The
fold's queues are then always the updates sent and not yet received (`chan_ok`, `queues_ok`), and
`theorem_run_timely` concludes `causal_t`, the Combined behavior and frontier safety after every event
of the run, with every event of every worker run once.

What stays a premise over the run's schedule is the rest of `causal_t` (`iface_t`): G5 (a `PerformOp` has
a legal decomposition), G16 (the parent's frontier and records) and the capability pool (a `RecvCap`'s
capability is in it). These are the operators' and the parent scope's interface contracts. The pool
could become per-message only if the log recorded which data messages a `PerformOp` minted; it does not.
15 items, 0 errors, no trigger notes.

## 1. Progress

| Phase | Content | Status |
|---|---|---|
| D0 | The spec and its safety proof in Verus (port of the Isabelle Combined model; a signed-multiset library; the timestamp laws as a trait) | **Done 2026-10-03** (spec and proof); the model-checkability review by inspection written 2026-10-04: `../spec/timely-spec.md` (verdict: model-checkable, with `propagate_all` the one closure; no departure from the Isabelle model tightens an action; invariant name table in its §8). `src/protocol/Timely/`, 13 modules, about 5,300 lines, 0 errors on the pinned and the rolling Verus, 0 auto-trigger notes. 2026-10-01: `zmset.rs`, `order.rs`, `justified.rs`, the exchange protocol (`exchange.rs`, `exchange_inv.rs`, `exchange_safety.rs`: `theorem_exchange_safe`). 2026-10-03: `finsum.rs`, `image.rs`, `graph.rs`, the propagation model (`propagate.rs`, `propagate_safety.rs`: `theorem_propagate_safe`), the view's monotonicity and `InvMsgInGlob` (`exchange_mono.rs`), and the combined protocol (`combined.rs`: `theorem_combined_safe`, Isabelle's `alw_safe_combined`). Departures from the Isabelle text, all widenings or proof devices: `is_path_sum` ranges over all path sums, not the minimal antichain (the statements get stronger); could-result-in includes equality by definition (reflexive at every pointstamp, needed since the exchange order ranges over all of `int × T`); `cm_all` is defined by counts without the `change_multiplicity` guard (`InvMsgInGlob` does the guard's work); `propagate_all` is a chain of `propagate` steps ending with empty worklists; the forward-implication multiset of a path replaces the inductive `loc_imps_fw`; `find_witness_from_frontier` and the `implied_frontier` results are not ported (not needed for safety); Isabelle's binary `justified_add` / `justified_with_add` inductions became one minimal-entry argument each |
| D1 | Port: `timely/src/progress/` compiles inside the crate, with its diff-1 ledger | **Done 2026-10-03** (the compile step; D2 brings the modules into `verus!`). `src/ports/timely/`: the nine `progress/` files and `order.rs` seeded by `scripts/port_seed_timely.py`, 97.8% verbatim of 4,125 lines, 91 rewrites all on `use` lines, paths and `#[derive]` lists (no statement changed); `shims.rs` (941 lines) supplies columnar (same layout), smallvec, serde markers, itertools, the logging types, `Push`/`Pull`, `Schedule`/`Activations`, `Worker`/`ProgressMode`. Compiles with 0 errors and 0 port warnings; local gate all green (rolling 2529 verified, 0 trigger notes). **Harness and baseline 2026-10-04** (`scripts/bench/timely/`, the raft-rs shape: one body, cargo against the original, `verus --compile` against the port): differential test 40/40 byte-identical traces (ChangeBatch, MutableAntichain, Tracker, Subgraph with toy children in both progress modes); micro-benchmarks: port never slower in steady state, 20–35% faster on tracker / subgraph, attributed entirely to T10 by a third build (original + Vec-backed smallvec); T10 costs 10× on short-lived one-element structures (5 → 55 ns). Ledger, probe, results: `port-audit.md` §4–§6 |
| D2 | Exec obligations and panic-freedom | **Done 2026-10-04** (exec layer). All ten files of `src/ports/timely/` are inside `verus!`: 238 items, 0 errors, 0 trigger notes; verified: every leaf module, `reachability::propagate_all`, `broadcast::send` / `recv` (the SendUpd / RecvUpd actions), `subgraph::step` (the body of `Schedule::schedule`) with its five actions, under `Tracker::wf` / `Subgraph::wf`. Trusted at D2 (the rows of `port-audit.md` §3.2 / §4.3): the constructors (`allocate_from`, `build` / `assemble`, `summarize_outputs`), the child interface (`PerOperatorState::schedule` / `shut_down`, the cells' guards, the activations handle, the channel), logging. Findings: D2-1 (`i64` delta accumulation can overflow; the original wraps), D2-2 (`into_option` / `as_option`'s debug check is a precondition), D2-3 (the premature-shutdown panic is inside the trusted child call). T15: `()` → `Root`. Verbatim 83.2% (raft-rs A2: 91%; the T13 files are 68% / 33%). Harness 40/40, benchmarks at the D1 baseline. What D3 inherits: the constructors' contracts (the dataflow's summaries), the counting half of G5, the three obligations |
| D3 | Instrumentation and coupling: every `schedule()` closes its segments; the operator contract trusted | **Done 2026-10-04** (started the same day). Done: the abstraction `src/ports/timely/alpha.rs` (`port-audit.md` §4.4): trait-level specs of `less_equal` / `results_in` / `followed_by`, the `TimestampLaws` trait proved for `u32` / `u64` / `usize` / `Root` / `Product`, location numbering with its inverses, the multiset views (batches, antichains, the tracker as `PConfig`), the tracker's connectivity as the spec's `Dataflow` with `lemma_dataflow_wf`. Then (2026-10-04, later): `ChangeBatch`'s functional contracts, `compact` / `update` / `extend` / `drain` / `drain_into` keep or add to the signed multiset `zmset_of` exactly while the batch's total magnitude fits an `i64` (finding D2-1 becomes a theorem with that bound), and leave canonical form (keys distinct, each entry its key's count) for a lawful key type (`key_laws`; G9 for `Product`); the invariant `wf_ord` threaded through every container; 362 items, 0 errors; harness 40/40. Finding D3-1 (a lone zero entry survives `compact`; `is_empty` is one-sided). Then: the `i64` bound as a sticky ghost flag on the batch (`exact`; the headroom assumption is "the flags stay set") instead of a hypothesis on every caller; `MutableAntichain`'s functional contract (`tracks`: the frontier lists the minimal positive elements of the updates' multiset; `update_iter` returns the spec's `frontier_changes`; `rebuild`'s greedy pass proved with G4; `requires_rebuild`'s shortcut proved sound), 387 items, 0 errors; harness 40/40; G10 (`clone_of`). Then: `key_laws` for `(Location, T)` (G9 spec impls of `Location` / `Port`); `once` obeys the iterator laws; the heap's `pop` / `peek` state the minimum (`Reverse`'s order spec); 390 items. **Propagate refinement DONE (2026-10-04, evening):** the tracker carries a ghost trace of spec configurations and two sticky flags (`exact`, `guarded` = G5); `propagate_all` (as three passes) extends the trace by `next_cm` chains (one per run of pointstamp changes) and `next_propagate` steps (one per worklist run), with the invariant `refines` (`port-audit.md` §4.4); `theorem_propagate_safe` applies to the trace; G11 (constructor). **Combined-model worker DONE (2026-10-04, night):** `propagate_all` also ensures the Combined view (`cm_all` of the pending batches, then the spec's `propagate_all` to empty worklists); `Subgraph` carries the ghost log (`LAction`: PerformOp / SendUpd / RecvUpd / Propagate), its views and segment ends, with the invariant `logs` (the views run along the log and end at the worker's view `lview`), inside the gate (root scope, local children) and while exact; `step` appends one segment per `schedule()`; `Progcaster::recv` reports the messages received; G12, G13. 480 items, harness 40/40, verbatim 81.7%. Model-checkability review of D0 written (2026-10-04, `../spec/timely-spec.md`; no spec change recommended). **Constructors' contracts DONE (2026-10-04, late):** `Builder::add_node` / `add_edge` state what they record; `allocate_from` / `Builder::build` state the tracker's tables as the builder's (`tables_of`, G11 extended); `lemma_builder_dataflow` proves `dataflow_of(tracker) == builder_dataflow(builder)`; `build_tracker` (T17) carries the builder-filling lines of `SubgraphBuilder::build` with the contract that the tracker's dataflow is the children's declared summaries plus the `connect` edges (preconditions G14); `assemble` ensures `dataflow() == dataflow_of(tracker)`; `dataflow_of_parts` made a function of the in-range summaries (`port-audit.md` §4.4). **D3 complete.** Next phase: D4 (composition: all workers' logs + the transport's FIFO ⇒ a `c_behavior`, then `theorem_combined_safe`) Next phase: D4 (composition: all workers' logs + the transport's FIFO ⇒ a `c_behavior`, then `theorem_combined_safe`) |
| D4 | Composition: N worker certificates + FIFO progress channels + a causal schedule ⇒ `FullSpec` ⇒ frontier safety | **Done 2026-10-05** (started the same day). **Core DONE 2026-10-05:** `src/ports/timely/compose.rs`: the inputs (`Comp`: the dataflow, `n`, each worker's views and log, the initial capabilities, a schedule of `Local { p }` / `RecvCap { p, x }` events, the `PerformOp` decompositions), the global configuration after `k` events (`cconfig_at`: `temp` / `prop` from the views, the FIFO queues from the logs' send/receive entries, `glob` / `caps` / the data pool replayed), the hypotheses (`certs_ok` incl. G15, `fifo` = G2, `sched_ok` incl. causality and G5's `legal_performop`), `theorem_compose` (⇒ `c_behavior`) and `theorem_compose_safety` (⇒ `safe_combined` after every event); 36 items. Port side: `Subgraph::logs` also fixes the first view (`init_view` with the injected `records`), `initialize`'s injection is the verified `inject_initial` (T18, the ghost log's start), `lemma_worker_cert` hands `certs_ok`'s per-worker clauses over; G11 states the fresh tracker's configuration, G13 `init_ready`. Spec widened: the two non-emptiness guards dropped (`spec/timely-spec.md` §5 row 9). **Output coupling DONE (2026-10-05):** the tracker's pushed changes are the implications' frontier changes (`pushes_since`), the scope's ghost `told` per input equals `frontier_mset(imp)` (`outputs_ok`, in `logs`), and `theorem_frontier_output` states where that frontier stands. **D4 complete**; the host-level reading of the hypotheses is `port-audit.md` §4.5 |
| D5 | Fidelity: differential testing on timely's examples, benchmarks, a runnable host | **Done 2026-10-08** (the fork, timely's tests, examples, stamp scenarios, the probe, throughput; P-1 fixed, P-2 addressed 2026-10-09; `port-audit.md` §6.4). harness and module-level baseline done 2026-10-04 (D1 row; `port-audit.md` §6); the fork, timely's examples and the real worker not started |
| D6 | The capability discipline verified (`capability.rs`, the counters, `builder_rc`), discharging the operator contract for operators built through it | **Closed 2026-10-08 after steps 1–3a** (step 4 not done, §0.1). **started 2026-10-07** (design: D6 against the code, below; the youngest code on the path, PR #813's stamps). **Step 1 DONE:** fourteen `dataflow/` files seeded verbatim and compiling (`port-audit.md` §4.13; T30, T31). **Finding D6-1** (`port-audit.md` §4.14): records sent under an empty capability set through an exchange pact are never delivered (`pushers::Counter` swallows the flush; #813 broke its premise); witnessed on the pin (0 of 3 delivered, controls 3 of 3, causal patch 3 of 3); found while stating the counters' contracts. **Step 3a DONE:** `pushers::Counter` verified against the invariant its own flush gate relies on (`CountCell`, InvCell semantics; T32); **D6-1 confirmed by the verifier**: on #813's code one obligation fails (`count_inv` at the data push's `release`), with the pre-#813 premise it verifies (`port-audit.md` §4.15); excluded in the crate by G18. **Step 2 DONE** (48d95622): the stamp's contracts (`port-audit.md` §4.16; T33). **Step 4 (the capability ledger) deferred** (user, 2026-10-07, on the recommendation below): D5 first |
| D7 | Nested scopes: the spec extension (a verified scope is an operator of its parent), `Refines`, child 0 | **Closed 2026-10-08 at route B** (assume-guarantee; 3c and route A not done, §0.1). **started 2026-10-05** (design §3.3.1). **Step 1, spec half DONE 2026-10-05:** `src/protocol/Timely/exchange_ext.rs` (the nested exchange: external classes `src` / `tgt`, `Deliver` / `Accept` with the environment premises, `RecvUpd` applying the inner part, `InvRecordCount` for inner pointstamps, `inv_ext_dom`, the vacancy chain with the external cases, `inv_msg_in_glob_ext`; 21 items) and `combined_ext.rs` (`c_next_ext`, `c_invs_ext`, `theorem_combined_safe_ext` for every record not at a scope output; 8 items); `exchange.rs`'s four record-count proofs factored into per-pointstamp count lemmas (the flat statements unchanged). The port-half work order is §3.3.2 (2026-10-05). **Port half, scope side DONE 2026-10-05** (`port-audit.md` §4.8): `Accept` in the ghost log, `local_step` over the external classes, the view's inner part, the gate lifted to scope inputs, `accept_frontier` / `harvest_inputs` / the node-0 drain arms coupled (a harvest is operator 0's `PerformOp`, so no separate `Harvest` action); the flat composition instantiated with no external pointstamps. **Composition over the nested model DONE 2026-10-07** (`port-audit.md` §4.9): `Comp.e`, the `Deliver` event, `accept_ok` / `deliver_ok` and the scope guards in `sched_ok` (G16, G17), `theorem_compose` ⟹ `c_behavior_ext`, `theorem_compose_safety` ⟹ `safe_combined_ext`, the D4 statement as the root-scope corollary; the instance lemma `lemma_ext_of_wf` (node 0 blank ⟹ `Ext::wf`), carried by `Subgraph::wf` from `build_tracker`. **Step 1 complete.** Step 2 re-read against the code (§3.3.3, 2026-10-07): a scope is a non-local child, so step 2 is the safety of its output report (`internals`), not G5 in `TOuter`. **Step 2, part 1 DONE 2026-10-07** (`port-audit.md` §4.10): the model lemma (`scope_out.rs`), `table_complete` widened to the scope's inputs, the tracker's output side coupled (`outview.rs`: `outs_since` through the drains and `propagate_all`), the scope's invariant `scope_out_ok` in `logs`, and `Subgraph::lemma_scope_output` (the report covers every inner record, except what a scope input's pointstamp covers through the scope summary). `to_outer` monotone for the instances. **Part 2 DONE 2026-10-07** (`port-audit.md` §4.11): the table's completeness reaches the scope (one row per location in `summarize_outputs`, `allocate_from` split so the call is verified and only the row distribution trusted, T28; the flag through `build_tracker` / `assemble` into `Subgraph::wf`); `lemma_scope_output` no longer assumes the table complete. T-E1 / T-E2 rerun: the same obligations fail, now the first link of the chain to the scope's report (a refinement finding at the scope's boundary). The gate's `outputs == 0` lifted (no proof change). **Step 2 complete** except the composition-level wrapper (a worker's view right after its `Propagate` equals the tracker's), which step 3 states with the two levels. Step 3 designed against the code (§3.3.4, 2026-10-07): assume-guarantee, the parent model gains a non-local operator with its own channel (3a), a joint behavior discharges both sides' premises (3b), then the port (3c) and the experiments (3d). **3a DONE 2026-10-07** (`spec/timely-spec.md` §10): `exchange_nl.rs` (23 items: two-channel record count, the vacancy chain with the second channel's case closed by `prem_h`, `InvMsgInGlob` for the receipt the behavior takes) and `combined_nl.rs` (9 items: `theorem_combined_safe_nl` for every record under `prem_h` at every state; the flat model the instance with an empty second channel, `lemma_flat_is_nl`). 3b, first part (2026-10-07): the `Refines` laws as trait specs (`spec_minimum`, `spec_to_inner`, `spec_summarize`; T29) and `refines_laws` proved for the identity and `Product`. **Route B chosen (user, 2026-10-07):** step 3 stated assume-guarantee with G16 and H as the interface premises (§3.3.6, `port-audit.md` §4.12); the joint behavior (route A) deferred. **3d, first part, DONE 2026-10-07:** the harness's nested scope (cfg 5 / 6, `Subgraph<u64, Product<u64,u64>>` inside `Subgraph<(), u64>`), 56/56; T-E3 run: witnessed on the patched original (12/16, timely's premature-shutdown panic), the port verifies (the violated statement is G16, a premise under B). Next under B: 3c (the parent's gate admitting non-local children, their `extract_progress` logged), the WCC example; route A later |
| D8 | Evaluation and the bug link: #654 replayed, Differential's examples and Materialize on the verified core | **Closed 2026-10-08**: the evaluation material is §0.1 and `port-audit.md` §6; Differential / Materialize not run. Earlier: The bug survey is done (2026-10-05, `historical-bugs.md`): no historical bug in the root-scope core; the replay candidates are #654 and #383 (one `summarize_outputs` contract, T-E1/T-E2, feasible before D7), #360 (after D7's scope inputs), #186 (after D6) |

Phase 1 of the pilot (`../case-studies/selection.md` §3, time-boxed to one or two weeks) is §5 below; it
takes pieces of D0, D1 and D8 and ends with a go/no-go.

## 2. The correspondence: spec ↔ code

This section is the Timely counterpart of `../raftrs/coupling.md` §1–§4, written before the fact. It is
the design the phases execute, and it will be rewritten from the code once D3 closes.

### 2.1 The spec (D0): the Isabelle Combined model, one worker at a time

The model has a global configuration; as for Raft, the ghost log is per worker, and the composition theorem
(D4) rebuilds the global one. Per-worker state (`'p` is the worker, `'loc × 't` the pointstamp):

| Isabelle field | Meaning | Lives in the worker's certificate as |
|---|---|---|
| `c_caps p` | the worker's capabilities, a signed multiset of pointstamps | `caps: zmset<(Location, T)>` |
| `c_temp p` | progress updates performed and not yet broadcast | `temp` |
| `c_glob p` | the worker's conservative view of all pointstamps in the system | `glob` |
| `c_pts`, `c_imp`, `c_work` (one `Propagate.configuration` per worker) | tracked pointstamps (`= glob`, `InvGlobPointstampsEq`), implications, worklists, each per location | `imp`, `work` (`pts` is `glob`) |
| `init p` | the worker has completed one propagation | `init` |
| `c_msg p q` | FIFO list of progress messages from `p` to `q` (global) | the network of the composition |
| `c_data_msg` | multiset of capabilities carried by in-flight data messages (global) | the network of the composition |

The six transitions of `Next'` (Combined.thy), each one ghost-log label:

| Action | Guard | Effect |
|---|---|---|
| `PerformOp(Δneg, Δmint_msg, Δmint_self)` | `Δneg ≤ caps`; `minting_self`: each self-minted pointstamp has a `≤` capability held; `minting_msg`: each message-minted pointstamp has a `<` capability held; the change is non-empty | `caps += Δmint_self − Δneg`; `data_msg += Δmint_msg`; `temp += Δ` |
| `RecvCap(loc, t)` | `(me, (loc, t)) ∈ data_msg` | `caps += (loc, t)`; `data_msg −= …` |
| `SendUpd(tt)` | `γ = temp ↾ tt ≠ 0`; `justified(caps, temp − γ)` | append `γ` to every outgoing progress queue; `temp −= γ` |
| `RecvUpd(from)` | `init`; the queue from `from` is non-empty | pop its head `M`; `glob += M`; `cm_all(M)`: for each `(loc, t)` in `M`, `change_multiplicity(loc, t, M#(loc,t))`, which updates `pts` and adds the frontier change of `pts(loc)` to `work(loc)` |
| `Propagate` | — | `init := true`; `propagate_all`: repeat `propagate(loc, t)` for a globally minimal worklist entry until all worklists are empty: `imp(loc) += work(loc)#t · t`, and every successor's worklist gains the frontier change of `imp(loc)` pushed through `summary(loc, loc')` |
| stutter | — | — |

The pointstamp order of the exchange protocol is could-result-in: `(l, t) ≤ (l', t') ⇔ ∃ s ∈
path_summary(l, l'). results_in(t, s) ≤ t'`. The dataflow is a locale: locations, a summary antichain per
ordered pair, `results_in` monotone and compositional, and **no proper cycle with a zero summary**
(`no_zero_cycle`, needed for antisymmetry). This last assumption is what Timely only warns about (G1).

What D0 has to build that the Raft spec did not need:

- a **signed-multiset library** (`zmset<T>`: `Map<T, int>` with finite support; `+`, `−`, `zcount`, image,
  positive part, `frontier` = minimal elements with positive count, sums over finite sets of workers and
  locations). The Isabelle proof lives on these; the SMT pain will be the sums over workers, the Timely
  counterpart of Raft's quorum counting;
- a **timestamp trait** carrying the laws the proof uses: a partial order compatible with a total `Ord`
  (what `timely::progress::Timestamp` promises in its doc comment), `results_in` monotone in both arguments
  and compositional, `followed_by` associative, the zero summary neutral. The proof is generic in `T`; the
  laws are trusted for the instances (`usize`, `Product`, `()`), as `PartialOrder`'s are for `HashMap` keys
  in raft-rs;
- the **model-checkable shape** is judged by inspection (`../feedback-abstract-spec` rule): finite workers,
  finite locations, timestamps and summaries bounded in a small instance. `propagate_all` as a `while` is
  the one place to watch: the spec keeps it as the reflexive-transitive closure of `propagate`, as the
  Isabelle `NextPropagate'` does. The review itself is `../spec/timely-spec.md` (2026-10-04).

The safety proof is ported invariant by invariant from the Isabelle sources, in the same order: the
exchange invariants (`InvRecordCount`: `records = glob(q) + GlobalIncomingInfo(q)`; `InvCapsNonneg`;
`InvJustifiedGII`; `InvTempJustified`; `InvMsgInGlob`; `InvInfoJustifiedWithGII` for monotonicity), the
propagation invariants (`inv_implications_nonneg`, `inv_imps_work_sum`: `imp + work = frontier(pts) +
Σ_pred after_summary(frontier(imp(pred)))`), and the combination (`InvGlobPointstampsEq`,
`InvMsgCMConditions`, `inv_init_imp_prop_safe`, then `safe_combined`). Monotonicity of `glob`
(`SafeGlobMono`) comes along because `InvMsgCMConditions` rests on it.

### 2.2 The code: one worker's `Subgraph` at the root

A worker runs `Worker::step` → `Wrapper::step` → `Subgraph::schedule()` for each dataflow it holds. One
`schedule()` is, in order (`subgraph.rs`):

```
accept_frontier()        parent frontier changes → tracker source updates at child 0   (dead at the root)
harvest_inputs()         records entering the scope → local_pointstamp                   (dead at the root)
progcaster.recv(final)   every received progress message appended to final_pointstamp
propagate_pointstamps()  final_pointstamp drained into the tracker; propagate_all(); frontier changes
                         handed to children; shutdown candidates
activate children        child.schedule(), then extract_progress(): the child's consumeds / internals /
                         produceds → local_pointstamp (child.local) or final_pointstamp (!child.local)
send_progress()          Eager, or a blocking entry remains ⇒ progcaster.send(local_pointstamp)
```

The intended attribution, one row per site (the `[X]` / `→ M` / `⇒ A` notation of `coupling.md` §3):

| Site | Effect on the view | Attribution |
|---|---|---|
| `Progcaster::recv` | `final_pointstamp` grows by each received message, in channel order | opens one `Recv` group per message; the group stays open across `propagate_pointstamps` (the debt: `glob` is not updated yet) |
| `propagate_pointstamps`, drain of `final_pointstamp` into `Tracker::update` | buffered in `target_changes` / `source_changes` | still open |
| `Tracker::propagate_all` step 1 (`pointstamps.update_iter`) | `[glob += M]`, `[work(loc) += frontier change]` per message | ⇒ `RecvUpd(from)` × k, closed one message at a time (BR2-style ghost decomposition of one drain into k spec steps, in receive order) |
| `Tracker::propagate_all` step 2 (the worklist heap) | `[imp(loc) += …]`, `[work(loc') += …]` repeatedly | ⇒ `Propagate` (one Tick segment; the loop body is `propagate(loc, t)` iterated, `init := true` after the first) |
| `pushed_changes` → `children[n].shared_progress.frontiers[port]` | the output handed to operators | the **output coupling** (§2.4): each change handed to an operator is a frontier change of `imp` at that target |
| `activate_child` → `extract_progress` | `[temp += Δ]` where `Δ` = the child's drained consumeds (−), internals (+), produceds (+ at each edge target); `[caps += internals − consumeds]`; `[data_msg += produceds]` | ⇒ `PerformOp(Δneg, Δmint_msg, Δmint_self)`, one per child scheduled, under the operator contract (G5) |
| a `pullers::Counter` pull (`ConsumedGuard` drop) | the consumed count at `(target, t)` | ⇒ `RecvCap(target, t)` then `PerformOp(Δneg = (target, t))`: the message's capability arrives and is consumed in the same segment, so `caps` never holds a target pointstamp at a segment boundary; the data pool is the composition's network |
| `send_progress` with `must_send` | `local_pointstamp` emptied, one message on every outgoing queue, including the worker's own | ⇒ `SendUpd(tt = everything)`: `γ = temp`, and `justified(caps, 0)` is trivial. Without `must_send`: stutter |
| `Subgraph::initialize` | children's initial internals (`peers` copies of `T::minimum()` per output, `builder_raw.rs`) → `final_pointstamp` → `propagate_pointstamps` | the initial `glob = records` of `E.Init` (every worker computes every worker's initial capabilities locally), then the first `Propagate` (`init := true`) |
| `accept_frontier`, `harvest_inputs`, child-0 arms of `propagate_pointstamps`, `pushed_output`, `output_capabilities` | — | dead at the root scope (no inputs, no outputs); D7 |

Why this is a ghost-log case and not a direct-refinement one: a single `schedule()` closes `k + 1 + m + 1`
actions whose state changes are interleaved across four helper calls, `glob` is updated in a different
function from the one that received the message, and the Isabelle `RecvUpd` applies the message to `glob`
and runs `cm_all` atomically where Timely buffers twice (`final_pointstamp`, then `target_changes`). The
`local_pointstamp` buffer is Pattern 1 (deferred effects) and the per-message decomposition of one drain
is Pattern 3 (`../method/failure-patterns.md`).

### 2.3 Views (the α of the port)

| Spec | Code | View |
|---|---|---|
| `glob(loc)` | `Tracker.per_operator[loc.node].{targets,sources}[loc.port].pointstamps` (`MutableAntichain`) | the signed multiset folded from `updates` (compaction, the `clean` prefix and `maintain_bounds` are representation); the buffers `target_changes` / `source_changes` and `final_pointstamp` are debt inside open segments |
| `imp(loc)` | `…[loc].implications` | the same fold |
| `work(loc)` | `Tracker.worklist: BinaryHeap<Reverse<(T, Location, i64)>>` | the multiset of `(t, diff)` entries at `loc` |
| `temp` | `Subgraph.local_pointstamp: ChangeBatch<(Location, T)>` | the fold |
| `caps` | not a field of the progress core: the capabilities operators hold and the messages at their inputs | a ghost shadow `caps_g`, written at each `PerformOp` / `RecvCap`; the operator contract (G5) is what ties it to reality until D6 |
| `init` | `Subgraph` has run `initialize` | a ghost flag set at the first `Propagate` |
| frontier of a signed multiset | `MutableAntichain::frontier` (rebuilt from `updates` on demand) | `frontier(M)` = minimal elements with positive count; `update_iter`'s returned changes = the frontier delta |
| `summary(loc, loc')` | `Tracker.nodes` (target → source, the operator's connectivity) and `Tracker.edges` (source → target, summary `{0}`) | the locale's `summary`; `path_summary` is derived in the spec, never computed by the code (the code's `target_summaries` / `source_summaries` serve only scope outputs: D7) |
| `results_in`, `followed_by` | `PathSummary::results_in` (returns `Option`), `followed_by` | the trait of §2.1; `None` on overflow is G3 |
| `could-result-in` order | never computed by the code | spec-only |
| a progress message | `ProgressMsg<T> = (source, counter, ChangeBatch<(Location, T)>)` | the fold of the batch; `source` is the sender's rank; `counter` is unused by the proof (the channel is FIFO, G2) |
| a data message | `Message<T, C>` with a `Stamp<T>` (a multiset of timestamps) and a record count | `Δmint_msg` = `record_count` copies of `(target, t)` for each `t` in the stamp (an empty stamp mints nothing; a multi-element stamp mints once per element, as the puller's `ConsumedGuard` accounts it) |

The static graph (`reachability::Builder`) is built before the first `schedule()` and never changes; it is
the certificate's constant, as `voters` is for raft-rs.

### 2.4 The output coupling, from the start

A13's lesson (`../raftrs/audit-2026-09-30.md` F2) is that an output handed to the host must be coupled to
the spec on day one, not after an audit. Timely's output is the frontier change pushed into
`children[n].shared_progress.frontiers[port]`, which the operator later reads as its input frontier. D3
states, in the invariant, that every change pushed is a change of `frontier(imp(target))` made by the
segment that pushed it (done 2026-10-05 as `outputs_ok`: the ghost `told` per input is `frontier_mset(imp)`), and `theorem_frontier_output` (D4, done) lifts it: at any point of the schedule, the
frontier an operator on worker `w` has been told for `loc2` is `frontier(imp_w(loc2))`, to which
`safe_combined` applies.

### 2.5 What is different from raft-rs, and what carries over

Carries over unchanged: the method layer's shape (`Entry`, `replay`, segments, `wf`, `log_inv`,
`fully_closed`, `theorem_log_refines`, the composition skeleton `ds_at` / `causal`), the porting discipline
(`../raftrs/port-audit.md` §1–§2), the diff-2 lint, the finding discipline (the verifier first, the witness
after). The method layer is currently specialized to Raft's `LogField` / `ActionLabel` / `action_holds`
(`../theory/README.md` §3.2); D3 is the first test of how much of `ghost_log.rs` is generic and how much
has to be instantiated per protocol. Both outcomes are results for the paper.

Different: the network is **FIFO per pair** for progress messages (the Isabelle `c_msg` lists and the
`hd` / `tl` in `RecvUpd`), not a grow-only set as for Raft; the data messages are a multiset. The
composition's environment assumption is therefore the channel contract of `../case-studies/selection.md`
§2: per-pair FIFO, no loss, no duplication (G2). The ghost-log entry for a receive needs the sender's
identity and the position in its queue, which `Recv(src, m)` already carries.

## 3. Scope: the gate, the boundary rows, the trusted base

### 3.1 Inside the gate at D3

- one dataflow per worker, the root scope only (child 0 has no ports: `accept_frontier`,
  `harvest_inputs`, the child-0 arms and `pushed_output` are dead), with every child a **local leaf
  operator** (`child.local == true`, built by `builder_raw` / `builder_rc`; a child subgraph has
  `local == false` and goes to `final_pointstamp` without exchange, which the model has no step for: D7);
- any `Timestamp` satisfying the trait laws of §2.1; `Product` and `usize` are the instances tested;
- both progress modes (`Eager` sends every round; `Demand` sends when a scope-wide negative or a child-0
  statement is pending, which under the view of §2.2 is "send everything or stutter");
- `ChangeBatch` and `MutableAntichain` in full, including lazy compaction; `Stamp` with zero, one or
  several elements; `Antichain`;
- the `Tracker` in full but for the scope-output summaries; the `Builder`'s `is_acyclic` as a check at
  construction (G1) rather than a warning.

### 3.2 Boundary rows (G1–G8, provisional)

| # | Type | Issue | Resolution |
|---|---|---|---|
| G1 | host contract, checked at construction | the model assumes no cycle of zero summaries (`no_zero_cycle`; without it could-result-in is not antisymmetric and the exchange proof does not apply). Timely's `Builder::build` only prints "Cycle detected without timestamp increment" and proceeds | the port's gated constructor refuses a graph that fails `is_acyclic`; the check itself enters the verified region (it decides `no_zero_cycle` for the finite graph). This is the first verifier-flagged site to expect: the model needs a condition the code does not enforce. **Done 2026-10-05** (`port-audit.md` §4.7): `is_acyclic` verified to decide `no_zero_path` (T23), `build` refuses and sets the tracker's ghost flag (T24), `lemma_scope_no_zero_cycle` gives the model's `no_zero_cycle` from the flag and the strict-advance law `advance_law` (proved for `Root` and `Product`; for the integers it is G3's headroom hypothesis) |
| G2 | transport contract (composition) | progress messages between a pair of workers are delivered in order, exactly once (since A18-6 the per-channel contract `run.rs::fifo_ok`, from which the FIFO-head premise of `causal_t` is derived); data messages are delivered at most once each; **R8:** the channel's record `sent()` is the batches handed to the pusher, in order (what the output binding is stated against) | the `Progcaster`'s channel (`worker.broadcast`, `timely_communication`) is a mechanism under a written contract; the `counter` field is not used by the proof |
| G3 | spec widening or boundary | `PathSummary::results_in` returns `None` on overflow and the tracker drops that implication; the locale's `results_in` is total | either the spec takes a partial `results_in` and the safety statement is restricted to timestamps with headroom, or the port requires headroom as raft-rs does for terms. Decided in D0 |
| G4 | trusted trait laws | the `Timestamp` / `PathSummary` instances satisfy the laws of §2.1 (in particular `Ord` is a linear extension of `PartialOrder`, which is what makes the heap's pop a globally minimal worklist entry, the guard of `propagate`) | trusted for the std instances and `Product`; stated as trait specs so a user instance is checked where it is written in Verus |
| G5 | operator contract (until D6) | the batches a child reports at `extract_progress` are a legal `PerformOp`: consumeds are bounded by the messages it received, internals are minted from capabilities it holds (`≤`), produceds are minted under a held capability (`<` in the could-result-in order, which an edge of summary 0 to a different location gives) | trusted at D3 (the Timely analogue of raft-rs's storage trait); D6 verifies `capability.rs` and the counters so that every operator built through `builder_rc` discharges it; user code outside the capability API stays trusted **2026-10-16:** the consumeds half is now a recorded event: the hook in `extract_progress` writes one `RecvCap` mark per consumed message before the `PerformOp` segment (§10.1), and `legal_decomp`'s `neg ≤ caps` is checked against the capabilities those marks moved in |
| G6 | scope | `child.local == false` (nested scopes) and child-0 ports | outside until D7 |
| G7 | scope | `drop_dataflow`, logging (`TrackerLogger`, `ProgressLogger`), `validate_progress` (debug only), `Drop for Tracker` | logging shimmed as in raft-rs (T1); the rest outside |
| G8 | not a constraint | the `Scheduler` / `Activations` (which child runs when, `temp_active`, `maybe_shutdown`, the `incomplete` flags) | scheduling policy, not protocol state: unmarked, free |
| G9 | trusted derived impls (D3, 2026-10-04) | `Product`'s derived `PartialEq` / `PartialOrd` / `Ord` are fieldwise equality and the lexicographic order; the same for `Location` / `Port` when `(Location, T)` keys get their laws | Verus does not analyse `derive`; the port states the impls' specs (`PartialEqSpecImpl` / `OrdSpecImpl` in `order.rs`), and `key_laws::<Product<A, B>>` is proved from them. The compaction proof of `ChangeBatch` (`port-audit.md` §4.4) is conditional on `key_laws` |
| G11 | trusted constructor (D3, 2026-10-04) | `Tracker::allocate_from` delivers `refines`: the spec's initial configuration as a one-element trace, `exact` and `guarded` set, duplicate-free tables and an indexable shape (`structural`) | the constructor is iterator chains over the builder (trusted at D2 already); its postcondition now names what the refinement starts from |
| G12 | delivered batches exact (D3, 2026-10-04) | a progress message pulled from the channel has its `exact` flag set | the wire carries the entries; whether the sender's accumulation overflowed is the sender's flag, matched at composition (D4) |
| G13 | trusted constructor, scope (D3, 2026-10-04) | `Subgraph::assemble` delivers `logs`: an empty ghost log at the scope's initial view, `exact` set | construction is plain Rust (trusted at D2); the view's initial configuration is the tracker's (G11) |
| G10 | trusted clone (D3, 2026-10-04) | a timestamp's `Clone` is the value (`shims::ghost::clone_of`, T16) | Verus's `Clone` has no contract for a generic `T`; the integers and `Product` are `Copy`, so the claim is true of every timestamp the port runs with; a user type with a non-identity clone would be outside it |
| G15 | initialization (D4, 2026-10-05) | each worker's `initialize` injects the sum of all workers' initial capabilities (`peers` copies of `T::minimum()` per output, `builder_raw.rs`), holds its own share as `caps0[p]`, and its first logged action is `initialize`'s Propagate; the composition takes the injected records as `records0 = Σ_q caps0[q]` (`compose::certs_ok`) | the per-worker injection is recorded in the ghost field `records` (`inject_initial`); that every worker injects the same multiset and that it is the sum of what the workers hold is a fact about `builder_raw`'s initial capabilities, trusted at D4 (D6 territory) **2026-10-16:** "its first logged action is `initialize`'s Propagate" is an explicit premise of `theorem_compose_timely_t` (per log: `nsegs ≥ 1 ∧ seg_label(0) = Propagate`); it is what discharges the model's `init` guard on `RecvUpd` (§10.1) |
| G14 | construction-time shapes (D3, 2026-10-04) | `build_tracker`'s preconditions: each child's declared summary has one row per input naming only its outputs; each stashed edge names an existing output and input; child 0's shape is `(outputs, inputs)`; each child's edge list has one entry per output | the first two are Timely's own checks (the `assert!`s in `PerOperatorState::new`, the builder's `debug_assert!`s), the last two are how `build` constructs child 0 and the children; `build` is plain Rust (T13), so they are taken on trust at the call |
| G16 | parent environment (D7, 2026-10-07) | an accepted frontier change lies at the scope's inputs, only advances, keeps the view non-negative, and dominates every input record the worker has not yet seen consumed (`compose::accept_ok`); a delivered record lies at a scope input and is dominated by every worker's view (`compose::deliver_ok`) | hypotheses of `sched_ok` at step 1 (the shape of the spec's `next_accept` / `next_deliver`); step 3 discharges the domination clauses from the parent's `safe_combined` at the scope's input. That `d` lies at child 0's sources is a port fact (`accept_frontier` updates only `Source(0, i)`) not yet in the certificate **2026-10-16:** the delivery half is a recorded event: the hook in `harvest_inputs` writes `Deliver` then `RecvCap` marks per record counted at a scope input; `deliver_ok_c` is the `eadmits` of the `Deliver` mark under `causal_t` (§10.1) |
| G17 | scope wiring (D7, 2026-10-07) | no `PerformOp` mints at a scope input or drops at a scope output; no `RecvCap` takes a scope-output record; no initial capability at child 0 | how the scope is built: inner operators' ports are not node 0's, a harvest drops at the input and mints at its edges' targets, the parent (not an inner worker) consumes at the outputs, child 0 is `PerOperatorState::empty`. Stated beside G5 (`legal_performop`) and G15 (`certs_ok`); D6's discharge of G5 covers the inner operators |
| G18 | message stamps (D6, 2026-10-07) | a message carrying records carries a non-empty stamp (`pushers::Counter::push`, one tagged `assume`) | excludes D6-1: PR #813's empty `CapabilitySet` sessions break it, and with them the counter's flush gate (`port-audit.md` §4.14–§4.15); without the gate the verifier fails `count_inv` at the data push |

### 3.3 Nested scopes (D7) are not optional for the evaluation

Every iterative Timely computation (`iterate`, `feedback` with `Product` timestamps) is a child `Subgraph`,
and Differential Dataflow and Materialize are built on them. The flat gate of §3.1 covers acyclic root
dataflows and timely's flat examples; it does not cover the WCC example of the ITP paper. D7 is therefore
on the critical path of D8, and its design is the one piece of spec work that is ours:

- **A scope is an operator of its parent.** From the parent's view a child `Subgraph` reports consumeds
  (its child-0 source pointstamps, `[XXX]`), produceds (`[YYY]`) and internals (the frontier of its own
  outputs filtered through `output_capabilities`), with a summary `Refines::summarize` of its internal
  paths. The parent's proof needs exactly G5 of it. So D7 proves: a verified `Subgraph<TOuter, TInner>`
  satisfies the operator contract in `TOuter`, given the `Refines` laws (`to_inner` / `to_outer` monotone,
  `summarize` sound: `results_in(summarize(p), t) ≤ to_outer(results_in(p, to_inner(t)))`, the doc
  comment's "or at least produces times less or equal").
- **The inner scope is another instance of the theorem**, in `TInner`, whose child 0 is the parent: the
  parent's frontier changes arrive as source pointstamps at child 0 (`accept_frontier`, a `PerformOp`
  whose minting is justified by the parent's own safety), and records entering are harvested as messages
  at the inner targets.
- The end-to-end statement composes the two: the frontier an inner operator sees is safe with respect to
  pointstamps in the inner scope and, through child 0, to every outer pointstamp that could reach the
  scope's inputs.

This is the one place the paper can say the spec grew to cover an implementation feature the published
model lacks, and it is the obvious reviewer question ("the proof is for a flat graph; real dataflows are
nested"). It is scheduled after the flat proof so that the flat result stands on its own if D7 overruns.

#### 3.3.1 The D7 design, written before the work (2026-10-05)

Read against the code once the gate is to be opened, the design above is right in outline and wrong in
one place: the parent's frontier does **not** travel as a `PerformOp`. Four facts fix the shape.

1. **The inner model already has child 0's locations.** The builder adds node 0 with `outputs` inputs
   and `inputs` outputs, so the inner `Dataflow` numbers the scope's ports like any operator's, and
   the Combined model's `glob` / `imp` / `work` are defined there. What is dead at the root is only
   the code that acts on them. Child 0's *sources* are the scope inputs (where the parent's records
   enter), its *targets* the scope outputs.
2. **`accept_frontier` writes the parent's frontier straight into the tracker's `source_changes` at
   `Source(0, i)`, per worker, never through `local_pointstamp` and never exchanged.** In the view this
   is `glob(p)` at a child-0 source changing without a message. Each worker's parent reports its own
   frontier (the parent-level `imp` on that worker), so the inner `glob(p)` at child-0 sources is a
   per-worker quantity, not a share of a global record count. The exchange invariant
   `records = glob(q) + incoming(q)` cannot hold there as stated.
3. **The exchanged entries at child-0 locations are diverted to the parent, not applied.** `harvest_inputs`
   puts `+δ` at every target of the edges from `Source(0, i)` and `−δ` at `Source(0, i)` into
   `local_pointstamp`; these are exchanged; when any worker drains a `final_pointstamp` entry at a
   node-0 location it reports it to its parent (`[XXX]` consumed at a source, `[YYY]` produced at a
   target) instead of calling `Tracker::update`. So the inner tracker's `glob` at child-0 sources is
   only ever the parent's frontier (fact 2), and the scope's consumed / produced reports to the parent
   are exactly the exchanged child-0 entries. This ordering is the correctness argument of nested
   scopes: worker `q`'s parent learns that record `t` was consumed at input `i` (and may advance its
   frontier past `t`) in the same drain in which `q`'s inner tracker records `t` at the inner targets.
4. **The outputs side is `summarize_outputs`'s tables.** `propagate_all` maps every pointstamp
   frontier change at a location through `target_summaries` / `source_summaries` into
   `output_changes[o]` (`results_in` of the summary, dropped on `None`: G3), and `propagate_pointstamps`
   drains `output_changes[o]` through `to_outer` and the `output_capabilities[o]` antichain into
   `shared_progress.internals[o]`: the scope's held capability at output `o` is the frontier of
   `{results_in(x, s) : x a pointstamp, s a summary from x's location to o}`, in `TOuter`.

**The model extension (spec, ours; refined 2026-10-05 against the exchange proof).** The inner
instance is the exchange protocol with two classes of *external* pointstamps, `src` (child 0's
sources, the scope inputs) and `tgt` (child 0's targets, the scope outputs), given as predicates on
pointstamps (`exchange_ext.rs`; the flat model is the instance with both empty). The parent's
frontier needs no state of its own: it *is* `glob[q]` at the `src` pointstamps (fact 2). Then:

- `Accept(q, d)`: `glob[q] += d` at `src` pointstamps only, and the worker's propagation state takes
  `cm_all(d)` (the tracker's `source_changes`); guards: the view stays non-negative there and only
  advances (every positive entry of `d` is at or above a positive entry of `glob[q]`); the
  **environment premise**: the new view dominates every `src` record still unseen by `q`, i.e. every
  `t` with `records(t) − gii_at(q)(t) > 0` (delivered and not yet reported consumed at `q`);
- `Deliver(p, t)`: a record at a `src` pointstamp enters the pool for worker `p` (the data the parent
  put on `p`'s scope input); the **premise**: every worker's view dominates it (`pos_below(glob[q], t)`
  for all `q`, the parent's `safe_combined` at its target `(scope, i)` through `to_inner`);
- `harvest_inputs` is then the standard actions: `RecvCap` × δ (the pool entry moves to `caps[p]`) and
  one `PerformOp` by operator 0 with `neg` the delivered capability and `mint_msg` δ at each edge
  target for receiver `p`; the change is justified by `supported` (the `−δ` at the source lies
  strictly below the `+δ` at the targets in could-result-in), so no new justification rule is needed;
- `RecvUpd` applies the message's *inner* part to `glob[q]` and to the propagation state; the external
  part is the scope's consumed / produced report to the parent (fact 3), an output of the model;
- `PerformOp` mints nothing at `src` pointstamps and drops nothing at `tgt` ones, `RecvCap` takes
  nothing at `tgt` (inner workers never consume scope-output records; the parent does); on the
  instance, `tgt` pointstamps are terminal in could-result-in (`node0_blank`).

The invariants: `InvRecordCount` restated for inner pointstamps only; new, `inv_ext_dom`: every `src`
record still unseen by `q` is dominated by `glob[q]` (the shape of the two premises); the queued and
unsent changes are non-positive at `src` pointstamps (harvests only); `glob` is zero at `tgt`
pointstamps and non-negative at `src`. The vacancy chain (`glob` non-positive up to `t` ⟹ the
non-target records are, ⟹ vacant; receipt keeps vacancy; `InvMsgInGlob` for inner pointstamps) is
the Isabelle argument with one extra case per lemma, the `src` case discharged by `inv_ext_dom` and
the `tgt` case by closure. `safe_combined` keeps its statement for every non-target record.

*As proved (2026-10-05, `exchange_ext.rs` / `combined_ext.rs`).* The laws on the two classes are
closure laws, not terminality: the `tgt` class is upward closed in could-result-in (nothing leaves a
scope output; a later time at the same output is still `tgt`) and the `src` class downward closed
(nothing enters a scope input). Both follow on the instance from node 0 having no internal
connectivity. The flat model is the instance with both classes empty (`no_ext`). The exchange-level
proofs reuse the flat per-action lemmas where an action is unchanged (`PerformOp`, `SendUpd`,
`RecvCap`, and the queue half of `RecvUpd` through the flat configuration `flat_recv` plus a
"the view is irrelevant" lemma), and re-prove by cases only the four lemmas of the vacancy chain.

**Steps, with the acceptance for each.**

1. *Inner instance with scope inputs (environment premise).* Spec: `ext`, `AcceptFrontier`, `Harvest`,
   the two invariants restated, `theorem_combined_safe` reproved under the premise. Port: lift
   `inputs == 0` from the gate; couple `accept_frontier` (AcceptFrontier, per port, per entry), the
   node-0 arms of `propagate_pointstamps` (the diverted entries become the reports), `harvest_inputs`
   (Harvest, one per `(input, time)` entry, the `+δ` / `−δ` pairs). The premise enters `certs_ok` as a
   per-worker, per-input clause. **Acceptance: the inner theorem under the premises, and the three
   paths coupled.** (T-E3, #360, is a step-3 experiment: at step 1 the premise is a hypothesis; only
   the composition of the two levels can fail when the set-up accepts the frontier too late.)
2. *Scope as an operator of its parent.* The scope's `consumed[i]` / `produced[o]` / `internals[o]`
   reports satisfy G5 in `TOuter`: `neg` ≤ held (the parent's capability at the scope's input is the
   record it delivered), `mint_msg` at the outputs justified by a held capability strictly below
   (an inner record at `x` with a summary `s` to `o`, and `summarize(s)` sound), `mint_self` the
   internals' frontier changes justified by the previous internals (the inner `imp`'s monotonicity
   through `output_capabilities`). This needs the `Refines` laws as trait specs (`to_inner` /
   `to_outer` monotone, `to_outer ∘ to_inner = id`, `summarize` an upper bound:
   `to_outer(results_in(to_inner(t), s)) ≤ results_in(t, summarize(s))`) and the output tables'
   contract (§4.5) read from the tracker: here the `allocate_from` glue closes. Lift `outputs == 0`.
   **Acceptance: the scope-as-operator lemma; T-E1 / T-E2 rerun and fail at `outputs_ok` /
   the G5 lemma, which makes them refinement findings.**
3. *Composition of the two levels.* The parent's `safe_combined` at `(scope, i)` discharges the inner
   premise; the inner theorem's output frontier is the parent's operator contract. End-to-end: an
   inner operator's told frontier is safe against inner pointstamps and, through child 0, against
   every outer pointstamp that could reach the scope's inputs. `Product<TOuter, TInner>` as the inner
   type, `Refines` for `Product` proved. **Acceptance: `loopdemo` / `iterative` in the differential
   harness; the WCC dataflow as the worked example.**

What this is not: it does not model the parent's capability layer (D6); G5 stays a hypothesis at
both levels; the exchanged child-0 entries are modelled as reports, not as pointstamps the parent
receives (that is the parent's `harvest_inputs` / `extract_progress` on its own level, covered when
the parent is itself an instance).

#### 3.3.2 D7 step 1, the port half: the work order (2026-10-05)

The spec half is in (`exchange_ext.rs`, `combined_ext.rs`; the D7 row). This is the code-side work
order, written against the port at `edd3c597` before the work, as §3.3.1 was; line numbers are that
revision's.

**What is already there.** `accept_frontier` (`src/ports/timely/progress/subgraph.rs:992`) and
`harvest_inputs` (`:1032`) are instrumented but frame-only: `self.inputs == 0 ==> *self ==
*old(self)` and `self.log == old(self).log`; the gate `gate()` (`:435`) is `inputs == 0 &&
outputs == 0 && all children local`. `propagate_pointstamps` (`:1140`) logs its `Propagate` and,
inside the gate, its drain loop cannot see a node-0 entry, so the `[XXX]` / `[YYY]` arms are dead
there. The log's segments close per `schedule()` (`:689`, `:809`); the per-worker certificates are
`certs_ok` and `sched_ok` (`src/ports/timely/compose.rs:222`, `:257`), whose clauses carry no
per-input premise yet.

**Work items.**

1. `gate()`: drop `inputs == 0`; keep `outputs == 0` and local children for this step (the outputs
   side is §3.3.1 step 2).
2. New log entries, one segment's worth each: `Accept` — the spec's `Accept(q, d)` (per port, per
   drained entry of `accept_frontier`; guard: the view stays non-negative and only advances); and
   `Harvest` — the spec's `RecvCap × δ` + one `PerformOp` of operator 0 with `neg` the delivered
   capability and `mint_msg` δ at each edge target (per `(input, time, δ)` entry of
   `harvest_inputs`, justified by `supported`).
3. The node-0 arms of `propagate_pointstamps` become the *reports*: a drained entry at a node-0
   source is `[XXX]` (consumed), at a node-0 target `[YYY]` (produced). The coupling states both
   that no tracker update happens for them (the code already diverts them) and that the values are
   the view's reports to the parent.
4. The environment premises into `sched_ok`: on `Accept`, the new view dominates every `src` record
   still unseen by `q` (the shape of `inv_ext_dom`); on `Deliver`, every worker's view dominates the
   delivered record. Both are hypotheses at this step; step 3 discharges them from the parent's
   `safe_combined` at `(scope, i)`.
5. Statement: the inner instance derives the extended theorem (`theorem_combined_safe_ext`: every
   record not at a scope output); with `inputs == 0` the flat D4 theorem stays a corollary (the
   `no_ext` instance).

**Acceptance.** Local gate green with the new obligations (baseline at `edd3c597`: 3251 verified,
0 errors, 0 trigger notes); the three paths coupled; `scripts/port_diff_timely.sh` unchanged on the
code diff (the instrumentation is the port's own files, diff-2). T-E3 (#360) stays a step-3
experiment: only the composition of the two levels can fail when the set-up accepts the frontier
too late.

#### 3.3.3 D7 step 2, re-read against the code: the scope's output report (2026-10-07)

Step 1 is complete (the D7 row). Read against the code before the work, as §3.3.1 and §3.3.2 were,
the step-2 plan of §3.3.1 is wrong in its framing and right in its ingredients. Three facts fix it.

1. **A scope is not a `PerformOp` of its parent's exchange.** `Subgraph::local()` is `false`, and
   the parent extracts a non-local child's progress into its *post*-exchange buffer
   (`final_pointstamp`, `subgraph.rs` `step`, the `if child.local { .. } else { .. }` arm). Each
   worker applies its own scope's reports to its own view; the parent never exchanges them. So the
   parent's view at a scope's ports is per worker and supplied by the scope, the mirror image of
   child 0 inside the scope (§3.3.1 fact 2). "G5 in `TOuter`" has no object: there is no parent-level
   decomposition to check.
2. **Two of the three reports are already the inner model's reports.** `consumeds[i]` and
   `produceds[o]` are the external parts of the inner exchange's messages, reported by each worker
   when its inner `RecvUpd` drains them (`[XXX]` / `[YYY]`, §4.8 of the audit). At the parent level
   they travel on the scope's own channel, the inner exchange, not on the parent's. Their meaning for
   the parent is step 3's business.
3. **The third report, `internals[o]`, is outside the model and is where the tables act.** In
   `propagate_all`'s drains, every frontier change `(t, d)` of a location's pointstamps is mapped
   through that location's table entries `(o, s)` into `output_changes[o]` at `results_in(t, s)`
   (dropped on `None`, G3). `propagate_pointstamps` then drains `output_changes[o]` through
   `to_outer` into the `MutableAntichain` `output_capabilities[o]`, and the frontier changes
   `filter_through` returns are `internals[o]`. The tables are `allocate_from`'s flattening of
   `summarize_outputs`'s result, the contract proved in §4.5 of the audit.

**Step 2, restated: the scope's output report is safe.** For every worker `q`, after its
`Propagate`, the frontier of `output_capabilities[o]` lies at or below `to_outer(results_in(u, s))`
for every inner record `(l, u)` not at a scope output and every path summary `s` from `l` to the
scope output `o`. This is what the parent needs from a non-local child (the counterpart of the inner
premise G16, discharged the other way round in step 3), and it is where a wrong table shows.

The proof chain:

- *Model (inner).* `out_mset(g, sum_to, pts, o)`, the multiset `Σ_l Σ_{s ∈ sum_to(l, o)}` of
  `results_in(·, s)` images of `frontier_mset(pts[l])`. Lemma: under `c_invs_ext`, for an
  initialized worker, every record `(l, u)` not at a scope output, and every path summary `s` from
  `l` to output `o`, a *complete* `sum_to` (every path summary dominated by a listed one) gives a
  positive element of `out_mset(.., o)` at or below `results_in(u, s)`. The steps: the vacancy chain
  gives a positive `glob[q]` entry `y ≤ (l, u)` in could-result-in; `pts[y.0]` holds `y.1`, so its
  frontier holds some `u'' ≤ y.1`; the path `y → l → o` has a listed summary `s*` below its sum;
  `results_in` is monotone in both arguments and composes (`Dataflow::wf`).
- *Tracker.* A ghost coupling for the output side, as `pushes_since` is for the pushed changes:
  what `output_changes` holds plus what was drained equals `out_mset` over the tracker's pointstamps
  with the tracker's tables (`target_summaries` / `source_summaries`), per output. Every frontier
  change in the drains already passes through the code that updates `output_changes`.
- *Tables.* `allocate_from` (G11) states that the tracker's output tables are the builder's table
  flattened, as `tables_of` does for `nodes`; `summarize_outputs`'s `table_complete` (proved,
  §4.5) then holds for them. The flattening stays trusted glue (the iterator chain), but the link it
  asserts becomes explicit and checked at the use.
- *Scope.* `output_capabilities[o]` tracks `to_outer` of the drained output changes; after the
  drain loop it is `to_outer`'s image of `out_mset(.., o)`. `internals[o]` are its frontier changes.
- *`Refines` laws as trait specs.* `to_outer` is monotone (proved for the identity instance and for
  `Product`'s outer projection). `to_inner` and `summarize` are not needed for this statement; they
  enter at step 3.
- *The gate.* `outputs == 0` is lifted (the inner theorem already excludes scope-output records);
  local children stay required (a non-local grandchild is step 3).

**Acceptance.** `theorem_scope_output` at the composition (every worker, after every `Propagate`);
the local gate green; the harness unchanged. T-E1 and T-E2 rerun with the bug in and
`summarize_outputs`'s completeness clause taken off its contract: `theorem_scope_output` fails, at
the table step. That makes them refinement findings in the sense of §4.6 of the audit: the bug breaks
a fact the end-to-end statement needs, not only a local contract.

*As found (2026-10-07, part 1).* `allocate_from` routes a scope input's row of the output table to the
scope summary (the scope's connectivity reported to the parent), not to `output_changes`. So the report
covers the inner records whose bound runs through a child's port; the ones whose bound runs through a
pointstamp at a scope input (the parent's frontier, accepted) are covered by the parent's own frontier
and the scope summary. `lemma_scope_output` states exactly this two-case bound; step 3 needs both halves.

**Step 3, restated.** The parent's model gains non-local children: their ports carry per-worker
views (`internals`, like child 0's `src` class inside) and their `consumeds` / `produceds` travel on
the child's channel. The parent's safety then holds under the premise that each worker's view at a
non-local child's outputs lower-bounds where the child's records can surface, which
`theorem_scope_output` discharges; the inner premise G16 is discharged from the parent's safety at
the scope's inputs. The two levels are one interleaved behavior, so the discharge is an induction
over a joint schedule, not a fixed point. T-E3 (#360, the frontier accepted too late) is run there.

#### 3.3.4 D7 step 3, against the code: the two levels composed (2026-10-07)

Steps 1 and 2 are in: the inner instance is safe under the parent's environment premises (G16), and
a scope's output report is safe (`lemma_scope_output`). Step 3 closes the loop. Read against the code,
three facts fix its shape.

1. **Parent to scope.** The parent's propagation hands the frontier changes at the scope's input
   `Target(c, i)` to child `c` (`shared_progress.frontiers[i]`, what the parent's `told` records:
   `told[i] == frontier(imp[i])`, D4). The scope's `accept_frontier` applies them, through `to_inner`,
   as `Accept` at `Source(0, i)`. So worker `q`'s inner view at the scope inputs is `to_inner` of `q`'s
   parent frontier at the scope's inputs as of `q`'s last `accept_frontier`.
2. **Scope to parent.** `extract_progress` of the non-local child writes `consumeds` (at `Target(c, i)`),
   `internals` (at `Source(c, o)`) and `produceds` (at the targets of `Source(c, o)`'s edges) into the
   parent's post-exchange buffer, per worker, never through the parent's exchange. `consumeds` and
   `produceds` are the external parts of inner messages as `q` receives them; `internals` are `q`'s
   output capabilities' frontier changes.
3. **Atomicity.** An inner operator's step puts its capability drops and its productions into one
   pre-exchange buffer, sent as one message. Worker `q` therefore learns a production at a scope
   output in the same `RecvUpd` in which it learns the drop of the capability that justified it.

**The model.** Assume-guarantee over the two proved models, not one flat model of both levels:

- *Parent side* (`exchange_nl.rs`, `combined_nl.rs`, new): the parent's exchange with a **non-local
  operator** `c`. Its steps (`NLStep(p, neg, mint_msg)`: consume at its inputs, produce at its outputs'
  edge targets) change the records like a `PerformOp` but put their statement on a **second channel**
  (`nlq[p][q]`, one queue per receiver) instead of `temp`; `RecvNL(p, q)` applies the head to `glob[q]`
  and the propagation state. Its outputs `Source(c, o)` are a per-worker class like the inner `src`:
  `NLInternals(q, d)` changes `q`'s view there. The record count becomes two-channel
  (`records = glob[q] + incoming(q) + nl_incoming(q)`, off the class); the vacancy chain gains the
  channel's case, discharged by the **premise H**: every positive entry of a statement in flight to `q`
  lies at or above a positive entry of `glob[q]` (the shape of `pos_below`).
- *Inner side*: `exchange_ext.rs` as is, with G16's premises.
- *Joint behavior*: a pair (parent configuration, inner configuration) linked by a coupling: the
  statements in flight to `q` are the external parts, mapped to the parent's locations and through
  `to_outer`, of the inner pre-exchange buffers and queues towards `q`; the scope's parent-level
  holdings at `Target(c, i)` are the inner records at `Source(0, i)` (through `to_inner`); `q`'s inner
  view at the inputs is `to_inner` of `q`'s told frontier at its last accept; `q`'s parent view at
  `Source(c, o)` is `q`'s output capability (step 2). Then H follows from the inner side (a production
  in flight is justified by a sender's capability strictly below it, fact 3, which `lemma_scope_output`
  bounds through `q`'s internals or `q`'s input frontier and the scope summary), and G16 follows from the
  parent side (the parent's safety at `Target(c, i)` and the told frontier's monotonicity,
  `exchange_mono.rs`). Each is used at a state strictly before the step that needs it, so the two
  discharges are one induction over the joint schedule.

Why not one flat model of both levels: it would carry two exchanges over the union of the two
pointstamp spaces and re-prove the Isabelle argument for it; assume-guarantee reuses both proofs and
both ghost logs, and adds one channel and one coupling.

**`Refines` laws needed** (trait specs, proved for `Product` and the identity): `to_outer(to_inner(t)) == t`,
`to_inner` monotone, and `summarize` an upper bound (`results_in(t, summarize(s)) ≤
to_outer(results_in(to_inner(t), s))`), the last for the scope summary's case of
`lemma_scope_output`.

**Stages, with the acceptance for each.**

- **3a, the parent side** (spec): `exchange_nl` / `combined_nl`, the two-channel invariants and
  `theorem_combined_safe_nl` under H. Acceptance: the theorem; the flat model the instance with no
  non-local operator.
- **3b, the joint behavior** (spec + coupling): the coupling above, H and G16 discharged, the joint
  theorem (the parent safe for every parent record and every inner record mapped out through the
  scope; the inner safe for every inner record and every parent record that can reach the scope's
  inputs). The risk is the told frontier's lag (fact 1: the inner view is as of the last accept); it
  is covered by the frontier's monotonicity, which the exchange's monotonicity invariants give.
- **3c, the port**: the parent's gate admits non-local children; their `extract_progress` into the
  post-exchange buffer is logged (`RecvNL` for consumed / produced, `NLInternals` for internals); the
  composition theorem over both levels' logs.
- **3d, the experiments**: T-E3 (#360, the frontier accepted too late), the differential harness with
  a nested scope (`loopdemo` / `iterative`), the WCC dataflow as the worked example.

#### 3.3.5 D7 step 3b, refined before the work: granularity and the coverage invariant (2026-10-07)

Worked through on paper against the code, the joint behavior of §3.3.4 needs two decisions first.

1. **A scope's step is one joint action.** Within worker `q`'s parent step the order is: the parent
   receives progress, propagates (the frontier told to the scope), schedules its children (the scope
   accepts, harvests, receives, propagates, and reports), and sends. The scope's `consumeds` and its
   new `internals` reach the parent's view in the same `extract_progress`. Split into separate model
   actions they would leave a gap (the parent sees an input consumed before it sees the internals that
   cover what the consumption produced) that the code does not have. The joint action is therefore the
   scope's whole step at `q`: the inner receipts and propagation, the parent's `NLRecv`s of the external
   parts and its `NLInternals`, at once. The parent's own actions and the other workers' stay separate.
2. **Coverage is stated on views, not records.** A production in flight to `q` may rest on an inner
   capability already dropped, its drop in flight too; `q`'s inner view still holds that capability
   (the inner record count), and `q`'s internals cover it. The invariant is: **every positive entry of
   `q`'s inner view is covered by `q`'s parent view.** An entry at an inner location is covered through
   the scope's outputs (`q`'s internals are the output view of `q`'s inner view as of its last step,
   and at the end of a scope step the inner view is that view); an entry at a scope input (the accepted
   parent frontier) is covered by the parent records at `Target(c, i)` whose consumption `q` has not
   seen, through the parent graph's summary at the scope node, which is `summarize` of the scope summary.

From the coverage invariant: `prem_h` (a production in flight to `q` is justified by a capability below
it, in `q`'s inner view by the record count, hence covered); and with the parent's safety, G16 (an
accepted frontier dominates what `q` has not seen consumed; a delivered record is dominated by every
inner view). Needed beyond §3.3.4: `summarize` monotone (a `Refines` law), and the parent graph's
summary from `Target(c, i)` to `Source(c, o)` holding `summarize` of every listed scope-summary entry
(what `Subgraph::initialize` reports; a hypothesis of the joint theorem at the model level, the port's
fact at 3c).

#### 3.3.6 D7 step 3 under route B (2026-10-07)

The user chose route B: state step 3 as assume-guarantee now, run the port and the experiments (3c,
3d), and return to the joint behavior (route A, §3.3.5, an estimated two to three weeks) later.

- **The interface.** The scope is safe under G16 (`theorem_compose_safety`, with `accept_ok` /
  `deliver_ok` in `sched_ok`); the parent is safe under H (`theorem_combined_safe_nl`, `prem_h` at every
  state); the scope's report is safe on its own (`lemma_scope_output`). G16 and H are the only facts
  each level takes from the other; the table in `port-audit.md` §4.12 lists, for each, the route-A
  argument that would discharge it.
- **What B cannot catch.** A bug in the order in which a scope accepts its parent's frontier and runs
  its children breaks G16 and nothing inside either proof. T-E3 (#360) is that bug, and it ran that way:
  witnessed on the original, verified on the port (`port-audit.md` §4.12). Under A the coupling "every
  child step of a scope step comes after the step's accept" would be an obligation of `step`, and
  the reordered code would fail it (expected, not yet run). This is the concrete case for A in the paper: B checks each level, A checks
  the protocol between them.
- **Order of work under B.** 3d first part done (nested harness, T-E3). Then 3c: the parent's gate
  admits non-local children, their `extract_progress` into the post-exchange buffer logged as the parent
  model's `NLRecv` / `NLInternals`, the parent's composition over its log with H as the premise. Then the
  WCC example (a nested `iterate` scope).

### 3.4 Trusted base (expected)

Verus; the transport (G2); the trait laws (G4); the operator contract (G5, shrinking in D6); the
`Scheduler`; serialization (`Bincode`, serde: the progress message is sent as the batch's fold, and the
encoding is a mechanism); the small wrappers the port introduces (as `../raftrs/coupling.md` §7.6).
Liveness, including the termination of `propagate_all` (the Isabelle model leaves it unproved too and uses
`while_option`), is not claimed; Verus's `exec_allows_no_decreases_clause` marks the loop.

## 4. Schedule

The main line is three steps (user, 2026-10-01): (1) write Timely's spec in Verus and prove it (D0);
(2) port the corresponding code to Verus (D1, D2); (3) apply the method (D3, D4, with D5 as the fidelity
evidence). Steps 1 and 2 are independent and run in parallel; step 3 needs both. D6–D8 widen the result
afterwards, as A7–A12 did for raft-rs; D7 repeats steps 1 and 3 for nested scopes.

Ordering principle as for raft-rs: the spec first, since it multiplies everything after it; the port in
parallel, since it is independent of the spec; anything that touches the method layer's generality (D3's
first contact with a non-Raft `ActionLabel`, D7's spec extension) gets a phase of its own.

### D0: the spec and the safety proof (4–8 weeks, the critical path)

1. `src/protocol/Timely/zmset.rs`: signed multisets over an arbitrary `T` as `Map<T, int>` with a finite
   domain, the operations the proof uses, and lemmas about sums over finite sets (the counterpart of the
   `lemma_replicator_count` family).
2. `src/protocol/Timely/types.rs`: `Location`, `Port`, the `Timestamp` and `PathSummary` traits with
   their laws as spec members, the dataflow locale as a struct of constants (`summary`, `path_summary`
   derived by a recursive spec over paths, `no_zero_cycle` as a predicate), could-result-in.
3. `src/protocol/Timely/exchange.rs`, `propagate.rs`, `combined.rs`: the configurations and the six
   actions of §2.1, `Init`, `Next`, `safe_combined`, written so that each action's guard and update is a
   finite, local predicate (model-checkable by inspection).
4. `src/protocol/Timely/safety_proof/`: the invariants in the Isabelle order (§2.1), as separate files per
   topic with each lemma carrying only the invariants it uses (the rlimit lesson of `spec/raft-spec.md`
   §7.3: opaque invariant bundles revealed only in leaf lemmas).
5. Acceptance: `theorem_safe_combined`, full-crate verification with zero auto-trigger notes on the
   rolling Verus; a written comparison of every Isabelle invariant to its Verus name (`../spec/timely-spec.md` §8).

Risk: the Isabelle proof uses Sledgehammer-discharged algebra on signed multisets and sums over `UNIV`;
the Verus cost of the same facts is unknown until the first invariant (`InvRecordCount`) is through. The
first two weeks of D0 answer that, and are also phase-1 deliverable 3 (§5).

### D1: the port (1–2 weeks, in parallel with D0)

1. `third_party/timely.lock` + `scripts/fetch_timely.sh` (done with this plan); the compatibility probe
   of `scripts/raftrs_compat_probe.py` run over `timely/src/progress/` (the script's root is hard-coded;
   generalize it). Measured by hand today: 75 closures, 76 iterator chains, 6 `unwrap` / `expect`, 12
   `Rc<RefCell<_>>` sites, 18 `SmallVec`, 7 `BinaryHeap`, 8 `dyn` in `progress/`.
2. `src/ports/timely/` mirroring `timely/src/progress/` file by file, with the transformations recorded
   in a diff-1 ledger under the existing categories where they apply (T1 logging shims, T3 combinators to
   loops, T6 sorting with a spec, T7 collection types, T8 formatting out, T9 one-offs) and new categories
   for what raft-rs did not need:
   - **T10** `SmallVec<[T; N]>` → `Vec<T>` (18 sites; the inline storage is an allocation optimization;
     measured in D5);
   - **T11** `columnar::Vecs<Vecs<Vec<_>>>` → `Vec<Vec<Vec<_>>>` (the four tracker tables; the columnar
     layout is a cache optimization; measured);
   - **T12** `BinaryHeap<Reverse<_>>` → a port-owned binary heap with a specification (`pop` returns a
     minimum under `Ord`); the worklist is the hot loop of `propagate_all`;
   - **T13** `Rc<RefCell<SharedProgress<T>>>` between a `Subgraph` and its children, and `Box<dyn
     Schedule>` / `Box<dyn Operate>` → a trusted child interface (`schedule()`, `take_progress()`,
     `push_frontier()`) with the operator contract G5 as its specification; the `PerOperatorState` keeps
     its shape;
   - **T14** `itertools::peeking_take_while` and `Peekable` in `propagate_all` step 1 → index loops over
     the drained, sorted batch.
3. Acceptance: the port compiles in-crate with `--no-verify`, the diff-1 ledger is complete, and the
   verbatim percentage is measured (raft-rs: 98%).

### D2: exec obligations and panic-freedom (1 week)

The aborts in `progress/` outside tests and doc examples: `subgraph.rs` 163 (children sorted by index),
563–564 (child 0's shape at `initialize`), 734 (a frontier reported to a shut-down operator: "Operator
prematurely shut down"), 800 / 812 (`validate_progress`, debug only); `reachability.rs` 179–180, 202–203
(debug asserts on shapes) and the four `unwrap`s of the worklist loop and the proposal merge;
`stamp.rs` 97 (`expect_singleton`); `frontier.rs` 314 / 319 / 798 (`TotalOrder` antichains have at most one
element, debug only). Each becomes `requires false` on `abort` and is either proved unreachable or flagged
with a precondition, in the A5 discipline. The one to watch is `subgraph.rs` 734: the model says a frontier
change can only reach a location whose implications are already non-empty; whether Timely can push a
change to an operator it has already shut down is a prove-or-find item.

### D3: instrumentation and coupling (3–5 weeks)

1. The views of §2.3 in `src/ports/timely/coupling.rs`; the `ChangeBatch` fold and the `MutableAntichain`
   frontier as functional specs on the ported types (the `compact` / `rebuild` paths change nothing in the
   view: these lemmas come first, since every later proof reads through them).
2. The method layer: either `ghost_log.rs` is generalized over a protocol trait (`LogField`,
   `ActionLabel`, `action_holds`, `label_compatible`), or a `ghost_log_timely.rs` is instantiated by copy.
   Decided by what the first attempt costs; either answer goes in `../theory/README.md` §3.2.
3. The sites of §2.2, in this order: `Propagate` (one site, no network), `RecvUpd` (the BR2-style
   decomposition of one `propagate_all` step 1 into k closes), `SendUpd`, `PerformOp` at
   `extract_progress` under G5, `RecvCap` at the puller, `initialize`.
4. The output coupling of §2.4 in the invariant from the first site on.
5. `inv = wf ∧ gate ∧ coupled ∧ graph_ok ∧ outputs_ok ∧ log_inv ∧ fully_closed`, `Subgraph::wf` includes it,
   fully closed at every exit of `schedule()`.
6. Acceptance: `lemma_worker_cert`: `inv ⇒ node_cert(log, graph, rank)`; the gate table of §3.1 as a
   configuration check in a gated constructor.

### D4: composition (1–2 weeks)

`theorem_compose` for Timely: N worker certificates, a FIFO network of progress messages per pair, a
multiset of data messages, a schedule that is a linearization of all workers' closes, and `causal` (a
received progress message is the head of its queue as sent; a consumed data message was produced) ⇒
`FullSpec(behavior_of(...))` ⇒ `safe_combined` at every step (`theorem_compose_safety`) and
`theorem_frontier_output` (§2.4). The index space is the worker rank, as for raft-rs (`rank` of §1.1 of
`../raftrs/composition.md`, with `peers` the universe).

Status 2026-10-05: the core is done (`src/ports/timely/compose.rs`, §1 row D4; since R7 (2026-10-16) `src/protocol/Timely/ghost_log_compose.rs`, the action-level route retired; the ledger is
`port-audit.md` §4.5). Differences from the plan: the schedule is a sequence of events, not of closes
(a `Local { p }` event performs `p`'s next logged action; the per-`schedule()` segments, `seg_ends`, are
not needed for safety, since every logged action is a spec action on its own); the capability side
(`caps`, the data pool, `glob`) is replayed from the schedule and the G5 decompositions rather than
carried in the certificates. `theorem_frontier_output` landed the same day (the output coupling: `port-audit.md` §4.5).

### D5: fidelity and performance (1–2 weeks)

The module-level harness exists since 2026-10-04 (`scripts/bench/timely/`, `port-audit.md` §6: 40/40
identical traces, the benchmark table with the T10 attribution build). D5 adds the fork and the examples.

1. **Differential testing.** The port is the `progress` module of a fork of timely at the pinned commit;
   both builds run timely's own examples (`barrier`, `bfs`, `pagerank`, `hashjoin`, `wordcount`,
   `distinct`, `exchange`, `unionfind`, `sequence`, `pingpong`; `loopdemo` and anything with `iterative`
   wait for D7) under several worker counts and seeds, with the progress trace (every `Progcaster` send
   and receive, every frontier change handed to an operator) formatted and compared field by field, as
   `scripts/bench/raftrs/diff.sh` does.
2. **Benchmarks.** The same examples, port vs. original, with the ghost code erased; `open-loop` for
   latency; the T10 / T11 / T12 substitutions measured separately, since each is a representation change
   the original made for performance.
3. **Host.** Timely's own worker loop is the host: the port replaces `timely::progress` in a fork; the
   `Scheduler` and the communication crate are untouched. This is also the adapter shell of the
   end-state (§6).

### D6: the capability discipline (2–3 weeks)

`capability.rs` (`Capability::new` increments `internal`; `delayed` requires `self.time ≤ new_time`;
`drop` decrements; `downgrade`), `pushers::Counter` (produced at each stamp element, times the record
count), `pullers::Counter` / `ConsumedGuard` (consumed on drop), `builder_rc::publish_progress` (the three
drains into `SharedProgress`). Proved: for an operator built through `builder_rc`, the batch it publishes
is a legal `PerformOp` given the capabilities it was handed. G5 narrows to "user logic does not forge a
`Capability`", which Rust's type system gives (the constructor is `pub(crate)`). The `Rc<RefCell<_>>`
buffers are T13 again; the capability's `Drop` is the one site where an effect happens in a destructor.

#### D6 against the code (2026-10-07)

Chosen by the user after D7 step 3 went to route B: D6 and D5 before route A, as the line with the
better chance of a new finding. Read against the pin (`9efd0107`), the code D6 covers is the youngest
code in the progress path: PR #813 (2026-08-18, unreleased; upstream master is still the pin) replaced
a message's timestamp by a **stamp**, a sorted multiset of timestamps, and lets an output session be
opened with a `CapabilitySet`: a message is then accounted once per stamp element on both ends, and
an empty stamp makes no progress claim at all. #817–#819 (2026-09-11/12) reworked the operator
library around it. The progress tracker did not change, so the Combined model needs no change: a
message of `n` records stamped `S` is `n` records at each element of `S`.

**The statement.** For an operator built through `builder_rc`, the batches `publish_progress` moves
into `SharedProgress` at the end of a `schedule()` decompose as a legal `PerformOp`
(`compose::legal_performop`): `neg` = the consumed messages (guards dropped) plus the capabilities
dropped, `mint_self` = the capabilities created, `mint_msg` = one entry per element of each sent
message's stamp at each edge target, every created capability at or above a capability or input
record held at the schedule's start, every sent element strictly above one. G5 then narrows from
"every child's batches are legal" to "operator logic reaches capabilities only through the API",
which Rust's privacy gives (`Capability::new`, `InputCapability::new`, `ConsumedGuard` are
`pub(crate)`).

**The ledger.** A ghost ledger per operator: the live capabilities per output (a multiset of
times), the live input guards per input (stamp × record count), the messages sent per output since
the last publish. Invariants: `internal[o]` is the live capabilities minus those at the last publish;
`consumed[i]` the guards dropped since; `produced[o]` the sent stamps × counts since. Every API method
keeps them: `Capability::new` / `delayed` / `downgrade` / `clone`, `InputCapability::delayed` /
`retain_stamp` / `retain_least`, `CapabilitySet::insert` / `try_delayed` / `try_downgrade`,
`Progress::give`, `ConsumedGuard`'s and `Capability`'s `Drop`. A capability or guard carries a linear
ghost token (`Tracked`); the two `Drop` bodies are the trusted rows (Verus does not verify `Drop`), each
stating that the token is returned and the batch updated by the same amount.

**What the proof must take from `give`.** `Progress::give` checks `valid(capability)` only under
`debug_assert!` (PR #689 downgraded it for performance). The proof needs it as a precondition: a
session opened with another output's capability mints an unjustified message (the #186 shape). So
the release build carries an unchecked obligation of the operator author; the port states it as
`give`'s `requires`, and T-E4 (#186) re-injects the misuse.

**Files** (diff-1 discipline, seeded by `scripts/port_seed_timely.py`): `dataflow/operators/capability.rs`
(617 lines), `dataflow/channels/{pushers,pullers}/counter.rs`, `dataflow/channels/pushers/progress.rs`,
`dataflow/channels/mod.rs` (`Message`; the byte encoding stays outside `verus!`),
`dataflow/operators/generic/builder_rc.rs` and `handles.rs`. The rest of the builder stack
(`builder_raw`, `Scope`, `Stream`, `Tee`, the pacts, the container traits) is shimmed as for the worker
at D1. The scope-boundary pushers (`enterleave.rs`'s `IngressNub` / `EgressNub`, `map_pointwise`) and
`feedback.rs`'s logic (`map_into`) come second: #813's commit message states their obligations
(pointwise maps keep multiplicities at boundaries; minimality restored only where the operator
accounts for itself), which become their contracts.

**Step 4 deferred (2026-10-07).** Worked out before starting: a capability's state is spread over
the `Capability` object, the `Rc`-shared internal batch it updates, and the operator's bookkeeping,
so proving "every minted capability is justified by one held at the schedule's start" needs a linear
ghost token per `Capability` matched by a ledger in the cell (vstd's `GhostMapAuth` shape), trusted
axioms for `Drop` and for "a live capability is counted", or a ghost parameter on `Capability::new`
(a signature change the port discipline does not allow). About two to three days, for code #813 left
unchanged apart from the stamp, which steps 2 and 3a cover. The design: the internal cell's ghost
component is the base (the capabilities live at the last publish) and the roots (times justified by
input records held), the invariant `zmset(batch) == live − base`, every positive entry rooted, and a
chain-collapse lemma at `publish_progress` (a capability minted from one minted in the same schedule
is rooted at the latter's root). D5 goes first: the real runtime with several workers, where the
remaining #813 surfaces (multi-element and empty stamps through exchange, feedback, enter/leave,
capture/replay) are exercised.

**Order.** (1) seed and compile; (2) `stamp.rs`'s order contracts (`insert`, `less_equal`,
`map_into`, `map_pointwise`, sortedness); (3) the counters and `Message::push_at` (produced / consumed
= stamp × count); (4) `capability.rs` with the ledger; (5) `give`, the input handle, `publish_progress`
and the theorem; (6) feedback and enter/leave; (7) T-E4, and D5's fork host with the examples under
several workers, which now also exercise multi-element and empty stamps.

### D7: nested scopes (3–5 weeks; design in §3.3)

Spec: the scope-as-operator theorem and the `Refines` laws; the child-0 rows of §2.2 come alive
(`accept_frontier` as `PerformOp` at child 0's sources, `harvest_inputs` as the messages at inner targets,
the `[XXX]` / `[YYY]` reports, `output_capabilities` as a `MutableAntichain` filter, `pushed_output` and
the scope-output summaries of `summarize_outputs`, which then enter the verified region). Port: `Refines`,
`Product<TOuter, TInner>` as a timestamp instance, `summarize`. Acceptance: `loopdemo` and `iterative`
examples in the differential test; the ITP paper's WCC dataflow as the worked example.

### D8: evaluation and the bug link (2–3 weeks, after D5; D7 for the Differential and Materialize parts)

1. **#654** (`../case-studies/selection.md` §3.1): PR #651 changed how operator connectivity is
   represented and Materialize's debug validator panicked; PR #658 fixed it. Replay: build the port's
   `reachability` against the #651 tree's connectivity representation and see which obligation fails
   (`validate_progress`'s "increment not supported by consumed or internal" is `PerformOp`'s `minting_self`
   / `minting_msg` guard in the spec's words, so the expectation is a G5 violation visible to the verifier
   once D6 is in). PR #327 the same way. The write-up follows the raft-rs rule: the verifier first, the
   witness after; a bug found by the authors' earlier work is not ours.
2. **Differential Dataflow** examples (`bfs`, `tpchlike`) with several workers and processes on the
   verified core (after D7); **Materialize** built against the fork, its own test suite as the functional
   check and a throughput comparison on one of its benchmarks as the performance check.
3. **Prior work**: the ITP paper names "a verified, executable variant of Timely Dataflow" as its
   authors' long-term goal. We do not ask them and do not wait on it (user, 2026-10-01): our work is
   ours whether or not a parallel effort exists. The paper writes "no public code-level proof found",
   checked once more against the public record before submission.

## 5. Phase 1 of the pilot: deliverables and the stop condition

From `../case-studies/selection.md` §3, instantiated:

1. **The boundary** (this document §2–§3): the code that is the progress core, the mechanisms and their
   contracts (G2, G4, G5, G8), the gate.
2. **The baseline**: timely's examples and Differential's `bfs` running on the pinned commit with several
   workers; `#654` replayed on the #651 tree (the validator panic reproduced) and absent on #658.
3. **One obligation stated against the abstract spec**: `RecvUpd` for one message in `propagate_all` step
   1, i.e. that `pointstamps.update_iter` on the drained batch is `glob += M` and `work += frontier
   changes` for the `MutableAntichain` view, including the lazy-compaction lemmas; and, from D0, the
   `zmset` library with `InvRecordCount` proved for `PerformOp` and `RecvUpd`. These two are the probes of
   the two unknowns (the view through `ChangeBatch` / `MutableAntichain`, and the SMT cost of signed
   multisets). **The D0 half is answered (2026-10-01):** the whole exchange safety proof went through in a
   day (§1), so the signed-multiset algebra and the sums over workers are within Verus's reach. The method
   that made it cheap: invariants stated by counts rather than multiset equality (no well-formedness side
   conditions), summands named as `spec fn`s returning closures (so proofs and specs share one closure
   term), and the Isabelle binary `justified_add` induction replaced by one argument about a minimal
   positive entry (`lemma_justified_sum`).
4. **Porting feasibility**: `progress/` compiling in-crate (D1 items 1–2) and the fork build of D5 item 3
   linking the ported module back into timely.

Stop phase 1 (per `selection.md` §3) if frontier safety itself would have to be trusted, which here means:
if T13 cannot be given a contract under which `extract_progress` closes `PerformOp` without trusting the
whole of `propagate_pointstamps`, or if the `zmset` sums are out of Verus's reach at the size of
`InvRecordCount`. Then sctp-proto replaces Timely as the non-consensus case study.

## 6. End state

A fork of timely at the pinned commit whose `progress` module is the verified port, usable by Differential
Dataflow and Materialize without source changes (the public API of `timely::progress` kept, as raft-rs's
was), with: the flat proof (D0–D4), the capability discipline (D6), nested scopes (D7), the differential
and performance evidence (D5), and the #654 replay (D8). The paper's claim: the first code-level proof of
Timely's progress tracking, generic in the timestamp type, covering the Rust implementation's batching,
lazy compaction, demand-driven sending and nesting.

## 7. Non-goals

- Liveness (`propagate_all` termination; a frontier eventually advancing).
- The communication crate and serialization; `drop_dataflow`; logging.
- Multi-threaded or multi-process verification: workers are sequential, the transport is a mechanism.
- User operator logic beyond the capability API (G5's residue after D6).
- A new proof of the abstract protocol's ideas: the Isabelle invariants are the template, cited as such.

## 8. Risks

| Risk | Where it bites | Mitigation |
|---|---|---|
| A parallel code-level effort by the ITP authors appears | the paper's novelty claim, not the work | accepted (user, 2026-10-01): we proceed regardless; the claim is written as "no public code-level proof found" |
| Verus cost of signed-multiset algebra and sums over workers | D0 | the `zmset` library first with `InvRecordCount` as the probe (phase-1 item 3); opaque bundles; split lemmas by topic |
| Generic `T: Timestamp` through the whole proof (raft-rs monomorphized) | D0, D3 | trait specs with laws; `usize` as the first instance if trait reasoning stalls, generalized after |
| T13: the `Rc<RefCell<SharedProgress>>` boundary | D1, D3 | the child interface is a trait with G5 as its contract, exactly the storage-trait shape; D6 verifies the other side |
| The method layer is Raft-specific | D3 item 2 | both outcomes are reportable; budget one week for the generalization attempt |
| Nested scopes need a spec the model lacks | D7, D8 | the flat result stands alone; the scope-as-operator design reuses G5 |
| Materialize's build and benchmarks are large | D8 | Differential's examples first; Materialize's test suite as the functional check |
| The worklist order (`Ord` on `T`) vs. the spec's minimality guard | D3 | G4 states it; `Product`'s `Ord` is lexicographic and compatible, checked in D0 |

## 9. Open questions to settle in D0 / D3

- **The four code-vs-model findings, assessed (2026-10-05; `port-audit.md` §4.6).** D3-1 (empty
  progress messages) is closed by the D4 widening. D2-1 (the `i64` accumulation) and G3 (the dropped
  implication on `results_in == None`) are harmless by a host argument, not by proof: each needs a stated
  host assumption or the partial-`results_in` spec to be closed. G1 (a zero-summary cycle is only warned
  about) is **closed by the gate (2026-10-05, `port-audit.md` §4.7)**: `is_acyclic` is verified to decide
  `no_zero_path`, `build` refuses a failing graph, and the model's `no_zero_cycle` follows with the
  strict-advance law (G3 for the integers); the witness of 2026-10-05 (`scripts/bench/timely/g1witness`:
  6 configurations, on the pinned original) saw no safety violation and a frontier stuck at `[0]` from the
  start, Timely's documented liveness failure. The `summarize_outputs` contract is **verified for soundness and
  completeness (2026-10-05)**, completeness under `single_source`, `node0_blank` and the ghost `exact` flag
  (G3); **T-E1 run** (the #651 bug fails the proof at its composition step) and **T-E2 run** (the synthetic
  dropped proposal fails the provenance obligation); `port-audit.md` §4.5. The `allocate_from` link (the
  frozen rows are the tracker's tables) is still trusted glue. These are contract findings in the
  refinement's vocabulary, not refinement findings: the tables are a premise of the model, read by no
  root-scope theorem; they become refinement findings with D7 (the parent consumes the child's
  summaries). Next: D7 (nested scopes), with D5 (fidelity) alongside.
- G3: partial `results_in` in the spec, or headroom as a precondition? (At D0: headroom; the port marks
  exactness lost on the `None` path. See the row above.)
- Does the Demand-mode rule (`is_global ∧ diff < 0 ∨ node == 0`) ever send a strict subset of
  `local_pointstamp`? Reading of `send_progress` at the pinned commit: no, it sends all or nothing. If a
  later version sends subsets, `justified(caps, temp − γ)` becomes a real guard and the operator-side
  unpublished buffers enter `temp`'s view.
- Are the four `unwrap`s in `reachability.rs` reachable (two are guarded by `peek`; two are in
  `summarize_outputs`, dead at the root)?
- Does `subgraph.rs` 734 (a frontier change for a shut-down operator) have a reachable path? The model's
  `change_multiplicity` guard suggests not, but shutdown is decided by `cap_counts == 0 ∧ implications
  empty`, which is a different test.

## 10. Refactor onto the common library (opened 2026-10-16)

The line closed (§0.1) before the common library existed (`src/protocol/ghost_log_*.rs`, 2026-10-14/15).
Its proof keeps its own log shape: `Subgraph::log` is a sequence of spec actions (`LAction`), with a
parallel sequence of views (`views`), the segment ends of each `schedule()` (`seg_ends`), the
frontiers told (`told`), the injected records, two flags, and in the tracker a trace of propagation
configurations (`trace`). The refactor makes it the third instance of the library, as Mako and kad are,
and measures what that buys. The branch `timely-1` was merged with `main` first (`bcc3b27a`; one Raft
rolling-split conflict taken from `main`, the README keeps both lines' rows).

**Accounting before** (ghost state beside the log): `Subgraph` — `views`, `seg_ends`, `told` (history
caches: H fails), `records` (the run's constant), `exact`, `tables_ok` (flags); `Tracker` — `trace` (a
component model), `exact`, `guarded`, `acyclic`, `tables_exact` (flags).

**Steps.**

| Step | What | Status |
|---|---|---|
| R1 | `src/ports/timely/glog.rs`: `TimelyP<T>` as a `LogProtocol`/`LocalInv` instance (state `LView`, fields `Temp`/`Prop`, labels = `LAction`, messages = progress multisets); one segment per worker action (`action_seg`, proved by the library's group lemmas); the bridge `actions_of` / `views_of` with `lemma_local_run_of_log`: a certified log yields the old `local_run`, so `compose.rs` is untouched at first | **Done 2026-10-16** (`68fdc4af`; 5 items) |
| R2 | The port writes `Entry` logs: `Subgraph::log: Seq<Entry>`, the instrumentation sites (`recv_actions`, the `PerformOp` pushes, `Accept`, the end of `step`) through `action_seg`; `views` and `seg_ends` go (H1: the view is the replay, the boundaries are the `Close` records); `spec_log()`/`spec_views()` become the bridge's views | **Done 2026-10-16** (`816b1d74`): eight sites through `action_seg` / `recv_segs`, `logs_core` = `log_inv` + `replay == lview`; `Progcaster::spec_source` gives the rank; rolling job on the tree 4459 verified, 0 errors, 0 notes |
| R3 | `told` as a log function: each frontier change handed to a child is a `Mark`; `outputs_ok` restated over the log. `exact`/`tables_ok` stay as flags (not histories); `records` stays as the run's constant (G15) | **Done 2026-10-16**: `LMark::Told { loc, time, diff }`, `told_at(log, i)` sums the marks at `i`; `outputs_ok` is stated over `told_at(log_of(), i)`; the hand-out loop appends a mark per change under the frame `view_frame_marks` (the log grows by marks only, kept certified by `lemma_marks_keep`); `propagate_pointstamps` ensures the Propagate segment followed by marks. glog + subgraph 75 verified, 0 errors |
| R4 | `Tracker::trace`: the propagation trace becomes a proof witness, not a field (as raft-rs's H3 removed the storage's `hist`) | **Done 2026-10-16**: `refines()` says the configuration is reachable (`reachable()`: some behavior ends at it); the four extension sites choose the behavior that reached the previous state and extend it; the stored trace, its frames and prefix clauses go. reachability + subgraph 166 verified, 0 errors |
| R5 | `compose.rs` over `Entry` logs directly (the bridge retired), then as an instance of `ghost_log_compose::ComposeProtocol` (dstep = the worker action applied to the Combined configuration, admits = FIFO + the operator contract + the scope premises) | **Done 2026-10-16** in two halves. *First*: `CompE` takes the workers' `Entry` logs (no views: they are the replays), `certs_ok_e` is the per-log certificate (`glog::log_inv` + closed + first action Propagate), `theorem_compose_e` / `theorem_compose_safety_e` / `theorem_frontier_output_e` reduce to the action-level proof through `comp_of` and the bridge; `Subgraph::lemma_worker_cert_e` delivers the certificate. *Second*: the Combined model's host events (`RecvCap`, `Deliver`) became **environment marks** in the worker's log, written by two trusted hooks, and the library gained `ComposeProtocolEnv` / `theorem_compose_env` (on `main`, `../raftrs/roadmap.md` T6); `src/ports/timely/compose_env.rs` is the instance (`TCfg`, `dinv_c`, `apply_action`, `estep`/`eadmits`, `theorem_compose_timely`, `theorem_compose_timely_t`). §10.1 below. |
| R6 | Measurement by the raft-rs accounting (`scripts/locality/timely_measure.py`), the framework row (`../theory/contract-framework.md` §8), the storyline evidence | **Done 2026-10-16** (below) |
| R7 | Layout as Raft's and Kademlia's: the log instance and the composition instance on the protocol side, the port keeping a bridge | **Done 2026-10-16**: `src/protocol/Timely/worker.rs` (the worker model `LView`/`LAction`/`local_step`/`local_run` and `init_pconfig`, over `Dataflow<T, S>`; `refine.rs` and `alpha.rs` re-export them), `src/protocol/Timely/ghost_log.rs` (the instance `TimelyP<T, S>`, `action_seg`, `told_at`, the marks and environment-mark lemmas), `src/protocol/Timely/ghost_log_compose.rs` (the `ComposeProtocolEnv` instance with `theorem_compose_safety_t` and `theorem_frontier_output_t` over `causal_t`); `src/ports/timely/glog.rs` is the bridge (type aliases fixing `S = T::Summary`, re-exports, `recv_segs` over the port's `RecvRec`). The action-level route (`compose.rs`: `Comp`, `GEvent`, `CompE`, `theorem_compose_e`) is retired: its output theorem is restated over the library's fold. |
| R8 | The output binding for progress messages as a theorem (the framework's obligation 2, `../theory/contract-framework.md` §1.2): what the worker handed its transport is what its log's `Send` records say | **Done 2026-10-16**: the channel shim carries the transport's record (`ProgressChannel::sent()`, uninterpreted; `push` appends the batch as the spec's multiset, `pull` leaves it; G2), `Progcaster::send` returns (ghost) whether a batch went out, and `Subgraph::logs_core` gains `spec_sent() == sends_of(log)` (`ghost_log::sends_of`: the `Send` records' messages in order), delivered by `lemma_worker_cert_e`. **What stating it exposed:** `send_progress` recorded a `SendUpd` whenever `must_send`, but the transport pushes only when the compacted buffer is non-empty (the spec's non-emptiness guard was dropped on 2026-10-04 for this very case, D3-1). A `SendUpd` with no transmission would put a message in the model's FIFO queue that no receiver ever consumes, so every later receive from that worker would fail the composition's queue-head premise and the theorem would hold of no real run. Now the segment is recorded exactly when the transport pushed; when it did not, the buffer's multiset was zero and the view is unchanged, so no segment is due. 2026-10-17: `sends_of` and its push / marks lemmas are the library's (`ghost_log_bind`), `ghost_log.rs` keeps the `TimelyP` wrappers. |
| R9 | The input binding for progress messages (the paper's IOMatch on the receive side): what the transport delivered is what the log's `RecvUpd` segments say, sender and sequence number included (the composition's FIFO premise reads both) | **Done 2026-11-01** (`4790d52f`): the channel shim carries the transport's record of what it delivered (`ProgressChannel::received()`, uninterpreted; `pull` appends each message as sender, sequence number and the spec's multiset, `push` leaves it; G2), `Progcaster::recv` ensures the records it returns are exactly the messages delivered (`recs_msgs`), and `Subgraph::logs_core` gains `spec_received() == recv_msgs_of(log)` (`ghost_log::recv_msgs_of`: the `RecvUpd` segments' messages in order), delivered by `lemma_worker_cert_e`. Before, the receive was bound only through the state: `recv`'s contract said the buffer gained the batches, while the labels' sender and sequence number were the proof's construction. |
| R10 | The child-report binding (IOMatch for the reports a child hands its scope), per activation | **Done 2026-11-01**: `extract_progress` returns (ghost) the report it drained (`ChildReport`: per input the consumed counts, per output the internal changes and the produced counts, each the entries that batch's `drain()` yielded, collected as the loops take them) and ensures the buffer gained exactly that report as pointstamp changes (`report_upds`: consumed counts negated at the child's inputs, internal changes at its outputs, produced counts at every target of the output's edges, in the code's order); `activate_child` ensures, inside the gate, for a lawful type and while exact, that its `PerformOp`'s delta is `batch_msg` of such a report. Port change: the non-last edge targets' `time.clone()` as `clone_of` (T16: the clone is the value, G10); `wrapping_neg_i64` states its `i64::MIN` case (the original's wrap); the T35 ghost result carries the report beside the log. **Per activation, not persistent:** the child's cell is `Rc<RefCell<SharedProgress>>`, mutated through `&self`, so no record of what the child exposed can grow on it across calls as `received()` does on the channel; the report exists within the call, and the contract states that the delta is the conversion of a report of the child's shape, witnessed in the body by the entries drained. A dropped batch, a wrong sign, a missed edge target or a wrong location fails the proof; that the cell held what the operator meant to report is the operator contract's side (G5). |

**Channels left unbound (2026-11-01).** The frontier changes the scope hands a child (`Told`): `outputs_ok`
ties the log's `Told` marks to the view's frontiers, and the code that writes the child's `frontiers`
batches records the marks at the same site, but no record of what was handed over exists to state the
equality against: the same shared cell, and a record per child would also need a trusted fact that the
children's cells are distinct. The parent scope's channels (the frontier changes `accept_frontier`
takes, the records `harvest_inputs` counts, the capabilities reported up) are bound by construction
only, as before.

R9 and R10 in the audit index (`audit-surface.md`, regenerated 2026-11-01): the case's own surface 804 →
817 lines (bindings +3: `received` ×2 and `spec_received`, placed beside `sent`; coupling +2: the
`logs_core` clause; trusted +8: the channel's record `received` and the trusted contracts that
state it, `pull` +4, `push` +1, the constructor `assemble` +1, and `wrapping_neg_i64`'s `i64::MIN` case); the instance gains `recv_msgs_of` (+10). R10's per-activation
binding is a step contract (`activate_child`), not part of the theorem's statement, so it adds nothing
to the index.

**Accounting after** (`scripts/locality/timely_measure.py` over the VIR of the refactored tree; the exec
files by line, the port's own proof modules by function role).

| Part | Lines |
|---|---|
| ghost state beside the log | `Subgraph`: `records` (the run's constant), `exact`, `tables_ok`; `Tracker`: `exact`, `guarded`, `acyclic`, `tables_exact`. No history: H holds (before: `views`, `seg_ends`, `told`, `trace` were histories) |
| the port's own proof modules (`glog`, `alpha`, `refine`, `compose`, `outputs`, `outview`, `acyclic`; 8,641 lines, 7,059 in items) | the instance `glog.rs` 359 (shapes and bridge 81, segment lemmas through the library's group lemmas 224, accessors 54); views 1,459 (definitions 305, laws and algebra 1,154); the action lemmas 1,866 (definitions 332, proofs 1,534); the composition 975; the output tables and the gate (D4/D7/G1) 2,400 |
| ghost lines inside the exec files (`progress/`, `order.rs`, `dataflow/`; the shims apart) | 7,472, of which refinement-related 1,620 (contract 163, proof 1,182, recording 24, spec/proof items 251) and ordinary 5,842 (panic and overflow freedom, the data-structure contracts of D2: `frontier`, `timestamp`, `order`, `change_batch`) |
| the spec and its safety proof (`src/protocol/Timely`, D0 and D7's extension) | 8,342 |
| covered exec code | 3,805 lines (the shims 1,318 apart); 309 exec functions, 279 verified bodies, 21 `external_body` (103 lines) |

Refinement only, implementation side: 7,059 + 1,620 ≈ 8,680 lines, 2.3 : 1 on the covered code
(raft-rs 0.9, Mako 0.8, kad 0.7). Timely pays more per covered line because the refinement is
deeper: the propagation algebra (`refine.rs`: a worklist run as the spec's `propagate_all`, 1,866
lines), the output-summary contracts (2,400) and the composition over a FIFO network with host
events (975) have no counterpart in the Raft ports. With the ordinary verification of the exec
files (5,842) the ratio is 3.8 : 1; with the spec and its safety proof, 6.0 : 1. The templated part
is the instance plus the recording lines, about 380 lines, 4% of the refinement proof (Mako 8%, kad
7%, raft-rs 29%): as for Mako and kad, the library removes the repeated statements, and the
reasoning that is Timely's stays.

What the refactor removed, in lines: `subgraph.rs` 2,836 → 2,913 with `glog.rs` added (456): the
views, segment ends and the told cache with their frames and extension lemmas went, the eight sites
now call `action_seg` / `recv_segs`, and the hand-out loop records marks; `reachability.rs` lost 115
lines of trace bookkeeping (the stored trace, its frames and prefix chains) for a `choose` at each of
the four extension sites.

Against the contract framework (`../theory/contract-framework.md` §8): `Couple` is `logs_core`'s
`replay == lview` under the gate, the exactness flags and the laws; `Segment`/`Close`/`LogInv` are
the library's (`group_ok_from`, one `Close` per worker action); `I(H)` is empty (a received message
carries its sender and FIFO position in its label); `Valid` is `TimelyP::enabled ≡ true`; the output
coupling is `outputs_ok` over the log's `Told` marks; the composition is the library's
`ComposeProtocolEnv` (`src/protocol/Timely/ghost_log_compose.rs`, §10.1; R7 moved it to the protocol side), the Combined model's host events being environment
marks of the worker's log.

### 10.1 Environment events as marks (R5, second half, 2026-10-16)

**The problem.** The Combined model (`src/protocol/Timely/combined.rs`, D7's extension) has two steps no
worker action performs: `RecvCap(p, x)`, a data message carrying capability `x` reaches one of worker
`p`'s operators (`data_msg −= (p, x)`, `caps[p] += x`), and `Deliver(p, x)`, the parent scope puts
record `x` on `p`'s scope input (`data_msg += (p, x)`). The code that performs them (the data
exchange, the pushers of the parent scope) is outside the verified progress core, so no segment of
the worker's log certifies them; the first-half composition (`compose.rs`) took them as `sched_ok`
hypotheses, that is, the schedule could insert them anywhere the premises allowed.

**The design chosen** (of two: a side channel of host events next to the logs, or marks in the
log). The events are **marks in the worker's log**, written by a trusted hook at the boundary where
the unverified component reports what it did, exactly as raft-rs's `Ready`/`Persisted` marks are. A
mark is not the component's own log entry; it is the verified core's record of an assumption about
the component, made at the point where the core *reads the effect* of the event. The library
(`ghost_log_compose.rs`, `ComposeProtocolEnv`) schedules a log's `Close` records and its environment
marks alike as events: a Close event runs `dstep` on its segment, a mark event runs `estep` under
`eadmits`. What the component is trusted for is `eadmits`, stated once per mark kind:

| Mark | Written by (trusted hook) | Reading of the code | `eadmits` (what the component owes) |
|---|---|---|---|
| `RecvCap { x: (target, t) }`, one per message | `PerOperatorState::extract_progress`, the consumeds loop, before the caller's `PerformOp` segment | the child reported `delta` consumed messages at `(target, t)`: each was a data message that reached it carrying that capability | `(me, x) ∈ data_msg`, `x` not a scope-output pointstamp |
| `Deliver { x: (src, t) }` then `RecvCap { x }`, one pair per record | `Subgraph::harvest_inputs`, the drain of `input_messages[input]`, before operator 0's `PerformOp` | `delta` records entered the scope at input `input` at time `t` (counted by the parent's pushers) and operator 0 takes them up | `deliver_ok_c`: `x` at a scope input, dominated by every worker's view (G16); then `RecvCap`'s clause |

A zero or negative count writes nothing. The marks are written only at closed points (`env_ok`, part
of `logs_core`; `lemma_env_marks_keep`), so the fold's node state is the same at the end of one event
and the start of the next. `extract_progress` carries the log in and out as ghost arguments (T35);
`activate_child`'s postcondition is `action_after_marks` (the RecvCap marks, then the segment);
`init_ready` says "no action yet" (`env_marks_after(empty, log)`) since `initialize`'s injection
runs the hook too.

**The instance** (`src/protocol/Timely/ghost_log_compose.rs`; written as `src/ports/timely/compose_env.rs`, moved by R7). `TCfg { g, e, n, caps0 }`; `dinv_c` the
shape facts; `apply_action` the Combined configuration after a worker action with the view the log
replays to (`PerformOp` through a chosen legal decomposition, `RecvUpd` popping the FIFO head,
`Accept` under `accept_ok_c`, `Propagate` setting `init`); `estep`/`eadmits` as in the table;
`lemma_step` through the library's `lemma_seg_facts` and the action-level proofs of `compose.rs`;
`theorem_compose_timely` = `theorem_compose_env` + `c_init_ext` of `dinit_c`.

**The receiver's flag.** The model's `RecvUpd` guard includes `init p`. It is not a fact of the
environment, so `theorem_compose_timely_t` does not ask it: `causal_t` is `causal_env` without the
flag, and `lemma_causal_of_t` discharges it from the certificates, given G15's clause that each log's
first segment is a Propagate: `lemma_init_flag` (the flag after `k` events is set iff one of the
worker's Propagate events ran among them, by induction over `ds_at_env`), `lemma_first_close_event`
(the first Close of a log is an event closing segment 0), `lemma_recv_after_propagate` (a RecvUpd
event's segment is ≥ 1, so the Propagate's Close lies before it), and the library's
`lemma_count_scheduled` (the worker's earlier event ran at an earlier step). The theorem's premises
are then exactly what the environment owes: the certificates (`certs_ok_env`: `log_inv`, closed,
`env_ok`), G15's first-Propagate clause, the schedule naming nodes with events left (`sched_ok_env`),
and `causal_t` (G2's FIFO head, G5's legal decomposition, G16's `accept_ok_c` / `deliver_ok_c`, the
pool's `(me, x) ∈ data_msg`).

**What stayed trusted.** The two hooks' readings of the counts (the table's third column), stated at
the hook and here; `initialize` running before the first `step` (G15, the trusted glue outside
`verus!`); the operator contract's other halves (G5: internals and produceds) still as premises of
`PerformOp`. Verified: `glog` + `subgraph` + `compose_env` + `compose`, 149 items, 0 errors, 0 trigger notes (2026-10-16).

## 11. The audit surface (A16 applied, 2026-10-17)

raft-rs's A16 (`../raftrs/roadmap.md` §3) applied to the port, as far as Verus allows (one upstream panic and one
near-limit proof, below); the ledger: `port-audit.md` §4.17.

- **The index.** [audit-surface.md](audit-surface.md) (roots: `theorem_compose_timely_t`, `theorem_frontier_output_t`,
  the scope's `lemma_worker_cert_e` and `logs`), checked in the rolling job. The port's own surface: 705 lines (771
  before), of which views 284 (`alpha.rs` 139, `shims.rs` 39, the tracker's 31 and the refinement module's 22 beside
  their structures, the scope's 22 with `lview`), scope 50 hand-written (the law bundles 18 in `surface/scope.rs`,
  `Subgraph::gate` / `view_exact` / `out_flags` 15 in `progress/subgraph.rs`, the acyclicity flag), coupling 25
  (`logs_core` / `logs` 18 in `progress/subgraph.rs`, the tracker's `refines` / `reachable` 7), bindings 45
  (`surface/bindings.rs` 21, the scope's `outputs_ok` / `out_pending` / `scope_out_ok` 19), trusted 301 (the contracts of
  the trusted items the closure reaches). Generated apart: `laws_hold` 50 (read as `gate.md`); structural 170 apart
  (the tracker's `frame_parts` and the `wf`s).
- **The directory.** `src/ports/timely/surface/`: `scope.rs` (the four law bundles of `alpha.rs` and the two of
  `outview.rs`), `scope_gen.rs` (`laws_hold`, generated), `bindings.rs` (the 21 spec functions of `outview.rs`, moved
  verbatim; `outview.rs`, 694 → 537 lines, keeps the lemmas and re-exports the names), `gate_schema.json`,
  `trusted.txt`. The port re-verifies as it was.
- **What stays where it was, and why.** Three things, each for a reason of Verus's, not of the method's:
  (1) the views stay in `alpha.rs` (1,825 → 1,756 lines: only the law bundles left it), a dedicated port-own file since
  D3. Moving its 49 spec functions to `surface/views.rs` (tried) pushed `summarize_outputs`'s final loop
  (`progress/reachability.rs`) over the default rlimit: that proof uses 28M of the budget's ≈30M on `main` already,
  and the move changed only the declaration order of the SMT context; with the budget doubled the solver wandered
  for over half an hour instead of failing. With the views back in `alpha.rs` the module verifies as before (110/0),
  so they are indexed where they are; (2) `gate`, `view_exact`, `out_flags`, `outputs_ok`, `out_pending`,
  `scope_out_ok`, `spec_sent` and the accessors read the scope's fields and are `closed`, as in kad; (3) `logs_core`,
  `logs` and `lview` were to move (the coupling to `surface/couple.rs`, the view generated from a schema, as kad's
  `inv_body` and `node_view_body`), and the attempt is withdrawn: any spec function over `Subgraph<TOuter, TInner>`
  defined in another module, as an inherent method or as a free function over `&Subgraph`, makes Verus 0.2026.10.12
  panic (`vir/src/sst_to_air.rs:510`, `Option::unwrap` on `None`, in that module's run and in the whole-crate run).
  kad's `impl Behaviour` in `surface/couple.rs` does not; what differs is `Subgraph`'s `reject_recursive_types`
  attributes and `where` bounds. Until the cause is found upstream, the three stay where they are and the index
  points at them; the worker view (`lview`, 10 lines) is hand-written and has no table.
- **The trusted manifest.** `surface/trusted.txt`: every `external_body`, `assume_specification` and `uninterp` of
  `src/ports/timely`, 128 items on 87 lines (71 external bodies, 13 uninterpreted hooks and transport records, 3 std
  specifications; no `admit`), each with its reason; `scripts/trusted_manifest_lint.py --port src/ports/timely
  --manifest src/ports/timely/surface/trusted.txt` in the lint job. 189 of the 301 trusted lines are `shims.rs`'s
  (the cells, heaps and columnar containers timely builds on, which vstd does not specify); the two environment hooks
  of R5b are in `progress/`.
- **The laws as a table.** `surface/gate_schema.json` (the generator's `predicate` form) → `surface/scope_gen.rs`
  (`laws_hold`, the 22 conjuncts verbatim, each with its id, kind and explanation) and [gate.md](gate.md): 5 clauses
  say the traits' methods are specified at all, 17 are the laws (the two partial orders, the summary monoid, the
  action). The table names the configuration gate (`Subgraph::gate`, 5 hand-written lines: the root scope with local
  children) and `view_exact` beside them: together they are what every theorem of the port assumes. The laws are
  theorems for `u32`, `u64`, `usize`, `Root` and `Product` (`alpha.rs`); for any other `Timestamp` type they are the
  assumption.

Nothing here changes the proof or its result; it changes where a reviewer looks. Of the four cases, Timely's
surface is the least gathered: a near-limit proof and an upstream panic kept its views and its coupling in the
files they were in. The index is what makes that acceptable: it says where each item is.

*Revised 2026-10-18 (A17).* With the index unfolding the port's own opaque predicates, rooting the scope's
`pub fn`s and `Schedule` impl and the host-implemented timestamp traits (`Timestamp`, `PathSummary`,
`PartialOrder`, `Refines`: 20 method declarations), and unfolding the trusted contracts, the port's own
surface is 804 lines (views 332, scope 61, coupling 31, bindings 79, trusted 301), not 705. The `Operate`
methods of the scope (`set_external_summary`, `get_internal_summary`, ...) are shells outside `verus!` and
do not appear: they are the host's entry, trusted as such (`port-audit.md` §3).

*A17b (2026-10-18).* The second review found the D6-1 gate (`assume(record_count > 0 ==> stamp.len() > 0)`
in `Counter::push`, G18) absent from the trusted manifest, which the scanner did not look for; it is listed
now, as the kind `assume`, and the manifest's line for `record_count` no longer says "nothing relied on": the
flush accounting of `Counter::push` relies on its contract. The index now resolves the library's trait
declarations to `TimelyP`'s implementations (`action_holds`, `cfg_ok` with `no_zero_cycle`, ...: instance 108
→ 219 lines, spec +56); the own figure stays 804.

## 12. StateMatch in the one format (2026-11-22)

The format is `theory/contract-framework.md` §8.4. Timely was in its shape except for the marks. StateMatch is one
equation in `Subgraph::logs_core` (`progress/subgraph.rs`), `replay(init_lview, log) == lview()`, and the worker's
view `LView` has two fields, both computed from the code: `temp` from the pre-exchange buffer, `prop` from the
tracker with every pointstamp change it has received applied at once. So there is no tie. What changed (form only):
- *Marks.* `lview`'s two fields carry `// [code]`.
- *`replay_fields_inv(&self, s)`* beside `lview`, `true` with its reason; `logs_core` states it after the equation.
- *What the rest of `logs` is.* `outputs_ok` binds what the log says each child was told (`told_at`) to the view's
  frontiers: the output to the children, IOMatch's kind. `scope_out_ok` is the code's own invariant (`code_inv` in
  the format): the scope's output capabilities are the image of the tracker's output view. Their names are kept;
  `logs`' doc comment says which is which. The sends and receipts (`spec_sent`, `spec_received`) are IOMatch.
- *The condition.* The equation holds under `laws_hold && gate && view_exact`. Unlike quinn's and Qdrant's
  conditions, it reads premise flags (PREMISE in §8.3's census: `exact`, the tracker's exactness): the view is the
  model's only while every accumulation has been exact. The view itself reads none of them (the lint forbids it).
- *The lint* has a `timely` row. *The audit surface:* `replay_fields_inv` is classed as coupling
  (`audit_surface.py`), and the index is regenerated (coupling +1).

The field table, generated (`python3 scripts/statematch_lint.py timely --table`):

| `LView` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `temp` | code | `batch_msg(shape, self.local_pointstamp@)` | | |
| `prop` | code | `cm_all(dataflow_of(tr), pconfig_of(tr), pending_view(tr).add(inner_part(ext_of::<TInner>(shape), batch_msg(shape, self.final_pointstamp@))))` | | |

Verified: the Timely modules, 1,144 verified, 0 errors, as at `main`. No proof changed.

Negative controls (each mutant of `progress/subgraph.rs`, all Timely modules verified):

| Mutant | Result | Where it fails |
|---|---|---|
| `lview`'s `temp` read as the empty multiset | 3 errors | `activate_child`, `send_progress`, `step` |
| `lview`'s `prop` without the post-exchange buffer | 4 errors | `accept_frontier`, `propagate_pointstamps`, `lemma_inject_initial_end`, `step` |
| `scope_out_ok`'s first clause replaced by `true` | 2 errors | `lemma_out_propagate`, `lemma_scope_output` |

**Gate (2026-11-22).** On `2eb67966`, clean and pushed (`main` `d025b77f` is in it): format, lint, test, rolling,
mako, drift all pass; rolling 10,489 verified, 0 errors (as on `main`); 0 trigger notes; the audit surface matches
every index. Logs in `~/gate-logs/timely-statematch-2eb67966`. Not merged into `main`.

## 13. The I/O records on the library's `IoRec` (A24, 2026-11-23)

Until now the two records of the progress channel were uninterpreted functions of the trusted channel
(`ProgressChannel::sent()`, `received()`), and the trusted `push` / `pull` stated the equations on them. So "the
record gains exactly what crossed" was an assumption about the transport, in the transport's own words; the other
cases state it on the library's record (`protocol/ghost_log_io.rs`), in verified code around a trusted forwarding
call (contract-framework §8.5).

**As built.**
- `Progcaster` holds the records: `gsent: Tracked<IoRec<ZMset<(int, T)>>>` and `grecvd: Tracked<IoRec<(int, int,
  ZMset<(int, T)>)>>` (ghost fields, erased; ledger: a T13-style addition to the struct, no executable change).
  `Progcaster::sent()` / `received()` read them; their types and every contract above them
  (`Subgraph::spec_sent`, `spec_received`, the bindings in `logs_core`) are as they were.
- `Progcaster::send` crosses the batch it is about to hand over (`batch_msg(shape, the compacted buffer)`), then
  calls the pusher: record before hand-out. `Progcaster::recv` crosses each delivered message (sender, sequence
  number, the batch's reading) as it is taken from the puller.
- The trusted `push` and `pull` state nothing about a record any more: they are forwarding calls. `push` keeps its
  premise (SB-3: the batch handed over reads as the message the log records) and `pull` its contract on what the
  transport delivers (well-formed, of this dataflow, exact: G2). The two uninterpreted functions are gone from the
  trusted manifest (128 items in 95 lines).
- The constructor (`Progcaster::new`, plain Rust) makes the records with `Tracked::assume_new()`; nothing is known
  of their content at the start, as nothing was known of the channel's.
- Lint (`scripts/io_boundary_lint.py`): the case is listed (wrappers `send`, `recv`; fields `Progcaster.gsent`,
  `grecvd`), and the transport's two calls are raw hand-overs allowed only inside them (`.channel.push(` in `send`,
  `.channel.pull(` in `recv`). `ghost_fields_lint.py`: both fields of kind `IO`.
- Controls (`scripts/timely/negative_controls.py`), each rejected: a hand-over with no crossing (`tmio-send`), a
  crossing of another batch (`tmio-content`), a delivery with no crossing (`tmio-recv`), a delivery recorded under
  another sender (`tmio-recv-content`); the record extended outside the wrappers (`tmio-lint-cross`), the pusher
  called outside `send` (`tmio-lint-raw`).
- Verified at the default rlimit: `progress::broadcast` 3, `progress::subgraph` 64, 0 errors, no trigger notes.

**Scope, stated.** Data messages between operators have no record: they are outside the progress protocol's spec
(the spec's messages are the progress updates), as before.

**Not done here** (the two further levels the other cases have, to decide):
1. *The equation at the step.* The subgraph's steps state the lifetime bindings (`logs_core`: the record equals the
   log's sends / receipts, under the gate), not `sent_gains` / `recvd_gains` per step; the step-contract checker's
   row for Timely is not strict.
2. *The run model on the records.* `protocol/Timely/exec.rs` reads what was sent and received off the log
   (`sent_upds`, `recvd_from`), and its network premise (`net_fifo`) is over those. Stating it over the records
   (the channel delivers, in order, what the pushers were handed) needs the records at each call boundary in the
   run and a bridge from the bindings to the log's events.

**Gate.** Green on `f09b37bc` (origin/main `f9d87fe9`), six jobs: 10,567 verified, 0 errors, 0 trigger notes; the
audit surface matches the regenerated index; step contracts no new gap. Logs: `~/gate-logs/timely-io-f09b37bc`.

## 14. IOMatch at the step: strict, and against the log in the library's words (§8.6 of the contract framework, 2026-11-24)

§13 left the step level open: the records were crossed in `Progcaster::send` / `recv`, but `Subgraph::step`, the one
step of the case, stated only `wf`, `logs` and the log's growth. It now states both halves.

**As built.**
- *Frames.* `accept_frontier`, `harvest_inputs`, `propagate_pointstamps` and `activate_child` ensure
  `self.progcaster == old(self).progcaster` (they do no I/O; their loops already carried it). `send_progress` ensures
  the receive record as it was and the send record as it was or one batch longer. `Progcaster::send` ensures, whatever
  the batch's reading, that a batch handed over is one message the send record gained (until now its equation on the
  record was conditional on an exact buffer).
- *Half 1 at `step`.* `sent_gains(sent0, sent1, gain(sent0, sent1))` and the same for the receive record: the records
  gained what the call handed to the transport and what the transport delivered to it. The call returns neither, so
  the gains are named as the records' own suffixes (as Qdrant's `apply_entries` does).
- *Half 2 at `step`, equal.* `io_bound()` is the guard of `logs_core` (lawful types, the gate, an exact view).
  `io_step(o)`: `sent_equal(.., as_is, sends_of(log1).skip(|sends_of(log0)|))` and `recvd_equal(.., as_is,
  recv_msgs_of(log1).skip(|recv_msgs_of(log0)|))`: the batches handed over are the log's new `Send`s and the messages
  delivered the messages of its new `RecvUpd` segments, each in order, read as they are. `step` ensures
  `old.io_bound() && self.io_bound() ==> self.io_step(old)`; `lemma_io_step` derives it from the bindings before and
  after (`logs_core`) and the records' growth. The guard is the bindings' own: outside it the record and the log are
  not tied (an inexact buffer is sent as it is, and the log records nothing for it).
- *The check.* Timely's row is strict and `log_io`: `step` is both the emitting and the taking step and reads `=log`
  in both columns. The audit-surface index is regenerated (`io_bound` under scope, `io_step` under bindings; the
  library's step forms).

**What the library's forms say and do not say here.** Both halves are equations and fit `sent_equal` /
`recvd_equal` with the identity reading. They hold under a guard on both ends of the step, which the forms leave to
the case, as Qdrant's R1 guard. Nothing else to report.

**Controls** (`scripts/timely/negative_controls_step.py`, each rejected): `io_step` without its send half (`tm8-def`);
`step` without `io_step` (`tm8-step`); the gain equal to all the log's sends (`tm8-sends`) or all its `RecvUpd`s
(`tm8-recvs`), not the new ones.

No executable line changed. Verified at the default rlimit: `progress::broadcast` 3, `progress::subgraph` 65 (with
`lemma_io_step`), 0 errors, no trigger notes.

Still open from §13: the run model on the records (`protocol/Timely/exec.rs` reads sends and receipts off the log).

**Gate.** Green on `ff5940f2` (from origin/main `0dab81b9`), six jobs: 10,618 verified, 0 errors, 0 trigger notes; the
audit surface matches the index; step contracts no new gap. Logs: `~/gate-logs/timely-iostep-ff5940f2`.

**Merge gate.** Green on `350471d9` (origin/main `93d11477`, raft-rs's §8.6, merged in), six jobs: 10,621 verified, 0
errors, 0 trigger notes; step contracts no new gap. Logs: `~/gate-logs/timely-iostep-350471d9`.

## 15. TM-CH: the scope's report to its parent, recorded (2026-11-29, the user; raft-rs A26's kinds, `theory/contract-framework.md` §8.8)

A worker's subgraph has no storage. Besides progress messages (§13, §14), what crosses its boundary is the shared
progress cell: it reports to its parent scope (`consumeds`, `produceds`, `internals`) and to its children (their
frontiers), and reads its children's reports and its own frontiers. The survey of 2026-11-28 found the children's
frontiers under a contract beside a `Told` mark (`outputs_ok`), and the report to the parent unbound at the write. This
step records that report. No executable line changed.

**The record.** `Subgraph::gscope` is an I/O record (`IoRec<ScopeIo<TOuter>>`): one entry per write into the parent's
side of the shared cell, as it crossed (`Consumed`, `Produced` or `Internal`, with the port, the outer time and the
count). It is extended in `propagate_pointstamps` only, where the cell is written (the lint lists it). The capability
changes of one output are gathered in a ghost local while the filter holds the capability's borrow, and cross right
after that loop.

**The statement** (`scope_step`, a postcondition of `propagate_pointstamps`). Over one call the record gains two runs:
- the reports of a batch, in its order (`scope_reports`): an entry at child 0, the scope's own ports, is reported at
  its outer time, a source as consumed with the count negated (wrapping, as the code), a target as produced; any
  other entry reports nothing. With the batch laws and an exact buffer the batch is the final pointstamp batch as a
  multiset (the compaction reorders and merges it);
- then entries that are all `Internal`: changes of the output capabilities.

The first run is the other half of D7's accounting: the loop already proved that the tracker gains the *inner part*
of the batch; now the entries left out of it are proved to be exactly what is reported to the parent. A comment said
so before.

**Not done.**
- The `Internal` entries are bound by kind only. Their values are what `filter_through` returned for each output; the
  relation of the capabilities to the output view is `scope_out_ok`, as before.
- The statement stays on `propagate_pointstamps`. `step`'s contract does not carry it: every other function that
  takes `&mut self` would have to state the record unchanged.
- The children's reports coming in (`extract_progress`) and the parent's frontier (`accept_frontier`) are logged
  actions on trusted reads (G5, G16); no receive record for the cell.
- Construction and `Operate::initialize` are outside the verified region (G11, G13 to G15); the record's first value
  is trusted with the constructor.
- `SharedProgress`'s fields are `pub`: the cell is shared with the parent and the children by design.

**Verified.** The 63 Timely modules: 1,146 verified, 0 errors; `propagate_pointstamps` at its `rlimit(40)` as before.
Controls, each rejected: a produced report not crossed; a consumed report crossed without the negation; a capability
change crossed as `Produced`; `scope_report` reporting an inner entry (child 1's).

**Gate.** Green on `8348b119`, six jobs: 10,627 verified, 0 errors, 0 trigger notes; the audit surfaces match (Timely
478 items); step contracts no new gap; harness 671 lines identical; tests 2,733/0; Mako and drift pass. Logs:
`~/gate-logs/timely-channels-8348b119`.

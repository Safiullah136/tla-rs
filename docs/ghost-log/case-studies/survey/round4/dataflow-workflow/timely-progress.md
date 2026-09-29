# timely-dataflow: distributed progress tracking (`timely/src/progress/*`)

Surveyed 2026-09-29. Clone: `repos/timely-dataflow` (depth 1, HEAD 9efd010, 2026-09-22).
Measurement scripts: `<scratchpad>/cat2/dw-tools/loc.sh` (cut each file at its first column-0
`#[cfg(test)]`, then `cloc` code lines) and `dw-tools/shape.sh` (line counts, `grep -cE`, same cut).

## Identity
| | |
|---|---|
| URL | https://github.com/TimelyDataflow/timely-dataflow (MIT/Apache) |
| Stars / last push | 3,649 / 2026-09-22, not archived (`gh api repos/TimelyDataflow/timely-dataflow`) |
| crates.io | `timely` 635,576 total / 96,415 recent, v0.31.0 (2026-07-14); `timely_communication` 578,306 / 96,604; 19 reverse deps |
| Production users | **Materialize**: `timely = "0.31.0"` from crates.io (`MaterializeInc/materialize` `Cargo.toml` line 532; the `[patch.crates-io]` section patches postgres, rdkafka, iceberg, duckdb etc. but not timely). **Pathway** (62,214★) vendors a fork (`external/timely-dataflow`, `Cargo.toml` line 124). **Bytewax** (2,054★) pins `rev = "432ef57"`. |
| Maintenance | Active: 2026 PRs on progress tracking itself (#822 "Fewer scope schedules from progress tracking", closed 2026-09-25; #807 "Intra-process progress exchange medium", open; #799 "split PortConnectivity"). |

## Core and shape
The protocol: each worker runs the same dataflow graph. Operators report *pointstamp* changes
(capabilities held, messages produced, messages consumed) as signed counts; each worker batches them
(`ChangeBatch<(Location, T)>`), broadcasts them to all workers (`Progcaster`, `broadcast.rs`), applies
the batches it receives, and propagates them through the graph (`reachability::Tracker`) to compute
each operator input's frontier. Nested scopes are `Subgraph`s, which present upward as one operator.

| Files (non-test, `cloc` code) | LOC |
|---|---|
| `progress/reachability.rs` | 623 |
| `progress/subgraph.rs` | 548 |
| `progress/frontier.rs` (antichains) | 394 |
| `progress/change_batch.rs` 115, `stamp.rs` 110, `broadcast.rs` 106, `operate.rs` 102, `mod.rs` 72, `timestamp.rs` 71 | 576 |
| **`progress/` total** | **2,141** |
| capability accounting that feeds it: `dataflow/operators/capability.rs` 352, `generic/builder_raw.rs` 174, `generic/builder_rc.rs` 167, `channels/pullers/counter.rs` 61, `channels/pushers/counter.rs` 37 | 791 |
| **core incl. capability accounting** | **≈2.9K** |

Shape (`dw-tools/shape.sh timely/src/progress/*.rs`): async_fn 0, await 0, tokio 0, unsafe 0,
atomic 0, Mutex/RwLock 0, thread::spawn 0, `Rc<RefCell` 8 lines, Arc 0, panic-family 4, unwrap/expect 2.
Capability/counter files: all 0 except `Rc<RefCell` 26 lines, panic 6, unwrap 5.
Other friction: 8 `dyn` lines (`Box<dyn Operate>`, `Box<dyn Push/Pull>`), 67 generic `impl<` blocks over
`Timestamp`/`PathSummary`/`Refines`, and `reachability.rs` uses the `columnar` crate's `Vecs` (13 lines).

Host (not verified): `communication/src` 2,260 LOC: atomic 9, Mutex 9, thread::spawn 2, Arc 9 lines.
This is the channel layer: one OS thread per worker, crossbeam/MergeQueue channels between threads in a
process, TCP threads between processes. The `Rc<RefCell>` in the core is shared **only within one worker
thread** (operators ↔ their subgraph via `SharedProgress`), so criterion 1 holds: nodes = workers, the
network = the broadcast channels (FIFO per sender/receiver pair). `Subgraph::schedule`
(`subgraph.rs` ~287–345) is one worker step: accept frontier, harvest inputs, `progcaster.recv`,
`propagate_pointstamps`, run children, `send_progress`.

## Safety property
Every frontier a worker exposes to an operator is a safe lower bound: no message or capability at a
timestamp that the frontier has passed can exist anywhere in the system (Brun et al.'s `Safe`: if a
pointstamp is vacant in a worker's local view `glob`, it is vacant in the true global state `rec`, and stays so).

## Spec source
- Abadi, McSherry, Murray, Rodeheffer, "Formal analysis of a distributed algorithm for tracking
  progress" (FMOODS/FORTE 2013, LNCS 7892, pp. 5–19): the *clocks protocol*, proved in the TLA+ Proof System.
- Brun, Decova, Lattuada, Traytel, "Verified Progress Tracking for Timely Dataflow" (ITP 2021, LIPIcs 193,
  paper 10) and AFP entry `Progress_Tracking` (Isabelle/HOL, ~7K lines: exchange protocol 3,100, local
  propagation 1,700, combined 1,200). They show the clocks protocol "subtly fails to capture behaviors
  supported by Timely Dataflow" (non-upright changes) and give an *exchange* model with per-worker
  `caps`/`temp`/`glob` and FIFO queues `msg c w w'` ("We model first-in-first-out queues as lists").
  Their actions map directly onto the code: `perf_op` ↔ an operator step + `extract_progress`,
  `send_upd w P` (send any subset P as long as the unsent rest stays *justified*) ↔ `send_progress`
  (which in Demand mode holds back updates unless a globally visible subtraction is pending,
  `subgraph.rs` `send_progress`), `recv_upd` ↔ `Progcaster::recv`, local propagation ↔ `Tracker::propagate_all`.
- Both are abstract and small enough to model-check (TLC over a 2–3 worker, 3-node graph). The spec
  would be theirs, not ours: this is spec provenance of type 2 ("the authors' own model").
- Gap we would fill: the Isabelle model has one flat dataflow graph. Nested scopes (child 0 as the parent
  boundary, `propagate_pointstamps` [XXX]/[YYY]) are not modelled, and that is exactly where #327/#331
  went wrong (below).

## Bug signal
Searches: `gh search issues --repo TimelyDataflow/timely-dataflow progress` → 64 issues; `"progress tracking"` 23;
`gh search prs ... progress` → ~30 PRs, list filtered by fix/progress/frontier.
- **#327** (2020, merged) "fix validate_progress in subgraph": "It's unsafe to create capabilities based on
  the input frontier of the operator: a negative incoming point-stamp change may be in flight, which would
  cause a race condition downstream … found as part of the verification effort at ETH, by @saradecova."
- **#331** (2020, merged) "Relax pointstamp validation": #327's check was too strict "owing to the
  hierarchical nature of progress tracking"; differential's `bfs` with `-n2` crashed.
- **#654 → #658** (2025): Materialize crashed in `validate_progress` ("Progress error; internal …",
  `subgraph.rs:790`) after #651 changed reachability connectivity to a sparse map; root cause a shadowed
  variable, fixed in #658 ("Linear reachability, take 2", merged 2025-03-26).
- **#108** (2017) "Notifications out of order" (notification delivered at a time below one already delivered).
- **#757** (open PR, 2026-03) automated audit: "`ChangeBatch::compact()` skips single zero-valued entries",
  "`OrderReversed` inconsistent `PartialEq`/`Ord` splits notification counts"; I read `change_batch.rs:292–305`
  and confirmed the `len() > 1` guard leaves a lone zero entry in place (benign for frontiers, but a real
  invariant violation of "compacted ⇒ no zero entries").
- Honest read: few bugs, mostly caught by debug-only validation, and the core changes often (#651, #658,
  #799, #807, #822), which is where new bugs would come from. A *new* bug is plausible but not likely; a
  reproduction target exists (#654's shadowing bug, or #327's race at a pre-2020 commit).

## Evaluation plan (criterion 6)
Port `progress/` + capability accounting into a verified timely fork (same public API), then
(1) `[patch.crates-io] timely = { path = ... }` in Materialize and run its TPC-H / feature benchmarks on a
multi-worker cluster replica; (2) differential-dataflow's `tpchlike` and `bfs` examples with `-w4 -n2`.
Progress propagation is on the hot path (#822 is a perf PR), so overhead is measurable and meaningful.

## Criteria
| # | Score | Evidence |
|---|---|---|
| 1 | ✓ | `progress/`: 0 async/unsafe/atomic/Mutex; per-worker thread; workers interact only through broadcast channels. Friction: 34 `Rc<RefCell` lines (intra-thread), 8 `dyn` lines, trait generics |
| 2 | ✓ | frontier is a safe lower bound on outstanding pointstamps (Isabelle `Safe`) |
| 3 | ✓ | FORTE'13 TLAPS clocks protocol + ITP'21 Isabelle exchange/propagation models, abstract, TLC-sized |
| 4 | ✓ | 2.1K (`progress/`) + 0.8K (capabilities/counters) ≈ 2.9K |
| 5 | ✓ | 3,649★, 96K recent downloads; Materialize (crates.io 0.31.0), Pathway, Bytewax |
| 6 | ✓ | patch timely under Materialize / differential benchmarks, multi-process |
| 7 | △ | #327 (found by the Isabelle effort), #331, #654/#658 (2025 Materialize crash), #108, #757; few and mostly caught by debug checks |
| 8 | ✓ (risk) | Algorithm verified in Isabelle, no code-level proof found. Risk: Lattuada (a Verus author) co-wrote the Isabelle proof; the ITP paper names "a verified, executable variant of Timely Dataflow" as their long-term goal |
| 9 | ✓ | new family: distributed progress tracking / termination-detection by counting |

## Effort and blockers
- Port: ~2.9K LOC; monomorphize `T` to `u64` and `Product<u64,u32>`; replace `Rc<RefCell<SharedProgress>>`
  with explicit hand-off in the port (deviation from verbatim), trust `columnar::Vecs` behind a spec.
- Spec: take the Isabelle exchange + local-propagation models as they are (one flat graph), then add nested
  scopes as a refinement step.
- Composition: N worker nodes, FIFO broadcast channels, the dataflow graph as a parameter. Similar in kind to
  raft-rs (per-node certificates over a message network), different in content (commutative counting, no leader).
- Biggest risk: the overlap with the ETH/Lattuada line of work (criterion 8) and the nested-scope gap in the
  spec. Secondary: PR #807 would add a concurrent shared-memory exchange medium; we would verify the channel medium.

## Verdict: **Recommended**

# Temporal sdk-core (repo now `temporalio/sdk-rust`): workflow state machines

Surveyed 2026-09-29. Clone: `repos/sdk-core` (depth 1 of `github.com/temporalio/sdk-core`, which redirects to
`temporalio/sdk-rust`; HEAD 0eb03f2, 2026-09-18). Scripts: `<scratchpad>/cat2/dw-tools/{loc,shape}.sh`.

## Identity
| | |
|---|---|
| URL | https://github.com/temporalio/sdk-rust (`gh api repos/temporalio/sdk-core --jq .full_name` → `temporalio/sdk-rust`) |
| Stars / last push | 528 / 2026-09-29, 92 open issues |
| crates.io | `temporalio-sdk-core` 2,278,636 total / 2,119,424 recent, v0.9.0 (2026-09-04) |
| Real reach | The Rust core is a git submodule of all four other SDKs (`.gitmodules`: sdk-python `temporalio/bridge/sdk-core`, sdk-typescript `packages/core-bridge/sdk-core`, sdk-dotnet `src/Temporalio/Bridge/sdk-core`, sdk-ruby `temporalio/ext/sdk-core`). PyPI `temporalio` **37.7M downloads last month** (pypistats); npm `@temporalio/core-bridge` **13.3M** (2026-08-29..09-27). |
| Maintenance | Very active (Temporal Technologies). |

## Core and shape
The worker replays a workflow's event history. Each command the workflow code issues (start timer,
schedule activity, …) creates a small state machine; each history event must be matched against the
front of the command queue (`WorkflowMachines::handle_command_event`, `workflow_machines.rs` ~926–990),
otherwise a nondeterminism error (NDE) is raised. The machines are declared with an `fsm!` proc-macro
(`macros/src/fsm_impl.rs`, 444 LOC) as transition tables, e.g. `timer_state_machine.rs`:
`StartCommandRecorded --(TimerFired(..), shared on_timer_fired) --> Fired`.

| Files (`crates/sdk-core/src/worker/workflow/`, non-test `cloc`) | LOC |
|---|---|
| `machines/workflow_machines.rs` (dispatcher, command/event matching) | 1,462 |
| 17 `fsm!` machine files (activity 839, child_workflow 751, local_activity 704, nexus 675, update 380, signal_external 270, timer 241, workflow_task 222, patch 207, cancel_external 193, …); `cancel_nexus_op` (104) is commented out in `machines/mod.rs`, so 16 are compiled (5,061) | 5,165 |
| `machines/mod.rs` 17 + `workflow_machines/local_acts.rs` 87 + `transition_coverage.rs` 49 (test-only module) | 153 |
| **machines total** | **6,693** (6,780 with `local_acts.rs`) |
| sync driver around it: `managed_run.rs` 1,338, `workflow_stream.rs` 663, `history_update.rs` 633 | 2,634 |

Shape, `machines/*.rs` (non-test): async_fn 0, await 0, tokio 0, unsafe 0, atomic 0, Mutex 4, thread::spawn 1,
Arc 1, panic-family 17, unwrap/expect 22. The 4 Mutex lines and the 1 `thread::spawn` are all in
`transition_coverage.rs`, which `machines/mod.rs` includes only under `#[cfg(test)]`; so the production
machines have 0. `workflow_machines.rs` holds `Rc<RefCell<InternalFlags>>` (single-threaded) and
`Arc<WorkerConfig>` (read-only). `managed_run.rs` and `workflow_stream.rs`: 0 async fn, 0 await
(1 `tokio::` line and 1 Arc in managed_run). The async boundary is `workflow/mod.rs` (8 async fn, 23 await,
5 atomic, 2 Mutex lines) and `history_update.rs` (4 async fn for history pagination, 1 `unsafe` pin projection
at line 411): host.

## Safety property
During (re)play, every command-type history event is consumed by exactly one pending command of the same
kind and identity, in order, or the task fails with an NDE: core never silently applies an event to the wrong
command, never resolves one activity/timer/update twice, and never emits a command after the workflow
completed. (The property is about the worker node; the Temporal server, written in Go, is the environment.)

## Spec source
No formal model found (`gh search code --owner temporalio --extension tla`, `.qnt`: 0 hits; web search:
nothing). Sources are Temporal's API protos and docs (`arch_docs/sdks_intro.md` defines NDE), the Go
server's mutable-state machines, and the `fsm!` tables themselves, which are code-shaped. We would write
the abstract "durable execution" spec (history as an append-only log; a workflow task consumes a prefix and
appends commands) ourselves: provenance type 3 ("no spec at all"), which iggy already fills.

## Bug signal
`gh search issues --repo temporalio/sdk-rust --label bug` → 139 issues. With `nondeterminism` 9, `replay` 15,
`patch` 12, `"local activity"` 16 (bug-labelled). Safety-typed examples:
- **#888** (2025-03) "Possible bug double-sending update acceptance".
- **#110** (2021) "Completed activity for which cancellation was requested causes duplicate `ResolveActivity` activation job".
- **#659** (2023) "Local activity markers might create commands after workflow completion".
- **#1231** (open, 2026-04) "ScheduleNexusOperation doesn't raise NDE on Operation or Service mismatch" (missed detection).
- **#803** (2024) "Local activity combined with cancellation … can get out of order on replay"; **#680** (2024) "Possible invalid transition in Timer FSM".
- Many others are false NDEs (e.g. **#1613** open 2026-09-25, #1146 open, #943, #906): availability, not safety,
  but a refinement proof against a spec that admits the behavior would expose them as spec/impl mismatches.

## Evaluation plan (criterion 6)
Build `sdk-python` (or sdk-typescript) with the verified machines in its `sdk-core` submodule, run Temporal's
`features` conformance suite and the `temporalio/omes` load generator (102★, pushed 2026-09-29) against a
Temporal dev server; compare throughput/latency with the stock core.

## Criteria
| # | Score | Evidence |
|---|---|---|
| 1 | ✓ | machines: 0 async/unsafe/atomic in production code; driven synchronously by `managed_run`/`workflow_stream`; `fsm!` macro must be expanded for Verus (port not verbatim) |
| 2 | △ | command/event matching and at-most-once resolution are crisp, but "correct" is relative to lang determinism, which must be modelled as an environment assumption |
| 3 | △ | no formal or normative model; we write the spec |
| 4 | △ | 6.7K machines + 2.6K sync driver; a subset (timer 241 + activity 839 + signal_external 270 + patch 207 + dispatcher 1,462 ≈ 3.0K) is feasible |
| 5 | ✓ | 37.7M PyPI/month, 13.3M npm/month; the core of 4 SDKs |
| 6 | ✓ | submodule swap in sdk-python, `features` + `omes` load |
| 7 | ✓ | 139 bug-labelled; #888, #110, #659, #1231 (open), #803 |
| 8 | ✓ | none found |
| 9 | ✓ | new family: durable execution / deterministic replay (shared with Restate below) |

## Effort and blockers
- Port: expand `fsm!` (via `cargo expand`) or re-express each table as a Verus enum + transition fn;
  abstract the prost-generated `HistoryEvent`/`Command` types (huge) to the fields the machines read.
- The composition is thin: one verified node (the worker) against an abstract server, like rumqttc's client.
- Biggest risk: criterion 3. Without a normative or authors' model, the spec is ours and could be accused of
  being fit to the code; and 17 machines mean a large, repetitive spec.

## Verdict: **Optional** (highest impact and best bug story in this slice; weakest spec source)

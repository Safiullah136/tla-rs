# oxidecomputer/steno: distributed sagas for Omicron

Surveyed 2026-09-29. Clone: `repos/steno` (depth 1, HEAD b47f830, 2026-07-06). Scripts: `<scratchpad>/cat2/dw-tools`.

## Identity
| | |
|---|---|
| URL | https://github.com/oxidecomputer/steno |
| Stars / last push | 170 / 2026-09-19 (`gh api`); 26 open issues |
| crates.io | `steno` 509,016 total / 47,045 recent; last release 0.4.1 (2024-07-01); 0 reverse deps on crates.io |
| Users | Omicron's Nexus runs every control-plane saga (instance create, VPC create, region replacement, …) on it; no other users found |

## Core and shape
`src/` non-test `cloc` 3,989: `saga_exec.rs` 1,545, `sec.rs` 1,060 (Saga Execution Coordinator), `dag.rs` 508,
`example_provision.rs` 271, `saga_log.rs` 220, `saga_action_func.rs` 120, `store.rs` 76, rest 189.
Shape (whole `src/`): async_fn 41, await 63, tokio 9, unsafe 0, atomic 0, Mutex 5, Arc 85, unwrap/expect 67.
Per file: `saga_exec.rs` 9 async fn / 30 await / 5 Mutex / 33 Arc; `sec.rs` 17 async fn / 32 await.
Decisive: the executor's state is `live_state: Arc<Mutex<SagaExecLiveState>>` (`saga_exec.rs:326`, `:384`,
`futures::lock::Mutex`), and each node's action and undo action runs in its own `tokio::spawn`
(`saga_exec.rs:1071`, `:1117`) and updates that shared state under the lock. That is memory shared across
tasks on a multi-threaded runtime, which criterion 1 excludes. The synchronous part is small:
`saga_log.rs` (220, recovery from the event log) and `dag.rs` (508).

## Safety property
An undo action runs only for a node whose action started, never before the action finished, and at most
once; recovery from the saga log never re-runs a node the log records as done (given idempotent actions).

## Spec source
Garcia-Molina & Salem, "Sagas" (SIGMOD 1987); Caitie McCaffrey's "Distributed Sagas" talk, which steno's
`README.adoc` (lines 6–8) names as its basis, plus a "Divergence from distributed sagas" section. No formal model.

## Bug signal
Steno itself: 21 issues total; #17 "panic in node_exec_state" (open, 2021), #26 "Sagas need better handling of
undo actions that fail" (open), #302 "SEC seems to stop handling requests while inside SecStore" (open, 2024).
Omicron: `gh search issues --repo oxidecomputer/omicron steno` 61; `saga recovery` 51; `saga unwind` 108.
The safety-relevant ones are in the *actions* or Nexus's DB layer, not in steno: #6069/#6071 (2024,
"vpc_create saga failed after recovery: node not idempotent"), #2094 "Tracking issue for saga idempotency
safety" (open), #5948 "saga recovery failed due to incomplete log due to pagination bug".

## Criteria
| # | Score | Evidence |
|---|---|---|
| 1 | ✗ | `Arc<Mutex<SagaExecLiveState>>` shared by per-node `tokio::spawn` tasks; 41 async fn |
| 2 | ✓ | undo/redo ordering and log-recovery safety are crisp |
| 3 | △ | sagas paper, no model |
| 4 | ✓ | 4.0K |
| 5 | △ | one user (Omicron), 170★ |
| 6 | △ | only through Omicron's test suite / simulated rack |
| 7 | △ | safety bugs are in Omicron's actions and DB layer, not steno |
| 8 | ✓ | none found |
| 9 | ✓ | sagas are a new family |

## Verdict: **No** (criterion 1)

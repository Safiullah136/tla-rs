# ArroyoSystems/arroyo: checkpoint barriers and the object-store checkpoint protocol

Surveyed 2026-09-29. Clone: `repos/arroyo` (depth 1, HEAD 0630bec, 2026-09-25). Scripts: `<scratchpad>/cat2/dw-tools`.

## Identity
| | |
|---|---|
| URL | https://github.com/ArroyoSystems/arroyo (Apache-2.0 / MIT per crate) |
| Stars / last push | 5,042 / 2026-09-29 |
| crates.io | not published as crates (`arroyo-worker`: not found) |
| Users | Cloudflare acquired Arroyo in April 2025 and uses it for Cloudflare Pipelines (Cloudflare blog "Just landed: streaming ingestion on Cloudflare with Arroyo and Pipelines"; arroyo.dev "Arroyo is joining Cloudflare"). Whether Cloudflare runs this open-source tree unmodified I could not determine. |

## Two protocol pieces
1. **Chandy–Lamport-style barrier alignment** (Flink's asynchronous barrier snapshots). `CheckpointCounter`
   (`crates/arroyo-operator/src/lib.rs` ~71–110, about 40 lines) tracks which inputs are blocked; the
   alignment itself lives in the async operator run loop (`arroyo-operator/src/operator.rs` ~673–705 and
   ~966–1047: `counter.mark`, `blocked.push`, `collector.broadcast(SignalMessage::Barrier(..)).await`).
   `operator.rs` + `lib.rs`: 1,484 LOC, 31 async fn, 64 await, 8 tokio, **3 unsafe**, 1 Mutex, 27 Arc lines.
2. **Object-store checkpoint metadata protocol** (new, "worker-leader mode"): crate `arroyo-state-protocol`,
   added by PR #1051 (merged 2026-05-05, +5,172/−624), "a series of state machines over the underlying protocol
   types and workflows over those state machines that interact with storage". Generation fence file
   (`current-generation.json`), per-generation manifests, per-epoch records and `committed.json` markers, GC.
   Non-test LOC 1,670: `workflow.rs` 767, `types.rs` 301, `gc.rs` 207, `store.rs` 188, `resolve.rs` 88,
   `state.rs` 60, `lib.rs` 59. Shape: async_fn 30, await 53 (all in `workflow.rs` 11/32, `store.rs` 16/12,
   `gc.rs` 3/9); the pure decision part (`state.rs`, `resolve.rs`, `types.rs`) is ≈450 LOC with 0 async.
   The driver is the job controller (`arroyo-worker/src/job_controller/*`, 2,405 LOC, 21 async fn, 64 await,
   7 Mutex, 11 Arc lines). The design document is a Google Doc linked from PR #1051 (not public-checkable).

## Safety property
Exactly-once state: recovery always restores the latest *committed* checkpoint of the current generation; a
fenced (stale) generation can never commit; GC never deletes files a restorable checkpoint references.

## Bug signal
`gh search issues --repo ArroyoSystems/arroyo checkpoint` 18 issues, `gh search prs … checkpoint` 103 PRs.
- **PR #1124** (2026-08) "Fix race condition that could prevent stopping checkpoint finalization in leader mode":
  "final checkpoints to be skipped on recovery, rolling back to the previous checkpoint, despite the final
  checkpoint committing" (a real safety bug for exactly-once sinks).
- **PR #1003** (2026-02) "Preserve epoch continuity when restarting without state": new checkpoints numbered
  below `ignore_state_before_epoch`, so every later restart silently ignored state.
- **PR #1086** (2026-06) checkpoint cleaning failures starving checkpointing (liveness); **#224** (open, 2023)
  exactly-once Kafka sink recovery during commit phase.

## Criteria
| # | Score | Evidence |
|---|---|---|
| 1 | ✗ | barrier alignment inside async tokio operator loops (31 async fn, 3 unsafe); metadata protocol steps are async workflows (30 async fn); pure part ≈450 LOC |
| 2 | ✓ | exactly-once restore / generation fencing / GC safety |
| 3 | △ | Chandy–Lamport / Carbone et al. ABS for barriers; the metadata protocol only in a private-ish Google Doc |
| 4 | ✓ | 1.7K (state-protocol) |
| 5 | ✓ | 5,042★, Cloudflare Pipelines |
| 6 | △ | would need Arroyo's integration tests in leader mode on object storage; feasible but not a drop-in |
| 7 | △ | #1124, #1003 are real, recent, and safety-typed; few |
| 8 | ✓ | none found |
| 9 | △ | object-store generation fencing is the same family as slatedb's manifest protocol (the slate's young-slot alternate) |

## Verdict: **No** (criterion 1; the provable pure part is thin and the protocol lives in async workflows)

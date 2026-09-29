# restatedev/sdk-shared-core: the SDK-side invocation state machine ("VM")

Surveyed 2026-09-29. Clone: `repos/sdk-shared-core` (depth 1, HEAD 511152b, 2026-09-21).
Scripts: `<scratchpad>/cat2/dw-tools/{loc,shape}.sh`. This is **not** the Restate server or its replicated
loglet (rejected in round 3 as async-heavy); it is the sans-IO library every Restate SDK embeds.

## Identity
| | |
|---|---|
| URL | https://github.com/restatedev/sdk-shared-core (MIT) |
| Stars / last push | 7 / 2026-09-21; 6 open issues (`gh api repos/restatedev/sdk-shared-core`) |
| crates.io | `restate-sdk-shared-core` 884,473 total / 588,121 recent, v7.0.3; 3 reverse deps; `restate-sdk` (Rust SDK) 845,796 / 578,622 |
| Users | README: TypeScript, Python, Go, Ruby and Rust SDKs. PyPI `restate-sdk` 284,947 last month; npm `@restatedev/restate-sdk` 879,905 (2026-08-29..09-27). Server `restatedev/restate` 4,488★. |
| Maintenance | Active: 30+ merged PRs in 2026 (e.g. #95 2026-08-14, #97 2026-09-21). |

## Core and shape
`trait VM` (`src/lib.rs` ~430–560): input side `notify_input(Bytes)`, `notify_input_closed`,
`notify_error`; output `take_output() -> Bytes`; user-code side `sys_input`, `sys_state_get/set/clear`,
`sys_sleep`, `sys_call`, `sys_send`, `sys_awakeable`, `sys_run`, `sys_write_output`, `sys_end`, and
`take_notification`/`is_completed` for completions. Everything is synchronous; the SDK's language runtime
owns the HTTP stream and calls in. During replay each `sys_*` call must match the next journaled command
(the "journal mismatch" check, `vm/transitions/journal.rs`).

| Files (non-test `cloc`, `src/tests/` and `service_protocol/generated/` excluded) | LOC |
|---|---|
| `vm/mod.rs` 1,351, `vm/transitions/journal.rs` 865, `vm/async_results_state.rs` 364, `vm/errors.rs` 369, `vm/context.rs` 223, `vm/transitions/{async_results 183, input 173, mod 108, terminal 51}`, `vm/run_state.rs` 68 | **3,755** |
| `service_protocol/*` (messages 948, header 176, encoding 138, version 69, mod 22) | 1,353 |
| rest (`lib.rs` 424, `tracing_pretty.rs` 284, `error.rs` 187, `request_identity.rs` 139, `retries.rs` 129, `fmt.rs` 69, `headers.rs` 24) | 1,256 |
| **crate total** | **6,364** |

Shape, whole crate (non-test): async_fn 0, `.await` 3 lines, all false positives (identifiers `awaiting_on_policy`,
`awaiting_on`), tokio 0, unsafe 0, atomic 0, Mutex 0, thread::spawn 0, Arc 0, panic-family 13, unwrap/expect 7.
One `SystemTime::now()` in `request_identity.rs:278` (JWT check, outside the VM). The cleanest shape in
this slice.

## Safety property
The journal the SDK emits stays a faithful record of one execution: on replay, a `sys_*` call that differs
from the journaled command is rejected (never silently re-bound), a `run` whose result is journaled is never
executed again, and nothing is written after `sys_end`/output.

## Spec source
A normative prose protocol document: `docs/service-invocation-protocol.md` (402 lines, in-repo, 2026) and
`restatedev/service-protocol` `service-invocation-protocol.md` (27 KB, last push 2025-02-14): stream lifecycle,
journal model, completions, signals, suspension, failures. We would write an abstract "journal + runtime"
spec anchored to it (like smoltcp and RFC 9293). No formal model found (`gh repo list restatedev`: `jepsen`,
`e2e-verification-runner`, no TLA+/Quint).

## Bug signal
Small repo, so few issues (13 total). Safety-flavoured ones:
- **PR #57** (2026-01-27) "Add `await` journal mismatch check": a class of mismatches went undetected before.
- **PR #95** (2026-08-14) "Fix issue where cancellation may cancel also compensation calls in sagas".
- **#61** (2026-02) "`GetStateKeys` replay fails with command type mismatch when lazy state is enabled" (false mismatch).
- **PR #84** (2026-06) "Fix sys_run interface to return whether the run was replayed or not".
- sdk-typescript **#656** (2026-03) "TerminalError stacktrace reconstruction during replay can result into journal mismatch".
- `gh search issues` "journal mismatch": sdk-typescript 3, restate 1, sdk-python 0, sdk-rust 0.

## Evaluation plan (criterion 6)
Swap the verified VM into `restate-sdk` (Rust) or the Python SDK build, run Restate's `e2e-verification-runner`
and `jepsen` suites plus a load test against a real `restate-server`.

## Criteria
| # | Score | Evidence |
|---|---|---|
| 1 | ✓ | sans-IO, 0 async/unsafe/atomic/Mutex/Arc across 6.4K |
| 2 | △ | journal-faithfulness properties are crisp, but depend on user-code determinism as an assumption |
| 3 | ✓ | normative prose protocol document (in-repo + `service-protocol` repo); no formal model |
| 4 | ✓ | VM 3.8K, crate 6.4K |
| 5 | △ | 7★ repo; 588K recent crates.io downloads, ~1.2M/month across PyPI+npm; Restate 4,488★ |
| 6 | ✓ | Rust/Python SDK + restate-server + e2e/jepsen suites |
| 7 | △ | #57, #95, #61, #84, ts#656: real but few |
| 8 | ✓ | none found |
| 9 | ✓ | durable execution / journal replay (same family as Temporal sdk-core: take one) |

## Verdict: **Optional** (best shape and a normative spec; lower impact and a thinner bug story than Temporal)

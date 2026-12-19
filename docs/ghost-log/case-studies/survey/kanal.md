# kanal — case-study suitability

Paths: upstream clone `scratchpad/repos/kanal` (HEAD 65723e13, 2026-07-19); Specula records `scratchpad/specula-cs/systems/kanal/` (modules `core` [curated `case-studies-kanal`] and `send-many` [2 pipeline runs, no bug reports in checkout]).

## 1. Identity
- https://github.com/fereidani/kanal — "the fast sync and async channel": MPMC bounded/unbounded/rendezvous channels; a single internal mutex protects a `VecDeque` plus a wait-list of raw `Signal` pointers, and handoff between sender/receiver happens through the signal's atomic state word (`LOCKED`, `LOCKED_STARVATION`, `UNLOCKED`, `TERMINATED`).
- 1,763 stars; pushed 2026-07-19; not archived; v0.2.0-beta1, edition 2021. Active. No successor. 100% Rust (16 Rust files / 4,435 code lines, `cloc .`).
- Crate-side verification: **loom** model of the handoff protocol (`cfg(loom)` shims in 7 of 9 src files, `tests/loom.rs`, `Cargo.toml:27-30`); no Miri/Kani CI found.

## 2. Core module(s)
Core = `src/internal.rs` (407: channel state under mutex), `src/signal.rs` (619: wait/wait_timeout/handoff state machine), `src/lib.rs` (1,875: sync `send*/recv*` incl. timeouts, close), `src/future.rs` (849: hand-written `Future`/`Drop` impls for async), `src/mutex.rs` (146: custom lock), `src/pointer.rs` (102), `src/backoff.rs` (206). `cloc src` = 9 files, **2,701 code**. Partly separable: the queue+wait-list under the mutex is a sequential critical section, but the bugs live in the lock-free signal handoff and in `Future::poll`/`Drop` cancellation paths outside it.

## 3. Code-shape metrics (`src/`, `grep -rnE <pat> src --include='*.rs' | wc -l`)
| metric | count |
|---|---|
| `unsafe {` blocks | **113** (149 `unsafe` tokens; 32 `unsafe fn`, 3 `unsafe impl`) — highest of the four |
| `Atomic*` type mentions | **17** |
| `Ordering::` uses | **50** (`SeqCst` 0 / `AcqRel` 4 / `Acquire` 22 / `Release` 11 / `Relaxed` 18); `fence(` **11** |
| `async fn` / `.await` / `futures::` | 0 / 35 / 32 — `future.rs` implements `Future` by hand; the 35 `.await` hits are 31 in `lib.rs` doc-tests + 4 in `future.rs` docs; `futures::` is the loom-`futures` feature + docs |
| `Mutex<` | 3 (own `mutex.rs`) |
| `.unwrap()` / `.expect(` / `panic!` / `assert*!` | 47 / 3 / 5 / 59 |
| `dyn` / `impl<` | 0 / 56 |
| crypto crates | 0 (50 `ring::` hits are `Ordering::` substrings; 1 Cargo.toml hit is a false match) |
| serde / `HashMap` | 0 / 0 |
| `thread::spawn` | 19 (tests/docs) |

Files with unsafe/atomics: `pointer.rs backoff.rs signal.rs future.rs internal.rs mutex.rs lib.rs` (all but `error.rs`, `primitives.rs`). The `Signal` is a raw pointer to a stack frame of the waiting thread — inherently outside Verus's ownership model.

## 4. Spec & proof availability (one line)
No published formal spec; Specula `base.tla` 866 LOC + `MC.tla` 293 + `Trace.tla` 333, hunts `MC_hunt_{signal_race,close,future_rendezvous,future_cancel}.cfg` with invariants incl. `HalfCloseDetection, RefCountConsistency` (10 `INVARIANTS` lines); nothing reusable in our repo; no Verus/Prusti/Creusot/Kani/RustMC work on kanal found (WebSearch 2026-09-09; RustMC text 0 hits) — kanal's own loom model is the closest existing formal artefact.

## 5. Specula bug list (overview.md: 3 new, 0 known; plus 1 documented limitation not counted)
| # | bug | class | found by | status (gh api 2026-09-09) | ours? |
|---|---|---|---|---|---|
| K-1 | cancelling `ReceiveFuture` pushes handed-off data to the front of a bounded queue without a capacity check -> queue > capacity (TOCTOU between `capacity()==0` test and `push_front`) | **invariant** (safety: `len <= capacity`) | MC (`MC_hunt_future_cancel.cfg`, BFS < 1 s, 5-state counterexample); reproduced | none cited | yes in principle: an atomic channel spec forbids the enqueue -> unclosable action; blocked because it is a `Drop` impl of an async future over unsafe signal state |
| F2-2 | `SendManyFuture` drops the in-flight element's `SendError` when the channel closes with elements remaining -> silent data loss | **invariant** (safety: no accepted element lost) | code review (F2-2 in modeling brief); reproduced | fixed PR #62 merged 2026-06-24 | yes in principle (same shape as raft "committed entries never lost"); same blocker |
| F1-1 | `wait()` after `wait_timeout()` mishandles `LOCKED_STARVATION`, reports a live channel closed and lets data be reclaimed while the counterpart still reads it | **UAF** (two-thread state-word race; not ordering-strength) | code review (F1-1); reproduced Level 3 with injected delay, 20/20 | none cited | no: needs thread-interleaving reasoning on an atomic state word (VerusSync territory) |
| (K-2) | `ReceiveFuture::drop` on a rendezvous channel loses data | documented limitation | MC (6-state) | known, not counted | — |

Totals: **2 invariant (safety-typed), 1 UAF; 0 weak-memory-ordering, 0 deadlock/livelock, 0 panic.** MC-found: 1 (+K-2); code review: 2; F3-1 (close protocol) was a false positive. Paper Table 1 numbers not in checkout (catalog: 3 runs).

## 6. Effort (one line)
Not estimable as a port: 113 `unsafe` blocks, raw stack-frame pointers in the wait-list, hand-rolled futures with `Drop`-time cancellation; the two safety bugs are cheap to *specify* (~1 wk atomic channel spec from Specula's base.tla) but unreachable by a verbatim Verus port.

## 7. Story value (one line)
Different family (in-process channel), popular, 2/3 bugs are genuinely safety-typed (capacity, no-loss) which is the most "our-shaped" bug list of the four — but the code shape is the least portable (highest unsafe count, async cancellation paths).

## 8. Verdict: **No**
kanal is the one crate whose bug list looks like ours (2 of 3 are invariant violations an atomic spec would forbid outright), but its implementation is the least Verus-compatible of the four: 113 `unsafe` blocks, 50 ordering annotations plus 11 fences, a custom spinlock, and signal handoff through raw pointers to other threads' stack frames, with the bugs sitting in `Future::poll`/`Drop` cancellation code rather than in any sequential handler. The remaining bug is an interleaving UAF that needs thread-level reasoning our method does not do. Biggest risk: a port would have to re-implement the channel around an owned queue, at which point K-1/F2-2 disappear by construction and nothing is learned about upstream kanal.

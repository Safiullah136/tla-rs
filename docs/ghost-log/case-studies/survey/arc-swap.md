# arc-swap — case-study suitability

Paths: upstream clone `scratchpad/repos/arc-swap` (HEAD 147d6c03, 2026-06-28); Specula records `scratchpad/specula-cs/systems/arc-swap/` (29 runs; curated rounds `case-studies-arc-swap{,_2,_3,_4}`).

## 1. Identity
- https://github.com/vorner/arc-swap — "atomic operations on `Arc` itself": a lock-free, debt-based (hazard-pointer-like) `ArcSwap<T>` with a fast per-thread debt slot, a helping fallback, and a global `LIST_HEAD` of debt nodes.
- 1,413 stars; pushed 2026-06-28; not archived; v1.9.2, edition 2018 (`gh api repos/vorner/arc-swap`, `Cargo.toml`). Active (ordering fixes merged 2026-02/03). No successor. 100% Rust (27 Rust files / 3,093 code lines whole crate, `cloc .`).
- Crate-side verification: Miri (`-Zmiri-permissive-provenance`) + macOS ThreadSanitizer + proptest in `.github/workflows/test.yaml`; **no loom** — the `model`/loom-based linearizability test was removed in 2020 (commit e3f8538).

## 2. Core module(s)
Core = `src/lib.rs` (1,336 lines: `ArcSwapAny`, load/swap/CAS), `src/debt/{mod,helping,list,fast}.rs` (918 lines: debt slots, helping protocol, node list), `src/strategy/{hybrid,mod}.rs` (406); `cloc src` = 21 files, **2,204 code** / 2,379 comment. There is no `step(msg) -> outputs` shape: every operation is a multi-thread interleaving over `AtomicPtr`/`AtomicUsize` fields, so logic and "I/O" (the atomics) are the same thing.

## 3. Code-shape metrics (`src/`, `grep -rnE <pat> src --include='*.rs' | wc -l`)
| metric | pattern | count |
|---|---|---|
| `unsafe {` blocks | `unsafe \{` | **37** (69 `unsafe` tokens; 19 `unsafe fn`, 7 `unsafe impl`) |
| `Atomic*` type mentions | `\bAtomic(Usize\|Isize\|Bool\|Ptr\|U..\|I..)\b` | **53** |
| `Ordering::` qualified | `Ordering::` | 27 (crate does `use Ordering::*`, so bare names dominate) |
| bare orderings | `SeqCst` 45 / `AcqRel` 7 / `Acquire` 17 / `Release` 12 / `Relaxed` 34 | **115** ordering tokens |
| `fence(` | | 0 |
| `async fn` / `.await` / tokio,futures | | 0 / 0 / 0 |
| `Mutex<`/`RwLock<` | | 9 (fallback `RwLock` strategy in `strategy/rw_lock.rs`) |
| `.unwrap()` / `.expect(` / `panic!` / `assert*!` | | 36 / 7 / 1 / 146 (mostly tests, doc-tests) |
| `dyn` / `impl<` | | 17 / 69 |
| crypto crates | `ed25519\|blake\|sha[0-9]\|bls` in Cargo.toml | 0 (the 29 `ring::` grep hits are `Ordering::` substrings) |
| serde inside logic | | 12 hits, all in optional `src/serde.rs` |
| `HashMap` iteration dependence | | 3 hits, tests only |

Files carrying unsafe/atomics: `ref_cnt.rs weak.rs strategy/{rw_lock,mod,hybrid}.rs cache.rs lib.rs debt/{helping,list,fast,mod}.rs`. The whole core is weak-memory code: correctness hinges on 5 specific `SeqCst` sites (`hybrid.rs:52`, `debt/mod.rs:65-79`, `debt/list.rs:101`, fallback `storage.load`) that Specula's model treats as adversarially relaxable.

## 4. Spec & proof availability (one line)
No published TLA+/Ivy/Coq proof of arc-swap; Specula's `base.tla` is 544→1,417 LOC across rounds (+`MC.tla` ~190, `Trace.tla` ~400), invariants `MCNoUseAfterFree, ReaderHoldsAlivePtr, WriterPaysAllDebts, NoABAViolation, StaleSnapshotSafety, CooldownDrainSafety, PayAllCompleteness, TypeOK` (8 `INVARIANTS` lines in `_2.._4` cfgs, 33 in round 1); nothing reusable in our repo (not a distributed protocol); no Verus/VerusSync/Prusti/Creusot/Kani/RustMC work on this crate found (WebSearch 2026-09-09; RustMC PDF text has 0 hits for `arc-swap`).

## 5. Specula bug list (overview.md: 3 new + 5 known = 8)
| # | bug | class | found by | status (gh api 2026-09-09) | ours? |
|---|---|---|---|---|---|
| N1 | fallback `storage.load(Acquire)` misses a `SeqCst` swap -> reader holds freed ptr | **weak-memory / UAF** | MC (SC-label relaxation hunt `MCPickRelaxSite("FallbackLoad")`, reproduced under Miri seed 39, `_3/confirmed-bugs.md` Bug 2) | fixed, commit d5dd00c; PR #203 closed 2026-03-21 (issues #198/#200 closed same day) | no — Verus has no weak-memory model |
| N2 | generation wraparound discards a `LocalNode` before `confirm_helping` reuses it -> panic, poisoned slot | **panic** (invariant on gen counter; 32-bit only after 2^30 fallbacks) | MC (`_4` Family 5, 28-state BFS counterexample in 6 s; reproduced by `cargo test` patch) | no upstream issue cited | in principle via panic-freedom, but the panic sits inside unsafe debt-list pointer code -> blocked by port |
| N3 | `HybridProtection::attempt` builds an owned guard from a stale ptr after debt payment fails -> provenance-invalid UAF | **UAF** (pointer provenance) | not determinable: no curated record in the sparse checkout (only overview.md; `_4/modeling-brief.md:217` notes the related upstream fix 63fa111 for #186/#156) | none cited | no — provenance/unsafe |
| K1 | ordering gap in `Debt::pay` lets writer miss a published debt | **weak-memory / UAF** | MC counterfactual (F1) | overview says Open; GitHub: #198 and #200 both closed 2026-03-21 | no |
| K2 | historical `Relaxed` failure ordering in `Debt::pay` | **weak-memory / UAF** | MC counterfactual, Miri-reproduced with fix reverted | fixed PR #195 merged 2026-02-01 | no |
| K3 | `Debt::pay` success-leg ordering | **weak-memory** (wrong-pay / missed refcount inc) | MC counterfactual; Miri reproduction *failed* on x86_64 | fixed, issue #204 closed 2026-04-04 (commit cccf354) | no |
| K4 | fast-path confirm-load ordering gap (#76) | **weak-memory / UAF** | MC counterfactual, Miri-reproduced | fixed, #76 closed 2025-02-12 | no |
| K5 | under-ordered `LIST_HEAD` load -> stale node snapshot | **weak-memory / UAF** | MC counterfactual, Miri-reproduced | fixed, #164 closed 2025-12-23 (commit d849a2d) | no |

Totals: **7/8 weak-memory-ordering bugs (6 of them UAF), 1 panic, 0 protocol-safety, 0 liveness.** Found by MC: 7 (5 of which are counterfactual "relax one SC label" reproductions of already-fixed bugs, i.e. spec-faithfulness evidence rather than new findings); code review: 0 confirmed (CR1-CR5 were doc/clarity only); N3 unattributed. Paper Table 1 numbers: not in the checkout (catalog only lists run counts: 29). Our method could surface at most N2.

## 6. Effort (one line)
Not estimable as a port: the core is 100% weak-memory/unsafe code with no sequential handler; a Verus treatment would be a VerusSync tokenized-state proof of the debt protocol (a research project in itself, several months), not a ghost-log refinement; spec writing alone ~2 wks starting from Specula's `base.tla`.

## 7. Story value (one line)
Different family (single-process lock-free memory reclamation, not a distributed protocol) and the bugs are weak-memory/UAF, exactly the class our method excludes by construction; a comparison would be Specula-vs-loom/GenMC/VerusSync, not Specula-vs-us.

## 8. Verdict: **No**
arc-swap fails the hard constraints outright: 37 `unsafe` blocks, 53 `Atomic*` mentions and ~115 memory-ordering annotations in a 2.2K-LOC core, and 7 of Specula's 8 bugs are memory-ordering UAFs that only exist under a weak memory model, which Verus (and our SC-atomic spec style) cannot express. There is no sequential `step` function to instrument; every reader operation is a 7-boundary interleaving (Specula's own `analysis-report.md:103`). The one bug we could in principle state (the generation-wrap panic) is inside unsafe pointer code we could not port. Biggest risk if attempted anyway: an SC-modelled port would "verify" a version in which all 7 ordering bugs are invisible, i.e. a vacuous result.

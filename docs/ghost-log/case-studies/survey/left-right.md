# left-right — case-study suitability

Paths: upstream clone `scratchpad/repos/left-right` (HEAD e1848f56, 2026-08-08); Specula records `scratchpad/specula-cs/systems/left-right/` (curated `case-studies-left-right{,_2}` + one phase-4 rerun).

## 1. Identity
- https://github.com/jonhoo/left-right — "lock-free, read-optimized concurrency primitive": two copies of a `T`, an oplog applied twice via an `Absorb` trait, readers register an epoch counter, the writer swaps an `AtomicPtr` and waits for all readers' epochs to advance before mutating the old copy. Extracted from `evmap`.
- 2,281 stars (most of the four); pushed 2026-09-01; not archived; v0.11.8, edition 2018. Active but slow-moving (two Specula-related PRs #144/#150 sat open Apr–Jul 2026 and were closed unmerged). No successor. 100% Rust (11 Rust files / 1,110 code lines, `cloc .`).
- Crate-side verification: **loom** (`cfg(loom)` shim `src/sync.rs`, used in `write.rs`), Miri, ASan, LSan in `.github/workflows/safety.yml`; `sync.rs:9` FIXME notes loom downgrades `SeqCst` to `Acquire`, so loom cannot check the two `SeqCst` fences.

## 2. Core module(s)
Core = `src/write.rs` (812: publish/try_publish/take_inner/epoch wait), `src/read.rs` + `src/read/guard.rs` (378: enter/epoch bump), `src/aliasing.rs` (430: `Aliased<T, D>` double-ownership wrapper), `src/lib.rs` (301: `Absorb` trait + docs). `cloc src` = 8 files, **945 code** — smallest of the four. Partially separable: the *oplog apply* is a sequential `absorb_first/absorb_second` call sequence, but the safety-relevant part (epoch protocol, pointer swap, aliasing) is the concurrent part.

## 3. Code-shape metrics (`src/`, `grep -rnE <pat> src --include='*.rs' | wc -l`)
| metric | count |
|---|---|
| `unsafe {` blocks | **11** (23 `unsafe` tokens; 3 `unsafe fn`, 4 `unsafe impl`) — lowest of the four |
| `Atomic*` type mentions | **28** |
| `Ordering::` uses | **26** (`SeqCst` 7 / `AcqRel` 3 / `Acquire` 13 / `Release` 2 / `Relaxed` 6); `fence(` **5** (`read.rs:172`, `write.rs:428` are load-bearing SeqCst fences) |
| `async fn` / `.await` / tokio,futures | 0 / 0 / 0 |
| `Mutex<` | 1 (`Arc<Mutex<Slab<Arc<AtomicUsize>>>>` epoch registry) |
| `.unwrap()` / `.expect(` / `panic!` / `assert*!` | 9 / 6 / 0 / 36 (+ `unreachable!` at `read.rs:146`, the Bug-2 site) |
| `dyn` / `impl<` | 0 / 48 (generic over `T: Absorb<O>`) |
| crypto crates | 0 (26 `ring::` hits are `Ordering::` substrings) |
| serde / `HashMap` | 1 / 3 (docs/tests only) |

Files with unsafe/atomics: `sync.rs aliasing.rs write.rs read.rs read/guard.rs`. `aliasing.rs` exists to hold one `T` behind two owners with a phantom "who drops" parameter — the exact aliasing pattern Verus's ownership model forbids.

## 4. Spec & proof availability (one line)
No published formal spec/proof of left-right (a jonhoo issue #17 asked for loom testing; nothing beyond that); Specula `base.tla` 602/790 LOC + `MC.tla` 212/240 + `Trace.tla` 287/339, invariants `TypeOK, VariantSafety` plus hunts `MC_hunt_{ordering,absorb,deadlock,variants,F1_uaf,F1_uaf_fixed,F2_panic,F3_liveness,F4_snap}.cfg` (7–9 `INVARIANTS`, 3 `PROPERTIES`); nothing reusable in our repo; no Verus/VerusSync/Prusti/Creusot/Kani/RustMC work on left-right or evmap found (WebSearch 2026-09-09; RustMC text 0 hits).

## 5. Specula bug list (overview.md: 2 new + 1 known = 3)
| # | bug | class | found by | status (gh api 2026-09-09) | ours? |
|---|---|---|---|---|---|
| N1 | `Aliased::change_drop` does `ptr::read(&self.aliased)` without `mem::forget(self)` -> dropping the original frees data the returned alias still references (double-free/UAF; direction currently unused in-tree) | **UAF** (ownership bug in unsafe code) | code review (CR-1); reproduced | none cited | no: Verus has no `ptr::read`; the whole `Aliased` type is un-portable |
| N2 | reentrant `ReadHandle::enter` after `take_inner` installed a null ptr reaches `unreachable!` (`read.rs:146`) | **panic** | MC (`MC_hunt_F2_panic.cfg`) + reproduced black-box Level 0 | overview says Open; PR #150 closed unmerged 2026-07-18 | yes in principle: `enter()` panic-freedom obligation would fail once `take_inner` + nested guard are in the model; the logic is ~30 lines but sits on an `AtomicPtr` load |
| K1 | `take_inner` reuses a stale `last_epochs` snapshot and misses a reader that entered before the null swap -> writer frees data being read | **UAF** (thread-interleaving race on epoch counters, verified at SC; upstream TSAN evidence) | MC (`MC_hunt_F1_uaf.cfg`, 16-state trace at depth 20) + code review + upstream PR #144; reproduced Level 3; fix verified by `MC_hunt_F1_uaf_fixed.cfg` (13.68M states, no violation) | overview says Open; PR #144 closed unmerged 2026-07-18 | no: requires two-thread interleaving inside one process (VerusSync tokenized epochs), not a per-node handler refinement |

Also examined and dismissed by Specula: memory-ordering fault injection (Family 1, false positive — both fences present), oplog non-determinism (Family 2, user contract), clone-while-guarded deadlock (known historical, fixed 2018), long-held guard starving the writer (documented). Totals: **2 UAF (one ownership, one interleaving), 1 panic; 0 weak-memory-ordering, 0 protocol-safety, 0 liveness.** MC-found: 2; code review: 1. Paper Table 1 numbers not in checkout (catalog: 3 runs).

## 6. Effort (one line)
Not estimable as a ghost-log port; however this is the only one of the four where a *different* Verus method is plausible: 945 LOC, 11 `unsafe` blocks, 28 atomics, and Specula's spec already found K1 at SC, so a VerusSync tokenized state machine over `epochs`/`ptr` (est. 3–6 wks for someone who knows VerusSync) could prove the publish/enter protocol and expose N2 and K1.

## 7. Story value (one line)
Different family (RCU-like reader/writer separation), the best-known of the four (jonhoo/evmap lineage), 2/3 bugs are memory-safety not protocol-safety; no direct overlap with our method, but a plausible VerusSync side-study.

## 8. Verdict: **No** (for the ghost-log method) — Optional only as a future VerusSync side-study
left-right is small (945 LOC core) and its unsafe surface (11 blocks) and atomic surface (28 mentions, 26 orderings, 5 fences) are the lightest of the four, and Specula's most important finding (K1, the `take_inner` epoch race) manifests under sequential consistency, so it does not depend on weak memory. But it is still a two-thread shared-memory protocol with `AtomicPtr` swaps and an aliasing wrapper that Verus's ownership discipline cannot express, and there is no sequential handler or message boundary for a ghost log to refine. 2 of 3 bugs are UAFs the method does not target. Biggest risk: mistaking "small and SC-findable" for "portable" — the `Aliased<T, D>` double-ownership at the heart of the crate would have to be redesigned, so the verified artefact would not be upstream left-right.

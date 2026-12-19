# papaya — case-study suitability

Paths: upstream clone `scratchpad/repos/papaya` (HEAD 92b44993, 2026-08-21); Specula records `scratchpad/specula-cs/systems/papaya/` (modules `core` [2 curated runs `case-studies-papaya{,_2}`] and `resize` [2 pipeline runs, reports not in checkout]).

## 1. Identity
- https://github.com/ibraheemdev/papaya — "fast and ergonomic concurrent hashmap for read-heavy workloads": lock-free open-addressing table with two-phase insert (entry CAS, then metadata byte), blocking or incremental resize with a parker, and epoch-based reclamation via the `seize` crate.
- 943 stars; pushed 2026-08-21; not archived; v0.2.5, edition 2021. Active. No successor. 100% Rust (20 Rust files / 6,437 code lines whole crate, `cloc .`).
- Crate-side verification: CI `safety.yml` runs Miri, AddressSanitizer, LeakSanitizer and stress tests; **no loom, no Kani**.

## 2. Core module(s)
Core = `src/raw/mod.rs` (2,844 lines: probe/insert/remove/resize/iter state machine) + `src/raw/utils/{parker,tagged,counter,stack,mod}.rs` (534) + `src/raw/alloc.rs` (235); public wrappers `src/map.rs` (1,691) / `src/set.rs` (916). `cloc src` = 12 files, **3,539 code**. Not separable: every operation is a CAS loop over shared table memory guarded by `seize` epochs; there is no message/step boundary.

## 3. Code-shape metrics (`src/`, `grep -rnE <pat> src --include='*.rs' | wc -l`)
| metric | count |
|---|---|
| `unsafe {` blocks | **109** (137 `unsafe` tokens; 18 `unsafe fn`, 7 `unsafe impl`) |
| `Atomic*` type mentions | **39** |
| `Ordering::` uses | **77** (`SeqCst` 16 / `AcqRel` 4 / `Acquire` 39 / `Release` 18 / `Relaxed` 23); `fence(` 0 |
| `async fn` / `.await` / tokio,futures | 2 / 7 / 4 — all in doc-comment examples for `pin_owned()`; the map API is synchronous |
| `Mutex<`/`RwLock<` | 2 |
| `.unwrap()` / `.expect(` / `panic!` / `assert*!` | 20 / 1 / 4 / 72 |
| `dyn` / `impl<` | 0 / 88 (heavily generic: `K, V, S: BuildHasher`, `ResizeMode`) |
| crypto crates | 0 (77 `ring::` hits are `Ordering::` substrings) |
| serde inside logic | 22 hits, all optional `src/serde_impls.rs` |
| `HashMap` | 202 hits (it *is* the type; std `HashMap` not used for logic) |

Files with unsafe/atomics: `set.rs map.rs raw/alloc.rs raw/utils/{tagged,counter,stack,parker,mod}.rs raw/mod.rs` (i.e. every non-serde file). Epoch reclamation (`seize`) is an external unsafe dependency with no clean trusted boundary usable by Verus.

## 4. Spec & proof availability (one line)
No published formal spec/proof; Specula `base.tla` 613 (round 1) / 752 (round 2) LOC + `MC.tla` 166/212 + `Trace.tla` 219/366, invariants `NoDuplicateEntry, NoLostEntry, ProbeChainIntegrity, PromotionSafety, ResizeStatusConsistency, CopiedCountBound, MetaConsistency, TagConsistency, NoUseAfterReclaim, NoStaleMetaOnEmptySlot, NoParkedOnAborted, IterWeakSnapshot, IterNoDoubleYield` (from `spec/*.cfg`); nothing reusable in our repo; no Verus/VerusSync/Prusti/Creusot/Kani/RustMC verification of papaya found (WebSearch 2026-09-09; RustMC text 0 hits). Closest formal work is VeriStruct/Verus verified *sequential* data structures, not a concurrent map.

## 5. Specula bug list (overview.md: 6 new, 0 known)
| # | bug | class | found by | status (gh api 2026-09-09) | ours? |
|---|---|---|---|---|---|
| 1 | aborting a blocking resize unparks the *source* table's parker, not the next table's -> waiters blocked forever | **deadlock** (liveness) | MC (`MC_hunt_parker_deadlock.cfg`, depth-7 counterexample in 5 s) + code audit; reproduced (16/16 threads stuck, `repro/test_bug1_abort_deadlock.rs`) | fixed PR #92 merged 2026-04-16 | no (liveness) |
| 2 | sustained hash-collision pressure makes concurrent resizes abort/restart without progress | **livelock** | dynamic testing during Bug 1 reproduction (not MC) | none cited; documented warning exists | no (liveness) |
| 3 | delayed phase-2 metadata store overwrites a concurrent removal's tombstone -> empty slot non-reusable | **invariant** (slot leak / probe-chain bloat, `NoStaleMetaOnEmptySlot`) | MC (`MC_hunt_meta_overwrite.cfg`, depth 11 in 16 s) + code audit; reproduced | Wontfix, PR #95 closed unmerged 2026-06-15 | yes *in principle* (spec forbids the store; would be an unclosable action) — blocked by port |
| 4 | remove+reinsert during iteration yields a key twice with different values | **invariant** (API contract, `IterNoDoubleYield`) | MC (`MC_hunt_iter_double_yield.cfg`, depth 11 in 7 s); reproduced | none cited | yes in principle (iterator-snapshot spec) — blocked by port |
| 5 | `ResizeMode::Incremental(0)` allows a no-copy resize -> `reserve` livelocks | **livelock** | not determinable: `resize` module `confirmed-bugs.md` is listed in `.record/files.tsv` but absent from the sparse checkout | none cited | no (liveness) |
| 6 | panic in user callback after failed CAS retry leaks the key owned by `HashMap::compute` | **other** (memory leak on unwind) | same missing record | none cited | no (Verus does not model unwinding/leaks) |

Totals: **1 deadlock, 2 livelock, 2 invariant (safety-typed), 1 leak; 0 weak-memory, 0 UAF, 0 panic.** MC-found: 3; testing: 1; unattributed: 2. Also cleared by MC (no violation): two-phase insert 844M states, resize race 1.53B, reclamation 206M. Paper Table 1 numbers not in checkout (catalog: 4 runs).

## 6. Effort (one line)
Not estimable as a port: bugs 3–4 are the kind of safety property our spec style states well, but the code that violates them is a 109-`unsafe`-block CAS loop with epoch reclamation and no per-node sequential handler, so Verus port cost is "rewrite the map" (months), not "port verbatim".

## 7. Story value (one line)
Different family (shared-memory concurrent data structure), well-known but not a distributed protocol; 2/6 bugs are safety-typed and only 1/6 has an upstream fix merged; a direct Specula comparison would be against loom/GenMC or VerusSync, not against us.

## 8. Verdict: **No**
papaya has the most safety-typed findings of the four (tombstone overwrite, iterator double-yield) and a compact invariant set that would translate to a Verus spec, but the implementation is the antithesis of the method's input: 109 `unsafe` blocks, 77 ordering annotations, external epoch reclamation, and lock-free CAS loops with no sequential step to instrument. 4 of 6 bugs are liveness or leak, outside safety-only. Biggest risk: even a heroic VerusSync-style proof would target a re-implementation, so "we verified papaya" would not be true of the upstream code Specula analysed.

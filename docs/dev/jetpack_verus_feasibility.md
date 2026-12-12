# Feasibility Assessment & Gap Report: Deductive Verification of Jetpack (tla-rs)

- **Scope**: assess whether the `tla+2tlars` front end of tla-rs can turn `jetpack.tla` directly into an implementation that can be deductively verified (in Verus).
- **Method**: a close reading of both sides in parallel, compared item by item: (a) which constructs Jetpack's TLA+ uses; (b) what the TLA+→Verus front end of tla-rs (`transpiler/src/tla/{tokenizer,parser,translator}.rs`) actually supports.
- **Input sources**: the `tla/` directory of the `stonysystems/jetpack` repository: `jetpack.tla` (808 lines), `base_raft.tla` (652), `jetpack_raft_composition.tla` (437). **Note: these files are not in the tla-rs repository.**

---

## TL;DR (conclusion first)

**Going directly from `jetpack.tla → jetpack.rs` is not feasible.** The root cause is that the **modeling paradigms are orthogonal**, compounded by more than ten front-end gaps (some cause outright parse errors, others **silently produce semantically wrong Verus**).

For Jetpack to go through tla-rs deductive verification, **the three modules must first be flattened and rewritten wholesale as a per-replica single-process spec**. That is **rewriting the protocol model**, not something translation can do automatically.

The one piece of good news: Jetpack is **pure safety and action-level** (only `[]` invariants, no `WF_`/`SF_`/`<>` liveness), and that side of it is friendly to the transpiler.

---

## 1. The most fundamental gap: orthogonal modeling paradigms

| | **Jetpack TLA+** | **Input the tla-rs front end expects** |
|---|---|---|
| State | Global multi-server arrays: `currentTerm[i]`, `log[i][j][k]`; `msgs` is a network-wide message bag | A single state record `s` for a single process; each variable is a field of the local replica's state |
| Actions | Explicitly take a server index: `HandlePreacceptRequest(i, m)`, updating `arr[i]` | `Next(s, s_, c)`, no server index, a local `s→s_` transition |
| Composition | Assembled with `INSTANCE base + wrapper`; no single file can be verified on its own | A single self-contained module |
| Variable count | The composition has **32 variables** in total (mostly Map-of-Map / bags) | Fixtures usually have 4~10 scalar fields |

**Evidence**: in `jetpack.tla:139-171` the variables are initialized via `[i \in Server \|-> ...]`; the action `SendBeginRecovery(i)` (:452) writes `arr[i]`. Compare the fixture that ships with tla-rs, `transpiler/tests/tla_examples/Raft.tla:12`: there `currentTerm/state` are **scalars** and actions **take no index**. The front end (`translator.rs:4977-4986`) maps each `VARIABLE` to a field of `LState` and has no notion of a per-server `[Server -> T]` array.

> This is not a case of "the syntax is slightly off"; these are two different philosophies of protocol modeling. The front end can stuff `currentTerm[i]` in (as a Map field), but **the semantics then become "a single global state record holding a pile of Maps", which does not line up with real distributed semantics**.

---

## 2. Blocker list (outright errors / silent mistranslation)

| # | Gap | Jetpack evidence | transpiler evidence | Consequence |
|---|---|---|---|---|
| B1 | **Global multi-server arrays vs a single process** | `jetpack.tla:139-171`, `base_raft.tla:97-109` | `translator.rs:4959-4986` has no per-server notion | Paradigm mismatch; needs a wholesale rewrite |
| B2 | **`@` (the EXCEPT old-value reference) is a hard parse error** | `[currentTerm EXCEPT ![i] = @ + 1]` all over base_raft | `parser.rs` `parse_primary_expr(659-762)` has no branch for `At` → `Err("Unexpected token: At")` | **The whole file fails to parse** |
| B3 | **Nested `EXCEPT ![i][j]` is silently mistranslated** | `jetpack.tla:386-388` `[log EXCEPT ![i][j]=..]` | `translator.rs:2078-2119` generates flat, side-by-side inserts `f.insert(i,v).insert(j,v)` instead of `f.insert(i, f[i].insert(j,v))` | **No error, but a semantically wrong spec comes out** |
| B4 | **Multi-module composition via `INSTANCE ... WITH` is dropped** | `composition:86-91` `INSTANCE base_raft` / `INSTANCE jetpack WITH ...` | `parser.rs:277-307` parses it into `module.instances`, but `translator.rs:3162-3186` **never reads it** | Every definition of the instantiated modules is silently lost |
| B5 | **No tokens for the message bag's `@@` / `:>`** | `msgs @@ (m :> 1)` (`jetpack.tla:201-217`) | `tokenizer.rs` has no `TokenKind` for `@@`/`:>` | Fails already in the lexer |
| B6 | **Heterogeneous records are merged into one struct, with fields defaulting to `int`** | 9 message kinds + `View`/`JPool` (with `SUBSET`/function-valued fields) | `generate_record_structs(translator.rs:4913-4946)`, field type `.unwrap_or("int")(:4941)` | Set/sequence/nested fields all get the wrong type |
| B7 | **No evidence that any real multi-server spec runs end to end** | — | The fixtures are all labeled "simplified/for testing"; `tla_examples_test.rs:441-660` only checks substrings such as `assert contains("pub struct LState")` and **does not check that the output compiles or verifies** | Green tests **cannot** be taken as evidence of feasibility |

---

## 3. Hard list (each needs its own implementation work)

| # | Gap | Evidence | Notes |
|---|---|---|---|
| H1 | Array updates are always `Map.insert`, losing the `Seq` type | `translator.rs:2083` | `log` (Seq)/`votes` (Set) are treated as Maps, so the types of `.len/.insert` do not match |
| H2 | `RECURSIVE` is silently skipped, with no `decreases` | `parser.rs:161-174` | Recursive helpers such as `AddMessages`/`RemoveCmd`/`Dedup` cannot pass the termination check |
| H3 | Set comprehensions support only a single variable | `parser.rs:770-828` | `{[a,b] : a \in Q, b \in R}` (`Resubmit`:687) is a hard parse error |
| H4 | `CHOOSE` is not executable on the exec path | `jetpack.tla:195-196, 597`; `translator.rs:2421` → ghost `choose` | Must be replaced by a deterministic, executable search (take the extremum / break ties) |
| H5 | `Quorum = SUBSET + Cardinality` | `jetpack.tla:184-193` → `.powerset()` | The powerset cannot be enumerated; must be rewritten as an "ack count * 2 > N" test |
| H6 | `\o` sequence concatenation is mistaken for an octal escape | `tokenizer.rs:741` reports "Expected octal digits after \\o" | `RemoveCmd`/`Dedup` depend on it |
| H7 | No support for `LAMBDA` / `SelectSeq` | `FilterNoOps==SelectSeq(seq, LAMBDA ...)` (:243) | Needs new tokens + translation to `iter().filter()` |
| H8 | A giant 32-variable state + cross-module `UNCHANGED` | `composition:35-80` | The risk of type-inference/EXCEPT errors grows with the nesting depth |

---

## 4. What is transpiler-friendly (reusable)

- **Pure read paths parse**: multi-dimensional reads `f[i][j]`, `Cardinality`, `SUBSET`/`UNION`/`DOMAIN`, `CHOOSE` for picking a leader, and nested records all work at the parsing level (`parser.rs:1106/1999/588-597`, `translator.rs:2610`). **The front end "can read but cannot reliably write".**
- **Pure safety, no liveness**: Jetpack has only `[]` invariants and no `WF_`/`SF_`/`<>`. That spares us the whole temporal-logic/fairness side.

---

## 5. Conclusion and recommended route

**Core conclusion**: the two independent analyses agree that **the real `jetpack.tla` cannot go straight down this pipeline**. The bottleneck is not "a few missing operators" but "orthogonal paradigms + a write path (`@`/nested `EXCEPT`/types) and multi-module composition that are all unreliable".

There are three possible routes:

| Route | What it involves | Effort | Assessment |
|---|---|---|---|
| **R1. Rewrite the spec as single-process** | Manually reduce Jetpack to a per-replica `s/s_` spec (drop the `[i]` dimension, drop the `messages` bag, turn quorums into counts, make CHOOSE deterministic), then run it through the tla-rs pipeline | Large | **The recommended long-term route**, but validate a minimal slice first |
| **R2. Extend the transpiler front end** | Add `@`/nested `EXCEPT`/`INSTANCE` inlining/per-server arrays/type inference to the front end | Larger (changes the tool itself) | General, but slow to pay off; can come as a by-product |
| **R3. Bypass the TLA+ front end and hand-write the Verus spec** | Following `src/protocol/Paxos/paxos.rs`, hand-write a minimal Verus spec of Jetpack's recovery layer | Medium | **Fastest for the minimal slice, "single-value agreement in the recovery layer"** |

**Recommended first step**: take **a minimal slice of R3**, i.e. hand-write a Verus spec of "3-phase single-value agreement in the recovery layer + an assumed base contract" (single-process `s/s_` style), reusing the pattern of the Paxos proof already completed in the repo. It sidesteps **every blocker** listed in this report (it touches neither the TLA+ front end, nor multi-server arrays, nor INSTANCE), and it is the smallest viable unit for getting the "Jetpack-in-Verus" route to work. R1/R2 scale it up afterwards.

---

## Appendix: evidence sources

- Jetpack TLA+: `stonysystems/jetpack@jetpack` branch, `tla/{jetpack,base_raft,jetpack_raft_composition}.tla`
- tla-rs front end: `transpiler/src/tla/{tokenizer,parser,translator}.rs`, `transpiler/src/main.rs` (the pipeline subcommands), `transpiler/tests/tla_examples/*.tla`, `transpiler/tests/.../tla_examples_test.rs`
- Reference for the tla-rs input paradigm: `src/tla+/TwoPhase/Twophase.tla` (the single-process paradigm, generated in reverse by verus2tla)

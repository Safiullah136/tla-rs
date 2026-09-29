# rust-crdt (`crdts` crate) — category-1 candidate (CRDT library)

`$S` = `<scratchpad>/cat1/`.
Clone `$S/repos/rust-crdt`, HEAD `c92f8d1`, commit date **2024-05-06** (a docs fix).

## 1. Identity

- `gh api repos/rust-crdt/rust-crdt`: **1,545 stars**, `pushed_at 2024-06-16`, not archived.
  **Dormant** ~2.3 years; one open 2025 issue (#159) unanswered.
- crates.io `crdts`: **2,504,658 total / 915,744 recent**, max 7.3.2 (2023-08-08). The recent
  downloads are almost all version 7.3.2 and track **`smg-mesh`** (1,650,491 / 865,587 recent;
  "Mesh gossip protocol and distributed state synchronization for Shepherd Model Gateway",
  `smg-project/smg`, an LLM-routing gateway). Other reverse deps (23 total): MaidSafe/Autonomi
  (`sn_registers`, `sn_node`, `ant-registers` — older versions), `proptest-lockstep`, `banyanfs`,
  `pollen-crdt`, `libmarathon`.
- Algorithms follow Riak DT (ORSWOT with deferred removes, VClock, Map with reset-remove
  semantics, MVReg, LWWReg, GCounter/PNCounter, GSet, GList, List (LSEQ-like), MerkleReg).

## 2. Core module(s)

`cloc src`: **20 files, 3,094 code lines**. Largest: `map.rs` 713 lines, `orswot.rs` 549,
`vclock.rs` 358, `vvwe.rs` 332, `identifier.rs` 323, `merkle_reg.rs` 315, `list.rs` 293.
API is two traits (`src/traits.rs`): `CmRDT { validate_op, apply(op) }` and
`CvRDT { validate_merge, merge(other) }`, plus `ResetRemove`. Pure data structures, no I/O at all.
Tests: `test/` 2,207 code lines, quickcheck-based (`#[cfg(feature = "quickcheck")]`).

## 3. Code-shape metrics (`$S/shape.sh src`)

| metric | count |
|---|---|
| `async fn` / `.await` / `tokio::` | **0 / 0 / 0** |
| `unsafe` | **0** |
| `Atomic*` / `Ordering::` | **0 / 0** |
| `Mutex`/`RwLock` | **0** |
| `unwrap()` / `expect(` / `panic!` | 4 / 0 / 1 |
| `dyn ` | 6 (quickcheck `shrink` iterators) |

`HashMap`/`HashSet`/`BTreeMap` everywhere (Verus has specs for `HashMap`/`HashSet`; iteration order
reasoning will be needed for `merge`).

## 4. Crisp safety property

Yes, the textbook one: **strong eventual consistency** — two replicas that have applied the same
set of (causally delivered) ops, or merged the same set of states, are in equal states; plus
per-type semantics (e.g. ORSWOT: an element is present iff some add-dot is not covered by a
remove context — "add wins"; `merge` is a join: commutative, associative, idempotent).

## 5. Spec availability and prior formal work

- No authors' spec. But this is the best-studied corner of formal methods for replicated data:
  Gomes, Kleppmann, Mulligan, Beresford, *Verifying Strong Eventual Consistency in Distributed
  Systems*, OOPSLA 2017 (Isabelle; RGA, counter, OR-Set, op-based); *Verifying SEC in δ-CRDTs*
  (arXiv:2006.09823, Isabelle); Nieto et al., ECOOP 2023 (Iris/Aneris, state-based CRDTs);
  Nagar & Jagannathan, *Automated Parameterized Verification of CRDTs* (CAV 2019); *Type-Checking
  CRDT Convergence* (PLDI 2023). All on models, none on this code.
- 2026: Jacob, Stuber, Hartenstein, *Towards System-Oriented Formal Verification of Local-First
  Access Control* (arXiv:2604.23560) verify their own replicated data type **in Verus** — direct
  related work for any CRDT case study (they name Keyhive/Matrix as future work).

## 6. Bug signal

Issues/PRs (`gh search issues|prs --repo rust-crdt/rust-crdt`): #33 "reset_remove.rs example
fails" and #35 (open since 2018) "Improve testing to generative testing to catch bug discovered in
broken reset_remove.rs example"; PR #67 "examples/reset-remove was merging in an already modified
map"; PR #118 "Bug fix: make identifier dense" (List identifiers, 2021); #159 (2025-11, open)
"Map failed to validate_op using new AddCtx". Few bugs reported, but also few eyes since 2023.
Riak's ORSWOT/Map lineage is known to be subtle (deferred removes, reset-remove on nested CRDTs);
`map.rs` + `orswot.rs` deferred-op paths are the prove-or-find targets.

## 7. Effort and biggest blocker

- Port is easy (3K LOC, pure, generic over `M`/`A`). The spec is an abstract "set of delivered ops
  → value" function per type; the ghost log per replica is the sequence of applied ops/merges.
- **Biggest blocker: fit to the method's story.** This is a library of data types, not a node
  protocol: there are no handlers, no messages defined by the library, no network. The composition
  theorem collapses to "replicas with equal delivered-op sets have equal state", which is exactly
  the classical CRDT proof — the paper would read as "we re-did Gomes et al. on Rust code".
  Nested `Map<K, V: CmRDT>` with reset-remove is where the proof would get interesting.
- Secondary: project dormancy — findings would have no maintainer to receive them (smg-mesh would).

## 8. Verdict — **Optional**

Cleanest code in the CRDT group (0 unsafe/async/atomic, 3K LOC), real downstream downloads, a
crisp SEC property and a rich literature to compare against. But it exercises our method only
degenerately (no protocol, no messages), and the project is dormant. Good as a small secondary
study or a "CRDT sanity" appendix, not as the headline category-1 case.

**Could not determine**: what fraction of `smg-mesh`'s correctness actually rests on `crdts`
(which types it uses); whether Autonomi's current network still uses `crdts` (its latest
`ant-registers` is 0.4.7 from 2025-01).

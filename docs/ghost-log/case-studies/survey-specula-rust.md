# Case-study candidate survey: the 12 Rust systems in Specula's Table 1

Date: 2026-09-09. Question: of the 12 Rust systems evaluated by Specula (arXiv 2607.25333, Table 1), which
could serve as case studies for our ghost-log refinement method? The per-system evidence (clones, cloc, grep
counts, a per-bug classification of what Specula recorded, searches for public specs/proofs) is in the
`survey/` directory, one file per system; this document is the summary and the verdicts.

The method's hard constraints (which decide "is it possible at all"): the core protocol logic consists of
sequential handlers (no async, no tokio channels mixed into the logic); no unsafe and no atomics with memory
orderings; cryptography/serialization can be made `external_body` behind a clean boundary; an atomic spec +
Verus inductive safety proof is required (or has to be written); we prove only safety (+ panic-freedom), not
liveness, and do not model crash recovery. Reference point: raft-rs, a synchronous state machine with a
6K LOC core and spec + proof already available; port + instrumentation + composition took about 1 week.

## 1. Summary table

| System | Protocol family | Core code shape | Spec / proof | Specula bugs (safety / panic / liveness / crash / weak memory) | We can catch | Estimated effort | Verdict |
|---|---|---|---|---|---|---|---|
| tikv/raft-rs | Raft | Synchronous, 6K, 0 async/unsafe/atomic | Available | 4: 0/1/3/0/0 | 1 (panic) | Done | Baseline |
| openraft | Raft (vote partial order, lease, prevote, N-way joint) | Engine 3.9K + dependencies 5.5K, 1 async fn, 0 unsafe/atomic/HashMap; ~250 lines of decision logic remain in raft_core | Needs a fork of the spec (std mode 1–2 weeks + 1 week of proof review; adv mode +6–9 weeks) | 0 by TLC (447 million states), 1 audit finding at debug_assert level | — | 7–9 weeks (std) | Optional: best shape, but still Raft and no bug story |
| async-raft | Raft | 2.5K core, 42 async fn / 115 await, storage awaited inline | Reuse ours | 8: 4/0/3/1/0 (TLC 5 + review 3) | 4 (the commit pre-check and the optimistic initial matchIndex would show up directly as failures to close; reads and snapshots need spec extensions) | 5–7 weeks | No (dead since 2021; port = rewrite) |
| AptosBFT / Jolteon | 2-chain HotStuff | SafetyRules etc. ~3.5K synchronous, 0 async/lock/atomic; RoundManager 2.1K all async + `Arc<Mutex<SafetyRules>>` | No TLA+; LiDO (PLDI'24, Coq) proved Jolteon's safety + liveness and can serve as a blueprint | 1: 0/0/0/1/0 (double vote from signing before persisting; upstream #18298 closed, maintainers do not acknowledge it) | 0 (needs a crash model) | 3.5–5 months | Recommended (conditional): best-fitting shape and the proof has a blueprint, but no bug story |
| Sui / Mysticeti-C | DAG BFT | Core is synchronous and command-driven, 6.5K production LOC, 0 async/unsafe/atomic; but `Arc<RwLock<DagState>>` is shared across tasks, 64 BTreeMap uses, ~160 abort points | No TLA+; S&P'26 Rocq (LiDO-DAG) protocol-level proof, not portable | 2: 0/2/0/0/0 (both found by TLC, neither fixed) | 2 (hit directly by panic-freedom) | 5–7 months | Optional: cleanest bug story, highest cost (8–12 weeks of DAG proof) |
| Autobahn | Slot-pipelined BFT + DAG dissemination | 2.7K core, 0 unsafe/lock, but 26 async fn / 88 await, 147 unwrap, HashMap iteration order determines commit order | No spec/proof of any kind that can be ported | 21: 12/5/3/1/0 (TLC 3 + review 18; 15 confirmed by the authors by email) | 11 definite + 7 conditional | 4.5–6 months | Optional: largest overlap with Specula, but 17 stars, unmaintained, and the cryptography is a FIXME |
| spdm-rs | Device authentication / AKE session protocol (DMTF SPDM) | 20K core, `no_std` + `forbid(unsafe)`, 0 atomic/HashMap, `maybe_async` fully synchronous under `is_sync` (confirmed to compile); 21 `handle_*` responders + a 7-state connection machine + a 3-state session machine; post-send state transitions have to be moved into step | None; the Tamarin models (USENIX Sec'23/CCS'25) only provide a list of properties | 10: 6/1/2/0/0 (+1 policy; 8 confirmed by developers; 3 fixed, 3 still at HEAD) | 5–6 | 3–4.5 months | Optional (strong runner-up): a different protocol family, 60% of bugs safety-type, maintained by Intel |
| HotShot | HotStuff-2 | 10.5K, 96 async fn, all state in `Arc<RwLock<Consensus>>`, 3 unsafe ManuallyDrop | No machine-checked proof of HotStuff-2 | 6: 1/0/1/2/0 (+2 conditional) | 1 | 8–11 months | No (archived; port = reimplementation) |
| Aptos Quorum Store | Narwhal-style dissemination (no consistency property) | DashMap + AtomicU64 with mixed orderings, a spawn per message, 6 select! | — | 2: 0/1/1/0/0 (both from review/tests) | 0 | — | No |
| arc-swap | Lock-free pointer | 37 unsafe, 53 Atomic, 27+~115 Ordering | — | 8: 0/1/0/0/7 | 0 | — | No (weak memory) |
| papaya | Lock-free HashMap | 109 unsafe, 39 Atomic, 77 Ordering | — | 6: 2 invariant / 1 deadlock / 2 livelock / 1 leak | 0 | — | No |
| kanal | Channel | 113 unsafe, 17 Atomic, 50 Ordering + 11 fence | — | 3: 2 invariant / 1 UAF | 0 | — | No |
| left-right | Two-copy read/write separation | 11 unsafe, 28 Atomic, 26 Ordering | — | 3: 2 UAF / 1 panic | 0 | — | No (Verus cannot express the dual ownership in `Aliased<T>`) |

(The bug classification is in §5 of each system's file. "We can catch" = given a suitable spec, the bug would
show up as an action that fails to close or as a panic-freedom obligation that cannot be proved.)

## 2. Conclusions

**Only 5 are feasible (openraft, AptosBFT, Sui, Autobahn, spdm-rs), and none of them is a quick win; the 4
concurrency libraries plus HotShot, Quorum Store and async-raft are "No".**

Three firm conclusions:

1. **The concurrency libraries are out as a family** (arc-swap / papaya / kanal / left-right): their bugs are
   fundamentally about memory ordering and UAF, and Verus has no weak-memory model; the relevant tools
   for them are loom/GenMC-style stateless model checking or VerusSync, not us. Our search
   found no Rust verifier (Verus/Prusti/Creusot/Kani) that has verified any of these four crates.
2. **The cost is set by the spec + proof, not by the code.** For all five feasible systems, porting the code
   is on the order of 4–8 weeks; the difference lies in the proof: openraft can fork our Raft proof (a matter
   of weeks), Jolteon has LiDO's Coq blueprint (4–6 weeks), SPDM's invariants are fairly local (3–5 weeks),
   and Mysticeti/Autobahn need Byzantine inductive invariants written from scratch (8–12 weeks; Moonshot's
   Ivy proof, with 190 invariants / 140 person-hours, is the nearest data point).
3. **"Finding Specula's bugs" holds for only three systems**: Sui (2/2, all panics, unfixed), spdm-rs
   (5–6/10, safety-type, 3 of them still at HEAD), and Autobahn (11–18/21, but the code is unmaintained and
   the cryptography is the authors' own FIXME). On openraft and AptosBFT, Specula itself found no safety
   bugs, so all we could offer is the positive result "0 safety bugs + N panic obligations".

## 3. Recommendation

The three case studies are positioned as raft-rs (done, the most complex, deployed in tikv) + two
repositories that are "well known, need not be this complex, and preferably come from a different protocol
family". By this standard:

- **Second: spdm-rs (recommended).** The only system that satisfies all of "a different protocol family + a
  direct head-to-head with Specula + bugs mostly safety-type + an acceptable code shape". `no_std`,
  `forbid(unsafe)`, zero atomics, purely synchronous under `is_sync`, a cryptography boundary through `fn`
  pointers: a portable shape that is rare in real security libraries. DMTF SPDM is the underlying standard for
  PCIe/CXL IDE and TDISP, and CVE-2023-31127 shows that state-machine bugs in this protocol are real and
  serious. Budget: 3–4.5 months. The main risk is writing a two-role spec from a prose standard and proving
  it through to transcript/key consistency; the property list from the Tamarin papers has to serve as an
  external anchor for the spec, so that the spec does not become a restatement of spdm-rs's own reading of
  the standard.
- **Third: one of two.** If a BFT family is wanted, choose **AptosBFT** (the SafetyRules layer is a
  synchronous module isolated for auditing, LiDO provides Jolteon's invariant structure, Aptos mainnet,
  6.4K stars; cost 3.5–5 months; the weakness is that there is no bug story unless a crash model is added to
  adjudicate #18298). If a low-risk third one with "the same spec, a different code shape" is wanted, choose
  **openraft** (its Engine/Runtime architecture is the textbook shape for the method, and Specula's
  `INSTRUMENTATION.md` already maps 15 handlers to actions; 7–9 weeks; the weakness is that it is still
  Raft, and 0.10 is an alpha that changes daily).
- **Sui and Autobahn are not recommended as the main line**: Sui has the prettiest bug story, but the DAG
  proof + the `RwLock<DagState>` refactor add up to 5–7 months; Autobahn is Specula's flagship, but it is a
  17-star prototype with zero issues that, by its own account, has cryptography turned off, so "we proved it"
  carries little external value.

Any side-by-side comparison must state one thing clearly: Specula's raft-rs/openraft results (TLC, hundreds
of millions of states, 0 safety violations) are external corroboration of our conclusion that there are
"zero safety bugs inside the gate"; and of the 74 bugs Specula reports across the 13 systems in the table
(70 without the raft-rs baseline), the roughly 35–40 that
fall within our reach are all conditional on "having a spec". Where the spec comes from, and whether the code
can get into Verus, is the real gap between the two methods.

## 3.1 Revised selection scope (decided 2026-09-09)

User decision: the case studies go from 3 to **4 = 2 with many users + 2 with few users and immature code**,
and the explicit goal of the latter is to **actually find bugs**. The basis is the anti-correlation in this
survey's data (the §1 table + the comparison above of Sui/Aptos vs Autobahn/spdm-rs): the odds of finding a
safety bug in the core of a mature system are low to begin with, so hanging the "find bugs" metric on a system
with a large user base is a mismatch. Division of labor:

- **Many users (2)**: raft-rs (done) + 1 more. The value is "it can verify real production code"; bugs are not
  the KPI. On systems of this kind, bug yield comes mainly from two levers: panic-freedom and "the project's
  own logic" (roadmap §5 0b/0b-0).
- **Few users, immature (2)**: the value is the bugs. The selection criteria become "small (can be verified
  within a few weeks) × protocol state machine × has a safety property × acceptable code shape × not yet
  swept by formal methods (or swept by Specula, allowing a head-to-head comparison)". In this table, the
  natural members of this category are Autobahn (17 stars, 21 bugs, 12 safety-type) and spdm-rs (58 stars,
  10 bugs, 6 safety-type, maintained by Intel); beyond that, young Rust systems outside Specula's table need
  a separate survey.

## 4. Previously parked candidates (tendermint-rs, smoltcp, omnipaxos, LDK)

Not rechecked in this round. How they relate to this table: omnipaxos is in the same category as openraft
(Rust consensus libraries, same family); the tendermint-rs light client is in the same category as spdm-rs
(non-consensus protocol state machines whose property is the consistency of verification rules); smoltcp
differs from both (a TCP state machine; its spec can be anchored to RFC 9293). If AptosBFT/openraft ends up as
the third, these can serve as alternates, down-weighted according to "whether they overlap with Specula".

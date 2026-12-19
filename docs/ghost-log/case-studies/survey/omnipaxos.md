# haraldng/omnipaxos — case-study suitability

Scratch paths used below:
- clone: `scratchpad/repos/omnipaxos` (`git clone --depth 1` then `git fetch --unshallow`), HEAD
  `bd234be231626ebb552a8e2f1825901aa0d19ba7`, **2025-02-15**, "Use peers to check who to send
  Prepare to. Fix #156". Workspace version `0.2.2`.
- TLA+ clone: `scratchpad/repos/omnipaxos-tla` (`git clone --depth 1`), HEAD
  `0cea08abd2a490a1c505fb9004c2834c638ebb7d`, 2023-03-14, "First commit" (the only commit).
- Specula records: **none.** `ls scratchpad/specula-cs/systems/` returns 30 systems
  (aleph-bft, aptos, arc-swap, asterinas, async-raft, autobahn, babylon, bespoke-olap, ccc,
  dqueue, hotshot, kanal, left-right, libspdm, locksvc, openraft, papaya, raftkvs, slatedb,
  spdm-rs, sregym, substrate, sui, swiftpaxos, tikv, tokio, vibeos, vibetensor, vsr-rs, xline)
  — **no `omnipaxos`**. See §5.

---

## 1. Identity

- Repo: https://github.com/haraldng/omnipaxos — "OmniPaxos is a distributed log implemented as a
  Rust library." KTH (Harald Ng, Seif Haridi, Paris Carbone). Published as
  **Omni-Paxos: Breaking the Barriers of Partial Connectivity, EuroSys '23**
  (DOI 10.1145/3552326.3587441, DBLP `conf/eurosys/NgHC23`).
- `gh api repos/haraldng/omnipaxos`: **222 stars**, 44 forks, 12 watchers, 17 open issues,
  `archived: false`, `created_at: 2021-02-24`, **`pushed_at: 2025-11-17`**, Apache-2.0,
  homepage omnipaxos.com.
- **The `pushed_at` is misleading.** `gh api repos/haraldng/omnipaxos/branches` + per-branch
  `commits?sha=<b>&per_page=1`:

  | branch | last commit |
  |---|---|
  | `master` (default) | **2025-02-15** |
  | `harald-metronome-worksteal-flush-no-leader` | 2025-11-17 ("fix cache for large pids") |
  | `metronome-nobatch` | 2024-11-17 |
  | `no-cache` | 2025-02-04 |
  | all 12 others | 2022-05 … 2024-03 |

  The 2025-11 push is a **research-experiment branch for a follow-up paper (Metronome)**, not
  maintenance of the library. Nothing has landed on `master` since 2025-02-15 — **19 months of
  zero maintenance** as of 2026-09.
- `gh api repos/haraldng/omnipaxos/tags` and `/releases`: **empty — no git tags, no GitHub
  releases, ever.**
- Commit history (`git rev-list --count HEAD` = **146 commits total since 2021-02**;
  `git log --format=%ad --date=format:%Y | sort | uniq -c`):

  | year | commits |
  |---|---|
  | 2021 | 40 |
  | 2022 | 17 |
  | **2023** | **78** (paper year + the only two releases) |
  | 2024 | 7 |
  | 2025 | 4 |
  | 2026 | **0** |

- Contributors (`gh api .../contributors`): **8**, of which `haraldng` = 108 of 146 commits.
  Effectively a one-author project with a second contributor (`kevin-harrison`, 14).
- Language mix (`cloc --include-lang=Rust .`): 52 Rust files, **9,058 code lines** in the whole
  workspace. Pure Rust, no C#/Go/Clojure. Four crates: `omnipaxos` (library),
  `omnipaxos_storage` (MemoryStorage + RocksDB PersistentStorage), `omnipaxos_ui` (TUI),
  `omnipaxos_macros` (derive).
- Maintenance status: **effectively dormant.** Not archived, no successor announced, but no
  release since 2023-11-06, no master commit since 2025-02-15, and open issue #138 ("Release a new
  version with `write_atomically` in `Storage`", 2024-08-23) is still unanswered.

---

## 2. Core protocol module(s)

`cloc --by-file omnipaxos/src` → 20 files, **3,813 code**. Split by role:

| file | code | role |
|---|---|---|
| `storage/internal_storage.rs` | 471 | **protocol** — log/index/snapshot/stopsign algebra, `sync_log`, `append_on_prefix`, `create_diff_snapshot`, trim/compact |
| `sequence_paxos/mod.rs` | 415 | **protocol** — `handle(m)` dispatch, `append`, `reconfigure`, `create_log_sync`, forwarding |
| `util.rs` | 404 | **protocol** — `LeaderState`, `PromiseMetaData` ordering, `Quorum`, `SequenceNumber`, `LogicalClock` |
| `sequence_paxos/leader.rs` | 381 | **protocol** — Prepare phase, `handle_majority_promises`, AcceptSync/AcceptDecide/Decide emission |
| `omni_paxos.rs` | 337 | **protocol wrapper + config validation** — `handle_incoming`/`take_outgoing_messages`/`tick`/`append`/`reconfigure` |
| `ballot_leader_election.rs` | 276 | **protocol (leader election)** — quorum-connected BLE, `update_happiness`, `check_takeover` |
| `sequence_paxos/follower.rs` | 257 | **protocol** — `handle_prepare/acceptsync/acceptdecide/decide/accept_stopsign`, `check_valid_ballot`, seq-num gating |
| `messages.rs` | 191 | **protocol** — message structs/enums (derives only) |
| `storage/mod.rs` | 114 | **protocol** — `Storage`/`Entry`/`Snapshot` traits, `StorageOp` |
| `storage/state_cache.rs` | 96 | **protocol** — in-memory mirror of persisted metadata + batching buffer |
| `errors.rs` + `lib.rs` | 56 + 22 | protocol-adjacent |
| **protocol subtotal** | **3,020** | **what a Verus port must cover** |
| `unicache/{lfu/mod,lru_cache,lfu_cache,lfu/serialization,mod}.rs` | 739 | feature-gated (`unicache`, off by default) dictionary-compression caches |
| `utils/{ui,logger,mod}.rs` | 54 | host |

Sibling crates: `omnipaxos_storage/src` **510** (MemoryStorage + RocksDB backend — pure host,
replaceable), `omnipaxos_ui` + `omnipaxos_macros` + `examples` **1,316**.

### Separability: **yes — this is the cleanest `step()` machine of any candidate surveyed.**

`omnipaxos/src/omni_paxos.rs` is literally the raft-rs `RawNode::step`/`ready` shape, with no
`Ready` struct needed because outgoing messages are drained explicitly:

```rust
pub fn handle_incoming(&mut self, m: Message<T>) {          // omni_paxos.rs:331
    match m {
        Message::SequencePaxos(p) => self.seq_paxos.handle(p),
        Message::BLE(b) => self.ble.handle(b),
    }
}
pub fn take_outgoing_messages(&mut self, buffer: &mut Vec<Message<T>>) { … }  // :293
pub fn tick(&mut self) { … }                                // :376  logical clock, no wall clock
pub fn append(&mut self, entry: T) -> Result<(), ProposeErr<T>> { … }         // :344
pub fn reconfigure(&mut self, new_configuration: ClusterConfig, …) { … }      // :352
```

The library ships **no network layer at all** (`grep -rn 'tokio\|std::net\|TcpStream' omnipaxos/src`
→ 0). The README's "no runtime, bring your own network" claim is literally true.

One structural difference from raft-rs: **storage is called synchronously inside the handlers**
through the user-supplied `Storage<T>` trait (`omnipaxos/src/storage/mod.rs:125-195`), rather than
being handed back to the host as a `Ready`. That is *fine, arguably better*, for our method:
`Storage` is a 19-method pure trait over (log, promise, accepted_round, decided_idx, compacted_idx,
stopsign, snapshot), and `write_atomically(Vec<StorageOp<T>>)` gives a single atomic-commit point
that maps directly onto a spec-level state update. In the Verus port, `Storage` becomes a trait
with a spec model and the concrete impls become `external_body`. The one wart: `StorageResult<T> =
Result<T, Box<dyn Error>>` (`storage/mod.rs:98`) — a `dyn` that must be erased in the port.

---

## 3. Code-shape metrics

All commands run from `omnipaxos/src` unless noted. "core" = the 20 files of `omnipaxos/src`;
"protocol" = the 12 files listed as protocol in §2 (3,020 code).

| metric | grep | core | protocol only |
|---|---|---|---|
| `async fn` | `grep -rn 'async fn' --include=*.rs .` | **0** | **0** |
| `.await` | `grep -rnF '.await'` | **0** | **0** |
| `tokio::` / `futures::` | | **0 / 0** | **0 / 0** |
| `unsafe` | `grep -rnE '\bunsafe\b'` | **0** | **0** |
| `Atomic*` | | **0** (1 hit is the word "Atomically" in a doc comment, `storage/mod.rs:130`) | 0 |
| `Ordering::` | | 12 — **all `std::cmp::Ordering`**, zero `sync::atomic::Ordering` | 12 |
| `Arc<` | | **0** | 0 |
| `Mutex` / `RwLock` | | 2 / 0 — both in `utils/logger.rs` (slog sink), host | **0** |
| `unwrap()` | | 39 | **12** (`internal_storage` 5, `util` 4, `sequence_paxos/{mod,leader,follower}` 1 each) |
| `expect(` | | 34 | **34** (`leader` 11, `follower` 10, `mod` 7, `omni_paxos` 4, `internal_storage` 1, `util` 1 — nearly all `READ_ERROR_MSG`/`WRITE_ERROR_MSG` on storage failure) |
| `panic!` | | 4 | **3** (`storage/mod.rs:205,209` `NoSnapshot::create/merge`; `util.rs:182` `"No Metadata found for promised follower"`) |
| `unimplemented!` | | 2 | **1 live** (`internal_storage.rs:154`, see §9) |
| `assert!`/`assert_eq!` | | 21 (19 of them in the `unicache` inline test modules) | **2** |
| `todo!` | | **0** | 0 |
| `dyn` | | 2 — `errors.rs:33` (`Error::source`), `storage/mod.rs:98` (`Box<dyn Error>`) | 2 |
| generics | `grep -rnE 'impl<\|pub struct [A-Z][A-Za-z]*<\|where'` | 120 lines; the whole library is generic over `T: Entry` and `B: Storage<T>`, with associated types `T::Snapshot` and (feature-gated) `T::UniCache` | |
| crypto (ed25519/blake/sha/bls) | | **0** | **0** |
| serialization in logic | `grep -rn serde` | 94 hits, **all `#[cfg_attr(feature="serde", derive(Serialize,Deserialize))]` derives**; the only runtime `serde_json` calls are in `unicache/lfu/serialization.rs` inline tests | **0 in protocol** |
| `HashMap` / `HashSet` | | 5 / 15 — **every single hit is inside `unicache/`** (LFU/LRU cache internals, feature-gated off by default). `grep -rn 'HashSet\|HashMap' sequence_paxos/ storage/ util.rs ballot_leader_election.rs messages.rs omni_paxos.rs` → **empty** | **0** |
| wall clock (`SystemTime`/`Instant`) | | **0** — time is a caller-driven logical tick (`LogicalClock`, `util.rs:393`) | **0** |
| randomness (`rand`) | | **0** | **0** |
| `spawn` / `thread` | | **0 / 0** | 0 |

Workspace-wide async check:

```
omnipaxos/src          async_fn=0 await=0 tokio=0 unsafe=0
omnipaxos_storage/src  async_fn=0 await=0 tokio=0 unsafe=0
omnipaxos_ui/src       async_fn=0 await=0 tokio=0 unsafe=0
omnipaxos/tests        async_fn=0 await=0 tokio=0 unsafe=0
examples               async_fn=4 await=6 tokio=7 unsafe=0
```

**Answer to caller question 1: YES, unqualified.** The entire library — all three crates and the
whole integration test suite — contains **zero `async fn`, zero `.await`, zero `tokio`, zero
`unsafe`, zero atomics, zero `Arc`, zero locks in protocol code, zero wall clock, zero randomness,
zero `HashMap`/`HashSet` on the protocol path, zero serialization inside logic**. Async exists only
in the four `examples/` files. This is a *better* port target than raft-rs on every one of these
axes, and it is ~half the LOC (3,020 protocol vs raft-rs ~6K).

Remaining port blockers, in order of cost:
1. `T: Entry` / `B: Storage<T>` generics with associated types `T::Snapshot` (and `T::UniCache`
   under a feature) — view functions per associated type, same class of work as openraft's
   `RaftTypeConfig` but with 2 associated types instead of ~8.
2. `Box<dyn Error>` in `StorageResult` — must become a concrete error enum or be erased.
3. 34 `expect(` on storage results: in the port these become either proof obligations
   (storage never fails) or an explicit error branch in the spec.
4. `PromiseMetaData`'s hand-written `PartialOrd` (`util.rs:36-51`) is **not a valid partial
   order** — see §9. The spec has to state the intended order, not the implemented one.
5. `#[cfg(feature = "unicache")]` appears at 34 sites *inside protocol files*
   (`sequence_paxos/leader.rs:182`, `follower.rs:76`, `mod.rs:87`, `storage/state_cache.rs` ×8).
   The port should pin `--no-default-features` + `macros` and exclude `unicache` (it is also the
   feature that breaks `sync_full_test`, issue #152).

---

## 4. Spec & proof availability

**Answer to caller question 2: yes, both a hand proof and a TLA+/PlusCal spec exist — and both
cover only a fraction of the code.**

### (a) The EuroSys '23 paper's hand proof
The paper states a safety proof built on two new properties, "Sequence Paxos Property **P2b**" and
"Sequence Paxos Invariant **P2c**" (a log-generalisation of Lamport's P1/P1a/P2c: *any proposal
issued must be a sequence that extends the highest-numbered sequence accepted among a quorum*),
with the proof in **Appendix A** alongside the PlusCal/TLA+ specification. I could **not retrieve
the PDF directly** — `dl.acm.org/doi/pdf/10.1145/3552326.3587441` returns HTTP 403 to both WebFetch
and `curl` with a browser UA, and the Semantic Scholar record
(`api.semanticscholar.org/graph/v1/paper/DOI:10.1145/3552326.3587441`) points only back at ACM
(open access, CC-BY, `citationCount: 15`). The above is from search-result excerpts of the paper
text, so treat the exact appendix contents as **unverified**. It is a *pen-and-paper* proof either
way — not machine-checked.

### (b) `haraldng/omnipaxos-tla` — the TLA+/PlusCal spec (found via `gh api search/code?q=OmniPaxos+extension:tla`)

- 4 stars, **one commit, 2023-03-14**, never updated since.
- `wc -l`: `omnipaxos.tla` **553**, `MC.tla` 21, `MC.cfg` 16.
- Invariants (`omnipaxos.tla:545-551`):
  - `Validity` — decided entries were proposed.
  - **`UniformAgreement == \A x,y \in Servers : decidedIdx[x] <= decidedIdx[y] => Prefix(logs[x], decidedIdx[x]) = Prefix(logs[y], decidedIdx[x])`** — this is exactly the crisp safety property
    we want (§5/§9 property signal).
  - `Integrity` (decided log grows monotonically as a prefix) — checked by a PlusCal `assert` inside
    the `Decide` macro (`:43`), not as a TLC invariant.
- `MC.cfg` was **generated 2022-01-12** and was model-checked at `NSERVERS=3, NPROPOSALS=3, MAXB=3`
  in "~20 minutes" (README). That is a *tiny* configuration — 3 servers, 3 commands, 3 ballots.
- **What the spec does NOT model** (from reading `omnipaxos.tla` end-to-end):
  - **Ballot Leader Election is abstracted away.** README: "the Ballot Leader Election and clients
    are modeled as an external process `ble_client` that generates events to the servers"
    (`omnipaxos.tla:509 BLECLIENT`, which nondeterministically bumps `current_rnd` and picks a
    `current_leader`). The paper's headline contribution — quorum-connected leader election — is
    *not* in the spec.
  - **No flexible quorums.** `MAJORITY == NSERVERS \div 2 + 1` is hardcoded at `:10`.
  - **No StopSign / reconfiguration.** `grep -c StopSign omnipaxos.tla` → 0.
  - **No snapshots, no trim/compaction, no `LogSync`, no sequence numbers, no batching,
    no resend, no `NotAccepted`, no `PrepareReq`.** The spec's message set is
    {LEADER, PREPARE, PROMISE, ACCEPTSYNC, ACCEPT, ACCEPTED, DECIDE, PROPOSE}; the code's is
    {PrepareReq, Prepare, Promise, AcceptSync, AcceptDecide, Accepted, Decide, AcceptStopSign,
     NotAccepted, ForwardedProposals, ForwardStopSign, Compaction} (`messages.rs:160-183`).
  - The spec's `ACCEPT` carries one command; the code merged accept+decide into `AcceptDecide` and
    added session/counter `SequenceNumber` gating (`util.rs:373-391`).
- **Verdict on reusability:** the spec is a genuinely useful *starting point* for the atomic spec —
  the state variables (`logs`, `decidedIdx`, `promisedRnd`, `acceptedRnd`, `promises`,
  `accepted`, `chosenIdx`) and the three safety properties transfer verbatim, and
  `GetMaxPromise` / `HandlePrepare` give the intended prepare-phase semantics in ~40 lines. But it
  describes a **January-2022 protocol** and the implementation was substantially rewritten in
  2023-11 (§9). It is **not a proof**, and TLC at (3,3,3) is a weak sanity check.

### (c) Prior formal-methods work on OmniPaxos
Search (`gh api search/repositories?q=omnipaxos` → 42 repos; WebSearch for Jepsen/Kani/Verus/Coq):
- **No Jepsen suite, no Kani, no Loom, no Coq/Isabelle/Ivy, no deterministic simulation.**
- Two KTH ID2203 course projects do black-box linearizability checking:
  `wenboxia/ID2203_Final_Project` ("OmniPaxos Jepsen Linearizability Testing", 0 stars) and
  `MKLepium/ID2203-Distributed-Systems-Final-Project`, whose README says (verbatim, via WebFetch):
  *"We also have a special test case that can demonstate a bug in the current version of the
  Omnipaxos library."* — reproduced by switching the OmniPaxos dependency and running
  `snapshot_test.py`. **No technical detail, no upstream report.** An unexplained, unfixed
  snapshot-path bug claimed by a third party is a live prove-or-find lead.
- Also `wilmerjohansen/battle-testing-omnipaxos` and `isakibul15/Battle-testing-OmniPaxos-Project`
  (0 stars each) — course "battle testing" projects, no published findings.

### (d) Reuse from our repo
**Essentially none.** OmniPaxos is Paxos-family, not Raft: leader election is decoupled and
*safety-neutral* (BLE only mints ballots; all safety is enforced by the Prepare/Promise handshake),
there is no `votedFor`, no `AppendEntries` prev-log-index matching, and the prepare phase adopts
"the promise with max `(n_accepted, accepted_idx)` suffix" rather than Raft's "leader has all
committed entries by construction". Our 17-action `LNextAtomic` and its inductive invariant do
**not** transfer. What *does* transfer is the pipeline: the ghost-log machinery, the rank-index /
routed-entry composition theorem (A4), and the handler→action instrumentation pattern.

---

## 5. Specula's bug list for this system

**There is none — OmniPaxos is not in Specula's Table 1.**
`ls scratchpad/specula-cs/systems/` lists 30 systems (§0); `omnipaxos` is absent. The closest
Specula subjects are `swiftpaxos`, `vsr-rs`, `raftkvs` and `openraft`.

What the *absence* of prior tool coverage means for us:

- **Upside (the honest one).** Every Specula-covered system in round 1 came pre-shopped: we could
  read their bug list and predict our result before writing a line. On OmniPaxos we would be first.
  RUBRIC2's young slot explicitly prefers "has NOT been model-checked before (or has, so we can
  compare)" — OmniPaxos is the *rare middle*: the authors model-checked a 2022 abstraction of the
  protocol at (3,3,3) and then rewrote the implementation, so we get **both** a comparison point
  and untouched ground. The framing writes itself: "the authors' own TLA+ spec covers 8 of the 12
  message types and none of reconfiguration, flexible quorums or snapshotting; we verify what it
  does not."
- **Downside.** No Specula record means (a) no ready-made instrumentation table (openraft handed us
  15 mapped handler points for free), (b) no independent confirmation that the code is
  model-checkable at all, and (c) no head-to-head "Specula found X, we found Y" comparison — which
  was a stated goal of the survey. We would be paying full price for the action mapping.
- **A caution.** Specula's team surveyed a lot of Rust consensus code and did *not* pick OmniPaxos.
  The most likely reason is §3 of the next section: it has no users. Absence of coverage here is
  weak evidence of low impact, not of hidden treasure.

---

## 6. Effort estimate

| stage | estimate | notes |
|---|---|---|
| **spec writing** | **2-3 wk** | `omnipaxos-tla` gives the state shape and the three safety properties for free, but only for the 2022 protocol. Writing the Verus atomic spec for *today's* code means adding: `AcceptDecide` (merged accept+decide), `LogSync` (snapshot + suffix + `sync_idx` + stopsign, `mod.rs:400`), `NotAccepted`, `PrepareReq`/`Phase::Recover`, `SequenceNumber` gating, flexible quorums (`is_prepare_quorum`/`is_accept_quorum` as spec parameters with the overlap side-condition `R+W > N`), and StopSign. Ballot Leader Election is modeled as an **adversarial ballot oracle** (exactly as the TLA+ `ble_client` does) — this is *sound and cheap*, and it is the paper's own claim ("separates liveness and safety logic"), so 276 LOC of BLE drop out of the safety obligation entirely. Estimate ~16-20 actions. |
| **safety proof** | **4-6 wk** — the dominant cost | This is a **Paxos** agreement proof (P1a/P2b/P2c chain to `UniformAgreement`), structurally different from our Raft Leader-Completeness proof. Nothing from `LNextAtomic`'s invariant transfers. Mitigations: the property is a clean prefix-agreement, the invariant chain is textbook and there is published mechanized guidance for MultiPaxos in TLAPS (arXiv:1606.01387, "Formal Verification of Multi-Paxos for Distributed Consensus"). Flexible quorums make it *easier* to state (the proof needs only "every prepare-quorum intersects every accept-quorum", i.e. `R + W > N`, which is exactly what `ClusterConfig::validate` enforces at `omni_paxos.rs:114`) but adds a genuine new obligation — see §9. StopSign adds a "sealed log" invariant. |
| **Verus port** | **2-3 wk** | 3,020 protocol LOC (half of raft-rs), and §3 shows **zero** of the usual blockers: no async, no unsafe, no atomics, no locks, no `HashMap`, no clock, no randomness, no serialization in logic. Real costs: `T: Entry`/`B: Storage<T>` generics with 2 associated types; erasing `Box<dyn Error>`; 34 `expect(` + 12 `unwrap()` + 3 `panic!` + 1 live `unimplemented!` as panic-freedom obligations; deciding whether the `Storage` trait is spec-modeled (recommended) or `external_body`. |
| **ghost-log instrumentation** | **1.5-2 wk** | No Specula instrumentation table exists, so the handler→action map must be written from scratch. The good news: the handler set is small and already named after protocol actions — `handle_prepare`, `handle_promise_prepare`, `handle_promise_accept`, `handle_acceptsync`, `handle_acceptdecide`, `handle_accepted`, `handle_decide`, `handle_accept_stopsign`, `handle_notaccepted`, `handle_preparereq`, `handle_leader`, `accept_entry_leader`, `accept_stopsign_leader` — 13 entry points across `leader.rs` + `follower.rs`, each 10-60 lines. |
| **composition** | reusable (~days) | `take_outgoing_messages` is the natural outputs boundary; the A4 rank-index/routed-entry theorem applies. Reconfiguration (StopSign → new `OmniPaxos` instance with a new `configuration_id`) is a *second* composition layer if we want cross-configuration safety — see §9. |
| **total** | **~10-14 wk** for Sequence Paxos + flexible quorums + StopSign-within-one-configuration; **~8-10 wk** if StopSign is deferred | raft-rs: ~1 wk port+instrument+compose with spec+proof pre-existing; the Raft spec+proof itself was several weeks. |

The shape of the cost is the mirror image of openraft: **the port is cheaper than raft-rs's, the
proof is the whole bill.**

---

## 7. Story value

- **Protocol family: genuinely different from Raft.** Paxos/Multi-Paxos lineage with (i) a
  *decoupled, safety-neutral* leader election, (ii) log-suffix adoption at prepare time rather than
  Raft's leader-append-only, (iii) flexible read/write quorums, (iv) log-sealing (StopSign)
  reconfiguration. Every round-1 candidate that was code-shape-suitable (raft-rs, openraft,
  async-raft) was another Raft. This is the strongest single argument for OmniPaxos.
- **Notability: published but small.** EuroSys '23 (a top-tier systems venue), 15 citations
  (Semantic Scholar), 222 stars. Not production infrastructure by any measure.
- **Specula overlap: zero** (§5). No direct comparison available.
- **Safety-typed bugs:** the open and historical issues are safety-typed (§9) — log divergence in
  the sync path (#152), stopsign-decidedness ambiguity (#96), wrong suffix on promise (#19). These
  are exactly the failure class our method catches.
- **A clean modeling story worth writing up.** The paper's central design claim is "we separate
  liveness (leader election) from safety (Sequence Paxos)". Our method can *check that claim*: if
  the safety proof goes through with BLE modeled as an unconstrained adversarial ballot oracle,
  we have machine-checked the paper's separation argument — which the authors only argued informally
  and their own TLA+ assumed rather than proved. That is a genuinely nice paper sentence,
  independent of whether we find a bug.

---

## 8. Verdict: **Optional, leaning No for the "young" slot on the user-base criterion**

The code shape is the best of anything surveyed: 3,020 protocol LOC, a literal
`handle_incoming`/`take_outgoing_messages`/`tick` state machine, and **zero** async, unsafe,
atomics, locks, hash maps, clocks, randomness or in-logic serialization anywhere in the library —
it is a smaller, cleaner raft-rs, in a different protocol family, with a crisp published safety
property (`UniformAgreement`) and an author-written TLA+ spec to bootstrap from. But RUBRIC2's
young slot requires the system be "genuinely used by someone (not a paper artifact with zero
users)", and the numbers say it is close to exactly that: **29,814 lifetime crates.io downloads,
last release v0.2.2 on 2023-11-06, no git tags or GitHub releases ever, 146 commits total, 4
commits in 2025 and 0 in 2026, master untouched for 19 months, 3 external reverse dependencies (all
from one 2026 project, `tsoracle-*` by prisma-risk, 181/153/23 downloads), 8 contributors of whom
one wrote 74% of the commits**. `gh api search/repositories?q=omnipaxos` returns 42 repos, of which ~30 are
KTH ID2203 / Boston-University course projects with 0-3 stars each. It is a well-built paper artifact with a handful of student users and one
recent hobbyist downstream. Biggest risk: **the code we would verify is not the code anyone runs** —
master diverged from the last published release by a near-total rewrite of the storage layer and of
all three `sequence_paxos` files (§9), so a bug found on master is a bug in unreleased, unused,
unmaintained code with no maintainer left to accept the fix (issue #138, an open release request,
has sat unanswered since 2024-08).

Recommend it **only** if the panel is willing to relax "genuinely used" to "published at a top
venue, so the protocol matters even if the crate does not", in which case its bug likelihood and
port cost are both excellent. If "used" is hard, prefer a candidate with real deployment.

---

## 9. Bug-likelihood assessment — **4 / 5**

### Maturity signals

| signal | measurement |
|---|---|
| age of protocol-critical code | `git log --follow`: `sequence_paxos/{mod,leader,follower}.rs` first commit **2023-02-22** (3.5 y), 19-22 commits each; `ballot_leader_election.rs` 2022-02-10, 21 commits; **`storage/internal_storage.rs` first commit 2023-11-14, only 3 commits ever** — the single largest protocol file (471 LOC) has been touched three times in its life. |
| release status | **`0.2.2`, published 2023-11-06. No tags, no GitHub releases, no 1.0.** |
| **master vs. released code** | `git diff --stat <last-commit-before-2023-11-07> HEAD -- omnipaxos/src`: **1,501 insertions / 1,814 deletions across 16 files**. `storage.rs` (936 lines) was deleted and replaced by `storage/{mod,internal_storage,state_cache}.rs`; `leader.rs` 499 lines changed against 381 code lines, `follower.rs` 381 against 257, `mod.rs` 282 against 415. **Master is a near-total rewrite of the protocol core that has never been released and has never run in production.** |
| test suite size | `cloc omnipaxos/tests` = **3,394 code** in 15 files vs 3,020 protocol code → ratio **1.12 : 1**. But only **37 `#[test]` functions**, and only **16** `#[test]`/`#[cfg(test)]` markers exist inside `omnipaxos/src` + `omnipaxos_storage/src` combined (i.e. essentially **no unit tests of the protocol state machine** — openraft has 34 pure-state engine test files, 5,517 LOC). |
| **disabled tests** | `grep -rn '#\[ignore\]' omnipaxos/tests/` → **4 hits, all of them in `recovery_test.rs` (lines 13, 52, 88, 127)**. **The entire crash-recovery test suite is disabled**, and has been since issue #52 was opened **2022-09-01** (still open). |
| **failing test** | Issue **#152** (open, 2025-02-05, "Fix sync_test_full"): with `unicache` enabled, `sync_full_test` panics. The pasted output shows the follower's snapshot containing `[1,2,3,6,7,4,5]` at `trimmed_idx: 5` while the leader has `[1,2]` at `trimmed_idx: 2` plus `3,4,5,10,11,12` — i.e. **the follower's decided log is not a prefix of the leader's and its entries are out of order.** That is a `UniformAgreement` symptom, open and unfixed. |
| fuzzing / DST / Jepsen / model checking in CI | `.github/workflows/ci.yml` runs exactly: `test_all_features.sh -c` (cargo check over feature combos), `cargo test` on stable+nightly, `cargo fmt --check`, `cargo clippy -D warnings`, plus a nightly cron. `check.sh` adds nothing else. **No fuzzing, no proptest, no deterministic simulation, no Jepsen, no model checking, no sanitizers.** |
| closed correctness bugs in the tracker | 76 issues total (61 closed, 15 open) + 88 PRs. Correctness/consistency/data-loss-flavoured: **#19** "Wrong suffix and sync_idx when handling Promise in Accept phase … Otherwise the follower can be wrongly synced" (closed, a real safety bug); **#42** "Create snapshot if none when merging delta snapshot"; **#96** "Implicitly decided stopsign during prepare phase" (closed, quoted below); **#129** "trim is broken in `omnipaxos_storage::persistent_storage`" (filed by an external user writing conformance tests, who noted "the implementations in 0.2.2 have several other problems"); **#134** "Iconsistent indexes"; **#136** "Lost `ForwardProposals` messages are not recovered" (**open**); **#152** (**open**, above); **#156** "Leader sends `Prepare` to non-existing Peers" — root-caused by the reporter to `get_preparable_peers` (`util.rs:211`): *"`promises_meta` is a PID-indexed array. During enumeration, all indexes are marked as `NotPromised`, which later results in incorrect `NodeId` values."* This was the **last commit ever made to master**. |
| formal-methods study | The authors' own TLA+ at (3,3,3) covering the 2022 protocol (§4b); a pen-and-paper Appendix-A proof; two 0-star KTH course projects doing linearizability testing, one of which claims an unreported reproducible bug. **Nobody has ever formally analysed the code as it stands on master.** |

### Structural signals — own invention vs. translated reference

This is where OmniPaxos scores highest. Unlike raft-rs (a line-by-line translation of etcd/raft,
where every Specula finding was in tikv's *own* additions), **OmniPaxos is entirely its own
invention.** There is no reference implementation to translate from.

| component | LOC | own invention? |
|---|---|---|
| Quorum-connected BLE (`update_happiness`, `check_takeover`, `hb_timeout`) | 276 | **100% novel** — this *is* the EuroSys paper's contribution. Not in the TLA+ spec at all. |
| `LogSync` prepare-phase synchronisation (snapshot + suffix + `sync_idx` + stopsign in one message) | ~120 (`mod.rs:400-440`, `leader.rs:150-192`, `internal_storage.rs:313-360`) | **novel** — OmniPaxos's "flexible and parallel log migration". Not in the TLA+ spec. |
| Flexible quorums (`Quorum::{is_prepare_quorum,is_accept_quorum}`, `util.rs:449-461`) | ~45 | novel *for this codebase*; the idea is Howard et al.'s Flexible Paxos. Not in the TLA+ spec (`MAJORITY` is hardcoded). |
| StopSign reconfiguration | ~78 references across `sequence_paxos/` + `internal_storage.rs` | **novel** — "decoupling reconfiguration from log replication" is the paper's second contribution. Not in the TLA+ spec. |
| `SequenceNumber` (session, counter) message-gap detection + `reconnected()`/`Phase::Recover` resend protocol | ~90 (`util.rs:373-391`, `follower.rs:230-283`, `leader.rs:371-403`) | **novel** — an application-level TCP-session-and-sequence layer built into the consensus protocol. Not in the TLA+ spec. |
| `state_cache` (in-memory mirror of persisted metadata, written *before* the storage txn commits) | 96 | **novel**, and 2023-11-onwards only. |
| Sequence Paxos core (prepare/promise/accept/decide) | ~600 | classical Paxos, but restructured around log suffixes rather than single values |

Roughly **900 of 3,020 protocol lines implement mechanisms that exist nowhere else and are covered
by no spec, no proof, and no unit test.** By the raft-rs signal ("every finding was in own
additions"), that is the highest own-invention fraction of any candidate surveyed.

**`TODO`/`FIXME`/`unimplemented!` count** (`grep -rnE 'TODO|FIXME|HACK|XXX|todo!|unimplemented!' omnipaxos/src`): only **3 hits**, but one is live and interesting:

```rust
// storage/internal_storage.rs:154, inside read()'s (from_entry, to_entry) match
e => { unimplemented!("{}", format!("Unexpected read combination: {:?}", e)) }
```
— a catch-all arm over an `(IndexEntry, IndexEntry)` product where `IndexEntry ∈ {Entry, Compacted,
StopSign}`, i.e. 9 combinations of which 5 are enumerated. Reading across a trim/stopsign boundary
in an unanticipated order **aborts the process**. This is precisely the kind of obligation Verus
panic-freedom turns into a proof: either the missing combinations are unreachable (and we prove it)
or they are reachable (and we have a crash bug).

```
storage/mod.rs:94:  //fn size_hint() -> usize;  // TODO: To let the system know trade-off of using entries vs snapshot?
storage/mod.rs:91:  /// Whether `T` is snapshottable. If not, … leave the other functions `unimplemented!()`.
```
The second is a documented invitation for users to leave `unimplemented!()` in a trait they
implement — a panic surface by design.

**Rarely-exercised paths** (the RUBRIC2 signal):
- **Recovery** (`Phase::Recover`, `PrepareReq`, `reconnected()`): **all 4 tests `#[ignore]`d since 2022.**
- **Reconfiguration**: exactly **1** test function (`reconfig_test.rs:17 fn reconfig_test`) for the
  whole StopSign machinery. The docs (omnipaxos.com/docs/omnipaxos/reconfiguration) concede
  *"New nodes will not see the `StopSign` since they were not part of the old configuration"* and
  require manual operator provisioning — i.e. **cross-configuration safety is not a protocol
  guarantee at all**, it is an operator obligation.
- **Flexible quorums**: exactly **2** test functions (`flexible_quorum_test.rs`
  `flexible_quorum_prepare_phase_test`, `flexible_quorum_accept_phase_test`).
- **Snapshots/trim**: 4 + 4 tests, and the one known open failure (#152) is in this path.
- **UniCache**: 34 `#[cfg(feature="unicache")]` sites *inside protocol files*, feature off by
  default, and enabling it is what breaks `sync_full_test` (#152).

### Property signals — **yes, crisp and already written down**

`omnipaxos-tla/omnipaxos.tla:545-551` states all three, and `UniformAgreement` is the one that
matters: *for any two servers, the shorter decided log is a prefix of the longer*. It is a pure
safety property, expressible directly as a Verus spec predicate over the ghost logs, and it is the
classical Paxos agreement property (not a Raft-specific log-matching-by-term). Reconfiguration adds
a second: *once a StopSign is decided at index i, no server ever accepts an entry at index > i in
that configuration*. Both are exactly the shape our method proves. There is no
liveness-only-failure problem here.

### 3 most promising prove-or-find targets

1. **`InternalStorage::sync_log` + `SequencePaxos::create_log_sync`**
   (`omnipaxos/src/storage/internal_storage.rs:313-360`, `omnipaxos/src/sequence_paxos/mod.rs:400-440`).
   The prepare-phase log adoption: it composes `Trim(sync_idx)` + `SetCompactedIdx` + `SetSnapshot`
   + `AppendOnPrefix(sync_idx, suffix)` + `SetStopsign` into one `write_atomically` transaction,
   updates `state_cache.accepted_idx = sync.sync_idx + sync.suffix.len()` **before** the write, and
   in the delta-snapshot arm merges into a snapshot created from the local decided index — with the
   comment *"snapshots currently only work on decided entries"*. This is the P2c-critical step (the
   new leader must adopt a suffix that extends every accepted sequence in the prepare quorum), it is
   entirely OmniPaxos's own invention, it is the site of the open `UniformAgreement`-shaped failure
   in issue #152, and it is covered by 5 test cases and no spec. **Obligation: the segment closing
   `sync_log` must refine a spec action that preserves prefix-agreement with the max-accepted
   sequence.**

2. **`LeaderState::set_promise` / `PromiseMetaData::partial_cmp` / `get_max_decided_idx`**
   (`omnipaxos/src/util.rs:36-51`, `:134-176`). The "which promise wins" decision, i.e. the
   implementation of P2c. Two concrete smells: (a) the hand-written `PartialOrd` at `util.rs:36`
   returns `Equal` only when `(n_accepted, accepted_idx, pid)` all match but `Greater` on
   `(n_accepted, accepted_idx)` alone — so for two *distinct* peers with identical
   `(n_accepted, accepted_idx)`, both `a < b` and `b < a` hold. **This is not a valid partial order**
   and the `promise_meta > self.max_promise_meta` test at `:136` silently depends on iteration
   order. (b) `max_promise_sync` is taken from the max-`(n_accepted, accepted_idx)` promise
   (`:137`) while `decided_idx` is taken independently as the max over *all* promises
   (`get_max_decided_idx`, `:167`) — the two can come from different peers, and
   `handle_majority_promises` (`leader.rs:257`) then feeds both into `sync_log`. **Obligation: prove
   the adopted `(decided_idx, sync)` pair is jointly consistent, i.e. the max-decided index is
   within the adopted suffix.** Also note `util.rs:182 panic!("No Metadata found for promised follower")`.

3. **StopSign decidedness + flexible-quorum overlap under reconfiguration.**
   `internal_storage.rs:469 get_decided_idx_without_stopsign`, `:513 stopsign_is_decided`,
   `state_cache.rs:94/124`, `follower.rs:112 handle_accept_stopsign`, `leader.rs:135
   accept_stopsign_leader`. Issue **#96** (closed with no code fix identified) states the problem
   precisely: *"The `Promise` and `AcceptSync` messages both contain a stopsign and the decided
   index. However the stopsign is never treated as decided in these messages. Unfortunately the
   decided index could still imply that the stopsign should be decided and this would also be
   reflected in storage… the real issue is that the storage API defines 2 values that indicate if a
   stopsign is decided (decided index, stopsign entry). This means there is no single source of
   truth."* A redundant encoding of "is the log sealed" with 1 test covering it. Layer flexible
   quorums on top (`R + W > N` is validated only at `ClusterConfig::validate`,
   `omni_paxos.rs:114-129`, and the **new** configuration in a StopSign carries its *own*
   `flexible_quorum`, `omni_paxos.rs:99`) and there is a real question whether an old-configuration
   accept quorum and a new-configuration prepare quorum are required to intersect. **Obligation:
   the spec's `AcceptStopSign`/`DecideStopSign` actions plus a "sealed" invariant; the quorum
   overlap side-condition must be discharged for every reachable configuration.**

### Score justification: 4 / 5

Not 5, because the protocol core is 3.5 years old, has a pen-and-paper safety proof by competent
authors, has a real (if narrow) TLA+ model, and its Sequence Paxos trunk is classical Paxos —
the trunk is probably correct. Not 3, because everything *around* that trunk is novel, unspecified,
untested and unreleased: **~900 lines of own-invention mechanism (BLE, LogSync, flexible quorums,
StopSign, SequenceNumber sessions, state_cache) with zero spec coverage, a protocol core rewritten
in 2023-11 and never released, a fully disabled recovery test suite, one and two test functions for
reconfiguration and flexible quorums respectively, an open `UniformAgreement`-shaped failure
(#152), a live `unimplemented!()` catch-all in the log-read path, an invalid `PartialOrd` on the
promise-selection comparator, and no fuzzing/DST/Jepsen/model-checking in CI at all.**

---

## 10. What would our result look like?

**(a) Everything closes.**
> "We ported OmniPaxos's 3,020-line Sequence Paxos core verbatim into Verus and proved that every
> handler segment refines a hand-written atomic Paxos spec, yielding a machine-checked proof of
> Uniform Agreement — prefix agreement of decided logs — for the implementation as it stands on
> master, including flexible read/write quorums, snapshot-based log synchronisation and StopSign
> reconfiguration, none of which appear in the authors' own TLA+ specification. Because Ballot
> Leader Election is modeled as an unconstrained adversarial ballot oracle, the proof also
> mechanically confirms OmniPaxos's central design claim that safety is independent of the
> leader-election mechanism."

That is a real result, not "nothing to report" — the BLE-as-oracle sentence and the
"covers what their TLA+ does not" sentence both stand on their own. It is a *verification* headline
rather than a bug headline.

**(b) Something does not close.**
> "The segment closing `InternalStorage::sync_log` cannot be discharged against the spec's
> prepare-phase adoption action: the leader's adopted `decided_idx` (max over all promises) and its
> adopted log suffix (from the promise maximal in `(n_accepted, accepted_idx)`) may originate from
> different peers, so the resulting log is not guaranteed to extend every sequence accepted in the
> prepare quorum. The counterexample the proof failure hands us matches the divergence reported in
> open issue #152."

This is the outcome I would bet on, at maybe 50-60%, given #152 is an unfixed, reproducible,
agreement-shaped failure sitting in exactly that code. The catch is the one stated in §8: it would
be a bug in **unreleased code with no active maintainer**, so "confirmed upstream" is unlikely to
be achievable, and that materially weakens the bug story regardless of how good the finding is.

---

## Sources

- [Omni-Paxos: Breaking the Barriers of Partial Connectivity (EuroSys '23)](https://dl.acm.org/doi/abs/10.1145/3552326.3587441) — PDF returns HTTP 403; content of Appendix A cited from search excerpts, unverified.
- [haraldng/omnipaxos](https://github.com/haraldng/omnipaxos)
- [haraldng/omnipaxos-tla — TLA+/PlusCal specification](https://github.com/haraldng/omnipaxos-tla)
- [haraldng/omnipaxos-artifacts](https://github.com/haraldng/omnipaxos-artifacts) — EuroSys artifact; contains **no** TLA+ (checked `git/trees/HEAD?recursive=1`), last push 2023-03-15.
- [omnipaxos on crates.io](https://crates.io/crates/omnipaxos) — API: 29,814 downloads, v0.2.2 (2023-11-06).
- [OmniPaxos reconfiguration docs](https://omnipaxos.com/docs/omnipaxos/reconfiguration/)
- [MKLepium/ID2203-Distributed-Systems-Final-Project](https://github.com/MKLepium/ID2203-Distributed-Systems-Final-Project) — claims an unreported reproducible OmniPaxos bug.
- [Formal Verification of Multi-Paxos for Distributed Consensus (arXiv:1606.01387)](https://arxiv.org/pdf/1606.01387) — reusable guidance for the Paxos-family invariant chain.

# Case-study selection (2026-09-30)

This is the single selection document for the case studies after raft-rs. It replaces four earlier write-ups,
which it merges and corrects:

- our round 3 (2026-09-29): non-consensus candidates in transactions and replication, transport and messaging,
  and blockchain, CRDT and peer-to-peer protocols;
- our round 4 (2026-09-29): database and storage coordination, dataflow and workflow, routing and embedded
  protocols, scored against the fixed criteria;
- an independent survey (2026-09-30), written without reading rounds 3 and 4. It pinned 14 repositories,
  read primary sources, measured source sizes and ran one reproduction;
- that survey's cross-review of rounds 3 and 4, which re-cloned Timely, Restate's shared core and Crucible.

The four texts are in git history: rounds 3 and 4 as of commit `ba2f5197`, the independent survey and its
review as of `89dbb1f0`. The pinned versions and the size and download snapshots of the independent survey
are kept in `selection-evidence/evidence.json`, and its MQTT reproduction in
`selection-evidence/mqtt-pkid-repro.rs`. Timely, Restate and Crucible, which that snapshot does not cover, have
their pinned commits, counts and sources in `selection-evidence/additions-2026-09-30.json`, counted with
`selection-evidence/strip_test_modules.py`. Rounds 1 and 2 (`slate.md`, `survey/`) are older and are cited only
where a fact carries over.

**Revision (same day).** A review of the first version corrected six things, all applied here:
- Timely's contribution is the link to the Rust code, not a proof of batching or cancellation (§3, §4.1);
- pilots run in two phases, and only the first is time-boxed (§3);
- Restate's mismatch property and its stop condition (§4.4);
- one rule for host mechanisms, applied equally to Timely's channels and rumqttd's buffers (§2);
- a bug-to-theorem table, with #654's history corrected (§3.1);
- the evidence for Timely, Restate and Crucible (`selection-evidence/`).

**Standing constraints.** The paper targets OSDI. Verifying multi-threaded code is a follow-up project and is
not part of this paper. This is a selection study: nothing below has been ported, specified, proved or
benchmarked, and no candidate is claimed to meet all nine required criteria before a pilot has run.
(Superseded on 2026-11-03 for multi-threaded code: lock-based concurrency is now in scope, §0.1.)

## 0. Current plan

### 0.1 Ten case studies for OSDI '27 (user, 2026-11-03)

**Decision.** The paper's case table grows from six to ten before the OSDI '27 deadline (abstract 2026-12-01,
paper 2026-12-08). The user chose the four new cases from survey round 8 (`survey/round8/README.md`):
**quinn-proto, delta-rs, kube-runtime and Qdrant's `ConsensusStateMachine`**. Rules set the same day:

- Production systems only. Mako stays on `main` but is not in the table.
- Impact comes first.
- Lock-based concurrency is in scope, as in TiKV's concurrent host. Safe Rust is acceptable, including a small
  amount of `unsafe` that can be rewritten as safe code. This relaxes criterion 1 (§1) and the standing constraint
  above.
- Every case still proves its own spec's safety, keeps the port discipline (only Verus-rejected syntax changes,
  recorded in a T ledger) and fills a full table row: stars, verbatim share, spec/impl/proof/audit lines, external
  contracts, bugs total and new, and a performance comparison against the original.

| # | Case | Domain | Pin | Scope | Spec (new unless noted; our own proof) | First witness | Performance route |
|---|---|---|---|---|---|---|---|
| 1–6 | raft-rs, OpenRaft, TiKV transactions, smoltcp, libp2p-kad, Timely | consensus, transactions, networking, P2P, dataflow | – | – | – | done | done |
| 7 | **quinn-proto** streams and flow control | QUIC transport | quinn `aea1e538` (2026-11-03) | `StreamsState`, `Send`/`Recv`, assembler, send buffer, range sets: about 2.45K lines (`round8/network.md` §3) | RFC 9000 streams and credit-based flow control (`network.md` §2, §3.3) | The reset-then-stop double credit in release 0.11.19 (fixed on main by `6c69f9f4`), and GHSA-53rm on 0.11.18 | quinn `perf/` (bulk and many-stream, `noprotection` mode) and `bench/`, swapped in through `[patch.crates-io]` |
| 8 | **delta-rs** commit loop and conflict checker | table formats (data lake) | delta-rs `460c9040` (2026-11-03) | Conflict checker, protocol checker, committer: about 2.0K lines (`data-systems.md` §3) | Delta `PROTOCOL.md` optimistic concurrency over a per-version put-if-absent register, properties 1–5 (`data-systems.md` §3.3) | Leads D1 (an ambiguous conditional PUT commits a blind append twice) and D2 (a table-creation race skips conflict checks), witnessed in the first week | `crates/benchmarks` (`write`, `merge` with `latency_store`) and N concurrent appenders against MinIO |
| 9 | **kube-runtime** watcher, reflector `Store`, controller runner and scheduler | cluster control plane | kube `d956e12a` (2026-11-02) | About 1.75K lines; the `applier` wiring in `controller/mod.rs` stays host (stretch) (`coordination.md` §2.1) | The API server as an object store with a totally ordered history: list, watch from a resourceVersion, 410, bookmarks, streaming lists. The API server's behaviour is an external contract | #2110 on 4.2.0 (fixed in 5.0.0, 2026-11-01); lead at `watcher.rs:636-641` | kind or k3s with 10^4 churning objects (events/s, memory, reconcile latency); a real controller (Linkerd's policy controller or Vector) through `[patch]` |
| 10 | **Qdrant `ConsensusStateMachine`** with its raft-rs host | vector database | qdrant `dev` `0dc965af` (2026-11-03) | CSM 2,640 lines + glue 280; the host contract of `consensus_manager.rs` and `src/consensus.rs` (`data-systems.md` §2.1) | An abstract cluster-metadata model: replay safety at every crash point, metadata invariants after every committed operation, and, stacked on our Raft spec and the raft-rs refinement, the same `ClusterState` on every peer | Open #10894 (replay after 6 of 8 actions rejected); the snapshot-index lead at `consensus_manager.rs:1365-1366` | Latency of consensus operations on a 3-node cluster (collections, shard transfer, resharding); `vector-db-benchmark` to show the data path is unchanged |

**Risks to check in phase 1.**
- **quinn-proto.** The handles that hold `&mut` and `Chunks::drop`, which credits flow control. The code churns
  (17 commits on `streams/` since 2026-09-01), so the pin stays fixed and the T ledger small.
- **delta-rs.** The async commit loop becomes a step function between its six host calls. Outside contributors are
  auditing the same checker, so D1 and D2 go first.
- **kube-runtime.** The core is thin, and its correctness rests on the API server's list/watch contract. The
  `Store`'s `RwLock` (one writer, many readers) is the concurrency to model. Anvil (OSDI'24) trusts this code, so the
  case discharges part of a Verus system's trusted base.
- **Qdrant.** The CSM became the apply path on `dev` on 2026-10-23 (#11254), after v1.20.0, so no release ships it
  yet: findings are against `dev`. Large configuration types (`CollectionConfigInternal`) must be abstracted.
  Qdrant pins raft-rs `aafb07c7`, while our port is pinned at `ad13f3d9`; the difference decides how much of the
  raft-rs proof carries over.

**Backups, in order:** rumqttc (phase 0 conditional go: upstream idle for six months, one named production user),
tungstenite, Restate `sdk-shared-core`.

**Schedule.**
1. **Phase 1, two to three days per case,** each in its own worktree: the boundary, a spec draft with its
   properties, the port's first cut and the first witness. A case stops if its port needs a logic change, if its spec
   proof looks longer than two weeks, or if its core cannot be separated from its host without rewriting. The next
   backup then takes the slot.
2. **Full cases, about three weeks each,** done by about 2026-11-24, each with a green gate, its table row and its
   performance comparison. Each case gets its own directory under `docs/ghost-log/` with a roadmap, as the earlier
   cases have.
3. **2026-11-24 to 2026-12-08: the paper.** Ten cases do not fit the current one page per case, so §5 shrinks to
   table rows and one paragraph for most cases; §6 is still to be written.

### 0.2 The plan of 2026-09-30: six case studies (libp2p-kad added 2026-10-04; openraft replaced noraft 2026-10-05)

| Direction | Case study | Spec it refines | Status |
|---|---|---|---|
| 1. Verify a mature system | tikv/raft-rs | Raft (ours, proved) | done (A0–A12) |
| 1. Verify a mature system | Timely dataflow progress tracking (§4.1) | Timely progress (new; port the authors' Isabelle/TLAPS proofs) | to start: phase 1 |
| 1. Verify a mature system | rust-libp2p Kademlia DHT (§4.10, `../libp2p/survey.md`) | Kademlia routing table, lookup and records (new; from the paper and the libp2p spec) | to start: pilot |
| 2. Verify an immature system, find bugs | databendlabs/openraft (`../openraft/roadmap.md`; replaced noraft, user, 2026-10-05) | Raft (ours), widened (roadmap §2: S2–S7 for the first cut, S8–S9 after) | planned: O0–O8 |
| 2. Verify an immature system, find bugs | omnipaxos (§5b) | Multi-Paxos (new), widened for Sequence Paxos's trim, snapshots and log synchronisation | after the Paxos spec |
| 3. From a spec to a verified, performant implementation | Multi-Paxos (§5c) | Multi-Paxos (new; proof shape from Chand, Liu, Stoller, FM 2016) | after the Paxos spec |

**Status, 2026-11-01.** The table is the plan of 2026-09-30. The cases on `main` are now raft-rs, Mako, libp2p-kad,
Timely, OpenRaft, smoltcp and TiKV's transaction layer (`../README.md` §4). TiKV's transaction layer (§4.3) was taken
up on 2026-10-20 as a full case, not only as a boundary study, with Shuai Mu's model as its spec's starting point
(`../tikv/roadmap.md`).

**Two specs, each refined by two implementations.** The Raft spec is refined by raft-rs and by openraft (openraft works on a widened copy, and a spec-to-spec theorem shows the raft-rs spec refines it: `../openraft/roadmap.md` §0, O9); the new
Multi-Paxos spec by our performant implementation and by omnipaxos. With Timely, five case studies need three
specs and three safety proofs, of which Raft's exists. The shared specs are also the paper's answer to "was the
spec trimmed to fit the code?": one abstract spec accepts implementations by different authors at different
maturity.

**Three mature systems from three protocol families** (user, 2026-10-04): raft-rs (consensus), Timely (dataflow
progress tracking) and libp2p-kad (overlay routing) are kept together to show the method's generality. libp2p-kad
has the strongest industrial footprint of the three and a bug story on lookup termination and routing-table
admission, but its safety properties are local to one node (`../libp2p/survey.md` §3, §6).

**Order.**
1. **Multi-Paxos spec and its safety proof.** It is the critical path, since it unblocks two case studies.
2. **openraft,** in parallel (`../openraft/roadmap.md`). The Raft spec and proof carry over with widenings that
   raft-rs must still satisfy, so it tests whether the Raft spec is abstract enough. Its first cut is about 11–13
   weeks (roadmap §4), much more than noraft would have cost; in exchange it has production users (Databend's meta
   service) and a 2026 run of safety fixes in the code we verify (`survey/round7/consensus.md`).
3. **Timely phase 1,** in parallel. Settle the overlap question with the ETH group, the boundary and the
   integration route first (§3).
4. **omnipaxos and the performant Multi-Paxos,** both on the Paxos spec. The performant one is benchmarked
   against Summerset MultiPaxos, with Compartmentalized MultiPaxos as the stretch target.
5. **libp2p-kad pilot** (`../libp2p/survey.md` §7): the routing-table and lookup spec with its invariants, then
   the re-injection of PR #4932's pre-fix iterator against the termination invariant. One to two weeks; it decides
   whether the study's bug story holds.

**Risks and fallbacks.**
- **Four of six are consensus protocols,** so reviewers may ask whether the method only works for consensus.
  Timely and libp2p-kad are the answer. If Timely's phase 1 fails (overlap, or frontier safety cannot be
  reached), sctp-proto (§4.2) replaces it; it is also not consensus.
- **For the omnipaxos slot, nodedb-raft** is a fallback bug-hunting candidate if its BUSL licence allows
  publishing a port.
- **noraft** is the fallback for the openraft slot (cheaper, same spec, bug N1 already reproduced; §5b).
- **Rabia** is the cheaper-proof fallback for direction 3.

**Presentation.** OSDI's page limit does not allow five equally deep case studies. Two are deep, one for each
kind of value of the method: raft-rs (verifying existing code) and the performant Multi-Paxos (developing
from a spec). Four are shorter, each making one point: openraft and omnipaxos (bugs found), Timely and libp2p-kad (beyond
consensus; libp2p-kad also carries the industrial-impact and interoperability points).

## 1. Criteria (fixed 2026-09-29)

Criteria 1–9 are required; 10 and 11 break ties.

**Can we do it at all?**

1. **Code shape.** The protocol core is a single-threaded state machine that handles one input at a time. No
   `unsafe`, no atomics, no memory shared across threads. `async` may appear only in the layer around the
   core, which is treated as host.
2. **A crisp safety property.** It can be stated as "no execution ever reaches a bad state". Convergence,
   liveness and performance properties are out of reach of the method.
3. **A source for the spec, a spec that can stay abstract, and a safety proof we write.** The source is a
   normative standard, the authors' own model, or a published protocol. The spec must be model-checkable
   and must not follow the code's structure; implementation detail is absorbed by the coupling, as in
   raft-rs. Whatever the track, we prove the spec's safety ourselves (route A; user, 2026-09-30). An
   authors' model-checked spec is a source and supporting evidence, never a substitute for the proof.
4. **A manageable size.** A core of a few thousand lines (raft-rs's 6K is the reference), so that the port,
   the spec and the proof fit in a few months.

**Is it worth doing for OSDI?**

5. **Practical impact.** We can name who uses it: large deployments, downloads, dependent projects. The
   project is maintained; a stalled one weakens the case.
6. **An evaluation in a real system.** The verified code can replace the original in a real system under
   real load, and performance does not drop.
7. **A bug story.** Bugs of the kind the proof excludes have occurred in practice, with issues as evidence.
   Ideally the method finds a new bug, or reproduces a known one: the original shows it, the verified version
   excludes it. What "everything closes" and "something does not close" would each let us write is known
   before we start.
8. **Distance from prior work.** No code-level verification of this code exists. If the authors have a model,
   it is usually bounded; we give an unbounded, code-level proof.

**How do the case studies fit together?**

9. **Different protocol families and different spec sources** across the set, answering "does it only work
   for Raft?" and "was the spec trimmed to fit the code?".
10. *(Preferred.)* Each case study shows a different side of the method.
11. *(Preferred.)* The set tells one story, for example TiKV from replication to transactions.

## 2. How the criteria are applied

The four write-ups did not apply the criteria the same way. Rounds 3 and 4 marked a criterion as passed on
weaker evidence than the independent survey. These rules settle the differences and apply from now on.

**Code shape (1).** The unit of judgement is the code that performs protocol transitions together with the
state it reads and writes, not a `sans-IO` label or the fact that a handler is synchronous.

- Several nodes running concurrently is not shared-memory concurrency: each verified core is still called
  sequentially, and the host may run many of them.
- **Protocol decisions stay in the verified code; mechanisms may be trusted.** A protocol decision is when
  to send, what to send, when to advance state on a persistence result, what to deliver to the application,
  and when to reconnect or resume a session. These are inside the proof. A mechanism moves or stores bytes
  without deciding anything: a transport, a storage write, a channel's synchronisation. It may be trusted
  under a written contract, for example FIFO per sender–receiver pair, no duplication, no loss while the
  connection lives.
- The same principle applies whatever a mechanism is called or however it is built. Timely's inter-worker
  channels and rumqttd's `Arc<Mutex<VecDeque<_>>>` packet buffers are both mechanisms and are treated the
  same way. For each, we check two things: that its contract actually holds, and that no protocol decision
  hides in the code around it, such as batching, dropping or reordering in the buffer handling. Wrapping
  protocol state in a synchronous method, or giving it an `external_body`, does not move a decision into a
  mechanism.
- State that is local to one thread (`Rc<RefCell<_>>` inside one Timely worker) is not shared memory.
- Immutable configuration behind `Arc<Config>`, and library types whose internals use atomics (`Bytes`),
  are a trusted library boundary, like `Vec` and `HashMap` in raft-rs. They must be listed with their
  contract, and the verified code must not depend on sharing them across threads. The independent survey
  treated them as blocking for SCTP and Quinn; we treat them as items to list, not as failures.
- An `unsafe impl Send/Sync` marker has no memory effect, but it is `unsafe` in the source. It fails
  criterion 1 as written until it is removed, which needs no behaviour change.

**Size (4).** Rounds 3 and 4 counted `cloc` code lines with test modules removed. The independent survey
counted physical lines with the usual test modules removed, comments included. The two are not comparable,
and neither is the proof closure: the data structures, callees, output construction and recovery paths the
verified code needs, plus a separate list of trusted code. Every size below says which count it is.

**Safety (2).** "Functional correctness", "single node" and "not consensus" are not reasons a property
cannot be safety: an incorrect output has a finite bad prefix. "Eventually retransmitted" and "eventually
compensated" are liveness. The safety that remains is that the information needed for them is never
wrongly discarded or reused.

**Spec source (3).** A standard or an authors' protocol document is a valid source even without TLA+. An
existing model is not automatically the model we need:
- it may not cover the chosen property (the SCTP SPIN model is about association setup and teardown);
- it may predate the mechanisms in the code (TiKV's transaction TLA+ has no async commit or 1PC);
- it may check only weak invariants (Informal's IBC TLA+);
- its exploration shortcuts may restrict behaviour (trust-quorum's `CHOOSE` in `Recv`, §4.7).

Passing TLC on a finite instance, plus refinement of code at every size, does not give system safety at
every size. That needs a parameterised safety proof of the spec, which criterion 3 now requires in every
track. Plugging in an authors' bounded model check (route B in `spec-sourcing.md`) is no longer an accepted
end point.

**The cost of proving the spec is therefore part of every choice.** Where it stands for the candidates this
document recommends:

| Candidate | Proof we must write | What we can build on |
|---|---|---|
| openraft (`../openraft/roadmap.md`) | the Raft proof, widened (S2–S9) | our own machine-checked Raft proof |
| noraft (§5b; replaced by openraft 2026-10-05) | the Raft proof, widened for noraft's variant | our own machine-checked Raft proof |
| omnipaxos (§5b) | Sequence Paxos including trim, snapshots and log synchronisation | the authors' paper proof; their bounded TLA+ |
| Multi-Paxos (§5c) | Multi-Paxos safety | a TLAPS proof of Multi-Paxos (Chand, Liu, Stoller, FM 2016, arXiv 1606.01387; Stony Brook); Lamport's Paxos invariants |
| Timely (§4.1) | progress safety, in Verus | the authors' Isabelle proof (ITP 2021) and TLAPS proof (FORTE 2013), to port rather than rediscover; nested scopes are new |
| sctp-proto (§4.2) | per-stream delivery and generation isolation | none: RFC prose only; end-to-end needs a sequence-window or packet-lifetime assumption |
| TiKV 2PC (§4.3) | Percolator atomicity and snapshot isolation | the authors' TLA+ (bounded TLC only) |
| EPaxos (§5c) | commit, recovery, and consistent execution order | EPaxos\*'s hand proofs; no mechanized proof anywhere; roughly 2–3× Multi-Paxos |

**Impact (5).** Crate downloads include CI and are not users. A parent project's adoption is not direct
evidence that the chosen version or feature is deployed. Adoption through several SDKs counts, but the
downloads of different ecosystems are not added up into one user count.

**Evaluation (6).** Every evaluation below is a plan. No candidate has been measured. Erasing ghost state
does not by itself mean no regression: port changes, replaced data structures and added runtime checks must
be measured.

**Bugs (7).** An issue is a lead. It becomes evidence once the input is legal, the affected version is
known, the fault assumptions are stated and the bug lies inside the verified scope. A bug found by someone
else's verification effort is not our finding. A verifier timeout is never a bug.

**Prior work (8).** We write "no public code-level proof found", never "none exists". smoltcp fails this
criterion as written: Galois verified TCP protocol logic and packet formats with Kani and checked the TCP
state machine with the Prognosis framework (seL4 Summit 2023), and an S&P 2024 poster verified its Ethernet,
IP and part of UDP. That work is bounded and not end to end, but it is code-level verification.

## 3. Recommendation

**First pilot: Timely progress tracking.** It gives the strongest method story of any candidate:
- the abstract progress protocol is already proved, including the accumulation, cancellation and partial
  sending of updates (§4.1);
- what is not proved is that the real Rust code (its caches, merging, send conditions, propagation and
  connectivity summaries) implements those abstract actions; nested scopes add a coverage gap of their own;
- it has a production user whose build we can swap.

Our contribution is therefore the connection from the proved abstract protocol to the Rust implementation,
plus the extra proof obligations of hierarchical scopes. It is not a new proof of the protocol.

**Second: sctp-proto.** It adds a standard-sourced transport protocol with the best known production bug:
a replayed stream reset deleted a newly reused stream.

**Third slot, chosen after the first two pilots, from three options:**
- **TiKV classic two-phase commit.** Best for criterion 11 (the TiKV story), but conditional on a boundary
  study.
- **Restate's shared core.** Durable execution, another family.
- **ureq-proto.** The lowest-risk standard-sourced core.

The resulting set is raft-rs, Timely and SCTP, plus one of the three. It covers consensus, progress
coordination and transport, and three spec provenances: our own spec aligned with raft.tla, the authors'
machine-checked proofs, and the RFCs.

Each pilot runs in two phases. Only phase 1 is time-boxed, and only phase 1 has stop conditions: it decides
whether the candidate is worth a full case study, not whether a full case study can be finished in two weeks.

**Phase 1 (one to two weeks): feasibility.**
1. The code boundary and the trusted boundary are written down, with every mechanism's contract (§2).
2. The original runs as a baseline in the real system, and one historical regression is replayed on it.
3. One key proof obligation is chosen and stated against an abstract contract independent of the code.
4. Porting that part to Verus and linking it back into the real system are shown to be feasible.

**Phase 2: the case study.** A proof from real inputs to visible outputs through the paths that carry the
implementation's complexity, the bug-to-theorem link of §3.1 established, and the integrated performance
experiment.

| Candidate | Phase 1 delivers | Stop phase 1 when |
|---|---|---|
| Timely | the boundary between the progress core and the channel mechanisms, with their contracts; Differential or Materialize running on the pinned version; the #651/#654 regression replayed; the chosen obligation (for example, one `Subgraph::schedule` round's frontier output is justified by the abstract state), with a porting sketch | frontier safety itself would have to be trusted, and only flat array helpers could be proved |
| sctp-proto | the proof closure and the plan for `Arc`/`Bytes`; str0m running on the pinned version; PR #30's bad and good versions replayed; the generation-isolation obligation stated against an abstract reset spec | the closure grows to the whole crate; only panic freedom could be proved; the hot path would have to be rewritten |
| TiKV 2PC | phase 1 only, as a boundary study: evidence that the reachable path in the chosen configuration touches no state outside the latches; the scheduler, latch and persistence contracts | the path needs the ConcurrencyManager or other shared state |
| Restate | one path (run, notifications, eager/lazy reads) as a small independent model checked at finite size; one official SDK running on the pinned core; PR #95's scenario replayed; the chosen obligation stated | the mismatch-detection theorem could only be stated by assuming that every call matches the journal (§4.4) |
| ureq-proto | a small spec without buffers or typestates; ureq running on the pinned core; one historical bug replayed; an obligation that connects outputs across two chunks and several reads | only parser panics could be proved, or the RFC spec would need the compatibility and streaming paths removed |

A proof that does not close is reported in one of four categories:
- a real implementation bug, which needs an executable counterexample under the stated environment;
- a model assumption that is too strong;
- an optimisation the standard allows but the model excluded;
- a tool or proof-engineering limit.

Only the first is a bug. The second and third are fixed in the spec or the coupling, and the change is
recorded.

### 3.1 Which theorem would exclude which bug

"The old version fails a test and the fixed version passes" and "the old version cannot satisfy the target
theorem" are different evidence. A pilot tries to establish the second; until then a bug counts only as a
lead for its property.

| Candidate | Bug | Observed bad behaviour | Target property | In the verified scope? |
|---|---|---|---|---|
| Timely | [#654](https://github.com/TimelyDataflow/timely-dataflow/issues/654), introduced by [#651](https://github.com/TimelyDataflow/timely-dataflow/pull/651), fixed by [#658](https://github.com/TimelyDataflow/timely-dataflow/pull/658) | the debug progress validator (`validate_progress`) panicked: an increment not supported by consumed or internal counts, after a change to how operator connectivity is represented. Found on unreleased master; never in a release | a published frontier is justified by outstanding work (§4.1); connectivity summaries feed local propagation | to audit: the abstract model takes summaries as given, so this is code the model does not cover; whether the panic implies a wrong frontier is not established |
| Timely | [PR #327](https://github.com/TimelyDataflow/timely-dataflow/pull/327) | a requirement found by the Isabelle work; the maintainer asked whether it only fixed a validator requirement | the same | to audit; not our finding |
| sctp-proto | [PR #30](https://github.com/algesten/sctp-proto/pull/30) | a retransmitted old reset deleted a reused stream | a reset acts only on its own stream generation | yes, if reset and reuse are in scope (§4.2) |
| sctp-proto | [PR #54](https://github.com/algesten/sctp-proto/pull/54) | stale acknowledgements and pending DATA across overlapping resets | generation isolation; no old data in a new generation | yes, same condition |
| TiKV 2PC | [#16620](https://github.com/tikv/tikv/issues/16620) | an atomicity violation (critical, 2024) | a primary is decided once | to audit: whether the path uses only latched state in the gated configuration |
| Restate | [PR #95](https://github.com/restatedev/sdk-shared-core/pull/95) | a missing handle treated as completed; cancellation-handle state after consumption | a completion belongs to the right logical call; an old cancellation affects no later call | yes, if notifications and cancellation are in scope |
| Restate | [PR #57](https://github.com/restatedev/sdk-shared-core/pull/57) | a replay mismatch not detected | an incompatible replay produces no further business command | yes |
| ureq-proto | [#9](https://github.com/algesten/ureq-proto/issues/9) → [#10](https://github.com/algesten/ureq-proto/pull/10) | an incomplete 302 accepted early; later `Set-Cookie` lost | splitting the input does not change the delivered message | yes |
| ureq-proto | [ureq #1137](https://github.com/algesten/ureq/issues/1137) → [#1139](https://github.com/algesten/ureq/pull/1139) | panic on an unsolicited 100 Continue followed by 200 | a 1xx response is never taken as final | yes (panic freedom plus the property) |

## 4. Candidates

Sizes are labelled "code" (`cloc` code lines, tests removed) or "physical" (physical lines, usual tests
removed). Commits are the pinned versions the surveys read.

### 4.1 Timely dataflow progress tracking — first pilot

- **Code.** [`TimelyDataflow/timely-dataflow` at `9efd0107`](https://github.com/TimelyDataflow/timely-dataflow/tree/9efd010790a4368c30be6d803f1e4066187179e2/timely/src/progress). `timely/src/progress/` is 2,141 code lines; with
  capabilities and the counting pushers and pullers the core is 2,932. That is 42% of the `timely` crate and
  30% of the five library crates (9,650). It has no `async fn`, `unsafe`, atomics or mutexes. Its
  `Rc<RefCell<_>>` stays within one worker thread. Workers exchange progress over channels, which are a
  mechanism under §2's rule: their contract (per-pair FIFO, no loss, no duplication) is written down and
  checked, and no progress decision may sit in the channel code.
- **Complexity the ghost log has to absorb.** `Subgraph::schedule` receives frontiers, collects input
  counts, receives progress messages, propagates, schedules children and sends progress, all in one call.
  `ChangeBatch` merges and cancels signed updates before a broadcast. A comment in `propagate_pointstamps`
  says some internal steps must complete atomically before it returns. So one input does not correspond to
  one spec step.
- **Safety.** When the system announces that an operator has finished a range of times, no legal in-flight
  message or capability can still produce input for it in that range. The model keeps work, messages and
  capabilities, not `SmallVec`s or cleaned prefixes.
- **Spec source.** Two proofs of the algorithm by the authors' side: Abadi, McSherry, Murray and Rodeheffer
  (FORTE 2013, TLAPS), and Brun, Decova, Lattuada and Traytel ([ITP 2021](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.10),
  Isabelle, in the [Archive of Formal Proofs](https://www.isa-afp.org/entries/Progress_Tracking.html)). The
  ITP model already has the implementation-shaped features:
  - pointstamp changes are signed multisets, so positive and negative updates cancel;
  - each worker accumulates changes in `temp`;
  - `send_upd` broadcasts only part of `temp`, provided what remains stays upright.

  The paper states that it models the progress tracking of the modern Rust implementation. Its actions
  (`perf_op`, `send_upd`, `recv_upd`, local propagation) line up with the steps of `Subgraph::schedule`.
- **What is not covered, and is our contribution.** No proof connects the Rust code to those actions:
  - `ChangeBatch`'s compaction and clean prefix;
  - the conditions under which progress is actually sent;
  - the propagation worklist;
  - the representation of operator connectivity, which the model takes as given and where the 2025 bug
    lived (§3.1).

  Nested scopes are a separate gap: the model is one flat graph, and
  [Decova's thesis](https://www.research-collection.ethz.ch/bitstream/handle/20.500.11850/444762/1/Decova_Sara.pdf)
  (§9.3) lists nesting as future work.
- **Impact.** [Materialize's `Cargo.toml`](https://github.com/MaterializeInc/materialize/blob/main/Cargo.toml)
  depends on `timely = "0.31.0"` without patching it. Pathway vendors a fork. Bytewax also uses Timely.
- **Evaluation.** Build Materialize, or Differential's `tpchlike` and `bfs` examples with several workers and
  processes, against the verified core.
- **Bugs.** Few, none of them ours, and none known to have shipped (§3.1):
  - PR #327 came out of the verification research, and the maintainer asked whether it only fixed a validator
    requirement rather than an observed violation.
  - #654: PR #651 (merged 2025-03-15) changed how operator connectivity is represented. Materialize, built
    against unreleased master, then panicked in the debug progress validator (2025-03-19). PR #658 (merged
    2025-03-26) redid the change without a shadowing bug that seemed to be the cause. timely 0.20.0 (2025-03-28)
    shipped the fixed version, and 0.19.0 predates #651, so no release contained the bug. It is still the best
    replay candidate, because it sits in code the abstract model takes as given.
- **Main risks.**
  - **Overlap.** Andrea Lattuada co-wrote the Isabelle proof and co-leads Verus, and the ITP paper names "a
    verified, executable variant of Timely Dataflow" as its long-term goal. No public code-level work was
    found, but this must be checked before committing.
  - **Nested scopes.** If the evaluation needs nesting, we must prove the projection or state the smaller
    coverage.
  - **What we cannot claim.** The first arbitrary-size proof of progress safety, or the first model of
    batching and cancellation; both exist. Our contribution is the connection to the Rust code as it is.

### 4.2 sctp-proto — second

- **Code.** [`algesten/sctp-proto` at `4f36eb81`](https://github.com/algesten/sctp-proto/tree/4f36eb81016b9a15d22e7a6d4bb68bb53b7f2ae9). It is sans-IO and `#![forbid(unsafe_code)]`, with one handler
  per chunk type matching RFC 9260's sections.
  - The association and the queues are 4,791 code lines.
  - The independent survey measured 6.3K physical lines for the main state logic and 12,014 physical lines
    for the crate.
  - The codec (about 4.3K) can be trusted.
  - `Arc<TransportConfig>` and `Bytes` payloads must be listed as a trusted boundary (§2).
- **Scope.** Ordered and unordered delivery, fragment reassembly, and the stream reset and reuse lifecycle
  (RFC 6525). Partial reliability (RFC 3758) must be in scope too, or the most meaningful complexity is lost.
  Handshake, timers and retransmission enter only as far as the proof closure needs them.
- **Safety.**
  - A reset acts only on the stream generation it was issued for.
  - A retransmitted request cannot damage state twice.
  - A delivered message belongs to the right stream and generation and is made of the right fragments.
  - A completed reset leaves no old data that could leak into the new generation.
  - TSNs and SSNs are finite and wrap, so the proof needs a generation argument or a stated window or packet-
    lifetime assumption; the same issue as TCP.
- **Spec source.** [RFC 9260](https://www.rfc-editor.org/rfc/rfc9260.html) and [RFC 6525](https://www.rfc-editor.org/rfc/rfc6525.html);
  we write the model. The SPIN model of Ginesin et al. ([USENIX Security 2024](https://arxiv.org/abs/2403.05663))
  covers association setup and teardown, not reset or data delivery.
- **Impact.** 3.07M downloads, mainly through [str0m](https://github.com/algesten/str0m) (a sans-IO WebRTC stack), plus ex_sctp. str0m issue #977 is
  considering a move to dcSCTP, which is a maintenance risk. Only 11 stars.
- **Evaluation.** str0m with the verified core, talking to a browser over data channels, with batched,
  fragmented and large messages, rapid close and reopen, and injected loss, reordering and duplication.
- **Bugs.** The best story of any candidate.
  - **PR #30** (merged 2026-03-17): a stream is reset and acknowledged; the application reuses its id; the
    network retransmits the old reset; the old code deletes the new stream. The author reports that this broke
    production WebRTC data channels, including a Polkadot light client's block-announce channel. That is the
    author's report, not reproduced by us.
  - **PR #54** (2026-08-06) serialised reset requests, isolated generations and handled stale acks and pending
    DATA.
  - In the related webrtc-rs code: #914 (one bad SACK stalls the association), #916 and #816.
- **Main risk.** The closure. If it has to include the whole crate, or porting needs the hot path rewritten, it
  stops being a months-scale case study.

### 4.3 TiKV classic two-phase commit — conditional

- **Code.** `src/storage/txn/actions` is about 2.0K code lines of synchronous functions over a snapshot reader
  and a write buffer (`MvccTxn`). With the command logic and the buffer it is about 4.6K; with the reader and
  `txn_types` about 7.3K.
- **Why it is conditional.** Commands run on a thread pool; latches serialise commands on the same keys, and
  reads take a snapshot without latches. Three things share memory outside the latches:
  - the ConcurrencyManager's `max_ts` (an `AtomicU64`) and its lock table, which reads update and async commit
    and 1PC depend on;
  - pipelined pessimistic locks;
  - in-memory pessimistic locks.

  TiKV enables both pessimistic-lock options by default (`pipelined: true, in_memory: true` in
  `src/server/lock_manager/config.rs`). A gate has to switch all of these off. The coverage and the workload's
  representativeness then shrink, and the result cannot be called verification of TiKV's main transaction
  path as deployed.
- **Safety.** A transaction's primary is decided once, never both committed and rolled back; snapshot isolation.
- **Spec source.** PingCAP's [`DistributedTransaction.tla`](https://github.com/pingcap/tla-plus/tree/master/DistributedTransaction) (891 lines, TLC, ten invariants, optimistic and
  pessimistic 2PC and `CheckTxnStatus`). It predates async commit, 1PC, shared locks (January 2026) and
  pipelined DML.
- **Impact and evaluation.** The strongest impact of all candidates. The evaluation joins the raft-rs
  experiment inside TiKV.
- **Bugs.** 65 issues labelled `type/bug` and `sig/transaction`, about 23 of them safety-typed by title, for
  example #16620 (atomicity, 2024, critical).
- **Next step.** The boundary study in §3, not a proof.

### 4.4 Restate `sdk-shared-core` — third-slot option

- **Code.** [`restatedev/sdk-shared-core` at `511152be`](https://github.com/restatedev/sdk-shared-core/tree/511152beec29e2c1c7ffd7dfd766e0284322c836). `src/vm/` is 3,755 code lines; the crate
  without tests and generated protobuf code is 6,366. No
  `unsafe`, atomics, mutexes or `async fn`: a synchronous VM takes bytes, system calls and runtime
  notifications.
- **Impact.** Shared by Restate's TypeScript, Python, Go, Ruby and Rust SDKs, per its
  [README](https://github.com/restatedev/sdk-shared-core/blob/511152beec29e2c1c7ffd7dfd766e0284322c836/README.md).
  The repository has 7 stars, which understates this.
- **Spec source.** The in-repo [service invocation protocol](https://github.com/restatedev/sdk-shared-core/blob/511152beec29e2c1c7ffd7dfd766e0284322c836/docs/service-invocation-protocol.md)
  document (normative prose). The model is
  independent of the code: a durable journal, the current attempt, logical commands, notifications and their
  order, and the end state.
- **Safety.**
  - A `run` whose result is journaled is not executed again.
  - A completion returned to user code belongs to the right logical call, in the protocol's order.
  - Replay that is incompatible with the journal produces no further business command. The protocol still
    requires the stream to end with exactly one terminator, so the SDK may, and must, close it with the
    prescribed error: an `ErrorMessage`, for a mismatch `570 JOURNAL_MISMATCH` (protocol document, lines 101
    and 349).
  - Eager and lazy state reads have the same key-value semantics.
  - An old cancellation does not affect a later compensating call.
- **Bugs.** PR #95 fixed a missing handle treated as completed, and cancellation-handle state after
  consumption, with a reserve → sleep → cancel → unreserve regression test. PR #57 added a missing replay
  mismatch check. The diffs were read; the tests were not rerun.
- **Two theorems, two sets of assumptions.** The theorem that a correct replay reproduces the journal's
  results may assume a deterministic or journal-compatible user program. The theorem that a mismatch is
  detected must not: it cannot assume that every call matches the journal, because that assumption erases the
  property. Phase 1 stops only if the second theorem can be stated no other way.
- **Main risks.** The relation between the real journal, the ghost history and externally visible calls. The
  theorem is about the SDK side only, not end-to-end exactly-once. Temporal's core is in the same family (see
  4.9), so at most one of the two.

### 4.5 ureq-proto — third-slot option, lowest risk

- **Code.** [`algesten/ureq-proto` at `bd8ec535`](https://github.com/algesten/ureq-proto/tree/bd8ec535c6567ab59683446b18fd6c36748afb16). 5,082 physical lines for client and server; 3,918 for the client
  with body, chunk and parser. `#![forbid(unsafe_code)]`; no atomics, locks or `async`. State advances through
  a typestate `Call<State>` over byte slices.
- **Impact.** 96.5M downloads; ureq (213.7M) depends on it with only the client feature. Hugging Face's hf-hub
  0.5.0 depends on ureq 3.
- **Spec source.** [RFC 9112](https://www.rfc-editor.org/rfc/rfc9112.html), with [RFC 9110](https://www.rfc-editor.org/rfc/rfc9110.html) for status semantics; we write the model: request–response
  association, body contents, completion and whether the connection can be reused.
- **Safety.**
  - Body bytes handed to the application come from the current response, in order, within message
    boundaries.
  - Consumed input matches delivered content.
  - A 1xx response is never taken as final.
  - An upgraded connection never returns to the pool.
  - "Complete and reusable" is reported only when the framing allows it.

  The proof must connect outputs at every `read`, not only at message end.
- **Evaluation.** The verified core inside ureq against real servers: keep-alive, small and large bodies,
  chunked, 1xx, redirects, truncated responses.
- **Bugs.**
  - ureq #1137 → #1139: an unsolicited 100 Continue followed by 200 panicked.
  - ureq-proto #9 → #10: an incomplete 302 was accepted early and lost later `Set-Cookie` headers. This bears
    directly on "splitting the input must not change the result".
  - #34 → #35: an invalid status code panicked.
  - The explicit `allow_partial_redirect` compatibility path must be reported, fixed or given its own contract,
    not silently excluded.
- **Main risk.** Depth. The code already has clean typestates, so unless the proof covers outputs across calls
  and chunks, it will not show why the ghost log is needed.

### 4.6 Oxide Crucible Upstairs — valuable, not first

- **Code.** [`oxidecomputer/crucible` at `310808d1`](https://github.com/oxidecomputer/crucible/tree/310808d1207b993932e6d0e45a6535d7d1af3ccd/upstairs/src).
  `Upstairs::apply(action)` is synchronous (`upstairs.rs:544`); in production code only `run`, `select` and
  two `await_deferred_*` functions are `async`. [RFD 444](https://rfd.shared.oxide.computer/rfd/0444) records
  the deliberate move from eight async tasks sharing locks to a synchronous core with async edges.
  - The Upstairs core (`upstairs`, `downstairs`, `client`, `active_jobs`, `deferred`, `mend`) is 7,162 code
    lines with test modules removed but test-only items kept, or 6,366 when each file is cut at its first
    `#[cfg(test)]`. The second count may drop production code that follows a test-only item, so the scope is
    6.4–7.2K. The Downstairs adds about 3.5K, and its handlers await storage.
  - Round 4 missed atomic state: `DownstairsClient.client_delay_us` is an `Arc<AtomicU64>` that the core
    writes and an I/O task reads (`client.rs:178, 1761, 1766`), and `UpstairsConfig.generation` is an
    `AtomicU64` whose setter the code says is test-only. Both must be cut out or reviewed before criterion 1
    passes.
- **Safety, as candidate properties still to be made precise.**
  - The durable history covered by a completed flush is never overwritten by reconciliation or live repair.
  - "At most one active Upstairs per generation" and "replicas identical after repair" are not yet contracts:
    each needs an observation scope and a fault model (partitions, concurrent writes) before it can be stated.

  Proving only the Upstairs and trusting the Downstairs would make the result weak.
- **Spec source.** [RFD 60](https://rfd.shared.oxide.computer/rfd/0060) and [RFD 177](https://rfd.shared.oxide.computer/rfd/0177) (prose). No formal model.
- **Bugs.** Field bugs:
  - [#1146](https://github.com/oxidecomputer/crucible/issues/1146): replicas diverged after live repair at equal
    generation and flush;
  - [#1555](https://github.com/oxidecomputer/crucible/issues/1555): a write was acknowledged while two replicas
    were faulted;
  - [#1765](https://github.com/oxidecomputer/crucible/issues/1765): customer disk corruption, open, root cause
    unknown, so not yet evidence;
  - [#1980](https://github.com/oxidecomputer/crucible/issues/1980): a production panic on an illegal state
    change, open.
- **Impact and evaluation.** Every Oxide rack runs it; 262 stars and no crates.io. It runs on Linux, and the
  repository has harnesses for evaluation (`dsc` with `crutest`, `nbd_server` with `fio`, and the live-repair
  fault test that found #1146).
- **Why not first.** The atomics, a 10K two-sided scope, prose-only spec and single-vendor impact.

### 4.7 Oxide trust-quorum — backup with the authors' model

- **Code.** [`omicron/trust-quorum/protocol` at `888be08e`](https://github.com/oxidecomputer/omicron/tree/888be08e840aa54155ac4e217e519d467834fb1a/trust-quorum), 4,163 physical lines, no I/O. `Node`, the coordinator,
  the persistent state and validation have no `unsafe`, atomics, locks or `async`.
- **The node core is not the whole product's safety.** The reconfiguration and commit decisions live in Nexus:
  - `nexus/src/app/trust_quorum.rs` (484 lines);
  - the background task (883);
  - the datastore (2,582);
  - `trust-quorum/src/task.rs` (2,434), which saves state before sending.

  Verifying the node core means assuming an abstract Nexus and storage contract.
- **The authors' model restricts scheduling.** [`trust_quorum.tla`](https://github.com/oxidecomputer/omicron/blob/888be08e840aa54155ac4e217e519d467834fb1a/trust-quorum/tla/trust_quorum.tla) receives messages with `CHOOSE m \in ms:
  TRUE`, which always picks the same valid message. The model's own comment calls this a state-space trade-off.
  Choosing among nodes nondeterministically does not recover arbitrary message order at one node. Route B would
  first generalise the receive to real nondeterminism, keeping the original model and the diff, and re-run the
  finite check before any proof. The configuration is 5 nodes, MAX_EPOCH 3, bounded crashes, plus a liveness
  property (`AllNodesUnlock`) that we cannot claim.
- **Bugs.** Not yet strong enough for criterion 7:
  - #11050 (Nexus may treat an uncommitted configuration as possibly committed and block retries) comes from a
    customer case but lives in Nexus, and shows a membership and retry error, not a leaked secret or two
    conflicting commits.
  - #9815 (the host never clears the secret cache) is end-to-end lifecycle.
- **Evaluation.** The real sled-agent path needs illumos/Helios, which can run on an ordinary server with
  SoftNPU. The simulated sled-agent on Linux does not meet criterion 6 alone.

### 4.8 rumqtt (rumqttc client state, rumqttd router) — small, useful as a bug experiment

- **Code.** [`bytebeamio/rumqtt` at `e886a788`](https://github.com/bytebeamio/rumqtt/tree/e886a788935d1b78a666b45124b9036cd6d14002).
  - The client's `MqttState`: 361 code lines for MQTT 3.1.1 and 521 for MQTT 5; 502 and 684 physical. It is
    sans-IO, with no `async`, `unsafe` or atomics.
  - Reconnection logic sits in the event loop and the framing layer: `pending`, `session_present`, `clean`,
    batched reads and writes. A cross-reconnect property needs that sequential logic extracted and verified.
  - The broker's router is 2,701 code lines with no `async`. It runs on its own thread and exchanges packets
    with connection tasks through `Arc<Mutex<VecDeque<_>>>` buffers. Under §2's rule these are a mechanism,
    treated like Timely's channels: they need a written contract (FIFO, no loss, no duplication), and the code
    that fills and drains them must be checked for protocol decisions such as batching or dropping.
- **Safety.** A packet identifier is not reused while its exchange is open, and an acknowledgement never
  completes the wrong exchange. QoS 2 retransmission causes no duplicate protocol-level delivery. MQTT's
  guarantees are protocol-level, not application exactly-once.
- **Bugs.**
  - **Reproduced by the independent survey** (issue #1057, a known bug): with `max_inflight = 2`, three
    SUBSCRIBEs without SUBACK get packet ids `[1, 2, 1]`. The run used the public `MqttState` API; see
    `selection-evidence/mqtt-pkid-repro.rs`.
  - **Round 3's two leads, read from the code.**
    - Reuse of a QoS 2 packet id after PUBREC: `handle_incoming_pubrec` empties `outgoing_pub[pkid]`, and the
      collision check looks only there. It still has to be driven through the event loop's inflight gate.
    - Duplicate delivery of a QoS 2 retransmission before PUBREL: MQTT only allows retransmission on session
      resumption, so inside one connection this needs a non-compliant broker. The realistic path is a
      reconnect, where `clean()` wipes `incoming_pub` (#664). The fact that `Event::Incoming` is what
      `poll()` hands the application still has to be checked against the protocol-level definition of
      delivery.
- **Why not a main case study.** Maintenance: the last release was 2025-11-21, the last commit 2026-05-01, and
  issue #1029 records a fork (`rumqttc-next`) created because of the PR backlog. The client core is also small,
  and extending to the broker brings back shared state.

### 4.9 Other candidates

| Candidate | Status | Reason |
|---|---|---|
| Quinn stream subsystem (`quinn-proto` at `ffa809c2`) | alternative to SCTP | Very strong impact (335M downloads; rust-libp2p's QUIC transport). Streams, assembler and send buffer are 2,938 physical lines, but `quinn-proto` as a whole (22K) has `unsafe`, `Arc` configuration and a `Mutex` token cache, and stream frames are dispatched from the 3.2K-line `Connection`. The result would be "Quinn's stream subsystem", never "QUIC". Bugs: #966, #2650. Pick SCTP or Quinn, not both |
| Temporal `sdk-core` workflow machines | behind Restate | About 6.7K code lines in 16 `fsm!` machines, no `async` or shared state in production code, bug history (#888, #110, #659, #1231). No spec source complete and suitable enough for this task has been found. The core is shared by the TypeScript, Python, .NET and Ruby SDKs, not by Go or Java |
| TiKV resolved-ts | no | Correctness rests on hand-offs across threads (`update_max_ts` before `global_min_lock`, `RegionReadProgress`, `TxnStatusCache`) |
| ibc-rs, Helios | no for OSDI | IBC: clean handlers and a normative spec, but upstream stalled since 2025-01-29, and chains prove each other's past state, which needs new composition work. Helios: a single-node verifier whose code mirrors its executable spec closely, so it shows little of the method |
| tendermint-rs light client | no | `unsafe impl Send/Sync` in `voting_power.rs` (lines 194–195); slow releases; consensus-adjacent. #282 (nil votes counted) is a real safety bug, worth citing |
| smoltcp | no (criterion 8); taken up later | Prior code-level verification exists (§2). Taken up anyway: Shuai's first cut (2026-10-06), then the N line ([roadmap](../smoltcp/roadmap.md)), on `main` since 2026-10-29. The prior work of §2 still has to be cited against any claim about it |
| rs-matter, stepfunc/dnp3, holo BGP | no | rs-matter: the sequential cut shrinks the property to replay protection. dnp3: non-commercial licence and state in async control flow. holo: no production users |
| Crucible-like or VSR systems elsewhere, Neon, RisingWave, Qdrant, Databend, Readyset, libsql, Arroyo, steno, lapin, h2 | no | Shared state across tasks or threads, or size |
| iroh-gossip, rust-crdt, differential-dataflow | no | The main value is propagation or convergence, or the core is not a protocol state machine, even though safety forms exist |
| maghemite (Oxide BGP, BFD, DDM) | keep for the multi-threaded follow-up | Fails only on shape and size; RIB-consistency bugs include #649, seen at a customer site |

### 4.10 rust-libp2p Kademlia (`libp2p-kad`) — added 2026-10-04

Surveyed in `../libp2p/survey.md` against the criteria of §1. In short: sequential core of 5,017 non-test lines
with the per-connection handler as host (criterion 1 passes); the spec must be written from the Kademlia paper
and the libp2p document, whose routing and lookup rules are non-normative (criterion 3 partial); the safety
properties are routing-table admission and eviction, lookup termination and result correctness, and record
quorum and expiry, all local to one node (criterion 2 partial); 15.2M downloads, used by Forest, fuel-core,
rust-ipfs and Substrate, though Polkadot's default moved to litep2p in 2503-7 (criterion 5); fixed bugs in the
termination rule (#4932, #4934) and admission (#1611), several panics, two open issues to explain (criterion 7).
Alternatives rejected on shape: litep2p's Kademlia (async core) and sigp/discv5. Pilot defined in that document's §7.

## 5. What rounds 3 and 4 got wrong

The independent survey and its cross-review corrected these; the corrections are applied above.

- **Crucible, criterion 1.** Marked as passing, but two atomic fields sit in the core's state (4.6).
- **rumqttd router.** Called free of shared state without stating the contract of its `Arc<Mutex<_>>` packet
  buffers or checking the code around them (4.8, §2).
- **smoltcp, criterion 8.** Marked "never verified at code level"; Kani and Prognosis work exists (§2).
- **rumqttc's second lead.** Stated as a QoS 2 violation without checking that a compliant broker can reach it
  (4.8).
- **Temporal.** "Every Temporal SDK" overstated the reach; Go and Java do not use the Rust core.
- **Sizes.** Rounds 3 and 4 mixed `cloc` code counts with other counts and compared them to raft-rs directly.
  Truncating a file at its first `#[cfg(test)]` also needs checking for production code after it.
- **Restate.** Rejected in round 4 for weak impact; its reach is through five SDKs.
- **Rejection wording.** Some rejections said "functional correctness is not safety"; §2 corrects that.

Where this document keeps round 3/4 judgements over the independent survey:
- **Shared read-only configuration and library internals** (`Arc<Config>`, `Bytes`) are a trusted boundary,
  not a failure of criterion 1.
- **ureq-proto is not the first pilot.** Its typestate structure makes it the least likely candidate to show
  what the ghost log adds.
- **TiKV 2PC stays in contention.** It is kept for criterion 11, as a boundary study first.

## 5b. Bug-hunting track: young implementations (2026-09-30)

A separate direction from §1–§5, set by the user on 2026-09-30:
- Rust, a single-threaded core, no `unsafe`;
- not very mature, and preferably a consensus or distributed protocol;
- a high chance of implementation errors.

Criteria 5 (impact) and 6 (evaluation) weigh less here, but a zero-user toy is still out.

**Two independent surveys are merged here.**
- **Ours**, with a manual bug pass. Three surveys cover Raft (59 repositories cloned), non-Raft consensus and
  replication (21 code bases measured), and other distributed protocols (about 540 repositories and 1,240
  crates searched). Each candidate was checked against the classic mistakes of its protocol family, with
  tests where cheap.
- **Round 5**, a separate session's survey of the same direction. It had no bug pass, but applied the hard
  criteria more strictly and added candidates. Its documents are in git history at `e2d36df1`.

Evidence is in `selection-evidence/young-2026-09-30/`: `raft/`, `nonraft/` and `other/` hold our notes,
tests, patches and outputs; `round5/` holds round 5's pinned commits, counts and count scripts.

**Round 5's conclusion that no new reachable safety bug was found is superseded.** Round 5 did no bug search.
The noraft and omnipaxos bugs below reproduce on the same commits it pinned.

**How the criteria are applied here,** taken from round 5 where it was stricter:
- **Async inside the core.** Async that interleaves protocol state inside the core does not count as host,
  even on one thread. This covers Iggy's `Cell`/`RefCell` state behind `&self` with awaits between steps, and
  Malachite's coroutine effects in `core-consensus`.
- **Scope of shape checks.** A clean grep of the chosen directory does not cover its dependencies. Atomics
  reached through a default feature count; iroh-gossip's `metrics` is an example.
- **Maturity is a filter, not evidence of bugs.** Being 0.x, having few tests or having many `unwrap`s shows
  nothing by itself, and an existing simulator does not exclude a candidate.
- **Panic freedom comes with a fault model.** Before claiming no panics, state what is allowed: configuration,
  membership and authentication, loss, reordering and duplication, crash and recovery, numeric bounds, and
  storage errors. Crash-fault Raft and Byzantine inputs are different models.

**Status of the bugs.** These bugs were found by reading and testing, not by the verifier. A pilot's job is to
show that the refinement fails exactly there: the verifier first, then the witness, as in raft-rs. Only then
can a bug be written up as found by the method. Otherwise it is written up as a known bug that the proof of
the fixed version excludes. Nothing has been reported upstream.

**Re-run by us** on fresh copies of the pinned clones:
- **noraft.** Committed position (2,4) carries term 1 in the term-5 leader's log after a restart.
- **omnipaxos**, release build. Index 0 is reported as decided `V(100)` by one node and `V(0)` by another.
- **rbft.** Four honest nodes seal different blocks at height 1 when messages are lost; no node is Byzantine.
  The repository's cargo configuration asks for `clang`, so the build used the system linker. Protocol code
  was not changed.

The other bugs marked "test" below were confirmed by the surveys' tests and not re-run by us.

**Upstream status, checked 2026-09-30** against each repository's issue and pull-request lists and keyword
searches:
- **noraft N1** is unreported. noraft has never had an issue, and its HEAD `f21ec166` (2026-08-22) is the
  commit we reproduced on.
- **raftbare's N3** was fixed by the author in noraft PR #22 without an issue. The published crate raftbare
  0.2.2 still has it.
- **omnipaxos's snapshot bug.** Its symptom is open issue #152 (2025-02-05), attributed there to Unicache; we
  reproduce it without Unicache.
- **omnipaxos's agreement violation** is unreported. The nearest items are #129 (storage trim length) and the
  unmerged PR #160.
- **rbft, nodedb-raft, kaya-raft, kube-leader-election, Nisshi, Hiqlite and toydb** have no matching reports.
  nodedb's safety epic #165 even states that ReadIndex closed the read hole.
- **Malachite's WAL issue** is known as #1445.

### Candidates

| Candidate | Protocol | Pinned | Users | Core (code) | Shape | Bugs (test = reproduced by a test) | Spec |
|---|---|---|---|---|---|---|---|
| **sile/noraft** | Raft (joint consensus, learners, snapshots) | `f21ec166` | 54★, 4,427 downloads; its two dependents (rufton, sukari) are the author's own | 1,691 | no_std, `forbid(unsafe)`, no I/O, 0 async | see below | ours, reused; three widenings (term markers as entries, truncation without append, the vote overwrite) |
| **haraldng/omnipaxos** | Sequence Paxos | `e48d757f` | 224★, 31K downloads, 0.2.3 released 2026-09-24; used by tsoracle (independent) | 3,700 (sync core) | sync core: 0 async, `unsafe`, atomics; the logger's mutex is off by default | see below | the authors' paper proof and TLA+, neither covering trim or snapshots |
| NodeDB `nodedb-raft` | Raft (pre-vote, check-quorum, single-server changes, learners, snapshots, ReadIndex) | `e235fe55` | 201★; used by NodeDB | 2,103 | 0 async in the core; reads `Instant::now` | D1 (test): no stale-term filter on append responses, so a late ack commits an entry held by 2 of 5; D2/D3 (test): ReadIndex without a current-term commit and with stale acks; D4 (test): snapshot install keeps a divergent suffix | ours, reused; licence BUSL |
| raylsnetwork/rbft | QBFT | `9312413a` | 15★, no users found, idle since 2026-03-20 | 2,968 | 0 async, `unsafe`, atomics | **fork** (test): proposal justification ignores round changes prepared for another block; an honest leader abandons a prepared value | ConsenSys's Dafny spec with a machine-checked proof, which the code claims to translate |
| Nisshi (formerly Tansu) group coordinator | Kafka consumer-group membership with generation fencing over a CAS store | `16d19ced` | 1,875★ | 2,822 | storage calls inside transitions (38 `async fn`) | N1/N2 (test): an offset commit rejected with `UnknownMemberId` is written anyway | Kafka's protocol; ours |
| circlefin/malachite, sync subsystem | Tendermint | `72143f6c` | 459★; Arc, Starknet pathfinder | 4,178 (`core-{driver,state-machine,votekeeper,types}`) | sync, `forbid(unsafe)`; `core-consensus` (3,224 lines, 34 coroutine `async fn`) holds real decisions and is out | a sync commit certificate is not written to the WAL (core-level test; known as #1445). Also recorded, not re-run: #1240 (proposer mismatch panic on catch-up), #1206, #1573 (engine layer) | Quint in repo |
| abcperf/minbft | MinBFT (needs a trusted USIG) | `16279183` | 8,952 downloads; academic use through ABCperf; no commit since 2024-05 | 5,690 | sync, 0 async, no shared state | none confirmed; audit points in new-view handling and the USIG ordering queue | the MinBFT paper; safety depends on the USIG assumption |
| toydb, kaya-raft, trembita, raftlog, Aditya-1304/raft, raft-io, Hiqlite `dlock`, kube-leader-election | — | see notes | — | — | — | toydb: two restart panics (test); kaya-raft: `div_ceil(2)` quorum for even sizes (test) and more; kube-leader-election: split brain on takeover without a precondition (test, fake API server); Hiqlite: waiters promoted on each node's clock (handler-level test); raft-io (`0e5072de`, created 2026-05, 191 downloads): watch only | — |

**noraft bugs:**
- **N1 (test, end to end).**
  - Two AppendEntries handled in one action batch are merged into a malformed append (`action.rs:135`,
    `log.rs:611-625`). The node acknowledges an entry it never persists, and after a restart a committed
    log position is lost.
  - `LogEntry::Command` is a unit value, and the host keeps command payloads. So N1 is a log-level violation
    (log matching and leader completeness over positions and terms). Stating it as a lost client write needs
    a host contract that binds payloads to (term, index).
  - noraft is not thinly tested: tests and property-based tests are 4,197 code lines, including a cluster
    safety PBT; its scenario tests (22) pass at HEAD. They miss N1 because the PBT never checks the contents
    of an append action.
- **N3 (test), in the predecessor.** raftbare 0.2.2 compares only the last index in the election restriction.

**omnipaxos bugs:**
- **Agreement (test).** After `trim`, resyncing a stale follower from below the compacted index without
  clamping `decided_idx` makes it report a different decided value.
- **Snapshot (test).** `sync_log` stores the new `decided_idx` before snapshotting, so a snapshot contains
  never-chosen entries. This matches open issue #152.
- **Scope.** The core panics on storage errors (24 `expect(READ_ERROR_MSG / WRITE_ERROR_MSG)`), so panic
  freedom holds only in a fail-stop storage model unless the code changes. The async runtime added in PR #170
  (883 code lines) carries protocol meaning (`append_notify`, index assignment) and is outside a proof of the
  sync core.

### Examined and not promoted

| Candidate | Reason |
|---|---|
| Apache Iggy VSR (`3a00b5ba`) | VSR shipped in the standard server with 0.9.0 (2026-09-21), so "clustering unreleased" in earlier notes is out of date. Excluded on shape: protocol state in `Cell`/`RefCell` behind `&self`, 17 non-test `async fn`, and an `await` between a check and a state change (`rollback_pipelined_prepare`); also a deterministic simulator already exists. Its history (#3824, #4073) is strong bug evidence |
| iroh-gossip (`2885dd9f`) | 1,847 code lines, clean except the default `metrics` feature (atomic counters). Safety is local: broadcast integrity, topic isolation, stale-neighbour handling. Open PR #163 (a stale neighbour's control message re-adds a removed peer to the broadcast sets) is a lead to watch |
| foca (`9b9963a2`) | The cleanest sequential core (2,274 code lines, `no_std`, `forbid(unsafe)`), with the author's own no-panic promise. But it is 2.0, maintained since 2021 and well tested, so it is not young; its safety (identity and incarnation ordering) is local |
| webrtc-rs/signaling (`cb04eac2`) | New (2026-07), 3,204 code lines, an authority core with epochs and a join barrier; the worker side is async with an atomic ID counter, and it has one downstream (AppRTC) and 221 downloads |
| hbbft (DMD fork), hotstuff_rs, Hotmint, hyperscale-rs, Commonware, AlephBFT, chitchat, PgDog, spacewalkhq/raft-rs, ruraft, ruaft, paxakos, rafter, Crabka KRaft | `unsafe` (hotstuff_rs), shared state or async decisions (Hotmint, Commonware, AlephBFT, chitchat, PgDog, spacewalkhq), size (hyperscale-rs), or no maintenance or use; reasons in the round-5 history and our notes |

### Recommendation for this track

1. **noraft first.** (Superseded 2026-10-05: openraft takes this slot, §0. noraft stays the fallback, and N1 can
   still serve as a short example.)
   - **Why:** our Raft spec and safety proof carry over; only the port and instrumentation are new. N1 sits on
     the persistence boundary that A11's certificates model, so the refinement should fail exactly at the
     acknowledgement of an unpersisted entry.
   - **Scope to state:** the claim is log-level; value-level claims need the payload contract above.
   - **Weakness:** real users are few.
2. **omnipaxos second.**
   - **Why:** a different protocol, independent adoption (tsoracle), an active release, and a confirmed
     agreement violation.
   - **Cost:** we write the spec for trim, snapshots and log synchronisation, and state the storage fault
     model.
3. **nodedb-raft as a third Raft variant**, if its BUSL licence allows publishing a port. It has the richest
   feature overlap with our spec and four confirmed bugs.

**Short examples at most:**
- rbft has the most striking bug and the best spec source, a Dafny proof, but no users.
- kube-leader-election.

**If the scope widens:**
- MinBFT is a research backup, if current use can be shown.
- Malachite's sync subsystem is a candidate only if a sync subprotocol is accepted as a case study.

## 5c. Spec-to-implementation track: an academic protocol, verified and faster (2026-09-30)

The last direction, set by the user on 2026-09-30. It shows the method's other value: developing an
implementation from a spec, not verifying an existing one.

**The case study has four steps.**
1. Write an abstract, model-checkable spec of an academic protocol.
2. Let the transpiler (the AutoMan reimplementation in `transpiler/`) generate a basic verified implementation.
3. Use the ghost log to develop a performant verified Rust implementation with batching, pipelining and
   persistence optimisations.
4. Beat the authors' unverified implementation on their own benchmark.

**Constraints from the user:**
- Not Raft: the paper already has too many Raft case studies.
- Multi-Paxos-family protocols are welcome, but not generated from the repository's RSL spec. That spec was
  debugged against an implementation and is not abstract.
- The spec may be rewritten from scratch.

Only RSL and Raft in the repository have a spec, a proof and generated code today, so the chosen protocol
needs a new spec and a new safety proof.

Three surveys covered leader-based Paxos variants, leaderless and fast-path protocols, and other academic
replication protocols. Notes, and the WPaxos counterexample below, are in
`selection-evidence/spec-to-impl-2026-09-30/`, in the subdirectories `leader-paxos/`, `leaderless/` and
`other-replication/`.

**A finding along the way: the authors' WPaxos TLA+ is unsafe.**
- **The spec:** `ailidani/paxi` `tla/wpaxos.tla` at `6823d0b`, which the TPDS'19 paper says was verified by
  model checking.
- **The violation:** its live `Safety` invariant requires all commit messages for an object and slot to carry
  the same value, and it fails. Phase-1b messages carry only a slot number, not the acceptor's accepted votes,
  so a second leader never recovers a committed value.
- **Reproduced by us:** we fetched the upstream file (byte-identical to the survey's copy) and ran TLC with the
  authors' constants (`Z=2, F=0, f=1, Objects={a,b}, MaxSlot=2`), a directed 18-step scenario and deadlock
  checking off. The final state holds two commit messages for object `b`, slot 1, with values
  `<<1,<<1,1>>>>` and `<<1,<<2,1>>>>`.
- **Why plain search missed it:** the violation is 36 PlusCal steps deep.
- **Scope:** the Go implementation's `P1b` does carry the log, so the bug is in the spec only. It has not been
  reported upstream.

### Candidates

| Protocol | Spec source | Authors' implementation | Published performance | Headroom and fairness | Main risk |
|---|---|---|---|---|---|
| **EPaxos**, via **EPaxos\*** (Ryabinin, Gotsman, Sutra, OPODIS 2025; arXiv 2511.02743, "Making Democracy Work: Fixing and Simplifying Egalitarian Paxos") | EPaxos\*'s TLA+ (616 lines, TLC-checked at 3 processes with Agreement and Visibility) and hand proofs. The original authors' TLA+ (718 lines, commit protocol only, no config) contains the ballot bug found by Sutra (IPL 2020) | efficient/epaxos (Go, 2013; 635★): ~1.6K lines of protocol code; durability is an fsync inside every handler, and the log is truncated at startup. A corrected EPaxos in imdea-software/swiftpaxos (Go, 2026, builds) | SOSP'13 LAN experiments: unbatched up to ~50K req/s, batched ~500K, durable ≤1.8K (read from charts) | Large; also beat the corrected swiftpaxos EPaxos, so the win is not only against a 2013 prototype | Proof effort, roughly 2–3× Multi-Paxos: recovery with fast ballots, cross-instance visibility, and the same order of conflicting commands under SCC-based execution. Keep dependency compaction out (Whittaker's bug) |
| **Summerset MultiPaxos with leader leases**, stretching to **Bodega** (Hu et al., OSDI 2026) | The authors' PlusCal/TLA+: MultiPaxos 244 lines with refinement to consensus, an SMR-style version with linearizability (646), a leased version (1,224); TLC over 11.2 billion states. Bodega 1,449 lines, 4.27 billion states | josehu07/summerset (async Rust, maintained; ~3K lines per protocol) | Normalised throughput; WAN and netem; 1 ms batching; fsync off by default | Moderate; Rust against Rust removes the language excuse. Wins must come from LAN throughput, fsync on and no fixed batch timer | Headroom; Bodega's leases need a time argument |
| **Rabia** (Pan et al., SOSP'21; named by two surveys) | The authors' Ivy (384 lines) and Coq (247 lines) machine-checked proof of the one-instance core; the replication layer is pseudocode | haochenpan/rabia (Go, 2023; builds; artifact-evaluated; no pipelining) | ~400–450K req/s batched on 3 GCP VMs (read from charts) | High, but the baseline is known to be weak | Randomised, not Paxos-family; the pipelined replication spec is ours |
| Compartmentalized MultiPaxos (Whittaker et al., VLDB'21) | None from the authors (prose) | frankenpaxos (Scala/JVM, unmaintained since 2022) | Batched MultiPaxos 200K → 800K cmd/s on ~15 machines | Large; could be read as Rust against the JVM | No spec |
| NOPaxos (Li et al., OSDI'16) | The authors' TLA+ for the whole protocol (648 lines, model-checked) | C++ (single-threaded replica; software sequencer shipped) | ~240K ops/s null RPC, 5 replicas, 10 GbE, with the hardware sequencer | High | Ordered delivery by the sequencer is an unverified environment assumption; compare against the software sequencer |
| WPaxos and PigPaxos (Paxi, Go) | WPaxos TLA+ is unsafe (above); PigPaxos has none | Paxi: HTTP clients, gob encoding, no batching | WAN or 25-VM benchmarks | Very large, but beating a strawman proves little | Weak baseline |
| Nezha, Tempo (fantoch, Rust), BPaxos, Omni-Paxos, Hermes | TLA+ (Nezha 1,499 lines, BPaxos, Omni-Paxos, Hermes), none (Tempo) | various | — | — | Nezha needs commercial clock sync; Tempo's baseline is a multi-worker Rust runtime; Hermes needs RDMA; Omni-Paxos's log protocol is Raft-like |

Rejected, with reasons in the notes:
- no authors' formal spec: Mencius, Quorum Leases, SwiftPaxos, Gryff, CRAQ, Derecho, Caesar, Atlas, CURP;
- no usable implementation: Zeus, Caesar, Atlas;
- already verified: TAPIR, where MIT reports a verified system that matches it;
- not academic: Accord.

**No mechanized proof or verified implementation of any EPaxos-family protocol was found.** The August 2026
consensus-verification SoK lists no leaderless entries. efficient/epaxos has three open safety reports and one
liveness report from December 2025, none answered by a maintainer: #26, #27, #28, #29.

### Recommendation for this track (revised 2026-09-30: the spec proof is ours)

1. **Multi-Paxos, with our own abstract spec and safety proof.**
   - **Spec.** Written from Lamport's Multi-Paxos and Summerset's 244-line canonical MultiPaxos (which
     refines ConsensusMulti), not from the repository's RSL spec.
   - **Proof.** Its shape is well known: a machine-checked TLAPS proof of Multi-Paxos exists (Chand, Liu,
     Stoller, FM 2016, from Stony Brook), and the quorum-intersection lemmas of our Raft proof carry over in
     spirit.
   - **Pipeline.** The transpiler generates the basic version; the ghost log carries the performant one.
   - **Baselines, one proof and two comparisons.**
     - Summerset MultiPaxos is the primary baseline. It is async Rust, maintained, has the authors' TLA+,
       and is the baseline of Bodega (OSDI 2026). Being Rust too, it removes the language excuse. The win must
       come from LAN throughput, fsync on, and no fixed batch timer.
     - Compartmentalized MultiPaxos (VLDB'21, JVM, 200K → 800K cmd/s on about 15 machines) is the stretch
       target: how far a verified single-threaded core on 3–5 machines gets.
   - **Extensions later.** Leader leases (Bodega) need a time argument; flexible quorums (Flexible Paxos) can
     be folded into the quorum definition.
2. **Rabia** if the proof must be cheapest: the authors machine-checked the one-instance core in Ivy and Coq,
   and the replication layer is independent slots. It is not Paxos-family and its baseline is widely seen as
   weak.
3. **EPaxos (EPaxos\*)** is demoted by proof cost. It remains the most novel target: no mechanized proof of any
   EPaxos-family protocol exists, and the original spec and code have documented bugs. It is worth
   revisiting only once the Multi-Paxos proof is done and reusable.

## 6. Evidence boundary and open questions

**Done:**
- pinned-source reading and scans of protocol boundaries, with pinned commits and counts for every
  shortlisted candidate in `selection-evidence/`;
- for Timely: the ITP 2021 model read for its update semantics, and the #651/#654/#658 timeline checked
  against crates.io releases;
- for Restate: the protocol's stream terminators and mismatch error checked in the protocol document;
- size counts, crates.io snapshots of 2026-09-30, and repository activity from `gh api`;
- reading the standards, the authors' documents, issues and fix diffs;
- one MQTT reproduction at the core API.

**Not done:**
- no candidate has been ported to Verus, audited through its full dependency closure, or given a new TLA+
  model with a TLC or Apalache run;
- no historical SCTP, Quinn, HTTP, Timely or Restate bug has been replayed locally;
- no replacement build has been measured;
- no maintainer has been contacted.

**Open:**
- **Timely.** Is anyone verifying the code already? The ETH thesis *Modelling and Verification of the Timely
  Dataflow Progress Tracking* is still unread; its server answered 429. Does the Isabelle `send_upd` condition
  admit exactly the Demand-mode `send_progress` rule? Does Materialize run multi-process Timely in production?
- **SCTP.** The production impact of PR #30 rests on the author's description. str0m's possible move to dcSCTP
  (#977).
- **TiKV.** How much of real TiDB traffic uses async commit and 1PC.
- **Crucible.** Deployment numbers are not public, and #1765's root cause is unknown.
- **Prior work generally.** "No public code-level proof found" is a search result, not a proof of absence,
  and should be confirmed with maintainers before the paper is final.

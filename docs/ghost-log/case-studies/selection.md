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
`selection-evidence/mqtt-pkid-repro.rs`. Rounds 1 and 2 (`slate.md`, `survey/`) are older and are cited only
where a fact carries over.

**Standing constraints.** The paper targets OSDI. Verifying multi-threaded code is a follow-up project and is
not part of this paper. This is a selection study: nothing below has been ported, specified, proved or
benchmarked, and no candidate is claimed to meet all nine required criteria before a pilot has run.

## 1. Criteria (fixed 2026-09-29)

Criteria 1–9 are required; 10 and 11 break ties.

**Can we do it at all?**

1. **Code shape.** The protocol core is a single-threaded state machine that handles one input at a time. No
   `unsafe`, no atomics, no memory shared across threads. `async` may appear only in the layer around the
   core, which is treated as host.
2. **A crisp safety property.** It can be stated as "no execution ever reaches a bad state". Convergence,
   liveness and performance properties are out of reach of the method.
3. **A source for the spec, and a spec that can stay abstract.** A normative standard, the authors' own
   model, or a published protocol. The spec must be model-checkable and must not follow the code's
   structure; implementation detail is absorbed by the coupling, as in raft-rs.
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
- Protocol-relevant shared mutable state cannot be moved into the host and then assumed correct. This covers
  reconnection, acknowledgement of persistence, commit decisions, actual sends and delivery to the
  application. Wrapping shared memory in a synchronous method, or giving it an `external_body`, does not
  satisfy criterion 1.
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
every size. That needs a parameterised safety proof of the spec (route A) or an explicitly cited theorem
with its assumptions.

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
- it has an independent, general proof of the protocol;
- the Rust code batches, cancels and nests where that proof does not;
- it has a production user whose build we can swap.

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

Each pilot is time-boxed to one or two weeks and must deliver the same five things:
1. an abstract safety contract independent of the code;
2. the code boundary and the trusted boundary, written down;
3. one complete refinement through a path that exercises the implementation's complexity;
4. a historical bug: the old version fails, the fixed version passes;
5. the verified core built into the real system, compared against a baseline.

| Candidate | Pilot delivers | Stop when |
|---|---|---|
| Timely | one progress propagation with batching and cancellation, from input counts to the published frontier; the data-channel and progress-channel contracts; one historical regression; the verified core running in a real worker | only flat array helpers can be proved and frontier safety itself has to be trusted |
| sctp-proto | a replay of PR #30's bad and good versions; an abstract reset and reuse spec; one proof of generation isolation; the proof closure and the plan for `Arc`/`Bytes` | the closure grows to the whole crate; only panic freedom can be proved; the hot path must be rewritten |
| TiKV 2PC (boundary study, not a proof) | evidence that the reachable path in the chosen configuration touches no state outside the latches; the scheduler, latch and persistence contracts | the path needs the ConcurrencyManager or other shared state |
| Restate | a small independent model of one path (run, notifications, eager/lazy reads) checked at finite size; the VM's returns and outgoing messages proved on that path; the core running inside one official SDK | the theorem has to assume the user program is deterministic, which erases the mismatch detection we want to prove |
| ureq-proto | a small spec without buffers or typestates; outputs proved across two chunks and several reads; one historical bug trace; the core built into ureq | only parser panics can be proved, or the RFC spec needs the compatibility and streaming paths removed |

A proof that does not close is reported in one of four categories:
- a real implementation bug, which needs an executable counterexample under the stated environment;
- a model assumption that is too strong;
- an optimisation the standard allows but the model excluded;
- a tool or proof-engineering limit.

Only the first is a bug. The second and third are fixed in the spec or the coupling, and the change is
recorded.

## 4. Candidates

Sizes are labelled "code" (`cloc` code lines, tests removed) or "physical" (physical lines, usual tests
removed). Commits are the pinned versions the surveys read.

### 4.1 Timely dataflow progress tracking — first pilot

- **Code.** `TimelyDataflow/timely-dataflow` at `9efd0107`. `timely/src/progress/` is 2,141 code lines; with
  capabilities and the counting pushers and pullers the core is 2,932. That is 42% of the `timely` crate and
  30% of the five library crates (9,650). It has no `async fn`, `unsafe`, atomics or mutexes. Its
  `Rc<RefCell<_>>` stays within one worker thread, and workers exchange progress over channels, which are
  host.
- **Complexity the ghost log has to absorb.** `Subgraph::schedule` receives frontiers, collects input
  counts, receives progress messages, propagates, schedules children and sends progress, all in one call.
  `ChangeBatch` merges and cancels signed updates before a broadcast. A comment in `propagate_pointstamps`
  says some internal steps must complete atomically before it returns. So one input does not correspond to
  one spec step.
- **Safety.** When the system announces that an operator has finished a range of times, no legal in-flight
  message or capability can still produce input for it in that range. The model keeps work, messages and
  capabilities, not `SmallVec`s or cleaned prefixes.
- **Spec source.** Two proofs of the algorithm by the authors' side: Abadi, McSherry, Murray and Rodeheffer
  (FORTE 2013, TLAPS), and Brun, Decova, Lattuada and Traytel (ITP 2021, Isabelle, in the Archive of Formal
  Proofs). The Isabelle model's actions (performing an operation, sending an update, receiving an update,
  local propagation) line up with the steps of `Subgraph::schedule`.
- **Impact.** Materialize's `Cargo.toml` depends on `timely = "0.31.0"` without patching it. Pathway vendors a
  fork. Bytewax also uses Timely.
- **Evaluation.** Build Materialize, or Differential's `tpchlike` and `bfs` examples with several workers and
  processes, against the verified core.
- **Bugs.** Few, and none of them ours:
  - PR #327 came out of the verification research, and the maintainer asked whether it only fixed a validator
    requirement rather than an observed violation.
  - #654 → #658 (2025) is a Materialize crash with a stack trace, caused by a shadowed variable. It is a
    regression introduced by a new optimisation and the best candidate for a replay.
- **Main risks.**
  - **Overlap.** Andrea Lattuada co-wrote the Isabelle proof and co-leads Verus, and the ITP paper names "a
    verified, executable variant of Timely Dataflow" as its long-term goal. No public code-level work was
    found, but this must be checked before committing.
  - **Nested scopes.** The Isabelle model is one flat graph, and Decova's thesis (§9.3) lists nesting as future
    work. If the evaluation needs nesting, we must prove the projection or state the smaller coverage.
  - **What we cannot claim.** The first arbitrary-size proof of progress safety; that already exists. Our
    contribution is the connection to the Rust code as it is.

### 4.2 sctp-proto — second

- **Code.** `algesten/sctp-proto` at `4f36eb81`. It is sans-IO and `#![forbid(unsafe_code)]`, with one handler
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
- **Spec source.** RFC 9260 and RFC 6525; we write the model. The SPIN model of Ginesin et al. (USENIX Security
  2024) covers association setup and teardown, not reset or data delivery.
- **Impact.** 3.07M downloads, mainly through str0m (a sans-IO WebRTC stack), plus ex_sctp. str0m issue #977 is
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
- **Spec source.** PingCAP's `DistributedTransaction.tla` (891 lines, TLC, ten invariants, optimistic and
  pessimistic 2PC and `CheckTxnStatus`). It predates async commit, 1PC, shared locks (January 2026) and
  pipelined DML.
- **Impact and evaluation.** The strongest impact of all candidates. The evaluation joins the raft-rs
  experiment inside TiKV.
- **Bugs.** 65 issues labelled `type/bug` and `sig/transaction`, about 23 of them safety-typed by title, for
  example #16620 (atomicity, 2024, critical).
- **Next step.** The boundary study in §3, not a proof.

### 4.4 Restate `sdk-shared-core` — third-slot option

- **Code.** `restatedev/sdk-shared-core` at `511152be`. About 3.8K code lines of VM (6.4K for the crate). No
  `unsafe`, atomics, mutexes or `async fn`: a synchronous VM takes bytes, system calls and runtime
  notifications.
- **Impact.** Shared by Restate's TypeScript, Python, Go, Ruby and Rust SDKs. The repository has 7 stars, which
  understates this.
- **Spec source.** The in-repo service invocation protocol document (normative prose). The model is
  independent of the code: a durable journal, the current attempt, logical commands, notifications and their
  order, and the end state.
- **Safety.**
  - A `run` whose result is journaled is not executed again.
  - A completion returned to user code belongs to the right logical call, in the protocol's order.
  - Replay that is incompatible with the journal produces no further output.
  - Eager and lazy state reads have the same key-value semantics.
  - An old cancellation does not affect a later compensating call.
- **Bugs.** PR #95 fixed a missing handle treated as completed, and cancellation-handle state after
  consumption, with a reserve → sleep → cancel → unreserve regression test. PR #57 added a missing replay
  mismatch check. The diffs were read; the tests were not rerun.
- **Main risks.** The relation between the real journal, the ghost history and externally visible calls. The
  theorem is about the SDK side only, not end-to-end exactly-once. Temporal's core is in the same family (see
  4.9), so at most one of the two.

### 4.5 ureq-proto — third-slot option, lowest risk

- **Code.** `algesten/ureq-proto` at `bd8ec535`. 5,082 physical lines for client and server; 3,918 for the client
  with body, chunk and parser. `#![forbid(unsafe_code)]`; no atomics, locks or `async`. State advances through
  a typestate `Call<State>` over byte slices.
- **Impact.** 96.5M downloads; ureq (213.7M) depends on it with only the client feature. Hugging Face's hf-hub
  0.5.0 depends on ureq 3.
- **Spec source.** RFC 9112, with RFC 9110 for status semantics; we write the model: request–response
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

- **Code.** `oxidecomputer/crucible` at `310808d1`. `Upstairs::apply(action)` is synchronous; in production code
  only `run`, `select` and two `await_deferred_*` functions are `async`. RFD 444 records the deliberate move
  from eight async tasks sharing locks to a synchronous core with async edges.
  - The Upstairs core is about 6.4K code lines; the Downstairs adds about 3.5K, and its handlers await storage.
  - Round 4 missed atomic state: `DownstairsClient.client_delay_us` is an `Arc<AtomicU64>` that the core
    writes and an I/O task reads (`client.rs:178, 1761, 1766`), and `UpstairsConfig.generation` is an
    `AtomicU64` whose setter the code says is test-only. Both must be cut out or reviewed before criterion 1
    passes.
- **Safety.** At most one active Upstairs per generation, and the durable history covered by a completed flush
  is never overwritten by reconciliation or live repair. The global forms ("replicas identical after repair")
  need a precise statement against partitions, concurrent writes and the fault model. Proving only the
  Upstairs and trusting the Downstairs would make the result weak.
- **Spec source.** RFD 60 and RFD 177 (prose). No formal model.
- **Bugs.** Field bugs:
  - #1146: replicas diverged after live repair at equal generation and flush;
  - #1555: a write was acknowledged while two replicas were faulted;
  - #1765: customer disk corruption, open, root cause unknown, so not yet evidence;
  - #1980: a production panic on an illegal state change, open.
- **Impact and evaluation.** Every Oxide rack runs it; 262 stars and no crates.io. It runs on Linux, and the
  repository has harnesses for evaluation (`dsc` with `crutest`, `nbd_server` with `fio`, and the live-repair
  fault test that found #1146).
- **Why not first.** The atomics, a 10K two-sided scope, prose-only spec and single-vendor impact.

### 4.7 Oxide trust-quorum — backup with the authors' model

- **Code.** `omicron/trust-quorum/protocol` at `888be08e`, 4,163 physical lines, no I/O. `Node`, the coordinator,
  the persistent state and validation have no `unsafe`, atomics, locks or `async`.
- **The node core is not the whole product's safety.** The reconfiguration and commit decisions live in Nexus:
  - `nexus/src/app/trust_quorum.rs` (484 lines);
  - the background task (883);
  - the datastore (2,582);
  - `trust-quorum/src/task.rs` (2,434), which saves state before sending.

  Verifying the node core means assuming an abstract Nexus and storage contract.
- **The authors' model restricts scheduling.** `trust_quorum.tla` receives messages with `CHOOSE m \in ms:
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

- **Code.** `bytebeamio/rumqtt` at `e886a788`.
  - The client's `MqttState`: 361 code lines for MQTT 3.1.1 and 521 for MQTT 5; 502 and 684 physical. It is
    sans-IO, with no `async`, `unsafe` or atomics.
  - Reconnection logic sits in the event loop and the framing layer: `pending`, `session_present`, `clean`,
    batched reads and writes. A cross-reconnect property needs that sequential logic extracted and verified.
  - The broker's router is 2,701 code lines with no `async`. It runs on its own thread and exchanges packets
    with connection tasks through `Arc<Mutex<VecDeque<_>>>` buffers. Round 3 treated those as channels; they
    are shared memory and need an explicit channel contract.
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
| Temporal `sdk-core` workflow machines | behind Restate | About 6.7K code lines in 16 `fsm!` machines, no `async` or shared state in production code, bug history (#888, #110, #659, #1231). No spec source at all. The core is shared by the TypeScript, Python, .NET and Ruby SDKs, not by Go or Java |
| TiKV resolved-ts | no | Correctness rests on hand-offs across threads (`update_max_ts` before `global_min_lock`, `RegionReadProgress`, `TxnStatusCache`) |
| ibc-rs, Helios | no for OSDI | IBC: clean handlers and a normative spec, but upstream stalled since 2025-01-29, and chains prove each other's past state, which needs new composition work. Helios: a single-node verifier whose code mirrors its executable spec closely, so it shows little of the method |
| tendermint-rs light client | no | `unsafe impl Send/Sync` in `voting_power.rs` (lines 194–195); slow releases; consensus-adjacent. #282 (nil votes counted) is a real safety bug, worth citing |
| smoltcp | no (criterion 8) | Prior code-level verification exists (§2) |
| rs-matter, stepfunc/dnp3, holo BGP | no | rs-matter: the sequential cut shrinks the property to replay protection. dnp3: non-commercial licence and state in async control flow. holo: no production users |
| Crucible-like or VSR systems elsewhere, Neon, RisingWave, Qdrant, Databend, Readyset, libsql, Arroyo, steno, lapin, h2 | no | Shared state across tasks or threads, or size |
| iroh-gossip, rust-crdt, differential-dataflow | no | The main value is propagation or convergence, or the core is not a protocol state machine, even though safety forms exist |
| maghemite (Oxide BGP, BFD, DDM) | keep for the multi-threaded follow-up | Fails only on shape and size; RIB-consistency bugs include #649, seen at a customer site |

## 5. What rounds 3 and 4 got wrong

The independent survey and its cross-review corrected these; the corrections are applied above.

- **Crucible, criterion 1.** Marked as passing, but two atomic fields sit in the core's state (4.6).
- **rumqttd router.** Called free of shared state, but its packet buffers are `Arc<Mutex<_>>` shared with
  connection tasks (4.8).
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

## 6. Evidence boundary and open questions

**Done:**
- pinned-source reading and scans of protocol boundaries;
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

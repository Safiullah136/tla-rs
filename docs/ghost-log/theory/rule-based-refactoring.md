# Toward reusable ghost-log proof rules

Recorded on 2026-10-09. This note captures a discussion of the method's value, the case studies, and
possible proof refactorings, for use in implementation planning and paper positioning. Refactoring may
change both log definitions and proof organization; preserving the current interfaces is not a
requirement. The note distinguishes evidence in existing code, proposed designs, and benefits that still
need evaluation. It describes neither a finished framework nor an implementation commitment. See the
[theory discussion](README.md) for background on semantics and observation boundaries.

## 1. Goal and assessment

**The existing cases justify extracting a small framework.** The clearest opportunity is to give a fixed
discipline to recurring work at the implementation–spec boundary: recording effects, retaining historical
evidence, closing actions, decomposing batches, and connecting local certificates to system properties.
Developers should know what to supply at each step without redesigning an entire collection of auxiliary
state and global proofs for every implementation.

This does not reduce system verification to a handful of `log_wf` invariants. Data representation, action
validity, and the correspondence of actual I/O and persistence to the spec still require substantial
domain reasoning. Evaluate three costs separately:

- **Proof construction:** how much custom proof a developer writes, and how much comes from templates or libraries.
- **Human semantic review:** which definitions, external contracts, and scope restrictions determine the meaning of the final result.
- **Framework development:** the one-time soundness proofs for the reusable rules, which remain real work.

There are not yet controlled measurements supporting claims that most proofs are automated or
quantifying how much effort the framework saves.

## 2. Why use a log? Potential benefits and evidence

### 2.1 The case is about proof organization and reuse, not expressive power

Refinement methods that admit auxiliary state, history variables, finite multistep matching, and
reduction can in principle express what the current log method proves. “One function call must match
one atomic action” is not a general limitation of traditional refinement. Batching alone is also a weak
comparison: constructing a `Next*` path directly is often quite natural.

The stronger question is: **for the same optimized implementation, can a log reduce the number of
auxiliary mechanisms a developer must design, and replace custom global reasoning with local obligations
and reusable rules?**

| Potential benefit | Current evidence | What still needs evaluation |
|---|---|---|
| An output can rely on a valid past action without requiring the current state to retain that action's conditions | raft-rs historical read witnesses and output-preservation lemmas | Compare with directly maintained pending outputs or certificates under the same assumptions |
| Sends, reads, persistence, and recovery share historical evidence | raft-rs output witnesses and its `durable / pending` prefix-certificate chain | Determine how much a common interface reduces auxiliary structures and their consistency proofs |
| A fixed proof workflow despite mismatched function and action boundaries | Raft open segments and closure across helpers; TCP handlers that perform several actions | Extract common interfaces and test direct reuse by new instances |
| Composable rules for optimizations | Append decomposition, deposit grouping/exchange examples, and TiKV framing lemmas | A unified soundness argument for genuinely interleaved unfinished operations, asynchronous completion, and crashes |
| A clear developer task list and more precise failure diagnosis | Coupling, Close, and composition already have distinct responsibilities | Check whether failures can reliably be attributed to recording, representation, actions, or the environment, rather than moved into another complex invariant |
| Smaller proof changes after optimization | Shared specs and local certificates make this plausible | Measure change propagation and verification stability before and after optimizing the same implementation |
| A focused review of semantic interfaces | The final theorem can identify specs, observations, external contracts, and scope conditions | Generate an accurate dependency inventory and ensure that hard obligations have not merely become caller preconditions |

The most promising implementations have several pending operations whose state updates, persistence
completions, and responses occur at different times, such as relevant paths in OpenRaft and TiKV. They
may need to maintain relationships among what happened, which effects took effect, and which outputs
that evidence now permits. **These are strong candidates for further work, not evidence that the current
framework handles arbitrary asynchronous interleavings.**

### 2.2 Would a traditional proof also need something resembling a log?

Direct proofs involving historical output justification and asynchronous completion often need history,
certificates, pending sets, versions, or dependencies. A common log may avoid maintaining these mechanisms
independently and then proving them mutually consistent.

That does not imply that a traditional method must reconstruct a full log. The information may be
compressed into tokens, sets, or version numbers, or supplied by an existing proof library. Some group
commit paths admit a concise direct proof by committing abstractly at flush and maintaining pending sends
afterward. The result also depends on the network's loss and duplication semantics.

Compare the proof structures needed for the same task. Do not handicap the baseline by forbidding ghost
state or forcing a state mapping that is plainly unsuitable for the implementation.

## 3. What the case studies contribute to the refactoring

This table summarizes the source and documentation review behind this note. The branches differ in
maturity and scope; their mechanisms are not features already supported by one common framework.
Verification was not rerun for every case during this review.

| Case | Existing structure and opportunities for reuse | Custom work and limits that remain |
|---|---|---|
| raft-rs | Replay of field effects, open/closed segments, batch decomposition, historical output witnesses, and persistence-prefix chains | Role-dependent views, message bundles, truncation and configuration changes, and host send/persistence contracts |
| Mako | Reuses the Raft ghost log and composition layer; open/set/send/close wrappers still duplicate work | Core-state mapping, locks, and host input conditions; protocol reuse does not remove implementation coupling |
| OpenRaft | `segment_ok` constructs witnesses for whole segments; prefix and frame proofs can be extracted | Compacted LogIdList, shadow log, relationships among accepted/durable/committed state, and timing/quorum evidence for reads; its RaftOR spec cannot simply be equated with the Raft spec |
| Kademlia | The full node log has typed fields carrying values, Open/Set/Send/Close, and provenance for queries and RPCs | TTL, routing and query state, and deferred table maintenance; whole-map Set records do not directly support exchanging independent key updates |
| TiKV 2PC | Stage/Submit/Applied/Discarded lifecycle, evidence for reads and replies, replay of actual storage edits, and framing for disjoint edits | MVCC representation and snapshot/latch/Raft-apply contracts; the certificate chain still requires serial linkage and does not prove an arbitrary concurrent host |
| Timely | `local_run` state/action sequences, local extension, FIFO composition, and `TimestampLaws` | Frontier/multiset algebra, operator capabilities, and nested-scope conditions; local `local_step` does not yet include every PerformOp legality condition, leaving obligations at composition |
| smoltcp | Handler-closed `Rec{step,now,recv,sent,post}` records; one handler records several actions in spec order | The `rel` between concrete state and endpoint, sequence-number wraparound, buffers, and assembler; N3/N4 have reached completion records, but N4 S1–S3, API, and `ng_*` scope conditions remain |
| Materialize exploration branch | Parameterized `Segment<S,A>`, `valid_history`, `close`, and history-refinement lemmas | The reference environment model for a lost CAS response is not a verified PostgreSQL backend; its maturity differs from a full port |

For Kademlia, use the full node in `src/protocol/Kademlia/ghost_log.rs` and `src/ports/kad/`, rather than
the early query-only prototype in `src/ports/libp2p_kad/ghost_log.rs`.

The most useful common structure is **valid histories and composable certificates**, not a single raw
record format. Raft field effects, TiKV staged storage edits, and TCP closed records serve different needs.

## 4. Proposed refactorings

### R1. Extract a small, protocol-independent certificate core

Let the core handle valid histories, append, concatenation, prefix preservation, and preservation of
historical evidence. Support at least two builders: one that records effects and closes segments, and
one that supplies already-proved state/action records. Both should produce a common certificate interface,
without requiring TCP or Timely to be rewritten as field-by-field Set records.

Materialize's generic history is a feasibility starting point. An earlier review extracted its purely
generic core unchanged and checked it with Verus `0.2026.10.04.fc7d32e` and `--no-cheating`, obtaining
2 verified, 0 errors. That result covers only the small core. A trial of the complete module hit a syntax
compatibility issue with mutable-reference postconditions; it did not establish that the full branch
passed or that the interface can already accommodate the other cases.

The acceptance criterion is reuse of the same core by at least two different protocols, preserving their
existing concrete-to-spec conclusions. Prefer bridge lemmas to existing certificates over rewriting every
protocol proof at once.

### R2. Generate typed effects and recording operations from a schema

Raft currently separates `LogField` and `LogValue`; mismatched pairs in `apply_set` fall through to a
no-op. A representation like Kademlia's `Effect::Term(value)` or `Effect::Store(value)` could rule out
meaningless combinations by construction, with generated replay, record, and local preservation lemmas.

The schema can declare fields, update granularity, and invariant dependencies. Supporting exchange of
operations on different keys would require per-key updates or semantic deltas, rather than only whole-map
replacement values.

Types alone do not establish that recording is complete and accurate. Recording operations must still
be tied to actual reads and writes, and the final guarantee must cover actual outputs. Verus should
check generated artifacts; generated correspondence must not be trusted by default.

### R3. Template frame and invariant-preservation proofs

Variants such as `inv_mid`, `inv_but_wire`, and `inv_sans_promotable`, and OpenRaft's long lists of unchanged
fields, contain substantial mechanical work. Field-dependency declarations could identify which invariant
clauses survive an update and which need new proofs, alongside standard open/record/close wrappers.

Semantic relationships still need proof—for example, constraints on commit after truncation, or why a
compacted representation denotes the complete log. Moving these conditions into a larger `log_wf` is not
itself a reduction in work.

### R4. Provide templates for batches and finite abstract paths

The developer supplies the initial correspondence, action validity for each element, and the needed loop
invariant. The framework supplies induction over the finite path, concatenation, and the resulting
certificate. Candidate instances include raft-rs append, Kademlia bucket maintenance, TiKV operations on
multiple keys, and Timely batches of input.

Constructing intermediate abstract states and relating the batch's outputs, errors, and atomicity remain
instance obligations. This template does not require exchange rules and does not imply that every batch
can be decomposed.

### R5. Unify stable evidence and effect lifecycles

An output can cite a closed action or valid prefix; the framework can prove that later extensions preserve
that evidence. Extract the common preservation machinery behind read witnesses, wire outputs, pending
certificates, and durable certificates.

The interface must distinguish:

- An output being permitted by the spec from the implementation actually producing it.
- A storage request being submitted from its effects taking effect or becoming durable.
- An effect known not to have occurred from an outcome left unknown by a timeout.
- An abstract read completing legally from the host having applied enough state to return the result.

For example, an unknown TiKV outcome cannot simply be classified as Discarded, and a CommitAck alone
cannot replace evidence about actual storage state. Some abstract Raft Sends witness a decomposition
rather than physical transmissions. Actual I/O needs its own correspondence rules.

### R6. Separate the reusable composition proof from environment models

Extract a common schedule, counting/projection machinery, and induction structure. Instantiate it for
networks allowing loss or duplication, FIFO channels, storage and recovery, and any required timing
contracts. Composed node histories should establish a global spec behavior satisfying the chosen causal
and observation constraints, so that the spec's safety theorem applies.

Do not force distinct environments into an underspecified universal network. Timely operator/scope
conditions and TiKV snapshot/apply conditions should appear explicitly as environmental obligations of
the certificates. A local certificate should not appear to prove more than it does.

### R7. Add exchange rules as a separate later component

Start by extracting footprint rules from TiKV's `same_key`, `disjoint_edits`, and read-stability lemmas.
Distinguish noninterfering state changes, delayed outputs justified by history, and commutation requiring
domain reasoning.

Rules must show that footprints cover actual accesses, guards survive the exchange, state and target
observations correspond, and necessary causal order is preserved. The framework can then prove closure
under repeated legal exchanges instead of requiring developers to prove each reordered sequence from
scratch.

This needs new soundness work. Equality of the final replay does not settle multiple open operations,
every execution prefix, crashes, or cross-node causality. The deposit examples are a starting point;
serial-segment proofs in the main production cases do not automatically become proofs of arbitrary
interleavings.

### R8. Keep the generic framework separate from domain libraries

Quorum reasoning, sequence arithmetic, signed multisets, and MVCC can each have their own libraries.
Report the benefit of sharing a Raft protocol proof across implementations separately from the benefit
of sharing a certificate framework across protocols. Reusable domain lemmas do not mean that the log has
eliminated domain reasoning.

Prefer a small generic core with generated concrete wrappers. A large trait layer spanning every
protocol from the outset risks extra quantifiers, trigger work, and solver instability.

### R9. Derive an obligation and trust inventory from the final theorem

Follow the final theorem's dependencies and distinguish machine-checked obligations, trusted interfaces,
conditions still owed by callers, and excluded configurations or APIs. Counts of `assume` or proof lines
alone do not characterize the human review burden.

In particular, adding `requires model::Next(...)` or gating out behavior that exposes a defect does not
complete the corresponding proof. Templates should make such conditions more visible and easier to
establish and audit.

## 5. A fixed workflow, with three implementation-specific interfaces

The intended workflow is to choose a spec and environment model, define the representation relation and
effect schema, instrument the implementation, instantiate action/batch templates, connect output and
persistence evidence, instantiate composition, and inspect the obligation inventory. Enable exchange
only where the implementation requires it.

Most custom reasoning should be concentrated at three interfaces:

| Interface | What the developer must establish |
|---|---|
| Representation | How concrete state, with any necessary auxiliary state, relates to abstract state. Allow relational, history-dependent, and lazy representations rather than requiring a pure `alpha(concrete) == replay(log)` |
| Action validity | Why the actual guards, reads, updates, and outputs constitute an action or finite path admitted by the independent spec. Close is where this proof is supplied |
| Environment bridge | How actual I/O, time, storage completion, recovery, and callbacks satisfy the local certificates and composition model |

Human review should focus on these interfaces, whether the spec expresses the desired property, and
whether the final theorem covers actual outputs and the claimed execution scope. `ep == replay(log)`
alone is insufficient: TCP, for example, also needs `rel` between the concrete socket and endpoint.

Conversely, supporting proofs and exchange lemmas checked by the verifier do not each need to be reproved
by hand. A custom invariant is not automatically part of the trusted base merely because it is custom.
The key questions concern the final theorem statement, external assumptions, and coverage. Smaller,
regular interfaces can help review, but there is no current basis for promising that a few `log_wf`
clauses are all a reviewer needs to inspect.

## 6. Suggested sequence and controlled experiments

This is a candidate sequence for future work, not an implementation schedule.

1. **Sequential core.** Use Kademlia and TCP to test whether effect and closed-record builders can share
   a small certificate core. Preserve existing conclusions through bridge theorems.
2. **Extract repeated work.** Factor out frame proofs, batches, and stable output/persistence evidence
   from raft-rs, Mako, and OpenRaft.
3. **Test the interfaces against different semantics.** Add Timely and TiKV to check whether residual
   environment obligations, relational representations, and staged/applied distinctions fit the interfaces.
4. **Restricted exchange and asynchrony.** Choose a real interleaved path, establish rules for observations,
   prefixes, and crashes, and build positive and negative examples before widening the scope.

Three experiments deserve priority:

- **A raft-rs log ablation.** Under the same code, spec, and host boundary, replace the shared log with
  abstract state and custom certificates. Compare the auxiliary state, consistency proofs, and change
  propagation needed for reads, wire outputs, and durability.
- **Interleaved independent TiKV keys.** Try an execution in which A takes a snapshot, B applies, then A
  applies. Use the existing framing proofs to replace the serial `linked` condition, with explicit
  snapshot, lock, and reply premises. This experiment has not been completed.
- **Positive and negative uses of the same exchange rule.** Accept independent updates while rejecting
  errors such as stale snapshots or checking a guard before locking. Paths related to KAD04 and Mako B17
  are candidates, after checking that their observations and environments support a fair comparison.

Allow the baseline auxiliary state, `Next*`, and existing libraries. Both methods must preserve the same
implementation behavior, spec, observations, and environmental assumptions. Record the split between
handwritten, generated, and library proofs; the number of auxiliary structures; changes required by an
optimization; verification time and stability; and remaining assumptions and scope. Separate the initial
cost of developing the framework from the cost of reusing it.

A reduction in difficulty means that the developer has fewer obligations or less reasoning to supply,
not merely that code has moved to another file.

## 7. How to position the contribution in the paper

The existing cases demonstrate the roles of historical witnesses, action segmentation, batch
decomposition, output evidence, and distributed composition. They provide a basis for extracting fixed
proof interfaces. Avoid claiming that general refinement is theoretically unable to handle these tasks.

If the proposed refactoring and evaluation succeed, a stronger contribution statement would be:

> Ghost logs provide a common refinement interface for optimized implementations. Developers establish
> local recording and action-validity obligations; the framework reuses proofs for historical evidence,
> execution reorganization, and distributed composition. This reduces auxiliary state and global
> reasoning tailored to implementation structure, while exposing the semantic interfaces and
> environmental conditions that still need review.

The scope of “execution reorganization” must match the actual proofs. This note does not establish
uniform support for arbitrary asynchronous interleavings, crashes, or prophecy. The strongest case would
show a real optimization for which a direct proof needs several mutually dependent auxiliary mechanisms,
while the rules leave only a small set of local obligations and allow the rest of the proof to survive a
change in implementation strategy.

## 8. Evidence and revisions

The principal source entry points are listed below. Timely links are pinned to the reviewed revision;
the other links use paths in this branch.

- [Raft log definitions and refinement](../../../src/protocol/Raft/ghost_log.rs),
  [composition proof](../../../src/protocol/Raft/ghost_log_compose.rs).
- [raft-rs coupling](../../../src/ports/raftrs/coupling.rs),
  [output witnesses](../../../src/ports/raftrs/outputs.rs),
  [persistence-certificate chain](../../../src/ports/raftrs/certs.rs),
  [composition bridge](../../../src/ports/raftrs/compose_bridge.rs).
- [Timely local history](https://github.com/ZhangZihao270/ghost-log-refinement/blob/aec7996d564ee419903ae0edc7e5fd678836da5c/src/ports/timely/refine.rs),
  [environment and composition conditions](https://github.com/ZhangZihao270/ghost-log-refinement/blob/aec7996d564ee419903ae0edc7e5fd678836da5c/src/ports/timely/compose.rs),
  [representation and TimestampLaws](https://github.com/ZhangZihao270/ghost-log-refinement/blob/aec7996d564ee419903ae0edc7e5fd678836da5c/src/ports/timely/alpha.rs).
- [deposit_batch](../../../src/examples/deposit_batch/log.rs),
  [deposit_settle](../../../src/examples/deposit_settle/log.rs).

Use the following commits and repository paths to inspect evidence from other branches with
`git show <commit>:<path>`, without switching the current branch. These are the revisions reviewed for
this note, not a promise that the branches remain unchanged.

| Case / branch | Reviewed revision | Principal paths |
|---|---|---|
| `timely-1` at the time of review | `aec7996d` | Raft, raft-rs, Timely, and example paths listed above |
| `raft-rs` | `c9071e84` | `src/ports/raftrs/{coupling,outputs,certs}.rs` |
| `work/mako-raft-log-refinement` | `80dffcc3` | `src/ports/mako/core/src/coupling.rs` |
| `openraft` | `dc0c59a3` | `src/ports/openraft/coupling/{segment,gstate,view,sends}.rs` |
| `libp2p-kad-fixes` | `d9d6f91c` | `src/protocol/Kademlia/{ghost_log,compose}.rs`, `src/ports/kad/{behaviour,table_log}.rs` |
| `work/tikv-2pc` | `1834fcb7` | `src/ports/tikv/{ghost_log,certificate,framing,representation,certified,storage}.rs` |
| `smoltcp` | `85979fb9` | `src/protocol/Tcp/{ghost_log,compose}.rs`, `src/ports/smoltcp/socket/tcp.rs`, `docs/ghost-log/smoltcp/{roadmap,coupling}.md` |
| `origin/work/materialize-persist-log-refinement` | `6510537a` | `src/ports/materialize_persist/{apply,schema_machine,retry,frontier}.rs` |

These artifacts support feasibility within the project, not novelty relative to prior research. A paper
still needs to compare history, reduction, block refinement, and existing verification templates
individually, without presenting shared techniques as exclusive capabilities.

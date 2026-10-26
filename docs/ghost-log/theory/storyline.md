# Keeping the evidence of execution: a history interface for flexible implementations

*A working storyline for the paper, from discussions with the project lead on 2026-10-12 and 2026-10-13. It
grows out of the critique and assessment in [log-abstraction.md](log-abstraction.md) §9.*

## 1. The claim

We verify the protocol code of production distributed systems against abstract, TLA-style specifications,
and the verification finds real bugs. The systems are raft-rs, openraft, libp2p-kad, smoltcp and Timely. One
of the bugs, a stale read in raft-rs (Finding 9), we reproduced inside TiKV's own integration tests under
scripted message faults. Mako, a Rust rewrite of a trimmed Raft core, is a second implementation of the Raft
specification and shares its proof.

The method rests on one idea. Optimized implementations change both the execution structure of the
specification's actions and the state those actions leave behind. We keep the protocol-relevant effects in a
ghost log. The evidence the proof needs then has a representation of its own, independent of the
implementation's data layout and call boundaries. Reusable rules organize the effects into a legal
execution of the specification.

## 2. Refinement asks for an explanation

To show that an implementation refines a specification is to explain it. Every state the implementation
reaches, and everything it has shown to the outside, must be the result of a legal sequence of specification
actions.

When the code mirrors the specification, the explanation is local. IronFleet's interface between
implementation and host protocol takes this form: "each step in the implementation corresponds to exactly
one step of the host state machine" (SOSP 2015, §3.5). An abstraction function maps each implementation
state to a protocol state, and each implementation step is checked against one protocol step.

Optimizations take this locality away. The code's shape stops looking like the execution the specification
describes:
- **Batching** merges actions: one call completes several of them.
- **Interleaving** scatters actions: one action spreads over several calls, and other actions run while it is
  half done.
- **Compaction** deletes the physical representation of the past: entries are replaced by a snapshot.
- **Persistence and recovery** keep only part of the effects: after a crash, only what reached the disk
  survives.

The explanation now reaches across time, in two ways:
- **Regrouping recent effects.** Batching and interleaving are explained by regrouping and reordering what
  happened recently into whole actions.
- **Explaining the present by the past.** Compaction and recovery are explained by operations whose traces
  are gone from the current state.

## 3. The evidence must be kept somewhere

Whatever the proof method, it has to answer the same questions:
- Which effects make up which action?
- Which operations does the current snapshot stand for?
- Which outputs have a durable state behind them?
- Which earlier state does an answer reflect?

The answers span functions, states and even process instances, since a restart continues an execution that
began before the crash.

For the second kind of explanation the evidence cannot be recovered from the current state. Take a state
machine that sums its entries, and compact after two appends:
- one execution appends `[1, 2]`;
- another appends `[2, 1]`.

Both leave the same snapshot (sum 3, two entries), but the specification's logs differ. No abstraction
function over the implementation's current state can map both correctly, so every proof has to keep part of
the past.

Direct proofs keep that evidence too, each piece in a construct of its own:

| The question | A typical direct construct | On the history |
|---|---|---|
| Which acknowledgements are still owed | A set of owed messages | The `Persist` records with no matching `Ack` yet |
| Which entries are complete | A map onto the completed prefix | The completed prefix of the replayed state |
| What a snapshot stands for | A ghost list of compacted entries | The replay of the `Persist` records |
| What survives a crash | A map of durable state, plus crash and restart steps | The prefix of the history at the last durable point |
| Which state an answer reflects | A witness linking each output to its state | The position of the segment that gave the answer |

A direct abstraction function also re-derives the correspondence from the current implementation state at
every step. When the implementation changes how it represents its state, the mapping has to be redesigned.

## 4. The log as the evidence

The ghost log records each effect when it happens, rather than asking the proof to recover every
correspondence from an implementation state that keeps changing shape. The proof connects code to
specification in three linked stages:

| Stage | Contract | What it establishes |
|---|---|---|
| Records and code | `Couple`, `Valid` | State changes, sends and receives correspond to records, each enabled where it is recorded. The replay of the records may show half-completed states |
| Effect rules and action certificates | `Segment`, `Close`, `LogInv` | Which effects make up a legal action, and which swaps, completions or cancellations are legal; every closed segment of the log is one |
| Node and distributed composition | the composition theorem | Node histories that meet the certificate conditions and the causal condition form a legal protocol behavior |

The contracts are those of `contract-framework.md`. Their library is one module, `ghost_log_core`
(replay, boundaries, `log_inv`, the closing lemma, the entry theorem, the swap rules), of which raft-rs and
the framework's toy service are the two instances; a protocol supplies its state, its actions and two
obligations, that the initial state satisfies the initial predicate and that each labelled action is one
step of the specification.

The record interface accepts half-completed states. Reading them as complete actions is the job of the rules
and of the segment contracts. The causal condition, that every received message was sent by some node,
belongs to composition, not to a single node.

The work divides between the two sides:
- **Each implementation proves** that its records are faithful and obey local rules, supplies the adapters
  between its representation and the effects, and, for actions with complex guards such as Raft's, proves
  that each closed segment is a legal action.
- **The protocol side is proved once**: the effect rules, the theorem that every legal prefix of a history
  has a legal interpretation preserving what clients observe, and the composition of node certificates into
  a distributed behavior.

The code may compress, merge or discard information for the sake of execution; the proof keeps evidence in
the form suited to reasoning. What stays with each implementation is the adaptation of its representation;
the interpretation of effects and the composition of nodes have a place where they are reused.

## 5. A running example

The specification has two atomic actions. Clients observe the messages they receive and their order; the
network may delay any message.

```rust
Append(e)    { entries.push(e); network.add(Ack(entries.len())); }
Query(limit) { network.add(Reply(limit >= entries.len())); }
```

### 5.1 Regrouping recent effects: batching and writes in pieces

**Batching.** The first implementation persists entries in batches and acknowledges them later; a query may
run in between. One execution and its records:

```text
flush([10, 20]); reply(1); ack(1); ack(2)
Persist(10)  Persist(20)  Reply(1, false)  Ack(1)  Ack(2)
```

- **The direct proof** keeps a set `owed` of acknowledgements that are due but not yet sent. The abstract
  network is the real one plus `owed`. Then `flush` refines two `Append`s, `reply` refines a `Query`, and each
  `ack` is a stutter.
- **The history proof** has each function record its effects and keep one invariant: the records obey the
  local rules and replay to the current state. A shared theorem, `log_refines`, reads `Persist` as `Append`,
  `Reply` as `Query` and `Ack` as a stutter. It shows that the resulting sequence is legal and preserves the
  client's receive history at every prefix; an acknowledgement still pending is in flight in the
  specification's network, and never written into the records.

**Writes in pieces.** The second implementation stores each entry as a header and a payload, written by
separate calls, and lets the writes of different entries interleave:

```text
i = reserve(); j = reserve();
header(i);        // entry 1: header only
payload(j, 20);   // entry 2: payload only
header(j);        // entry 2 complete, entry 1 still half written: the completed prefix is empty
payload(i, 10);   // both complete: one write completes two Appends
```

- **The old direct mapping** reads every slot as an entry, so it shows a half-written slot as an entry with
  a default value. Filling it in later would change an entry that is already in the abstract state, and the
  specification only appends. The direct proof switches to a map onto the completed prefix and proves a new
  simulation.
- **The history proof** records the piece writes as they happen; its replay shows the half-written slots.
  An adapter lifts the piece writes to `Persist` records whenever the completed prefix grows: the last
  `payload(i, 10)` becomes `Persist(10), Persist(20)`. The adapter needs its own proof; above it, the effect
  rules and `log_refines` carry over unchanged.

The new direct mapping also covers the first implementation, so both routes serve both. The difference is
where the new work lands: the direct proof redesigns its mapping and every function's simulation step,
while the history proof adds an adapter beneath rules and a theorem that stay as they were.

### 5.2 Explaining the present by the past: compaction

Let the implementation compact acknowledged entries into a snapshot (their sum and their count).
- **The direct proof** must add a ghost list of the compacted entries, because the snapshot does not
  determine them (§3). That list is a history variable, kept for this one mechanism.
- **The history proof** already has it: replaying the `Persist` records gives the compacted entries.

raft-rs meets the same situation when it compacts its log into a snapshot. Its proof first kept a ghost history
of entries in the storage for that purpose (A10); since A14 H3 the log view reads the compacted positions from
the replay of the ghost log, and the storage models only what it holds.

### 5.3 Across a restart: persistence and recovery

Let an entry count as durable only once its batch is synced, with several batches in flight, and let a crash
lose whatever was not synced.
- **The direct proof** must remember what each batch contained and how far persistence has reached, and
  relate that to the acknowledgements already sent.
- **On the history**, the durable state is the prefix of the history at the last durable point, and a restart
  continues from it.

In raft-rs, the persistence certificates are exactly such prefixes (A11). A restart is explained as one
`LStepAside`, with no new specification action.

### 5.4 The mechanisms together

With batching, compaction and recovery together, a direct proof keeps several pieces of history: the owed
acknowledgements, the compacted entries, and the content and progress of the batches in flight. It also
needs invariants that tie them together:
- only durable, acknowledged entries are compacted;
- every acknowledgement sent names a durable entry;
- after a crash, the compaction point does not pass the durable point.

On one history, each of these is an order between positions of the same sequence. The comparison between the
two ways of keeping this evidence is the experiment planned in §8.

## 6. What carries over

The history interface lets each extension add its own adaptation and reuse the rest:

| Extension | New or adjusted | Carried over |
|---|---|---|
| Writes in pieces (§5.1) | Representation relation and an effect adapter | The effect rules and `log_refines` |
| raft-rs A7-5, multi-entry appends | Implementation-side path and segment proofs, including the ghost decomposition of an append | The composition module and its bridge, untouched |
| raft-rs A11, crash and restart | Persistence certificates, generic prefix lemmas, the coupling of the restart path | The composition module and its bridge, untouched |
| raft-rs A13, output guarantees | `theorem_read_output` and its helpers, a stronger trigger binding in `wf`, one new spec action and its cases in the step lemmas | The statements and top-level proofs of the composition theorems |

The statements of the two composition theorems, and their top-level proofs, changed once after they were
written: at A9-1, which threaded the initial configuration through them. Changes to the specification add
cases to the step lemmas beneath them; mechanisms added on the implementation side leave the module untouched.

Across implementations, Mako reuses the ghost-log and composition modules directly, on the same Raft
specification as raft-rs (one guard relaxed). Its own proof supplies `lemma_node_cert` for its core and calls
`theorem_compose_safety`, as raft-rs does; its log is written in ghost code, so it uses the library's
operations in proof form, where raft-rs records as it executes. Both are instances of the same contracts.

Where each implementation's cost lies, measured on raft-rs (`../raftrs/roadmap.md`, A14): of about 6,400
lines of implementation-side refinement proof, about 2,000 are templated, about 950 represent the
implementation's state, and about 2,500 reason about the code. A14 moved the templated part into a library
and a generator. Mako, the second implementation, shows the effect (`../mako/roadmap.md` §6): of its
2,570 lines of refinement proof, about 200 are templated (8%, against raft-rs's 29%), 320 represent its
state, and the rest reason about its code; it defines no ghost operation and no bookkeeping lemma of its
own. It pays 1.4 lines of proof per covered line, 0.8 of them refinement (raft-rs: 1.7 and 0.9).

## 7. Scope

- **Foundation and contribution.** The ghost log is a history variable in Abadi and Lamport's sense. The
  contribution is what is built on it: a representation of the evidence independent of the implementation,
  the recording and certificate discipline, and rules and composition proved once.
- **Explanations fixed by the future.** The construction covers explanations determined by what has
  happened. When the place of an action in the order must be decided after its effects were exposed, a
  partial-order history (Khyzha et al.) or the retroactive commit R7 of `log-abstraction.md` §8.11 would
  extend it.
- **Instance proofs.** The interface fixes what each implementation must prove; it does not make every
  instance proof small. Representations and the guards of complex actions remain substantial work.
- **Case-study scope.** Each case study states its verified code, its adapters and its feature scope. The
  libp2p-kad line verifies upstream's code with each finding as a gate row; its fixes branch verifies the
  repaired code with those rows removed.
- **Related work.**
  - **Kernels**: CertiKOS derives the state of shared objects by replaying a logical log.
  - **Concurrent data structures**: FCSL's histories, and Khyzha et al.'s partial-order histories.
  - **Distributed systems**: Grove gives replicated state an append-only ghost log of operations. IronFleet,
    the reference point, uses direct refinement; its I/O journal belongs to the trusted network model.

  A systematic search for history-based refinement of distributed implementations is still to be done.

## 8. Evidence and its status

| Evidence | Where | What it shows | Status |
|---|---|---|---|
| Batching: direct, ETH-style and history proofs of one implementation | `experiments/ghost-log/group-commit-comparison` | §5.1, first part; `log_refines` over every legal prefix. 47 verified, 0 errors | To be committed |
| Writes in pieces: two implementations of one specification | `experiments/ghost-log/group-commit-variants` | §5.1, second part: the old mapping fails (`whole_map_fails_on_partial_write`), the adapter is shared, `log_refines` is reused, the new direct mapping covers both (`mappings_agree_on_complete`). 84 verified, 0 errors | To be committed |
| Deferred replies and crashes | `experiments/ghost-log/deferred-query-comparison` | Both routes cover every legal finite history. The history route needs the same cross-mechanism relations as the direct proof; a cancellation rule plugs into the existing certificate framework. 109 verified, 0 errors | To be committed |
| Compaction needs history | — | §3 and §5.2: no abstraction function over the current state exists | To do: a Verus theorem, in the style of `src/examples/deposit/no_direct.rs` |
| The mechanisms together | — | §5.4: the pieces of history and the invariants between them, direct against history | To do |
| The composition module across raft-rs's history | Commits `197bd499` (A7-5), `e1f4df62` (A11), `d29618ac` (A4), `c887f3d0` (A9-1) | §6 | On main |
| raft-rs and Mako sharing the composition | `src/ports/raftrs/compose_bridge.rs`; branch `work/mako-raft-log-refinement` | §6 | In place |
| Mako as a second instance of the library, on the current specification; its templated share | branch `work/mako-raft-log-refinement`, `../mako/roadmap.md` §6, `scripts/locality/mako_measure.py` | §6: the templated part paid once (8% against 29%); the log the only ghost state of both implementations | Measured 2026-10-15 |
| The cost split of raft-rs's proof | `scripts/locality/` on branch `raft-rs` | §6 | Measured 2026-10-12 |
| Timely as the fourth instance of the library: its four history caches (views, segment ends, the frontiers told, the propagation trace) replaced by the log's replay, its marks and a witness | branch `timely-1`, `../timely/roadmap.md` §10, `scripts/locality/timely_measure.py` | §6: refinement 2.3 : 1 on a deeper refinement; the templated part 4% | Measured 2026-10-16 |
| Environment steps of a model (Timely's `RecvCap`, `Deliver`: performed by code outside the verified core) as marks in the log, written by trusted hooks at the boundary and scheduled by the library's `ComposeProtocolEnv`; the model's `init` guard discharged from the certificates instead of assumed | `src/protocol/ghost_log_compose.rs` (env section), `src/protocol/Timely/ghost_log_compose.rs`, `../timely/roadmap.md` §10.1 | §4: what a hook is trusted for is one `eadmits` per mark kind, stated once | Verified 2026-10-16 |
| Outputs bound to the log in all three implementations: what the shell sends is a recorded `Send` (raft-rs `wire_ok`; Mako `sends_recorded` over `step`'s reply; kad `queue_ok_seq` in `inv`, `poll_k3`) | `4926d80a`, `aca96353`; `../mako/host-contract.md` §0/§2, `../libp2p/coupling.md` §3.1 | §4, §7 | On main 2026-10-15/16 |
| IronFleet's one-step interface and its crash limitation | IronFleet, SOSP 2015, §3.5 and §8 | §2 | Checked against the paper |

## 9. Next steps

1. **The compaction theorem and the combined example**: compaction, batches in flight and crashes, with both
   proofs. Count the pieces of history and the invariants between them on each side.
2. ~~**A14's library** and its use by Mako, to show the templated part paid once.~~ Done 2026-10-15 (§8).
3. **Commit the experiments** and complete the related-work search.

## References

- Abadi, Lamport. The existence of refinement mappings. TCS 1991.
- Hawblitzel et al. IronFleet: proving practical distributed systems correct. SOSP 2015.
- Gu et al. Building certified concurrent OS kernels. CACM 2019 (CertiKOS).
- Sergey, Nanevski, Banerjee. Specifying and verifying concurrent algorithms with histories and
  subjectivity. ESOP 2015.
- Khyzha, Dodds, Gotsman, Parkinson. Proving linearizability using partial orders. ESOP 2017.
- Sharma et al. Grove: a separation-logic library for verifying distributed systems. SOSP 2023.

# A common history interface for flexible implementations

*A working storyline for the paper, recorded 2026-10-12 from a discussion with the project lead. It grows
out of the critique and assessment in [log-abstraction.md](log-abstraction.md) §9.*

## 1. The claim

We verify protocol logic from production distributed systems against abstract, TLA-style specifications.
Our case studies cover raft-rs, openraft, libp2p-kad, smoltcp and Timely, and the verification finds real
bugs. One of them, a stale-read scenario in raft-rs (Finding 9), we reproduced inside TiKV's own
integration tests under scripted fault conditions. Mako, a Rust rewrite of a trimmed Raft core, provides
a second implementation for the shared composition proof.

Implementations connect to the specification through a common record of effects and a certificate
interface. Each implementation takes on explicit recording and certificate obligations. When an
implementation changes, the developer updates the affected recording, representation and action-legality
proofs. New effects may need new rules or adapters; once their certificates meet the existing interface,
the distributed composition proof carries over unchanged.

## 2. The problem

Start from the simple case, where implementation steps line up with protocol actions. IronFleet's
interface between implementation and host protocol takes this form: "each step in the implementation
corresponds to exactly one step of the host state machine" (SOSP 2015, §3.5). Each implementation step is
then checked against one protocol step through an abstraction function.

Optimized implementations break this alignment in different ways:

- one call performs several actions;
- one action spreads over several calls;
- other actions run while an action is half done.

Each kind of break requires a different correspondence between implementation and specification. It is
usually expressed as auxiliary state, a mapping, or a witness drawn from the history. Different patterns
thus bring different proof needs, and this is the motivation for a common interface.

## 3. A running example

The specification has two atomic actions:

```rust
Append(e)    { entries.push(e); network.add(Ack(entries.len())); }
Query(limit) { network.add(Reply(limit >= entries.len())); }
```

Clients observe the messages they receive and their order; the network may delay any message.

**Batching.** The implementation persists a batch in one call and acknowledges later. To compare complete
and partial writes, use the same storage layout for both versions: each entry occupies a slot containing
a header and a payload. The first version fills every slot it allocates before `flush` returns:

```rust
fn flush(&mut self, es: &Vec<u64>)  // append es to the store; no acknowledgement yet
fn reply(&mut self, limit: usize)   // send Reply(limit >= stored entries)
fn ack(&mut self, i: usize)         // send Ack(i)
```

One execution, summarizing each complete slot write as a `Persist` record:

```text
flush([10, 20]); reply(1); ack(1); ack(2)
Persist(10)  Persist(20)  Reply(1, false)  Ack(1)  Ack(2)
```

A direct proof handles this with a set `owed` of acknowledgements that are due but not yet sent. The
abstract entries are `decode(slots)`, and the abstract network is the real one plus `owed`. With that
mapping:

- `flush` refines two `Append`s;
- `reply` refines a `Query`;
- each `ack` is a stutter.

The log proof uses its effect rules to assemble the records into action segments:

```text
[Persist(10), Ack(1)]  [Persist(20), Ack(2)]  [Reply(1, false)]
     Append(10)            Append(20)            Query(1)
```

The shared theorem `log_refines` constructs a legal specification execution that preserves the client's
receive history. It covers every legal prefix, including prefixes with pending acknowledgements; any
missing acknowledgement is supplied only in the abstract witness.

**Writes in pieces.** The second implementation exposes the same header and payload writes as separate
calls and allows them to interleave:

```text
i = reserve(); j = reserve();
header(i);        // entry 1: header only
payload(j, 20);   // entry 2: payload only
header(j);        // entry 2 complete, entry 1 still half written: the completed prefix is empty
payload(i, 10);   // both complete: one write completes two Appends
```

The old direct mapping decodes every slot, so it no longer fits. Filling a half-written slot would change
an entry already in the abstract state, and the specification only appends. The direct proof therefore
maps the store onto its completed prefix and proves a new simulation.

The history proof records the partial writes directly; its replay includes the half-written slots. A
shared adapter lifts these records to `Persist` records whenever the completed prefix grows. In this
execution:

```text
reserve / header / payload records before the last write  ->  no Persist yet
the final payload(i, 10) record                          ->  Persist(10), Persist(20)
```

The adapter needs its own proof and serves both versions. Its output meets the original effect rules,
so the `Persist`/`Ack` proof and `log_refines` carry over unchanged. Both versions allow `reply` before
acknowledgements, but require all allocated slots to be complete when it runs.

The new direct mapping also covers the first implementation, so both routes can serve both
implementations. What differs is how the new work is organized and what carries over untouched.

**Other proof needs.** The example shows two patterns; crashes and reads bring two more:

| Pattern | Typical direct construction | On the history |
|---|---|---|
| Deferred output | A set of owed messages | The `Persist` records with no matching `Ack` yet |
| Half-written state | A map onto the completed prefix | The completed prefix of the replayed state |
| Crash | A map of durable state, plus crash and restart steps | The prefix of the history at the last durable point |
| Answers from an earlier state | A witness linking each answer to the state it reflects | The position of the segment that gave the answer |

These proof needs all concern effects that have already happened and what justifies them. A common history
of effects lets us derive them from one record.

## 4. How the history becomes the basis of the proof

The proof connects code to specification in three linked stages:

| Stage | What it establishes |
|---|---|
| Records and code | State changes, sends and receives correspond to records. The replay of the records may show half-completed states |
| Effect rules and action certificates | Which effects make up a legal action, and which swaps, completions or cancellations are legal |
| Node and distributed composition | Node histories that meet the certificate conditions and the causal condition form a legal protocol behavior |

The record interface accepts half-completed states. Reading them as complete actions is the job of the
rules and of the segment contracts.

The causal condition is part of composition: every received message was sent by some node. It is not
something a single node proves alone.

What is reused depends on what is shared:

- implementations that share effect semantics share the effect rules;
- a new representation may need a new adapter, as the pieces example did;
- for actions with complex guards, such as Raft's, the guards and the legality of each segment are proved
  by the implementation. raft-rs does this with per-path lemmas in its coupling layer.

## 5. What the history interface lets us reuse

**Derived facts from one record.** Completed entries and acknowledgements still owed are functions of the
same history. In the pieces example, completing entry 2 while entry 1 is incomplete leaves the completed
prefix empty, so it gives no basis for `Ack(2)`. Filling entry 1 advances the prefix through both entries;
the adapter produces two `Persist` records, and the existing rules justify both acknowledgements. This
lets implementations derive these facts without maintaining separate ghost copies and their consistency
invariants. The representation and effect rules still need to be proved.

**Relational reasoning reused through verified rules.** A read index may be handed to the host after the
request was processed, so the proof must connect the output to its earlier justification. In raft-rs,
`ready()` guarantees that each returned `ReadState` has a witness segment in the Ready's certificate log.
Once the composed schedule has executed that segment, `theorem_read_output` establishes a ready read
in the distributed protocol with the same context and index. The index is at least the commit bound
recorded for the request. The output proof reuses the composition theorem and the protocol's read
invariants. The host must still apply through that index before serving the read.

**What each extension added, and what it kept:**

| Extension | New or adjusted | Carried over |
|---|---|---|
| Writes in pieces (the example) | Representation relation and an effect adapter | The original `log_refines` |
| raft-rs A7-5, multi-entry appends (batching) | Implementation-side path and segment proofs, including the ghost decomposition of an append | The composition module and the bridge, untouched |
| raft-rs A11, crash and restart | Persistence certificates, generic prefix lemmas, the coupling of the restart path | The composition module and the bridge, untouched |
| raft-rs A13, output guarantees | `theorem_read_output` and its helpers; stronger trigger binding in `wf`; the new action `LTakeReadAnswer` and its cases in the action-dispatch lemmas | The original composition theorems, including their statements and proof bodies |

For A7-5 batching and A11 crash/restart, both the composition module and its implementation bridge remained
unchanged. Across the inspected raft-rs history, the two original composition theorems were introduced at
A4; their statements changed only at A9-1, which added the initial configuration parameter. This is
stability of the theorem statements and proof bodies: their certificate predicates and supporting lemmas
have evolved as guarantees were extended, as A13 illustrates.

**Across implementations.** Mako uses a frozen version of this repository's Raft specification at
`d7e04ed7`, with the S1 patch relaxing one guard. That patch leaves the ghost-log and composition modules
unchanged. Mako's own proof supplies `lemma_node_cert` for its core and calls `theorem_compose_safety`,
using the same certificate interface as raft-rs.

## 6. Scope

- **Implementation scope.** Each case study identifies the verified production logic, verification
  adapters, feature scope and any fixes. In particular, the Kad fixes branch verifies repaired code.
  Mako's trimmed Rust rewrite is reported separately from the production ports.
- **Foundation.** The history variable, in Abadi and Lamport's sense, is the common foundation. The
  contribution is the recording, certificate and composition discipline built on it, applied to
  implementations whose structure was not designed for verification.
- **Order fixed after the fact.** The current construction does not cover cases where the abstract order
  of actions must be fixed after their effects have been exposed. A partial-order history in the style of
  Khyzha et al., or the retroactive commit R7 of `log-abstraction.md` §8.11, are possible extensions that
  remain to be developed and verified here.
- **Instance proofs.** A fixed interface does not make every instance proof simple. Representation
  relations and the guards of complex actions remain real work in each implementation; raft-rs's
  measurements are in `../raftrs/roadmap.md`, A14.
- **Related work.** History-based refinement appears in kernels: CertiKOS replays a logical log to obtain
  the state of shared objects. It also appears in proofs of concurrent data structures: FCSL histories, and
  Khyzha et al.'s partial-order histories. IronFleet, the reference point for distributed systems, uses
  direct refinement: its I/O journal is part of the trusted network model, and the abstract state is
  computed from the host state. A systematic search for history-based refinement of distributed
  implementations is still to be done.

## 7. Evidence and its status

| Evidence | Where | What it shows | Status |
|---|---|---|---|
| One group-commit implementation, three proofs (direct, ETH-style, history) | `experiments/ghost-log/group-commit-comparison` | Deferred output; `log_refines` over every legal prefix, with an open segment's acknowledgement supplied only in the abstract witness. 47 verified, 0 errors | Untracked in the main checkout; to be committed |
| Two implementations of one specification | `experiments/ghost-log/group-commit-variants` | Writes in pieces; the old mapping fails, as shown by a verified theorem (`whole_map_fails_on_partial_write`); the adapter is shared and `log_refines` is reused; the new direct mapping covers both implementations (`mappings_agree_on_complete`). 84 verified, 0 errors | Same |
| Deferred replies and crashes | `experiments/ghost-log/deferred-query-comparison` | Both routes cover every legal finite history, including crashes and flushes with unknown outcome. The history route needs the same cross-mechanism relations as the direct proof. A new cancellation rule plugs into the existing certificate framework unchanged. 109 verified, 0 errors | Same |
| The composition module across raft-rs's history | A7-5: `197bd499^..9c19ee69`; A11: `e1f4df62^..54650ebb`; A4: `d29618ac`; A9-1: `c887f3d0` | A7-5 and A11 leave the composition module and bridge unchanged. The two original theorem statements were introduced at A4 and changed only at A9-1; supporting predicates and lemmas evolved separately | On main |
| raft-rs and Mako sharing the composition proof | `src/ports/raftrs/compose_bridge.rs`; branch `work/mako-raft-log-refinement`, `src/ports/mako/core/src/coupling.rs` | Mako directly reuses the certificate and composition modules from its frozen Raft specification; S1 does not change those modules | In place |
| A paired direct proof for a real Raft implementation | — | — | Not built; the paired proofs exist for the micro-experiments above |
| IronFleet's one-step interface and its crash-recovery limitation | IronFleet, SOSP 2015, §3.5 and §8 | The reference point of §2 | Checked against the paper |

## 8. Next steps

1. **Prepare the paper presentation** of §3, using short code and proof excerpts from the experiments.
2. **Finish the evidence audit.** Attach source references and commit ranges to the new rules, instance
   obligations and unchanged theorems in §5, and reconcile each case study's implementation scope.
3. **Commit the three experiments** and complete the related-work search.

## References

- Abadi, Lamport. The existence of refinement mappings. TCS 1991.
- Hawblitzel et al. IronFleet: proving practical distributed systems correct. SOSP 2015.
- Gu et al. Building certified concurrent OS kernels. CACM 2019 (CertiKOS).
- Sergey, Nanevski, Banerjee. Specifying and verifying concurrent algorithms with histories and
  subjectivity. ESOP 2015.
- Khyzha, Dodds, Gotsman, Parkinson. Proving linearizability using partial orders. ESOP 2017.

# Verifying an Existing Rust System with Ghost Logs

This guide walks through applying ghost-log refinement to an existing Rust system. It is intended for
developers doing the verification themselves or directing an AI agent. The goal is to preserve the
implementation and build a proof that a verifier can check and a developer can audit.

The proof has two parts: **show that the log faithfully explains the implementation's state and effects,
then show that its closed segments form a valid spec execution.** Connect that execution to actual I/O,
host behavior, and the system properties you want to establish.

The steps below use the shared library and case studies in this repository. The
[contract framework](theory/contract-framework.md) explains the design; the code defines the interfaces
available today. In particular, `Exchange`, `Segment`, and `Close` are names for proof responsibilities
in the design, not necessarily functions you can import under those names.

## 1. Define the verification target

Choose a component with a clear boundary: a Raft protocol core, a DHT's lookup and routing logic, or a
dataflow system's progress tracker. Identify what belongs to the verified component and what remains
the responsibility of the host, storage, and network.

Create `docs/ghost-log/<case>/README.md` and record the following.

| Item | What to record |
|---|---|
| Implementation | Upstream repository, pinned commit, source files, and entry points |
| Goal | The spec and safety properties to establish; whether the work also covers panic freedom, recovery, or other properties |
| Observations | Requests, return values, network messages, application events, and durability guarantees covered by the claim |
| Scope | Configurations, features, error paths, concurrency model, allowed failure points, and exclusions |
| Environment | Contracts for the network, disk, clocks, codecs, dependencies, and host call sequences |
| Versions | This repository's commit, spec revision, Verus version, and matching Rust toolchain |

Express scope restrictions as an explicit gate—a predicate describing supported configurations and
executions—or as entry-point contracts. State who establishes each condition. A runtime check can reject
unsupported input; a ghost precondition must be proved by the caller or declared as an environmental
assumption. A failing proof is not a reason to declare a branch unreachable.

The production case studies organize proofs around nodes or objects. Safe Rust's memory guarantees do
not establish protocol correctness. Shared-memory concurrency also needs contracts for locks or atomics,
access permissions, and invariant preservation. The [contract framework's concurrency sections](theory/contract-framework.md)
and [contract experiments](../../experiments/ghost-log/contract-example/README.md) provide small examples;
they do not establish support for arbitrary safe Rust programs. Liveness likewise needs its own
specification and proof.

Before moving on, you should be able to state the claim in one sentence: **which entry points, at which
revision, satisfy which properties, under which assumptions?** See the
[raft-rs gate](raftrs/gate.md) and [Mako host contract](mako/host-contract.md) for concrete examples.

## 2. Run a small example, then follow a full case study

Start with [ghost_log_toy](../../src/examples/ghost_log_toy/mod.rs). It uses the shared core directly and
covers appends, batching, compaction, durable images, and recovery. Read it in this order:

1. [model.rs](../../src/examples/ghost_log_toy/model.rs): spec states and actions, and the `ToyP: LogProtocol` instance.
2. [image.rs](../../src/examples/ghost_log_toy/image.rs): how the concrete representation relates to the full logical sequence.
3. [server.rs](../../src/examples/ghost_log_toy/server.rs): `couple`, `inv`, recording operations, segment closure, and `certificate`.
4. [path.rs](../../src/examples/ghost_log_toy/path.rs): a verified execution that connects the operations.

Run the following from the repository root, using your installed Verus binary and its matching Rust
toolchain:

```bash
VERUS_BIN=/absolute/path/to/verus
"$VERUS_BIN" --version
"$VERUS_BIN" --crate-type=lib --num-threads 4 src/lib.rs \
  --verify-only-module examples::ghost_log_toy::model \
  --verify-only-module examples::ghost_log_toy::image \
  --verify-only-module examples::ghost_log_toy::server \
  --verify-only-module examples::ghost_log_toy::path
```

This checks the four example modules against their dependencies' contracts. The shared library must
also be checked in a full verification run. Report this as a targeted run, not a repository-wide result.
Record the toolchain you use: the CI pin and the versions used by individual experiments may differ.

When this guide was first written, the command above was run against code revision `0ac93edb`, using
Verus `0.2026.10.12.4bfc2b4` and Rust toolchain `1.98.1`. It completed with **32 verified, 0 errors** and
exit code 0. This is a reproduction record for that revision.

The toy uses explicit in-memory models of disk and network. It records the spec's acknowledgment when
an append becomes logically complete and transmits it later. For proofs that reorder interleaved
effects, continue with the [batching experiment and its rules](../../experiments/ghost-log/contract-example/README.md).
That experiment has its own framework implementation; its API differs from the shared core.

Use **raft-rs as the main engineering reference**. Read its [port audit](raftrs/port-audit.md), then the
[surface definitions](../../src/ports/raftrs/surface/mod.rs). Follow `Raft::coupled` → `inv_mid` / `inv` →
`lemma_node_cert` through [coupling.rs](../../src/ports/raftrs/coupling.rs) and
[compose_bridge.rs](../../src/ports/raftrs/compose_bridge.rs) to see how the implementation invariant yields
a node certificate.

## 3. Choose the spec and identify what you can reuse

First determine whether you are verifying another implementation of an existing protocol or introducing
a new protocol. That determines the work you need to supply.

| Layer | Another implementation of the same protocol | A new protocol |
|---|---|---|
| Protocol spec and safety proof | Reuse if the revision and modeling assumptions agree | Adopt an existing spec, or define and verify one |
| Protocol-specific log instance | Reuse if event semantics and action interfaces agree | Implement `LogProtocol` and the local, certificate, and composition interfaces you need |
| Shared log library | Reuse replay, boundaries, closure, bindings, and composition lemmas | Reuse the same library |
| Implementation proof | Supply views, coupling, I/O bindings, and code-path proofs | Supply the same kinds of implementation-specific evidence |

The spec should describe the protocol's allowed behavior independently of the code's structure. Avoid
turning each Rust function into a spec action just to align their boundaries. Likewise, do not weaken an
action's guard merely because a code path is difficult to prove.

If the source spec is written in TLA+, document how its state, initial predicate, and actions correspond
to the Verus spec. Preserve guards, updates, and frame conditions—the fields an action leaves unchanged.
Distinguish the evidence for this translation from the evidence for safety: say what is proved, what is
generated, and what has been checked manually. A proof against the Verus model does not by itself establish
that it matches the original TLA+ file. See the [Raft spec and action mapping](spec/raft-spec.md).

When a spec change is necessary, **report the proposed change and its rationale before making it**, and
keep a reviewable record:

- What behavior does the current spec exclude? Point to the code or an execution that exhibits it.
- Is this an implementation bug, a modeling limitation, or a mismatch in the chosen verification scope?
- Does the change admit more behavior, restrict behavior, or change the observations? Do the claimed properties still hold?
- Which safety proofs, protocol instances, and ports need to be rechecked?

Keep this in `spec-changes.md` and include it in the final report. Results for a revised spec must not be
presented as results for the original target. Nor should two spec revisions be assumed equivalent. The
[OpenRaft spec history](spec/openraft-spec.md) provides an example of documenting these changes.

For a new protocol, start with [LogProtocol](../../src/protocol/ghost_log_core.rs). Supply the types for
states, fields, values, labels, messages, marks, and constants, along with
`init/apply/enabled/action_holds/init_ok/next`. Prove that the initial state is valid and that
`action_holds` implies the spec's `next` relation. Local `enabled` conditions do not replace the proof of
a complete action.

Finish this step with a pinned spec, a list of target properties, and a plan distinguishing direct reuse,
new interface instances, and new proofs.

## 4. Port the code without changing its behavior

Keep porting changes separate from proof instrumentation so that reviewers can inspect both:

```text
Pinned upstream source
    │ diff-1: adaptations required by Verus
    ▼
Rust code accepted by Verus
    │ diff-2: ghost instrumentation and proofs
    ▼
Code with a refinement proof
```

Preserve the module structure, function boundaries, call graph, control flow, update order, and error
handling. Do not merge functions to make segments easier to close, or serialize an interleaved
implementation to simplify the proof.

Some language features and dependencies need adaptation. For each transformation, record its reason,
locations, and semantic justification in `port-audit.md`. Replacing an iterator with a loop, for example,
requires preserving iteration order, early exits, and error propagation. Replacing a collection or codec
requires accounting for its operations, duplicate handling, and encoding semantics. Performance is a
separate question and needs separate evidence.

Prefer `vstd` and existing verified data structures and lemmas. If a shim is necessary, give it only the
guarantees the underlying component actually provides, and distinguish verified implementations from
trusted ones. Marking core protocol logic `external_body` leaves that logic unverified.

Work through ordinary code obligations as well: bounds checks, overflow, `unwrap`, panics, and data-structure
invariants. These proofs can support refinement and vice versa, but they establish different properties.
If panic freedom holds only within a gate, retain that qualification in the claim.

Apply the following rules throughout the port:

- Track compatibility adaptations and bug fixes separately. If you fix the original code, report the original failure and the proof of the fixed version separately.
- Ghost instrumentation must preserve runtime branches, return values, sends, and persistence timing.
- Make unsupported features explicit in the scope and contracts; do not silently delete them.
- Update generated files through their generators. In particular, never hand-edit `src/generated/`: change `transpiler/src/` and regenerate. Follow the generator instructions in other generated files as well.

The [raft-rs port audit](raftrs/port-audit.md) keeps separate ledgers for these two diffs. Its
[diff-2 lint](../../scripts/port_diff2_lint.py) helps detect unregistered edits, but uses syntactic rules
and supports only specific cases. A new port needs its own baseline and configuration. Neither the lint
nor differential testing alone proves semantic equivalence with upstream.

## 5. Define how the log represents implementation state

List the protocol-relevant fields, inputs and outputs, operating modes, and opaque components. Then define
one main relation:

```text
Couple(c, H)
```

This says that implementation state `c` correctly represents the state described by log `H`. Relevant
operations maintain this relation together; its definition can be factored into smaller predicates.
For a direct representation, its core may simply be:

```text
view(c) == replay(H)
```

Compaction, recovery, and more elaborate data structures need a richer relation. If the code stores a
snapshot summary and a suffix, the log can supply the full logical sequence. Prove that the summary
represents the corresponding prefix and that the suffix matches the remaining entries. There is no need
to reconstruct the discarded history from the summary.

Write a field-mapping table. Explain where each spec field comes from, which implementation fields are
omitted, and why the abstraction still supports the target properties. A view must not hide incorrect
behavior by omitting relevant information. Messages and application outputs need mappings too.

The framework's invariant has the following shape:

```text
Inv(c,H) = Couple(c,H)
         ∧ Valid(H)
         ∧ LogInv(H)
         ∧ I(H)
```

`Valid` captures local conditions on effects, `LogInv` establishes the validity of closed segments, and
`I` carries additional relationships within the history. A concrete invariant may also include conditions
on data structures, scope, queues, and certificates. For each clause, identify what it means, which
operation establishes it, which operations preserve it, and which proofs use it.

Use the log as the source of historical evidence. Additional history snapshots, tickets, or permission
tokens should be tied to that history rather than independently tracking protocol progress. At the same
time, keep implementation-specific representation facts in the implementation's coupling relation; they
do not need to become part of the generic library.

Compare the toy's [Server::couple](../../src/examples/ghost_log_toy/server.rs) with raft-rs's
[coupled](../../src/ports/raftrs/surface/couple.rs), [state and message views](../../src/ports/raftrs/surface/views.rs),
and [mapping tables](raftrs/views.md). Once every relevant field and boundary effect has an interpretation,
prove that construction establishes the initial state and `Inv`.

## 6. Instrument code paths and preserve the invariant

Start with one real entry point and follow its call chain, adding records and proofs as you go. For a
step with exclusive access to the relevant state, use a contract with the following shape. This is
pseudocode; the concrete names and parameters belong to the implementation.

```text
requires
    Inv(c,H)
    Pre(input,c,H)
ensures
    Inv(c',H')
    H' = H ++ Δ
    Effect(input,result,c,c',H,Δ)
```

`Effect` connects the actual input, result, and state changes to the appended records: which request was
consumed, what changed, and which message entered a queue. Merely finding a log that explains the final
state is insufficient. Code that receives 10 but writes and records 20 might preserve a state invariant
while failing to implement the request.

Treat the log as append-only by default. [GLog::retract_opener](../../src/protocol/ghost_log_handle.rs) has a
narrow exception: it may retract an opener that is the log's last record (no subsequent state writes or sends). This does not permit discarding certified segments, actual effects, or outputs.

The shared core's `Entry<P>` contains `Recv/Tick/Set/Send/Close/Mark`. **Replay applies only `Set` records.**
Action conditions, log-shape constraints, and I/O bindings give `Send/Recv` their meaning. The equality
`replay(H)==view(c)` alone says nothing about whether all actual I/O is represented correctly.

You may record individual effects as they occur or append a group at an appropriate boundary. Either
way, prove the correspondence and account for effects exposed before that boundary. Mako constructs
whole segments at the end of a call; Kad has a dedicated proof for deferred routing-table maintenance.
Both approaches require specific justification for recording effects later.

An action may span two functions: the first can leave an open tail for the second to finish and close.
A single function may also close several segments. Helpers can use narrower contracts, with the caller
restoring the full invariant at the appropriate boundary. Neither every assignment nor every function
boundary needs to coincide with a complete spec action.

Loops need progress invariants—for example, that the effects of the first `i` elements have been recorded
and the remaining suffix is unprocessed. Establish the records' contents, order, and frame conditions.
Account for effects on error, retry, and cancellation paths as well as successful ones.

For concurrent code, place the relevant obligations at permission handoffs. Other threads may append
while a function runs, so the exclusive-access formula `H'=H++Δ` need not describe the entire call. Prove
the contracts for each synchronized append and for each thread's access separately.

For your first proof, follow the toy's `persist(value)` from start to finish, then build the corresponding
chain for one of your own entry points:

| Part of the proof | What the toy does |
|---|---|
| Concrete update | `disk.push` and `ram.push` use `Image::push` to establish that both images represent the sequence extended by `value` |
| Recording | Two calls to `record_set` update the logical entries and the spec's acknowledgment set |
| Action validity | Establish the guard and full state relation for `Label::Append(value)`, then call `record_close` |
| Output binding | A later `ack(index)` requires proof that the acknowledgment is in the logical send set, then transmits and records it |
| Local theorem | `certificate` derives a valid spec execution from the closed log; `path::example` also checks the concrete delivery results |

Successful disk writes and deferred network transmission are choices in the toy's model. Substitute the
contracts of your actual components. Complete this chain for one entry point before expanding to other
branches, operations, and optimizations; this exposes missing action or output connections early.

At this stage, the records must account for the operation's effects and preserve the invariant. The log
may still have an open tail.

## 7. Prove segments valid and reuse the closure rules

To close a segment, identify its spec action and establish the guard, parameters, state updates, sends,
and unchanged fields. The shared core expresses this obligation as `action_holds` and extends `log_inv`
through `lemma_log_inv_push_close`. Each core `Close(label)` certifies one action. The design's more general
interface for closing several actions at once needs a concrete decomposition or an existing bridge.

Use the library for replay, prefix preservation, and composition rather than reimplementing their
inductive proofs.

| Need | Shared library to consult |
|---|---|
| Appending, replay, boundaries, closure, and the local execution theorem | [ghost_log_core](../../src/protocol/ghost_log_core.rs) |
| Openers, labels, destinations, and whole-segment construction | [ghost_log_local](../../src/protocol/ghost_log_local.rs) |
| Ghost operations called from executable code | [ghost_log_handle](../../src/protocol/ghost_log_handle.rs) (the log's handle, `GLog`); permissions in [ghost_log_node](../../src/protocol/ghost_log_node.rs) |
| Binding queued messages, application outputs, and batch messages to records | [ghost_log_bind](../../src/protocol/ghost_log_bind.rs), [ghost_log_wire](../../src/protocol/ghost_log_wire.rs), [ghost_log_outputs](../../src/protocol/ghost_log_outputs.rs) |
| Persistence certificates and their preservation as the log grows | [ghost_log_certs](../../src/protocol/ghost_log_certs.rs) |
| Typed event exchange | [ExchangeWith / lemma_exchange in ghost_log_core](../../src/protocol/ghost_log_core.rs) |
| Segment exchange and deferred recording | [ghost_log_defer](../../src/protocol/ghost_log_defer.rs) |
| Tickets for unfinished actions and a bridge to a serial explanation | [ghost_log_tickets](../../src/protocol/ghost_log_tickets.rs), [ghost_log_tickets_bridge](../../src/protocol/ghost_log_tickets_bridge.rs) |
| Composing node certificates under a causal schedule | [ghost_log_compose](../../src/protocol/ghost_log_compose.rs) |
| Building that schedule from a run: per-call and per-packet contracts instead of schedule premises | [ghost_log_run](../../src/protocol/ghost_log_run.rs) |

The library supplies common contracts; each instance establishes their premises for its protocol and
execution. Templates do not eliminate the reasoning about what an action means. When something is
missing, decide whether it is a protocol-specific rule or a reusable lemma. Put the former in the
protocol instance. For the latter, define a general contract, extend the shared library, and reverify
affected callers.

Three common implementation patterns illustrate this division of work:

| Pattern | Main proof work | References |
|---|---|---|
| Batching or interleaved action effects | Interpret each batch component; prove any required commutation conditions, then certify the resulting segments | [raft-rs batch mapping and BR1/BR2](raftrs/coupling.md); [contract experiment](../../experiments/ghost-log/contract-example/README.md) |
| Snapshot / compaction | Show that the new representation still denotes the full logical state; a representation change may leave the spec state unchanged | [Toy Image](../../src/examples/ghost_log_toy/image.rs); [raft-rs log_view_over](../../src/ports/raftrs/raft_log.rs) |
| Crash / recovery | Tie storage to certified history and use that history to explain the loaded and recovered state; prove a spec action if recovery changes spec state | [Toy crash/load/restore](../../src/examples/ghost_log_toy/server.rs); [raft-rs certificates](../../src/ports/raftrs/certs.rs) and [new_from_store](../../src/ports/raftrs/raw_node.rs) |

A `Mark` changes no replay state and certifies no spec action. Recording a representation change or host
event as a mark still requires the relevant coupling, I/O, or environment proof. It cannot hide a state
change or observation that the spec needs to explain.

Whether exchange is needed depends on the chosen interpretation of effects. Writes to different fields
are not necessarily independent: they may affect guards, values read, or observation order. Kad's
[defer instance](../../src/protocol/Kademlia/defer.rs) shows how to prove that maintenance segments commute
with particular protocol segments.

Exchange changes the proof's interpretation order. The original execution, actual observations, and
certified prefix remain subject to their contracts. An open tail neither authorizes arbitrary output
nor guarantees that the work can eventually be closed.

## 8. Connect the proof to I/O, persistence, and system properties

`LogInv` gives the closed log a valid spec interpretation. The final claim also needs a connection to the
program's actual behavior. Work backward from the final theorem's premises and check where each one
comes from.

**Inputs and outputs.** Bind the consumed request to the segment's input. Bind outgoing messages and
application results to records with the right contents, destination, and identity. Preserve that relation
as outputs move through queues, wait, and are removed, all the way to the declared output boundary. If
an unverified host performs physical transmission, state its obligation explicitly.

The required relation depends on the observation model. Some network models allow logical sends that are
never delivered, or several logical messages representing one batch. This does not justify treating all
outputs as sets or ignoring order and multiplicity. Explain every decomposition, filter, and unmodeled
output. A relevant output must not escape its binding obligation through `need=None`.

**Delayed sends and open tails.** A recorded send still needs a valid action interpretation. When the
output becomes visible, either certified history already covers it or an additional proof must explain it
under the observation model. A promise to check it at a later `Close` does not establish that the current
observation is valid. Whether the send function needs a separate proof depends on what earlier contracts
have established and carried forward.

**Persistence and recovery.** Bind persistence certificates to the data actually submitted to storage,
the completion result, and the corresponding log prefix. Prove that recovery reads data from storage
satisfying that contract; choosing an arbitrary valid spec state is not enough. The ghost log does not exist
at runtime and cannot recover lost data for the program. Its role is to retain proof evidence. If partial
writes, failed writes, or crashes during recovery are allowed, include them in the storage model and
function contracts.

**Distributed composition.** The local `theorem_log_refines` produces a spec execution for a closed log.
The shared `theorem_compose` additionally requires node certificates, a valid schedule, and message
causality over the whole schedule. A theorem conditional on `causal` does not itself prove that the
running system satisfies that condition, so do not leave those two as premises: instantiate `RunProtocol`
and use `theorem_run` ([ghost_log_run](../../src/protocol/ghost_log_run.rs)), whose premises are about one
call or one packet (C1: a node runs one segment at a time; C2: every consumed packet was emitted to the
node by a closed segment that began earlier; a node-local scope). State how your code meets C2 (the
segment that records a sent packet is closed by the end of the call that sends it) and which parts remain
network or host assumptions. A network that consumes its messages (FIFO queues, pools) needs its own
argument over the stamps' schedule (`stamp_sched`), as Timely's `run.rs` gives for its progress queues.
The [contract framework §5.4](theory/contract-framework.md) lists how each case meets C2.

See raft-rs's [bindings](../../src/ports/raftrs/surface/bindings.rs),
[composition bridge](../../src/ports/raftrs/compose_bridge.rs), and
[composition notes](raftrs/composition.md). Timely's
[environment-event composition](../../src/protocol/Timely/ghost_log_compose.rs) shows how to include
steps taken by the environment as well as by nodes.

You should now be able to trace the final property back to real entry points, state changes, and output
boundaries. Every connection left unproved must have an explicit environmental contract or scope limit.

## 9. Diagnose failures before changing the proof target

When verification fails, identify the cause before changing the code or contracts.

| Cause | Response |
|---|---|
| A missing mathematical fact or SMT hint | Add a lemma, loop invariant, frame fact, or trigger without changing the intended claim |
| An incorrect view, record, or binding | Correct the interpretation and check its other users |
| A path that violates the spec or can panic | Preserve the failed obligation, try to reproduce it on unmodified upstream code, and record a finding |
| A limitation in the spec's model | Follow Step 3's process for reporting the change and its effect on the properties |
| Uncovered host, library, or concurrent behavior | Make the gap explicit in the scope or trusted assumptions, or verify the missing component |

Every new `requires` clause needs a source. If the original caller cannot establish it, the proof's scope
has changed. If it excludes a discovered bug, report that as a finding or limitation. Do not bury the
condition in an invariant and present the result as unconditional.

Do not conceal unfinished obligations with `assume`, `admit`, vacuous contracts, or additional
`external_body` annotations. When a trusted boundary is necessary, record its guarantee, provider,
justification, and effect on the claim. Mark temporary placeholders as unfinished and exclude them from
completed-proof claims. Track trait and external-interface contracts used by verified bodies as well.

A finding should connect the failed obligation to the missing condition, an upstream execution that
exhibits it, its impact, and any fix and revalidation. Testing can establish reachability; a failed proof
alone does not establish an upstream bug. See the [raft-rs findings](raftrs/findings.md) and
[Kad findings](libp2p/findings.md).

## 10. Give reviewers a single starting point

Organize the project so that reviewers can find the definitions and trusted promises that determine
what the proof means. Keep the machine-checked derivations at their use sites or in proof modules.
A new case can use the following layout; existing cases differ in some names.

```text
src/ports/<case>/
  <original modules>.rs      Original logic, ghost records, and local proofs
  surface/
    views.rs                 Interpretation of states, messages, and results
    scope.rs                 Supported configurations and boundary conditions
    couple.rs                Main coupling relation and invariant definitions
    bindings.rs              Actual I/O related to log records
    trusted.txt              Trusted interfaces, assumptions, and reasons
  coupling.rs                Preservation and segment proofs
  compose_bridge.rs          Connection to system theorems, where needed

docs/ghost-log/<case>/
  README.md                  Goals, versions, reading order, reproduction commands
  port-audit.md              Ledger of changes from upstream
  gate.md                    Scope and the source of each premise
  host-contract.md           Guarantees required of the host and unverified components
  spec-changes.md            Spec changes and their effects, or an explicit record of none
  findings.md                Failed obligations and confirmed issues
  audit-surface.md           Index for human review
```

Small cases can combine these documents while retaining the relevant sections. `surface/` holds the main
definitions; `audit-surface.md` is the review entry point. Link to spec and library definitions rather
than duplicating them. The index should cover the definitions on which the final theorem, entry-point
contracts, and bindings depend. For generated definitions, retain enough information to review and
reproduce the path from schema through generator to output.

| Review area | Questions to answer |
|---|---|
| Spec and target theorem | Do they express the requirements and establish the claimed properties? |
| Views and `Couple` | Do they faithfully represent the implementation, including all relevant state? |
| Event semantics, labels, and rule premises | Do the actions and exchange rules capture the intended behavior, observations, and equivalence? |
| I/O bindings | Are actual messages and results covered with the required identity, order, and multiplicity? |
| Gate and host contracts | What behavior is excluded, and can callers satisfy the premises? |
| Trusted interfaces and verification configuration | Which bodies or semantics remain unchecked, and what guarantees does the proof assume? |
| Port changes | How does the verified version differ from the claimed upstream version? |

Once the goal, semantic interfaces, and trusted boundaries have been reviewed and the relevant proofs
have passed, reviewers need not reconstruct every SMT derivation. Moving definitions into `surface/`,
however, does not establish that the audit is complete. New protocols and trusted interfaces may add
review work; there is no fixed promise that every system needs only a handful of definitions checked.

The existing [audit_surface.py](../../scripts/locality/audit_surface.py) collects definition dependencies
from configured roots and lists entry-point and host contracts. Register the new case's roots, entries,
traits, and categories. A separate crate needs its own VIR export. A passing index check does not rule
out a semantic change to a definition with the same name; reviewers still need the source diff.

You can reuse [trusted_manifest_lint.py](../../scripts/trusted_manifest_lint.py) for a new port:

```bash
python3 scripts/trusted_manifest_lint.py \
  --port src/ports/<case> \
  --manifest src/ports/<case>/surface/trusted.txt
```

Replace `<case>` with the case name. The lint detects missing or stale entries; it does not validate the
trusted guarantees themselves. Include trust annotations, external dependencies, and build exclusions
that the script does not cover in the review as well.

Consult the indexes for [raft-rs](raftrs/audit-surface.md), [Kad](libp2p/audit-surface.md),
[Mako](mako/audit-surface.md), and [Timely](timely/audit-surface.md). Mako is a separate crate using an
exported spec at a pinned revision with patches. Its [verify.sh](../../src/ports/mako/verify.sh) manages
verification separately; results for the main crate do not cover it.

## 11. Verify and prepare a reproducible handoff

Use targeted checks during development. Before handing off the work, verify all modules in the case's
scope, its protocol and shared-library dependencies, and affected existing cases. A shared-library change
requires checking its other users; a spec change requires checking its property proofs and affected ports.

For the main crate, the full build entry point is documented in [CI](../../.github/workflows/ci.yml):

```bash
scons --verus-path="$VERUS_BIN" --skip-dotnet
```

This does not automatically cover separate crates or programs under `experiments/`. Add the new case to
the module tree and verification commands. Exporting VIR with `--no-verify`, compiling with Rust, or
checking zero target functions does not constitute a completed proof.

Include the following in the case's reproduction script or CI:

- Verification results, exit codes, and counts, checked against the declared module and entry-point coverage.
- Consistency checks for port changes, generated files, trusted manifests, and the review index.
- Differential tests against upstream for changes that could affect port fidelity, using the same inputs, configurations, and observations.
- A few meaningful negative tests for critical bindings or recovery guarantees. Sending the wrong payload, skipping persistence, or corrupting a compacted representation should fail the relevant proof obligation, not merely fail to compile. The [toy's negative-test script](../../scripts/ghost_log_toy_negatives.py) provides examples.

Record the commit, full commands, toolchain versions, exit codes, verification scope, and results.
Distinguish targeted from full runs, and retain historical reports as historical evidence rather than
substitutes for verification of the current revision.

The handoff should let another developer find:

1. The upstream revision, port changes, and precise verification scope.
2. The spec, target properties, and every spec change.
3. The proof chain from initialization through entry-point invariants, segment closure, and I/O bindings to the final theorem.
4. A review index covering semantic definitions, trusted contracts, and environmental assumptions.
5. Reproduction commands and results for the delivered revision.
6. Findings, unfinished obligations, and unsupported behavior.

Use the same process when adding a feature or optimization. A representation change affects `Couple`;
a change in effects affects recording and bindings; a change in how actions are executed may require
new segmentation or exchange proofs; an environmental change affects boundary contracts. Reuse the
library and protocol proofs where their contracts still apply, and add new semantic definitions and
premises to the same review index.

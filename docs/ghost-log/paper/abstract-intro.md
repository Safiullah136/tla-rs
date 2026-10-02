# Abstract and introduction: a draft and the story behind it

Drafted 2026-10-02 from `story.md` (the author's flow), `method/design.md`, `method/failure-patterns.md`,
`method/related-work.md`, `theory/README.md` and the README. Numbers are the README's as of 2026-10-01;
items marked `[check]` must be re-measured before submission. Project name: GLIDER (see `naming.md`).

## 0. The story in one line

> Production implementations of consensus protocols do not line up with their atomic specifications,
> so refinement proofs have required code written for the proof. GLIDER makes the implementation
> produce its own witness, a ghost log, and proves refinement of the log instead of the code: the
> alignment problem is solved once, in a theorem, and what remains at the code is a local contract.

The hook, the claim and the evidence must each be one sentence a reader can repeat:

- **Hook.** Direct refinement needs every function to end on an action boundary; real code does not
  (Ready/advance, batching, snapshots, late decisions). Eight patterns, three missing ingredients.
- **Claim.** A ghost log, tied to the code by a verifier-enforced coupling invariant, turns refinement
  into a statement about the log; the log ↔ spec theorem is proved once, blind to the implementation.
- **Evidence.** tikv/raft-rs, 98% of its lines unchanged, verified in Verus against a hand-written atomic
  Raft spec with its own safety proof; zero run-time cost; seven defects flagged, five witnessed upstream.

## 1. Abstract (draft, ~230 words)

Refinement is the standard way to verify a distributed system: prove safety on an abstract, TLA-style
specification, then prove that the implementation refines it. In practice the second step has required
implementations written for the proof, where every handler performs exactly one atomic action of the
specification. Production implementations are not written that way. They defer effects to the host,
batch and pipeline, truncate their logs, and decide late, so a single specification action is spread
across several calls and a single call performs several actions. A function's pre- and postcondition
relates only its entry and exit states and cannot express "half an action"; direct refinement breaks.

We present GLIDER, a method that proves such implementations correct without rewriting them. Ghost
instrumentation, which adds lines but changes none, records the implementation's protocol-state writes,
messages and action boundaries in a ghost log. A coupling invariant, enforced by the verifier, ties the
log to the real state and I/O, so the log cannot be fiction. Refinement becomes a property of the log:
every closed segment is one specification action, while helpers may leave segments open for their
callers. The theorem that a well-formed log refines the specification is proved once and reused across
implementations; what remains at the code is a local contract discharged site by site.

We apply GLIDER in Verus to tikv/raft-rs, the consensus core of TiKV. With 98% of its 7,265 lines kept
verbatim, we prove that every step the library takes is one a hand-written atomic Raft specification
allows, that any number of nodes under any causal schedule satisfy Raft's safety properties, including
linearizable reads, membership changes, snapshots and crash-restart, and that no panic in the verified
code is reachable. The ghost code is erased at compile time, so the verified library is no slower than
the original. The verifier flagged seven defects in raft-rs, five of them witnessed by tests on
unmodified upstream code.

## 2. Introduction (draft)

**§1 The gold standard, and where it stops.** Refinement from a TLA-style specification is how the
best-verified distributed systems were built (IronFleet, Verdi). The specification stays small and
abstract, so safety and even liveness can be proved there; the implementation is then shown to refine
it, so every reachable concrete state is one the specification allows. The method's record is strong,
but it has only ever been applied to implementations written for it. IronFleet's handlers each perform
exactly one protocol action, receive-compute-send inside one call; the generated-code route (AutoMan,
and this repository's tla-rs transpiler) achieves the same by construction, at 80–85% of the performance
of hand-tuned code and with the specification forced to be as concrete as the code.

**§2 Why existing implementations do not refine.** Production code is shaped by performance, not by
the proof. Take tikv/raft-rs, the Raft library inside TiKV. A follower's handling of AppendEntries, one
atomic action in the specification (update the log, persist, respond), is spread across five calls that
cross the library/host boundary: `step` changes memory and queues the response, `ready` hands the
persistence work and the response to the host, the host carries them out, `advance` closes the round.
One `MsgAppend` carries N entries, so one call performs N specification actions; a snapshot deletes the
log prefix the specification remembers; which proposal commits is decided by messages that arrive later;
an incoming RequestVote runs `step → become_follower → reset`, three call levels that each change
protocol state, and only the top one knows where the action ends. Direct refinement states, for each
function, a relation between its entry and exit states; it works if and only if every return point lies
on an action boundary, and each of these shapes breaks that condition. We catalogue eight such patterns
and show that, in the vocabulary of Abadi–Lamport and Lipton, every one is a missing *history*,
*prophecy* or *mover* that a direct proof must add by hand at each site. In a probe on unmodified
raft-rs, copying its own `can_vote` guard verbatim and evaluating it at the action's entry state was
unsound in 25% of 62,373 recorded steps: the code checks the guard three calls deep, after the state has
already changed.
The alternatives are to rewrite the code (IronFleet), to re-cut the specification along the
implementation's seams (which forks the specification with every optimization and forfeits the
model-checked, community TLA+ spec), or to give up the proof and validate traces at run time, as
MongoDB, etcd and Specula do, with no guarantee for the executions not observed.

**§3 Our idea: let the implementation witness its own execution.** We leave the code as it is and
add ghost instrumentation that records what it does: `Set(field, value)` for each write to protocol
state, with the concrete new value; `Send` for each message; `Recv`/`Tick` where an action starts; and
`Close(label)` where one ends, naming the specification action and its arguments. Three consequences
follow. (i) Because `Set` carries concrete values, folding the log yields the abstract state,
`replay(log)`, and a coupling invariant `α(state) == replay(log)`, checked by the verifier at every
function, pins the log to reality. (ii) Refinement becomes a statement about the log: for every
*closed* segment, the action named by its label holds between `replay` at its start and at its end.
Only closed segments must refine. A helper may leave half an action in the log for its caller to
finish; one call may close several actions, or none; a physical message may close N actions; the label
is chosen only at `Close`, when all the information is in. The log is the history variable, the late
label is the prophecy, and group labels with a serialization theorem supply the movers: the three
ingredients, built once instead of hand-grown at each site. (iii) The proof splits into two halves of
different nature. *Code ↔ log* is a local contract of three clauses, well-formed segments, coupling, and
guards proved from the path condition at each `Close`, discharged function by function and independent
of the code's shape. *Log ↔ spec* is one theorem, proved once, blind to the implementation, and reused.
A composition theorem then turns N per-node logs and a causal message schedule into a behavior of the
distributed model, which carries the safety invariant proved for the specification. The method does not
make the hard part of a refinement proof easier; it makes the hard part the only part left.

**§4 What we did.** We built GLIDER in Verus and applied it to raft-rs 0.7.0 (7,265 lines of non-test
code), the consensus core of TiKV, keeping 98% of the lines verbatim; the rest are the transformations
that bring the code into Verus's subset, each recorded in a ledger and checked by differential tests
against upstream (192 scenarios, identical traces). The specification is a hand-written atomic Raft in
the style of the community TLA+ spec, with its own machine-checked safety proof. The verified scope
covers elections with pre-vote, replication with batching and flow control, group commit, ReadIndex
reads, membership changes including joint consensus and learners, snapshots and log compaction, crash
and restart from persisted storage, and apply-before-persist. We prove that every step the port takes
is one the specification allows, that any number of nodes under any causal schedule satisfy Raft's
safety properties, and that every `panic!`, `assert!`, `unwrap()` and `fatal!` in the verified code is
unreachable. The ghost code is erased at compile time: the verified port runs no slower than the
original on cluster benchmarks (16–23% faster, for reasons unrelated to verification). Along the way the
verifier flagged seven defects in raft-rs; five are witnessed by tests on unmodified upstream code, among
them an abort at the first `advance()` and a leader abort on an empty `MsgReadIndex`. Three small
specimens (`deposit`, `deposit_batch`, `deposit_settle`) give machine-checked evidence for the theory:
the nonexistence of a direct abstraction once an observable output is split across calls, batch
factorization without swaps, and explicit movers for non-commutative interleavings.

**§5 Contributions.**
1. A diagnosis of why direct refinement fails on production implementations: eight patterns, reduced to
   three missing ingredients, with a machine-checked nonexistence result.
2. The ghost-log method: a witness the implementation produces, a verifier-enforced coupling that keeps
   it honest, a refinement condition on closed segments only, and a log ↔ spec theorem proved once.
3. The first machine-checked refinement proof of a production Raft library, tikv/raft-rs, against an
   abstract specification, at zero run-time cost and with the code left essentially unchanged.
4. Seven defects in raft-rs found by the verifier, five witnessed upstream.

**§6 Two beneficiaries (one paragraph, or in the discussion).** Existing systems: a specification can be
written for code that already exists, proved safe (or model-checked), and the code proved to refine it
without a rewrite. New systems: pipelines that generate code from specifications (AutoMan) must keep the
code as atomic as the specification; with the ghost log, generated or hand-written optimizations such
as batching can be added afterwards and proved against the same specification. The second is a direction
we have not yet evaluated and is stated as such.

**What the introduction must also say, briefly, to survive review.** The code is a port, not the crate
as shipped: Verus's subset forces changes (logging, trait objects, third-party crates), all recorded and
differentially tested. Liveness is not proved. The trusted base is the storage implementation, the host's
contract (persist before send, apply in order) and the boundary conditions listed in the artifact. Some
raft-rs features stay outside the verified gate (lease reads, asynchronous log fetch, `batch_append`).

## 3. Notes on the author's flow (`story.md`)

- The background → motivation → question → idea → method → impact order is right. Two changes make it
  land: name the alignment problem precisely (functions vs actions; entry/exit contracts cannot say "half
  an action") before the batching example, and state the three ingredients, so the reader sees a
  diagnosis, not a list of annoyances.
- "The intermediate layer is concrete enough and strips irrelevant details" undersells and misleads:
  that describes Igloo's hand-written interface models. Ours is not a third model written by hand; it is
  a witness the code produces, and the point is the division of labour (local contract vs one theorem).
- Do not lead with swap/compose. The raft-rs proof uses no swaps (single-threaded, one message at a
  time); movers appear only in the `deposit_settle` specimen. Lead with open segments and labels at
  Close; present movers as the third ingredient with its own specimen.
- Say why the log is trustworthy (coupling, enforced by the verifier). Without it a reviewer reads the
  method as trace validation with annotations.
- Impact 1: "extract the spec from the code" contradicts our own finding that extraction fails in
  principle (a trace is one behavior, a guard is counterfactual). Say "write a spec for existing code".
- Impact 2 (AutoMan + optimizations) is a vision with no evaluation yet; keep it, labelled as a direction.
- Add what the story omits: the evidence paragraph with numbers, the honest limits, and the related-work
  positioning in one sentence each (Igloo: traces as interface but I/O only and hand alignment; CCAL:
  state = replay(log) but the log is the spec; IronFleet: reduction on paper).

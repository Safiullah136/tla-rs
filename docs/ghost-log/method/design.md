# Ghost Log: A Verifiable Intermediate Layer Between Implementations and TLA Specs

> Design document. First draft 2026-08-06; rewritten 2026-09-22 to reflect where the project actually
> converged (open questions since decided and "next steps" since completed were removed, and the boundary
> statements from the old roadmap that still hold were folded into §8). Machine-verified evidence:
> `src/examples/deposit{,_batch,_settle}/` and `src/protocol/Raft/ghost_log*.rs` (the method layer), and
> `src/ports/raftrs/` (a full-strength instance on a real implementation).

## 1. Motivation

**Route A: spec → impl (what tla-rs originally did).** Generate the implementation, together with a
refinement proof, from a Verus TLA spec. The generated code tops out at 80–85% of the performance of
hand-tuned code; the hand-written code ends up larger than the generated code; `LNext` (the event loop /
scheduler) sits in `skip_functions` for every protocol, so the layer that decides "which action runs when"
lies outside the verified scope; and the spec is forced to be as concrete as the implementation, so the
benefits of abstraction vanish while the costs remain.

**Route B: automatic extraction, impl → spec.** This fails in principle. A log is one behavior, whereas a
state machine is a set of them; and guards are counterfactual ("under what conditions may this happen"),
which is information no trace contains. In an actual experiment that inferred expressions from traces,
omitting a single translation rule blew the action count up from 26 to 10,591.

**This approach.** Write the spec separately by hand, attach a ghost log to the implementation, and prove
that the log refines the spec. The key is to separate the part that requires reasoning about code from the
part that is pure log-level reasoning: the former becomes an interface contract that can be discharged
clause by clause, the latter a proof done once.

**What this route buys.** It does not make the hard part easier; it makes the hard part the only part
left. Previously, "the refinement does not go through" conflated two causes, "the shape is wrong" and "the
behavior is wrong"; the ghost log eliminates the former.

## 2. Core idea

```
Any parseable, runnable Rust implementation  +  ghost log instrumentation
              │
              │  P (three interface contracts, discharged one by one, §4)
              ▼
        log layer: Recv / Send / Set, each segment labeled with an action name
              │
              │  Theorem: ∀ log satisfying P ⟹ log refines spec   ← proved once, blind to the implementation
              ▼
        hand-written Verus TLA spec
```

What the log records:

```rust
enum Entry {
    Recv(src, Message),     // start of an action; supplies the action's parameters
    Set(Field, Value),      // one modification of protocol state, recording the concrete value
    Send(dst, Message),     // output of the action
    Tick,                   // start of a spontaneous action
    Close(label),           // closes the segment, tagged with the action name
}
```

**Control logic is not recorded.** The action name is recorded as a label (it supplies the witness for the
disjunct and aids diagnosis); guard conditions do not enter the log. See §5, "Why control logic stays out of the log", for the reason.

## 3. Formal correspondence

**① `replay`**: because `Set(f, v)` records concrete values, the abstract state is obtained directly by
folding over the log:

```rust
spec fn replay(log: Seq<Entry>) -> LState
    decreases log.len()
{
    if log.len() == 0 { LInitState() }
    else {
        let s = replay(log.drop_last());
        match log.last() { Entry::Set(f, v) => s.update(f, v), _ => s }
    }
}
```

**② Segmentation**: the flat log is cut into actions. A boundary is a `Recv` or a `Tick`; a segment ends
with a `Close`.

```
log:  Recv(m1) Set(term,5) Set(vote,2) Send(m2) Close | Recv(m3) Set(...) Close | Tick Set(...) Close
      └───────────── one action ────────────────────┘
```

**③ Coupling invariant**: it pins the log to reality; without it, the log could be pure fiction:

```rust
spec fn coupled(self) -> bool { alpha(self) == replay(self.log@) }
```

| In the log | Counterpart in the spec |
|---|---|
| A segment | An action |
| `Recv(m)` | The action's parameters |
| `Set(f, v)` × N | The update `s → s_` |
| `Send(m')` × K | `sent_packets` |
| `replay(log.take(b))` | The abstract state at a segment's start or end |

**Refinement theorem**: if a run of the implementation produces ghost log L, then
`LInit(replay(L.take(0)), c)` holds, and for every pair of adjacent boundaries,
`LNext(replay(L.take(b_i)), replay(L.take(b_{i+1})), c)` holds.

**Turning it into an inductive invariant**: Verus can only prove `requires/ensures` one function at a
time, so

```rust
spec fn inv(self) -> bool {
    &&& alpha(self) == replay(self.log@)                        // coupling
    &&& refines(self.log@.take(last_boundary(self.log@)))       // only CLOSED segments are required to refine
}
```

The last line is the crux. Refinement is required only of closed actions, and nothing is required of the
segment in progress; otherwise intermediate states could not satisfy the invariant. Every function carries
`requires old(self).inv() ensures self.inv()`: the inductive hypothesis holds → obligations are discharged
function by function → the global theorem holds.

**Shape of the per-function obligation**: when a function closes an action, it must prove
`LNext(replay(log.take(b)), replay(log'), c)`. This is done by picking a branch and proving its guard,
update and sent. `update` and `sent` are pure definition unfolding (the SMT solver does them
automatically); only the guard needs real reasoning, and the material for it is the path condition at that
point in the code, together with the coupling invariant, which translates `self.*` into `replay(log).*`.

**Composition** (A4): N single-node certificates + a causal schedule ⇒ a legal behavior of the distributed
model ⇒ the distributed safety invariant. This is `theorem_compose` in `ghost_log_compose.rs`; see
`../raftrs/composition.md`.

## 4. Interface contract P

| | Content | Enforced by | Blind spots |
|---|---|---|---|
| **①** | **Well-formedness**: segmentation is correct and every segment carries an action name | Typed ghost operations (`open_recv` / `ghost_set` / `ghost_send` / `close_seg`) + the `wf` invariant | Boundary rules for nested calls and spontaneous actions must be fixed in advance (for the discipline used on raft-rs, see `../raftrs/coupling.md` §3) |
| **②** | **Coupling**: every modification of protocol state is immediately accompanied by a log append | `coupled` is part of the invariant, enforced by the verifier | None (under Verus, `&mut` is exclusive, so write sites can be enumerated syntactically) |
| **③** | **GuardsHold**: the abstract state at the start of each segment satisfies that action's guard | ③c: Verus proof, covering all executions | None |

③ has two downgrade channels to weaker tiers, retained at the methodological level but **not pursued in
this project** (decided 2026-09-06). ③a is lightweight static analysis: symbolic execution that tracks only
the marked fields and treats everything else as Opaque, requiring the code to be parseable but not
verifiable. ③b is runtime assertions: the guard is evaluated inside `log_action()` and a violation panics;
this covers the paths actually executed and works in any language. Together they let the same artifact
yield conclusions of "analysis + checking" strength on code Verus cannot handle, and they are the main
vehicle for generalizing to other languages (§8).

## 5. What the log buys, and what it does not

**Two mechanisms, not to be confused**: α (the abstraction function) strips away implementation details
(HashMap → Map; caches / indexes / counters are ignored); the ghost log decouples granularity (one function
call ≠ one action).

**What decoupling granularity concretely buys**: a function may close several actions, and a function may
close no action at all (it only appends entries and leaves the closing to its caller). The second is the
crux. In real code, `step() → become_follower() → reset()` modifies state at all three levels, and only the
top level knows where the boundary is. The `ensures` of direct refinement relates only two points,
`old(self)` and `self`, and cannot express this; with a log, it can.

**Why control logic stays out of the log**: the guard can be evaluated thanks to the log (abstract state =
replay(log)), while the proof that it is true comes from the path condition at that point in the code. The
practical burden is that the `ensures` of every helper along the call chain must be strong enough to carry
the relevant facts to the point where the guard is evaluated.

**What it does not buy**:

| Kind of optimization | Freed by the log? | Handled by |
|---|---|---|
| Splitting / merging / inlining functions, control-flow restructuring, helper call chains | ✓ | log |
| N logical actions performed in a loop | ✓ | log (BR2) |
| Auxiliary state (caches, indexes, counters, batching buffers) | ✓ | α |
| Data-structure substitution (HashMap ↔ Map) | Partly | α, with bridge lemmas |
| Verus barriers (unsafe / async / trait objects / third-party crates) | ✗ | Unrelated to the log; on raft-rs, handled by porting (`../raftrs/port-audit.md` §2) |
| Optimizations that change abstract behavior (batching that changes atomicity) | ✗ | The spec must allow them |
| Optimizations that make α no longer a function of the current state (the `Ready` pattern) | Open segments | The segment carries the debt across calls and settles it at Close (`failure-patterns.md`, Pattern 1) |

For the eight patterns by which real implementations diverge from the spec, and how the log handles each,
see `failure-patterns.md`.

## 6. Early probe (2026-08, `experiments/ghost-log/`)

On unmodified raft-rs, a 90-line recorder plus a wrapper around `step()` collected 62,373 records, with 6
scalar fields marked. Two conclusions have held up. (1) Copying raft.rs's `can_vote` verbatim as the guard
and evaluating it on the action's **entry** state is unsound 25.1% of the time, whereas on the exit state it
holds 100% of the time. The root cause is that `step()` has already cleared `vote` / `leader_id` via
`become_follower → reset` before it checks `can_vote`, so the guard reads an intermediate state inside the
action, 75 lines and three call levels away from the entry. This is the minimal instance of "a function
that does not close an action", and the direct reason why §3 requires refinement only of closed segments.
(2) Slicing by "reads/writes of marked fields + message sends/receives", only 289 of the 2,966 lines in
raft.rs (9.5%) fall inside the slice, including just 1 of the 154 iterator chains and none of the 202
unwraps. But with only scalars marked, none of Raft's three most valuable invariants (Log Matching, Leader
Completeness, State Machine Safety) can be checked. The project therefore chose to go for a full ③c proof
and to mark `raft_log` as well, at the cost of porting.

## 7. What we can claim / what we cannot claim

What this project delivers is ③c: every step of the raft-rs port is a transition the spec allows
(unbounded, machine-verified), and N nodes plus a causal schedule ⇒ RaftSafetyInvariant (unbounded,
machine-verified). The trusted base: the Storage implementation; the host calling the verified entry
points; the two capacity `debug_assert`s that are all that remain after A5; and the boundary conditions
listed in `../raftrs/coupling.md` §5 (each is either decided in `valid_incoming` or is a documented host
contract).

We do not claim: that the implementation is fully correct (liveness is not proved); that the model covers
unmarked state; that the abstraction is the right one (`α(self) == replay(log)` proves that the log
faithfully reflects the marked state, not that the right fields were marked; the methodological answer is to
work backward from the invariants to be checked to decide what to mark); or that the code will take every
step the spec allows (fidelity; the liveness bugs Specula found belong to this category; it could serve as a
third lever, but is not scheduled).

## 8. Boundaries and deferrals

**Goal and boundary**: make existing SMR implementations of arbitrary structure amenable to formal
verification, without requiring them to be written for verification. The two halves of the obligation
differ in nature. `code ↔ log` is a pointwise local obligation, independent of the shape of the code;
`log ↔ spec` is pure ghost-level reasoning that does not know what language the code is written in, and one
proof is reused across implementations. What carries over is the `log ↔ spec` theorem; the `code ↔ log`
half does not come "for free".

**Ladder of claim strength** (must be stated in the title when crossing languages): Rust that Verus can
handle → proof / proof; Rust that Verus cannot handle → ③a + ③b / proof; Go / Java / C++ → ③b / proof. The
third rung is still stronger than trace validation (segmentation, replay and composition are proved once
and for all by the theorem, leaving only pointwise local assertions at runtime), but the advantage is
moderate.

**The iron rule for generalizing to other languages**: annotations declare the schema (which fields are
protocol state, where the action boundaries are); instrumentation produces the data. Annotations naturally
tend to become lies without anyone noticing; if the log were produced from annotations, that would amount
to writing a second implementation with nothing to prove the two consistent. Do not pick etcd as the first
non-Rust target (it hits two pitfalls at once: the `Ready` pattern and goroutine concurrency).

**Reordering (swap / mover)**: the `deposit_settle` specimen already implements explicit swaps (a mover table,
cell-by-cell moves, data-locked ordering; `failure-patterns.md` §3.3). The raft-rs mainline does not need
them (it is single-threaded and processes one message at a time, so there is no observable point in the
middle of interleaved writes); state-dependent guards (rely-guarantee-style stability) and multi-threaded
instruction-level interleaving remain deferred.

**Other deferrals**: speculative execution with observable side effects; the clock assumptions of lease
reads; crash / persistence ordering (the Perennial direction).

## References

- Specula: Scaling formal specifications for autonomous model checking of system code. arXiv:2607.25333, 2026.
- Ding et al. Runtime Protocol Refinement Checking for Distributed Protocol Implementations. NSDI'25.
- Cirstea, Kuppe, Loillier, Merz. Validating Traces of Distributed Programs Against TLA+ Specifications. SEFM'24.
- Hawblitzel et al. IronFleet: Proving Practical Distributed Systems Correct. SOSP'15.
- Chang et al. Verifying vMVCC. OSDI'23.
- Lipton. Reduction: A Method of Proving Properties of Parallel Programs. CACM 1975.
- Lorch et al. Armada: Low-effort verification of high-performance concurrent programs. PLDI'20.
- Abadi, Lamport. The existence of refinement mappings. TCS 1991.

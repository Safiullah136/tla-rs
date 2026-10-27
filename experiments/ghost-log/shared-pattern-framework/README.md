# One Ghost-Log Framework for Different Implementation Patterns

**Source availability:** This README records historical results from a local research prototype.
Its Rust and Python sources and verification scripts are not yet included in this repository.
File references and commands below require those prototype sources.

This experiment retains the original group-commit/batching spec and implementation pattern, then adds
an example in which two actions update internal state in stages. Its purpose is to demonstrate proof
machinery that is actually shared. It does not assume that direct refinement cannot unify these patterns,
or claim that the log proof is shorter for these small examples.

## Two examples for the paper

### Example 1: batching, multiple actions per call, and delayed acknowledgments

```rust
// Spec
Store(v) { entries.push(v); send(Ack(entries.len())); }
Reply(r) { send(Reply(r >= entries.len())); }

// Implementation
flush([v, w]);                 // Persist(v), Persist(w)
reply(0);                     // Reply(false)
deliver_reply();              // The client receives the reply before either physical Ack.
ack(1); ack(2);
deliver_ack(2); deliver_ack(1);
```

The spec and executable primitives are imported unchanged from the preceding experiment. A physical send
puts a message into a network that allows reordered, delayed, and duplicate delivery. The observation is
the complete client receive sequence. One flush records several Persists; a Store segment spans the flush
and a later Ack call.

### Example 2: two partial actions with noncommuting effects on shared state

```rust
// Spec
A() { x += 1; y += 1; }
B() { y *= 2; z += 1; }
ReadY() { return y; }

// Implementation: initially (x,y,z) = (0,q,0)
a_begin();                    // x += 1
b_begin();                    // y *= 2
read_y();                     // Returns 2*q; neither A nor B is physically complete.
a_finish();                   // y += 1
b_finish();                   // z += 1
read_y();                     // Returns 2*q+1.
```

The valid spec order is `B; ReadY; A; ReadY`. Reversing A and B would produce a final y of `2*q+2`, which
disagrees with the observations. The fields x and z are internal; ReadY is the only read interface. The
example has no crash operation or interface for reading the full state. The implementation uses `u64`
and checks overflow preconditions; the spec and effect semantics use mathematical integers.

## The code both proofs share

`framework.rs` knows nothing about Persist, Ack, x, y, z, A, or B. It is parameterized by a
`Model` that supplies state, event, action, and observation types, together with enabling conditions and
semantics for events and actions.

Operations in both examples maintain the same invariant:

```rust
valid(initial, log) && replay(initial, log) == concrete_view
```

Both call the same `append::<M>`. Each concrete operation still proves its own effects and frame
conditions. `concat::<M>` combines multiple events; the batch writer's `record_batch` uses induction over
an arbitrary `values` sequence, so a function is not restricted to recording one event.

Both global proofs ultimately call the same theorem:

```rust
certify::<M>(initial, physical_log, witness_completion, swap_plan, segments)
```

It combines three generic proofs:

1. `swap_preserves`: a local exchange preserves enabling conditions and the final replay state in arbitrary surrounding context.
2. `reorder_correct`: any valid finite swap plan preserves validity and replay for the whole log.
3. `collapse`: if each segment implements an action, the segment sequence yields a valid spec execution.

The replay state includes the observation history. Equality of final send sets therefore cannot justify
reordering messages the client has already received.

| Interface or obligation | Batching instance | Internal-state instance |
|---|---|---|
| Event semantics | Persist, Ack, Reply, Receive | X, PlusY, DoubleY, Z, Read |
| Action segments | Persist; Ack / Reply / Receive | X; PlusY / DoubleY; Z / Read |
| Local exchange conditions | A valid Ack commutes with effects that do not depend on it | Independent field effects commute; y updates and reads retain their order |
| Appending, exchange, induction, and action composition | The same generic functions | The same generic functions |
| Final refinement certificate | `certify::<Batching>` | `certify::<Internal>` |

The existing batching event definitions and local action/exchange lemmas are reused. Both new instance
proofs go through the generic `certify`; the batching side does not bypass the shared framework by
calling the old specialized `log_refines` instead.

## Generating certificates rather than choosing the example's order by hand

`generate_plans.py` uses the same algorithm for both examples:

1. Build a segment dependency graph from segment labels and read/write dependencies.
2. Topologically sort it to choose a segment order, rejecting cyclic dependencies.
3. Use a stable sort to generate adjacent swaps and write the plan to `plans.rs`.

The two y updates conflict, so the internal-state example automatically orders B before A. That pattern
is not hard-coded into the framework. Network dependencies are described at entry/message granularity,
allowing Ack(1) to move past Persist(2).

This is an untrusted certificate generator for finite traces, not a program analyzer. The developer still
supplies event semantics, segment membership, and dependency descriptions. An incorrect description or
algorithm cannot bypass Verus's checks of each exchange's enabling conditions and effect equality.
The generator does not automatically construct inductive certificates for arbitrary-length executions
or arbitrary control flow. Batching's exchange checks use the reused local Ack lemmas to help SMT; the
internal-state instance's local equalities are checked by unfolding their definitions.

## Checking observations at open prefixes

Both instances verify the critical open prefix:

- In batching, the client has received `Reply(false)` before the physical Acks have been sent.
- In the internal-state example, a read has returned `2*q` before either A or B is physically complete.

The certificate may use the missing tails of unfinished segments as a **witness completion**, but must
prove that the completion preserves the entire observation sequence already produced. It is neither
written back to the physical log nor executed by real operations. Every exchange and action is still
checked after completion. This constructs an abstract execution witness with the same observations;
it does not record nonexistent effects as if they had occurred.

The generic theorem applies to every finite log and certificate satisfying its premises. The two
executable drivers verify particular call structures with arbitrary parameter values. This is not
automatic verification of all schedules or open prefixes, nor an infinite-execution or liveness theorem.

## A fair comparison with direct proofs

The original batching proof uses `sent ∪ owed`; see the imported `batching_direct`. One direct mapping
for the internal-state example is:

```rust
alpha(s).x = s.x - int(pending_a);
alpha(s).y = s.y;
alpha(s).z = s.z + int(pending_b);
```

`direct_steps` verifies the simulation for all four steps: a_begin hides the early x update; b_begin
supplies the future z update; a_finish completes A; and b_finish stutters. It does not enumerate all
combinations of pending_a and pending_b.

### Which design choices should the paper compare?

Two different alpha functions are not, by themselves, meaningful evidence: the examples have different
states and specs. The useful comparison is **how the strategy for explaining unfinished actions changes**:

| Design choice | Direct batching proof | Direct proof of interleaved internal updates |
|---|---|---|
| Abstract action point | Store completes at persistence | A takes effect at finish, B at begin |
| Interpretation of unfinished effects | Add pending Acks to abstract sent | Roll x back, advance z, keep the actual y |
| Auxiliary information | An owed set, also derivable from persisted entries | pending_a / pending_b, which can come from control state |
| Main simulation equations | flush implements A*; a physical Ack cancels its owed counterpart and stutters | a_begin / b_finish stutter; a_finish / b_begin implement A / B |
| Relation to maintain | The union of physical sends and owed outputs | Arithmetic relationships between field updates and action phases |

Both are forward simulations. They are not different refinement theories or proof methods. The differences
are the instance's interpretation of auxiliary state, its abstract action points, and the simulation
equalities it must establish.

`comparison.rs` verifies four statements:

1. Delaying every Store until its physical Ack in the batching example would explain the intermediate `Reply(false)` as `Reply(true)`.
2. Placing both internal-state actions at begin would execute A;B and make the first read return `2*q+2`.
3. Placing both at finish would leave the first read at q, which is also wrong when q>0.
4. The mixed mapping above gives exactly the state after spec action B at that prefix, explaining the read of `2*q`.

Thus, batching's strategy of completing all actions early and supplying delayed effects cannot simply be
transferred to the second example. The log construction instead retains concrete effects, uses dependencies
to choose the reduction order, and checks action segments. What is shared is the generation and checking
of proof witnesses; local action contracts, exchange conditions, and segment membership remain
instance-specific.

A suitable paper claim is:

> Direct simulations instantiate the correspondence with different choices of abstract action
> points and auxiliary-state interpretations. The log framework handles both through the same
> effect-recording, reduction, and segment-composition interfaces.

The examples support a common framework for recording, reordering, and composing effects, with instances
supplying local semantic obligations. They do not show that direct refinement cannot offer a similar
framework or that logs necessarily reduce proof size. Segment selection, semantic proofs, and witness
completion for open prefixes are all part of the work.

## Verification

```bash
python3 generate_plans.py
VERUS_BIN=/path/to/verus bash verify.sh
VERUS_BIN=/path/to/verus python3 check_mutations.py
```

The recorded run used Verus 0.2026.10.04.fc7d32e with Rust 1.98.1 and `--no-cheating`.
On 2026-10-12 it reported **82 verified, 0 errors**, including imported modules and the four direct-proof
comparison lemmas. Negative tests in temporary copies omit a record for a concrete update, corrupt the
swap plan, or remove observation preservation for an open-prefix completion. A semantic verification
error is required; compilation failure or timeout does not count. The tests produced 1, 1, and 1 errors
and were all rejected. The generator also passed its cyclic-dependency rejection check.

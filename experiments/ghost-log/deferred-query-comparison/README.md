# Reading a Volatile Buffer and Replying After Persistence: A Paired Proof Audit

**Source availability:** This README records historical results from a local research prototype.
Its Rust and Python sources and verification scripts are not yet included in this repository.
File references and commands below require those prototype sources.

## Conclusion

**This example does not support the claim that direct refinement must keep adding relationships between
mechanisms while a log proof absorbs them through existing rules. Extending the comparison to every valid
finite history of the shared model makes the correspondence precise: the independently normalized history
has exactly the direct proof's action sequence, and its normal-form state equals the direct mapping.**
This is stronger than observing that both methods can prove the program, but it is not a lower-bound
theorem about all log designs or the human effort needed to develop a proof.

The investigation produced three concrete results:

1. The original action-segment templates and exchange mechanism cannot handle `Stage; Crash`, even with arbitrary valid witness completion. A theorem establishes that no such certificate exists. The missing piece is cancellation, not more SMT resources. This obstacle exists without early reads, so its library cost must not be attributed to the new read optimization.
2. One local cancellation contract handles an arbitrary valid Stage/Capture tail of any length, while continuing to use the unchanged generic `certify`. It does not enumerate combinations of action phases. This is positive evidence that the framework can be extended through reusable rules.
3. For every valid finite history—including arbitrarily many flush rounds, every allowed failure outcome, and prefixes ending in a crash—the independently constructed spec history makes exactly the direct proof's choices. Its summary, `normal_state`, equals `alpha`. These relationships have changed representation; they have not disappeared merely because they are not named `log_wf`.

Adding a local contract is expected instance work, not a defect. The comparison rejects counting shared
semantic design only against the direct proof, or treating an unchanged generic theorem as evidence that
new rules cost nothing.

## Proof routes and coverage

| Route | Result and scope | Instance-specific semantic work |
|---|---|---|
| Direct simulation, `direct.rs` | Every valid state and event, including arbitrary batches, Crash, definite failure, and uncertain partial persistence | `alpha`, `one_store`, `flush_refines`, `step_refines` |
| Exchange certificates, `reduction.rs` | A successful two-entry execution with an arbitrary query limit; verified bridge to the shared physical model | Effects, flush expansion, action segments, mover rules, exchange premises |
| Cancellation rule, `cancellation.rs` | Crash after any valid Stage/Capture tail; generic certificate framework unchanged | Reset projection, local absorption lemmas, cancellation segment |
| Independent batch normalization, `batch_normal_form.rs` | Any `Stage^a; Capture; Stage^b; Flush(d)`, followed by any supported valid suffix; a separate definite-failure theorem | Snapshot cut, `network_covers`, network/recovery composition |
| Independent whole-history normalization, `history_normal_form.rs` | Every valid finite history of the shared model, including multiple flush rounds and all allowed crashes and failures | Independent cut algebra, frame rules, normal-form summary and its maintenance; no calls to the direct proof |
| Whole-history adapter, `logged.rs` | Every valid finite history of the shared model | Explicit reuse of the direct witness and simulation lemmas; not an independent cost comparison |

The single-batch theorem permits any valid suffix of Stage, SendReply, Ack, Deliver, FlushFailed, and Crash,
in any order and of any length. It allows repeated crashes and arbitrary retained-message sets, but no new
Capture or Flush. A successful flush has `d=a+b`; an uncertain outcome permits any `0<=d<=a+b` while
respecting the shared model's uncertain-state blocking condition. Definite failure uses a separate
`failed_with_suffix` theorem rather than being treated as a successful empty flush.

`history_normal_form::all_histories` then removes the single-batch scheduling restriction. It covers every
valid finite log in the shared model: all prefixes, any number of flush rounds, crashes, definite failures,
and uncertain partial persistence. It is not a wrapper around `logged.rs`. The separate entry point
`independent.rs` does not even declare the direct, logged, or comparison modules and verifies this route
in isolation.

This whole-history route is a **new history normalization that preserves correspondence across prefixes**.
It does not claim that the old exchange-plan generator automatically handles arbitrary executions.
Its `normal_state` and `normal_step` definitions are part of its cost. All results concern safety refinement
of finite histories, not liveness or real disk/FFI correctness.

## One spec and one implementation model

The verified object is a transition-system model in Verus, not a production implementation, filesystem,
`fsync`, or FFI. Persistent state is the length of an append-only sequence. Query reads only that length;
entries are never overwritten or removed. There is one request, with neither request-ID reuse nor chains
of dependencies across requests. This deliberately small scope limits the conclusions.

```rust
Store() { durable += 1; net.insert(Ack(durable)); }
Query(limit) {
    require(request);
    request = false;
    net.insert(Reply(limit, limit >= durable));
}
```

The network permits delayed and duplicate receives, and a crash may discard any subset of messages.
Send time is not observable; the complete receive sequence is. Replies carry the query limit, preventing
a proof from changing the request parameter to match an answer. Crash preserves durable state, cancels
the outstanding request, and appends `Recovery(durable)` to the observation sequence. It may occur at any
API boundary during ordinary execution.

The physical model has a buffer, durable length, request state, a job holding snapshot/limit/answer, network
state, and an uncertain flag. A successful flush persists the entire buffer; definite failure leaves the
state unchanged. With an uncertain result, any complete-entry prefix between the old durable length and
the buffer length may have reached storage. The code cannot use this hidden result to keep sending; it
must wait for recovery. Both proof routes use the same `model.rs`.

A valid example is:

```rust
stage();             // buffer=1, durable=0
capture(limit=1);    // Save snapshot=1 and answer=true; consume the actual request.
stage();             // buffer=2
flush();             // durable=2
send_saved_reply();  // Send true.
```

The spec must allow the order `Store; Query(1); Store`. The order `Store; Store; Query(1)` would send false;
`examples::query_at_batch_end_is_wrong` proves that this ordering is incorrect.

## What the direct proof adds

The baseline flushes before Capture, requiring `buffer == durable` when Capture runs. Under that
restriction, the abstract Query can occur at the read, and flush corresponds only to Store actions.
Allowing Capture when `buffer > durable` introduces the obligations to retain the abstract request and
insert Query within the batch. This audit examines those concrete changes, not lines of proof, and does
not establish that every direct mapping must make the same choices.

The mapping uses the job already stored by the implementation. It introduces neither an extra ghost
outbox nor a dependency graph:

```rust
ready = job.exists && job.snapshot <= durable;
alpha.durable = durable;
alpha.request = request || (job.exists && !ready);
alpha.sent = physical.sent ∪ acks(durable)
             ∪ (ready ? { Reply(job.limit, job.answer) } : {});
alpha.observed = physical.observed;
```

`alpha.request` keeps the abstract request pending until persistence, even though the implementation has
already moved it into the job. `alpha.sent` admits the reply into the abstract network only once the
read's dependency is durable.

For each newly durable entry, the new batch lemma checks whether the execution has reached `job.snapshot`
and inserts Query at that point. `flush_refines` inducts over batches of arbitrary length. It proves both
that Query is enabled and that the saved answer is correct, rather than merely checking
`snapshot <= durable`. Other steps remain ordinary forward simulation. Crash can discard an abstract
reply that has not been sent physically, while abstract Acks may remain delayed indefinitely in the
asynchronous network.

The optimization does require new correspondence facts, but not a collection of independent auxiliary
structures that are difficult to keep consistent.

## What the frozen log framework provides

The experiment imports `shared-pattern-framework/framework.rs` by path without modifying it. Its SHA-256
must match this value before and after the work:

```text
03883f250f21f92b1f0b3683179f6761e45b32944ac0c2e42b754da06f229dbd
```

`reduction.rs` supplies a new FineModel and independently establishes:

- An atomic successful flush can be expanded into per-entry Persist events: `expand_successful_flush`. No external read or Crash occurs inside this expansion. An uncertain flush is not a successful instance of this lemma.
- `Stage; Persist; Ack` implements Store, and `Capture; SendReply` implements Query: `segment_contract`.
- Exchanges preserve the value actually read and enabling conditions in both orders: `local_swap`.
- FineModel's actions belong to the same original spec: `original_spec`.
- The fine-grained log agrees with the shared physical execution state: `same_physical_execution`.

Certificate generation also reuses the unchanged dependency-graph and stable-sort algorithm, producing:

```text
Stage₁ Capture Stage₂ Persist₁ Persist₂ SendReply Ack₁ Ack₂ Receive
    ↓
[Stage₁ Persist₁ Ack₁] [Capture SendReply] [Stage₂ Persist₂ Ack₂] [Receive]
```

The instance supplies the new dependency descriptions. In particular, SendReply depends on `durable:1`,
and Capture's read of the earlier version must precede Stage₂. The framework checks those choices;
it does not infer them without input.

The successful certificate calls the same `certify::<FineModel>`, with no changes to generic append,
exchange, or composition theorems. This demonstrates structural reuse, not the absence of new semantic
design after local effects have been recorded.

## Crash: a missing template and a reusable cancellation rule

`cancellation::old_templates_cannot_cover_crash` proves more than the failure of one exchange plan:

```text
physical = [Stage, Crash]
For every valid completion, valid exchange plan, and grouping built from the old templates:
    reorder(physical + completion) != flatten(groups)
```

The proof counts `#Stage - #Persist`. Every old Store template has one Stage and one Persist; all other
old templates contain neither, so every old grouping has count zero. `Stage; Crash` discards a volatile
update. Starting from the empty post-crash buffer, a valid completion cannot persist data from nowhere,
so its count is nonnegative. The physical log plus completion therefore has count at least one, and
exchanges cannot change that count.

This excludes only the old, count-balanced action templates, not the generic framework or other event
representations. It is also not a disadvantage specific to the early-read optimization: a recoverable
batching baseline without Capture must handle this prefix too. The result identifies the frozen library's
coverage, rather than charging missing baseline functionality to the optimization.

The extension adds one explicit template:

```text
[any valid volatile tail; Crash]  =>  one spec Crash
```

The volatile tail consists of Stage/Capture events. They preserve durable state, the network, and the full
observation sequence. Crash discards the buffer and job, absorbing the entire tail. `cancellation_segment`
inducts over arbitrary lengths, and `cancelled_prefix_certificate` calls the original `certify`.
Cancellation can therefore be expressed as a reusable rule. If the batching baseline already had that
rule, adding Capture would require only the local fact that Capture preserves the reset projection;
the arbitrary-tail induction and composition theorem would remain unchanged. This experiment started
without the rule and explicitly counts the work of adding it.

## Batch normalization and the direct mapping

Let the captured snapshot be `a` and the current durable length be `d`. Independent normalization produces:

```text
If d < a:  Store^d
If d >= a: Store^a; Query(limit); Store^(d-a)
```

`batch_normal_form::cut_contract` independently proves the sequence valid and computes its spec state,
without calling lemmas from the direct proof. Two separate comparison theorems then establish:

- `comparison::normal_form_equals_alpha`: the resulting spec state equals `alpha` of the physical batch state.
- `comparison::same_actions`: the entire action sequence—not just its final state—is identical to the direct proof's sequence. When `a=0`, Query has already occurred at Capture, which the theorem explicitly accounts for.

These express the same design choice in two ways. The direct proof executes Query upon reaching the
snapshot; the history proof cuts the Store sequence at that snapshot and inserts Query. The direct route
need not retain an execution log: the implementation already stores the snapshot this example needs.

When composing the network/recovery suffix, independent normalization also maintains:

```text
physical.durable == spec.durable
physical.observed == spec.observed
physical.sent ⊆ spec.sent
acks(physical.durable) ⊆ spec.sent
saved read is durable => its reply belongs to spec.sent
```

This is `network_covers`. It relates reads, persistence, and sends, and must count as a new obligation on
the log side. `comparison::same_network_facts` proves that the direct mapping supplies all of these facts;
`same_suffix_actions` proves that both routes choose the same abstract suffix steps.

The whole-history extension adds two explicit algebraic steps:

1. `advance_contract`: the spec actions between two persistence cuts are exactly the suffix added by the independent normal form.
2. `frame_trace`: an internal Store/Query sequence can carry the existing network messages and observation history without changing them.

Each code step then maintains a spec-history summary, `normal_state`. `normal_step` checks its evolution,
and `all_histories` inducts over the whole log. Separately from the independent correctness proof, the
comparison verifies:

```text
wf(p) => history_normal_form::normal_state(p) == alpha(p)
valid(log) => history_normal_form::normalize(log) == logged::normalize(log)
```

These are `comparison::all_states_equal` and `all_histories_equal`. The latter compares complete action
sequences across the entire shared model, no longer just a single batch or the successful path.

This gives a concrete comparison: once this normalizer maintains extensible spec prefixes, its summary
and preservation relation recover the direct simulation exactly. The independent route does not quietly
call direct lemmas; the two are developed independently and then proved equal. It would therefore be
misleading to count the design of the direct mapping while treating the same design in the normal-form
summary as free. Prefix-preserving normalization is a choice in this construction, not a requirement
imposed on every log method. The equivalence does not exclude offline reordering or witnesses chosen
differently for different prefixes.

These theorems concern the present constructions. They do not force every log design to use this normal
form, and identical final artifacts do not imply equal human effort in discovering them. Still, this
example leaves no concrete design difference supporting the proposed advantage. It should not be
presented as a case where direct proofs must accumulate auxiliary structures while log proofs avoid them.

## The dependency is required by correctness

`safety_boundary.rs` provides a counterexample independent of either proof method:

```text
Stage; Capture(limit=0); SendReply(false); Deliver(false); Crash(durable=0)
```

Removing SendReply's durability requirement makes this execution valid. No spec execution can produce
the same observations: receiving `Reply(0,false)` implies that durable was positive at some Query, and
persistent state cannot later return to zero. `no_spec_witness` proves this for every valid spec action
sequence, without relying on alpha, particular action points, or a particular normalizer. Every sound
proof must enforce this relationship. A framework can package the obligation, but cannot eliminate it.

## Assessment of the claim and paper wording

| Original question | Supported conclusion |
|---|---|
| What new relationships does the direct proof need between mechanisms? | Retain the abstract pending request, authorize Reply at the snapshot, and insert Query within the batch. No extra dependency graph or enumeration of phase combinations is needed. |
| Does the log proof derive them from existing rules? | The composition framework is reusable, but old segments cannot express cancellation. New cut and network relations carry the same central semantics as the direct proof. The new cancellation rule is reusable over arbitrary tails. |
| Are observations, crashes, and failure conditions matched? | Both use one model. Independent whole-history normalization and direct refinement cover every valid finite history with the same observations, including all allowed flush, Crash, and failure outcomes. |

**The research conclusion is to stop using this example to argue that logs eliminate relationships
between mechanisms that direct refinement must design.** It supports a different contribution: common
interfaces for effect recording, local reduction, and segment composition, with rules that can be reused
once established. It does not show that direct refinement cannot provide similar interfaces, or that
the developer's audit surface or workload is strictly smaller.

The paper can say:

> The log layer organizes implementation effects into reusable reduction and segment-composition
> rules. Reordering and cancellation share a common certificate checker; their semantic
> preconditions remain explicit instance obligations.

It cannot conclude that recording events alone completes the proof of a new optimization, or exclude
relationships in a new adapter from the cost of the log method. Comparing human review effort would
require an explicit trusted boundary and an account of which contracts are verified and which require
human review. This experiment has not established that audit process.

## Running the experiment

```bash
python3 generate_plan.py
VERUS_BIN=/path/to/verus bash verify.sh
/path/to/verus --crate-type=lib --no-cheating independent.rs
VERUS_BIN=/path/to/verus python3 check_mutations.py
```

Recorded on 2026-10-12: the full comparison reported **109 verified, 0 errors**, including the imported
shared framework. The independent entry point, which does not compile the direct-proof modules, reported
**40 verified, 0 errors**. The toolchain was Verus 0.2026.10.04.fc7d32e with Rust 1.98.1, using `--no-cheating`.
Negative tests must fail an assertion, precondition, or postcondition; compilation failures and resource
limits alone do not count.

All seven mutations in the final version were rejected, producing **5, 5, 4, 5, 1, 2, and 1** verification
errors: sending too early; dropping the abstract pending request; placing Query at the batch's end on the
direct route; reporting volatile recovery state; treating Persist as cancellable; placing Query at the
batch's end in history normalization; and omitting the saved reply's network certificate. The shared
framework's SHA-256 matched the frozen value, and rerunning certificate generation produced the same
exchange plan.

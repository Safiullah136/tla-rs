# Failure Modes of Direct Refinement: Eight Patterns by Which Real Implementations Diverge from the Spec

> Survey document, 2026-08-25 (updated 2026-08-26: the window principle, the deposit_settle specimen)
> Machine-verified evidence base: `src/examples/deposit/` (27 items), `src/examples/deposit_batch/`
> (28 items), `src/examples/deposit_settle/` (37 items, explicit swap)
> Related: `design.md` (method design), `design.md` §8 (boundaries and deferrals)

---

## 0. Question and conclusion

**Question**: in real implementations (etcd/raft, TiKV raft-rs, ZooKeeper, IronRSL, etc.), which patterns
make the code disagree with an atomic spec, so that "direct refinement" (choose an abstraction function α +
per-call ensures on every function) becomes infeasible or prohibitively expensive?

**Conclusion**: the common patterns fall into eight classes. Recast in the vocabulary of Abadi–Lamport (the
necessity of history/prophecy variables, 1991) and Lipton (movers/commutation, 1975), all eight come down to
**missing ingredients of three kinds**: history, prophecy, mover. Direct refinement has to patch each
such absence by hand, on the spot; the ghost log institutionalizes all three ingredients once and for all
(the log itself = the history variable; attaching the label at Close = deferred resolution of prophecy;
group labels + a commutative vocabulary + the serialization theorem = movers). This is the survey-level
evidence for the claim that the approach "does not make the hard part easier, but makes it the only part
left".

**The criterion for direct refinement** (used throughout this document): what a per-call ensures can express
is "a relation between the entry and exit points of this call". Direct refinement works if and only if
**the return point of every call lies on some action boundary** (call boundaries ⊇ action boundaries). Each
of the eight patterns is a way of breaking this condition.

**The "honest α" constraint**: the abstraction function may lie about **private state** (rewind), but must
not misreport **effects that have been observed**: messages already on the wire, bytes already written to
disk. A "refinement" that misreports the I/O history proves nothing. `examples/deposit/no_direct.rs` turns
the nonexistence of α under this constraint into a machine-checked theorem.

**The window principle** (the common root of Patterns 1, 2, 3 and 8, and the dynamic form of the
criterion): once an action is split across several fns, there is a **window spanning a return** between
"starting the work" and "finishing it". During the window, control is in the caller's hands, and what gets
inserted is decided by the external environment (event loop, timers, network), which the library has no say
over. So **interleaving is not a mere possibility; it is part of the input space**. Being single-threaded does
not help: a single thread only guarantees that there is no interleaving within one call (which is why nested
helper chains are safe), and once an action is split across calls, interleaving merely coarsens from the
instruction level to the call level. An implementation can perfectly well eliminate the window defensively
(for example, by flushing before settle), but only by surrendering scheduling freedom (module ownership,
batching cadence, I/O context). Real systems do not pay that price, so the window is usually open. The
precise characterization in a single-threaded world: **an action is atomic in the impl ⟺ all of its effects
are enclosed by a single top-level call** (i.e., the `fully_closed` exit discipline). What gets inserted into
the window determines which level of machinery is needed:

| Window contents | Specimen | Machinery needed |
|---|---|---|
| Empty (the caller happens not to insert anything) | `deposit` | Open segments |
| Actions of the same kind, mutually commutative | `deposit_batch` | Group labels + factorization (zero swaps) |
| Actions of different kinds, non-commutative | `deposit_settle` | Mover table + explicit swaps + data-locked ordering |

This yields the most concise reading of the refinement proof: **what the proof establishes is the
restoration of atomicity**. The impl really does give up atomicity (a concession to performance), and the
log proves that the non-atomic execution is equivalent to some atomic one (a promise to its users); in
other words, linearization over call-level interleavings.

---

## 1. Eight failure patterns

### Pattern 1: Deferred effects / split ownership of computation and execution

**Symptom**: effects do not happen where they are computed. The library works out "what to persist, what to
send", and the host (the application) carries it out at a time of its own choosing.

**Instances**:
- The `Ready`/`Advance` loop of etcd/raft and raft-rs: `step()` only modifies memory and **accumulates the
  responses in `r.msgs`**; `Ready()` hands them over; the application persists and sends; `Advance()` closes
  out the round. A single spec step, `LFollowerAppendEntries` (update ∧ persist ∧ respond), is scattered
  across five calls that cross the library/application boundary.
- Every callback- or queue-driven protocol library.

**Where it breaks**: the return point is stuck halfway through a step. All three candidate ensures are false
("no step taken": the state has changed; "one full step taken": the effects are incomplete; "half a step":
the spec has no vocabulary for it). If all of the split effects are private, a rewinding α can still save the
day (`examples/deposit/direct_deferred.rs`, machine-verified); but once some **observable output** has
already gone out during the first call, no honest α has anywhere to map to (`examples/deposit/no_direct.rs`,
a machine-verified nonexistence result).

**How the log handles it**: an open segment carries the debt across calls and settles it at Close. ✅
Existing mechanism (`examples/deposit/bank.rs`).

### Pattern 2: Persistence-ordering constraints (WAL-before-ack, group commit)

**Symptom**: in the spec, "change state ∧ respond" is atomic. The implementation must persist before
replying (promising and then forgetting is a protocol error), and to amortize fsync it merges the
persistence points of N clients into a single group commit, so the reply to command i happens inside the
fsync callback triggered by command j.

**Instances**: the WAL of every database; Raft persisting HardState before VoteResponse/AppendResponse;
etcd's batched fsync; InnoDB group commit.

**Where it breaks**: a variant of Pattern 1's wall (an action split across a return; call it W1 below), and
harder than the message case. "Persisted but not yet acknowledged"
is a long-lived intermediate state, and **crash recovery is a real observer that can cross-examine it**:
bytes on disk cannot be rewound. On top of that, attribution is scrambled (a reply hangs off a call
triggered by someone else).

**How the log handles it**: open segments + group labels (group commit is exactly the flush shape of
`deposit_batch`). ✅

### Pattern 3: Batching + pipelining

**Symptom**: one call processes N items (N determined by runtime data), and the tail of one batch overlaps
with the head of the next. The whole point of batching is to let stages overlap, so batching inevitably
brings interleaving.

**Instances**: batched delivery through `Ready.CommittedEntries` (`MaxCommittedSizePerReady` forces splitting
into batches); a single AppendEntries message carrying N entries; TiKV raftstore's pipelined apply /
async-io.

**Where it breaks**:
- **Variable arity**: a disjunctive contract for a fixed N (one disjunct per arity + k−1 ∃-quantified
  intermediate states) becomes an infinite disjunction when N depends on data, which is syntactically
  impossible. The escape hatch is a star-closure predicate (recursively, "take some number of steps"), but
  look closely at its shape: initial state + action sequence + step-by-step fold + ∃ chain of intermediate
  states. **That is exactly replay + is_behavior.** To express variable arity, direct refinement is forced to
  hand-roll a private trace object: in the proof, the loop invariant has to carry a chain of ghost states
  (= a hand-maintained log); every downstream consumer has to redo the induction; and it still only rescues
  the case where "all N steps fall entirely within one call".
- **Interleaving**: with several debts in flight, there is no consistent choice of rewind direction; when an
  action in the batch spans the start or end of a call, the head and tail of the star chain do not sit on
  this call's old/new.

**How the log handles it**: Close is recorded one action at a time, so arity appears in no mechanism at all;
group labels + a commutative vocabulary + the serialization theorem handle interleaving. ✅
`examples/deposit_batch/` (28 verified items, including the serialization theorem).

### Pattern 4: Information destruction (snapshot / compaction / GC)

**Symptom**: **the implementation forgets what the spec remembers**. The spec's log is unbounded and
complete; the implementation truncates its log, keeping only a snapshot + a tail; session tables and dedup
tables are periodically purged; LSM compaction discards old versions.

**Instances**: Raft log compaction + InstallSnapshot; RSL's log truncation point
(`CRemoveVotesBeforeLogTruncationPoint` in this repository); RocksDB compaction.

**Where it breaks**: a textbook case of a **missing history variable**. α is a function of the current
concrete state, but part of the spec state (the complete log prefix) has been **deliberately destroyed** by
the implementation, and α cannot conjure up deleted information. Direct refinement has to bolt on a ghost
retention area, added by hand at every point of destruction.

**How the log handles it**: immune by construction, since the log is that ghost retention area: the
truncated history is kept verbatim in the closed prefix. This is the most direct payoff of "the log = a
systematic history variable". ✅

### Pattern 5: Late decisions (late choice / linearization points that depend on the future)

**Symptom**: a spec step contains a nondeterministic choice, and the implementation learns what was chosen
only much later.

**Instances**: concurrent queues whose linearization points depend on the future (the Herlihy–Wing queue is
the classic counterexample); in consensus, "which proposal is eventually committed" is decided by a quorum
that arrives in the future; election ties are resolved by later messages.

**Where it breaks**: it needs a **prophecy variable**. Abadi and Lamport proved that without one, a
refinement mapping may fail to exist; Iris later mechanized prophecy precisely because there is no way
around it. As a function of the current state, α is forced to place its bet early, and on the execution
branches where the bet is wrong, refinement is false.

**How the log handles it**: **the label is attached only at Close**. What the action is and what its
parameters are get announced once all the information is in; the period during which the segment is open is
precisely the window in which "the prophecy has not yet been revealed". ✅ The least conspicuous yet deepest
move in the design of the log.

### Pattern 6: Speculative execution + rollback

**Symptom**: the implementation optimistically goes ahead, and undoes the work if validation fails. The spec
has no "undo" action; states on the speculative path lie on no spec behavior.

**Instances**: optimistic-locking retry loops; speculative apply (rolled back on conflict); rolling back the
opener of a no-op group under contract ① of the ghost log is its minimal form.

**Where it breaks**: a variant of W1. The spec does not recognize speculative intermediate states; α has to
hide the speculation, which is impossible if the speculation has **observable side effects**.

**How the log handles it**: clean undo is covered by rolling back a no-op group ✅; speculation with
observable side effects is a deferred item, not yet covered ⚠️.

### Pattern 7: Message-layer mismatch (coalescing / piggybacking / retransmission / session dedup)

**Symptom**: spec "sends" do not correspond one-to-one with packets on the wire. Heartbeats piggyback the
commit index (one packet carries the output of two spec actions); retransmission (one spec send appears N
times); session dedup (client retries never exist in the spec, and the implementation filters them with a
reply cache).

**Instances**: Raft heartbeat piggybacking; application-level retransmission; **IronRSL's reply cache** (in
this repository).

**Where it breaks**: α's coupling to the network must be a **quotient mapping** (the wire history modulo an
equivalence relation for coalescing/duplication), with a separate quotient for each optimization. The
contract can be written but is extremely brittle: change the optimization and everything starts over.

**How the log handles it**: a Send entry records the **semantic message**, not the wire packet (the
instrumentation point is placed at the semantic send); coalescing/retransmission at the wire layer is left to
the network model (the spec network already allows loss/duplication). ✅ Partly by mechanism, partly by
instrumentation conventions.

### Pattern 8: Read-path bypass (ReadIndex / lease read)

**Symptom**: read requests bypass the log. ReadIndex: record the current commit → wait for applied to catch
up → answer from the state machine; a single "read action" spans three phases and arbitrarily many calls.
Lease reads additionally depend on clocks.

**Instances**: etcd's ReadIndex and lease read; TiKV local read.

**Where it breaks**: it spans calls (W1), and the guard is "applied ≥ the recorded index" (fortunately
monotone, so its stability is benign); leases bring in **timing assumptions** outside the spec, which
already lie beyond the boundary of safety refinement.

**How the log handles it**: an open segment can carry the ReadIndex shape ✅; the clock axioms of leases have
to be added by any refinement method, so they are not a debt peculiar to the log ⚠️.

---

## 2. Theoretical synthesis: eight patterns, three ingredients

Abadi–Lamport (1991): the existence of a refinement mapping in general requires adding history variables +
prophecy variables. Lipton (1975) supplies the third ingredient: movers (commutation) to handle
interleaving. Seven of the eight patterns fall into these three cells (Pattern 7 is the exception; see the
note below the table), and the log's three mechanisms fill exactly one cell each:

| Missing ingredient | Patterns covered | How direct refinement patches it | Corresponding log mechanism |
|---|---|---|---|
| **history** (the past is forgotten / spans calls) | 1, 2, 4, 6 | Ghost bookkeeping added by hand at each site | Open segments + the closed prefix (the log itself) |
| **prophecy** (revealed only in the future) | 5 | Prophecy variables (notoriously hard to use) | Labels attached only at Close |
| **mover** (interleavings need serializing) | 3, 8 | Redo the linearization proof for each implementation | Group labels + commutative vocabulary + serialization theorem |

(Pattern 7 is α's network quotient mapping, and is absorbed by the instrumentation conventions.)

One structure keeps recurring: **every time direct refinement tries to survive, it is forced to grow one of
the log's organs**:
the ghost bookkeeping hand-added in cross-call scenarios = the summary of an open segment (seg_state/seg_sends/seg_trigger);
the `pending` that a rewinding α borrows = a history variable the implementation happens to carry;
the star predicate + ghost state chain forced by variable arity = replay + the boundary trace.
The only difference is whether these organs are private property, hand-rolled separately at each site, or
shared infrastructure, built once, with a theorem library, and able to drop to the weaker tiers, static
analysis or runtime checking (③a/③b).

---

## 3. The machine-verified evidence base

### 3.1 `src/examples/deposit/`: the single-flight spectrum (27 verified items)

A single atomic action `LDeposit(v) = v>0 ∧ balance'=balance+v ∧ sent'=sent+[Intent(v),Receipt(v)]` (both
messages are sent atomically), in a four-tier spectrum:

| Tier | Implementation shape | Direct refinement | File |
|---|---|---|---|
| A | All effects in one call | ✅ Naive α, one-line ensures | `direct.rs` |
| B′ | Private writes split, messages not split | ✅ Rewinding α (may lie about private state) | `direct_deferred.rs` |
| B | Observable output split across two calls | ❌ No honest α exists (proved) | `bank.rs` + `no_direct.rs` |
| — | Same as B, certified by the ghost log | ✅ | `bank.rs` |

The core theorem, `no_direct::theorem_mid_state_has_no_abstraction`: in no reachable spec state does the
emission history end with an orphan Intent, so the return point of `deposit` (where the emission history
does end with an orphan Intent) has nowhere to map under an honest α. At that same moment, `log_inv` holds as
usual (the log is bookkeeping, not abstraction: the open segment "holds" the orphan Intent without claiming
that any spec state contains it).

**The dividing line**: whether direct refinement lives or dies depends not on "whether the action is split"
but on "whether the **observable output** is split". Internal state can be rewound; a message that has
already gone out cannot be taken back.

### 3.2 `src/examples/deposit_batch/`: the interleaving extension (28 verified items)

The solution to Pattern 3 consists of three cooperating extensions:
1. **The network becomes a multiset** (batching reorders emissions across actions, so with a Seq network not
   even the final state refines; a TLA network is a set anyway);
2. **Group labels + incremental entries** (`Add(g, δ)` rather than absolute values, because absolute values
   bake in the effects of other groups; commutativity is designed into the vocabulary, not proved after the
   fact); a segment = a group projection and is no longer required to be contiguous;
3. **The serialization theorem**: the real log is left untouched (it is what ③b checks), and "commutation"
   is packaged on the ghost side as an erasure factorization, `lemma_erase_facts` (the total ledger = the
   ledger with g removed ⊕ the net effect of g; this is equivalent to bubbling the group to the end with
   adjacent swaps, with a single induction replacing a quadratic number of swaps). `theorem_log_refines`
   peels off one closed group per step, recurses, and splices the peeled-off group into one atomic step. The
   serialized log is never materialized; `LDeposit(replay(sub), replay(log), v)` is assembled directly from
   the factorization facts.

**Measured distribution of the burden**: what is new at the implementation layer = group-number bookkeeping
(annotation, not proof) + the loop invariant for flush; the closing obligation per group is the same as in
the single-flight version (one call to `lemma_push_close` + three preconditions). The log layer pays once
for 5 erasure/factorization lemmas + the serialization theorem, blind to the implementation.

**Honest limits**: in this specimen, every pair of entries commutes unconditionally (int increments +
multiset insertions), and the guard (v>0) does not depend on state. A protocol-level version needs two more
things: **conditional commutation** (disjoint footprints, per-key map increments; most side conditions are
discharged automatically by SMT) and **guard stability** (rely-guarantee: a guard stays true under
interference from other groups' effects, e.g., a quorum count that only ever increases. Most of Raft's key
guards are monotone: term, commit, applied, match; this is the deeper reason the protocol is friendly to
interleaving). This is the only substantive new burden at the implementation layer in the interleaving case,
estimated at a constant factor (×1.5–2), not an order of magnitude.

### 3.3 `src/examples/deposit_settle/`: explicit swaps (37 verified items)

This specimen realizes the hard half of "conditional serialization". The spec gains one action, `LSettle`, which sweeps
out the entire balance and resets it to zero (merchant settlement, i.e., read-and-clear; real-world
relatives include a cash register's end-of-day count, rolling over statistics counters, read-to-clear
registers, and draining a buffer). `balance := 0` is an **absolute write**: `[deposit 5;settle]` sweeps out
5, while `[settle;deposit 5]` sweeps out 0. The effects do not commute, and no vocabulary can absorb the
difference (reads can be tamed by "recording the observed value in the entry", and the settle entry does
record the amount swept out; **writes cannot**, since executing one at a different position gives a
different result). The factorization shortcut is therefore dead (demonstrated by
`lemma_add_settle_no_commute`), and the proof can only move entries one cell at a time:

- **Mover table** (`lemma_apply_mover_commute`): `Send`/`Close` commute with everything; `Add`/`Settle` are
  non-movers and do not let each other pass;
- **Explicit swap loop** (`lemma_mover_past_block`): a mover is moved past an entire block, one adjacent swap
  per induction step, an operation the previous two specimens never performed;
- **Data-locked ordering**: the serial order is dictated by the actual order of the non-movers (Close no
  longer orders freely); `settle_accurate` pins the recorded amount to the balance at the entry's real
  position, and during peeling, "movers do not touch the balance" is used to translate it to the serial
  position.

The impl runs the typical race: a deposit is credited while its receipt is still owed → the settlement
sweeps that money away along with everything else → the receipt is sent afterwards. The theorem serializes
this as "deposit first, settle after" (the only order the data allows), with the receipt bubbled past the
settle block. The negative example holds as well: two non-movers of one group straddling a settlement ⟹ no
legal serialization ⟹ the method correctly rejects it. A commutative world has no interleaving to reject;
this one does, and that is what gives this "conditional serialization" specimen its substance. This log
layer is strictly stronger than the batch scenario requires (it handles arbitrary interleavings of multiple
deposits + multiple settlements; Add↔Add never needs to be swapped, since only movers are moved).

### 3.4 The objection "why not split the spec?" and our response

The strongest standard objection: "These three effects do not happen instantaneously in the first place, so
it is more reasonable to split them into several actions."

**The criterion**: is the intermediate state **an interface of the protocol** (the outside world observes it
and acts on it, and it has its own correctness story, e.g., prepare in 2PC, or committed-but-not-applied in
Raft), or **an implementation tactic** (a deferral artifact that clients should not rely on)? Interface →
splitting is legitimate (both sides accept the commit | apply cut). Tactic → splitting just hides the cost:
the spec forks along with the implementation (all amortization is lost); implementation state leaks into the
spec (pending buffers); everything downstream gets more expensive (state-space blowup, restated invariants,
redone model checking); and **the proof obligation merely moves**: the atomic story that clients want still
ultimately needs a refinement from a fine-grained spec to the atomic spec, whose content is exactly the same
Lipton reduction.

**The structural answer**: the spec's granularity is determined by protocol semantics, the implementation's
by engineering. The two are always misaligned, and the implementation can always cut more finely than any
fixed spec granularity (asynchronous apply, response queues, batched fsync). Re-cutting the spec to chase the
implementation is an infinite regress; the log's position is to **stop cutting** at the semantic granularity
and let open segments absorb the remaining misalignment. For Raft, a real target, the objection collapses on
its own: the atomic spec is the community's TLA spec, which has been model-checked and has safety proofs
resting on it, and is not something we are in a position to redesign.

### 3.5 A concrete case in Raft: AdvanceCommitIndex and the Apply pipeline

Walk through the etcd shape with "a client submits Put(x=3), which becomes log entry 7":

```
call 1..k   step(AppendResponse)×N   lib: update match_index
call k      step(...)                lib: quorum reached → committed = 7 (in memory only, contained in the call ✅)
   ═══ arbitrarily long "committed, not applied" window (a protocol interface state, with its own lag metric) ═══
call k+1    Ready()                  CommittedEntries = [5,6,7] handed to the app as one batch
call k+2    app: apply(5..7) + reply to each client (real etcd applies asynchronously, split over further calls)
call k+3    Advance()
```

The commit | apply split is legitimate (it is an interface state), and the spec already splits there. But
three mismatches remain after the cut: Apply itself spans calls (the boundary between apply and respond
fails the interface criterion, so cutting there is illegitimate); batch arity is variable (one Ready settles
N Applys); and pipelining interleaves (the application is still applying [5..7] while the library has
already advanced commit to 9). The guard of Apply(i), "i ≤ commit_index", is monotonically stable: a benign
instance of guard stability.

---

## 4. Deferred items (an honest list)

- **Speculative execution with observable side effects** (the hard half of Pattern 6): the existing no-op
  rollback covers only clean undo.
- **Clock assumptions of lease reads** (Pattern 8): beyond safety refinement; requires explicit timing
  axioms (the same holds for any method).
- **Conditional commutation: half delivered.** Explicit swaps (pairwise movers + bubbling + data-locked
  ordering) were realized in deposit_settle (§3.3). The other half that remains is **state-dependent guards**
  (e.g., withdraw's `balance ≥ v`: the effects still commute, but finding a legal serialization order becomes
  a constraint-satisfaction problem, requiring a rely-guarantee-style guard-stability argument); the
  candidate specimen is deposit+withdraw. Beyond that lie "state-dependent observations" (echoing the
  balance back: equality constraints pin down the order). The dividing line is settled: **reads can be tamed
  by recording (turned into ordering constraints); writes cannot (they must be swapped)**.
- **Multi-threaded instruction-level interleaving**: a deferred item in §8 of the design document.

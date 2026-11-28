# Ghost-log Proof Framework: From Effect Records to Valid Action Segments

Design dated 2026-10-13. This document develops contracts and composition theorems from the two main proof obligations. It is a target design for proof refactoring; the formulas and interfaces use mathematical or Verus-style pseudocode. The small experiment in §8 verifies the core composition theorem and simplified instances of three implementation patterns. That section records the correspondence and differences between the design and code; the production case-study proofs had not yet migrated at that stage. Section 9 defines contracts for concurrent steps and the additional reasoning needed across steps. Sections 10–12 describe verified instances with one writer, multiple writers, and row-level locks.

**The entire log remains coupled to the implementation. Closing an interval proves that its effects form valid action segments, and a shared theorem composes the closed portion into a spec execution.**

Protocol state, execution progress, and phases are derived from the log rather than maintained as independently mutable ghost state. Local history snapshots preserve established facts; permission tokens control who may append records. Neither should become a second source of protocol state.

Contracts define what each part must establish. `Couple` is a predicate relating the implementation to its log, maintained as an invariant by the relevant functions. `Exchange/Segment/Close` state the premises and conclusions for exchanging effects, certifying segments, and closing an interval. The idea borrowed from Lion is to make proof obligations and their composition precise. The objects and contracts themselves come from the ghost-log proof structure.

## 1. Objects and the overall goal

The framework uses the following objects:

| Object | Meaning |
|---|---|
| `c : C` | Concrete program state, including opaque components constrained through interface contracts |
| `H : Seq<E>` | The object’s shared effect log; contracts determine the recording granularity and correspondence to execution, and may permit appending a whole group at once |
| `boundaries(H) : Seq<int>` | Certified closing positions derived from the `Close` records in `H`: 0 and the position after each `Close`. They are not stored separately; the log is the sole history |
| `Mark` records | Host-boundary events such as handing out a Ready and its hard state, reporting persistence, physical transmission, compaction, installation, crashes, and recovery. Marks change no replay state and belong to no action segment; at a closed boundary they extend the closed prefix. The examples’ `Tau` segments correspond to these records in the core library |
| `x : S` | Protocol state obtained by replay, possibly containing partial updates from an action |
| `s : S` | A state of the atomic protocol spec |

Replay and the spec use the same state type `S`. The names `x` and `s` distinguish values by their role: a replay result and a state in the corresponding spec execution. Fix an initial state `s0` satisfying `InitS(s0)`. Replay may update only some fields, so having type `S` does not imply that `x` is reachable through complete spec actions. Action validity is established when the interval closes.

`Couple(c,H)` connects the log to the actual data layout, operating mode, and opaque storage. A view `view(c)` can extract information still present in the code. The log supplies evidence for history that has been compacted away—for example, past append records that explain the current snapshot.

### 1.1 Individual effects: enabledness, updates, and observations

Let `e : E` be an effect record, such as `Persist(v)`, `SendAck(k)`, or `Receive(m)`. Let `o : O` be a chosen external observation, such as a message delivered to a client. The protocol defines `enabled/apply`. Replay uses the spec’s observation function `obsS`, written here as `obsE`:

```text
enabled : S × E → bool
apply   : S × E → S
obsE    : S     → Seq<O>
obsE(x) = obsS(x)
```

**`enabled(x,e)` states whether effect `e` is allowed in effect state `x`.** It gives the conditions for one effect. Sending `Ack(k)`, for example, needs a corresponding durable append; receiving a message needs evidence of a prior send. This is a local effect check, not a requirement that the effect already constitute a complete spec action.

Each implementation function that appends records must establish these conditions for every new event to preserve `Valid`. Writing a condition into `enabled` does not prove that the code satisfies it.

`Couple` and component contracts constrain the current representation, operating mode, and actual storage guarantees. Auxiliary history predicates express provenance relationships between records, as described in §3.

**`apply(x,e)` defines the state after applying effect `e` to `x`.** For example, `Persist(v)` appends logical data, `SendAck(k)` adds a message to the send set, and `Receive(m)` extends the receive history. These are mathematical state updates, not physical disk writes or network transmissions. The first main obligation connects the records to actual operations.

Together, the two functions define a valid effect step:

```text
x --e--> x' is valid iff:
    enabled(x,e) ∧ x'=apply(x,e)
```

**`obsE(x)` extracts the complete external observation sequence up to replay state `x`.** It is the same function as the spec’s `obsS`; it changes no state and creates no observations. If observations are client message deliveries, it returns the accumulated delivery sequence. A send can change the send set without extending that sequence until delivery occurs.

Observation data is part of `S`, updated by `apply` and extracted by `obsE`. The effect model must satisfy `obsE(s0)=[]`, and valid effects may only append observations: whenever `enabled(x,e)` holds, `obsE(x)` is a prefix of `obsE(apply(x,e))`. This retains the full ordered observation history, not just the latest output.

### 1.2 Logs: replay, validity, and observations

A log `H` contains a sequence of effects, replayed from an initial effect state `x`. The definitions above induce three functions:

```text
Replay : S × Seq<E> → S
Valid  : S × Seq<E> → bool
Obs    : Seq<E>     → Seq<O>
```

**`Replay(x,H)` applies the effects in order.** An empty log leaves the state unchanged. For an appended record, replay the previous log and apply the new effect:

```text
Replay(x,[])       = x
Replay(x,H ++ [e]) = apply(Replay(x,H),e)
```

**`Valid(x,H)` checks that each effect is enabled when its turn comes.** It uses `Replay` to obtain the effect’s pre-state and then checks `enabled`:

```text
Valid(x,[])       = true
Valid(x,H ++ [e]) = Valid(x,H) ∧ enabled(Replay(x,H),e)
```

Computing a replay state does not establish validity. `Replay` computes the result; `Valid` checks that the effects are allowed in that order.

**`Obs(H)` extracts the log’s observations.** With a fixed protocol initial state `s0` satisfying `InitS(s0)`, define:

```text
Obs(H) = obsE(Replay(s0,H))
```

Replay the log, then read the resulting state’s complete observation sequence. `obsE` takes a state; `Obs` takes a log.

**Interface difference recorded 2026-10-16.** In the production `ghost_log_core`, `replay_from` folds only `Set` records. `Send/Recv` do not enter the replay state; sends are projected separately through `seg_sends` and the `Send` records. Thus equal replay states do not imply equal send observations in that core. The I/O side is supplied separately by the input/output binding obligations in §5.3 (`wire_ok`, `sends_recorded`, `queue_ok_seq`); see also §8.1.

### 1.3 An example

This example observes client deliveries and uses three effect-state fields: a logical sequence `L`, a send set `sent`, and an accumulated receive sequence `received`. `Persist(v)` denotes a confirmed persistence effect. The corresponding request and the evidence that storage succeeded are omitted here; a concrete proof must establish both.

Define the message effects as follows:

```text
enabled(x,SendAck(k)) = 1<=k<=len(x.L) ∧ Ack(k)∉x.sent
apply(x,SendAck(k))   = insert Ack(k) into x.sent; leave all other fields unchanged

enabled(x,Receive(m)) = m∈x.sent
apply(x,Receive(m))  = append m to x.received; leave all other fields unchanged

obsE(x) = x.received
```

Starting from the empty state, assuming the request and successful persistence have been justified:

| New effect | Replayed `L` | Replayed `sent` | Replayed `received`, the current observation |
|---|---|---|---|
| Initial state | `[]` | `{}` | `[]` |
| `Persist(10)` | `[10]` | `{}` | `[]` |
| `SendAck(1)` | `[10]` | `{Ack(1)}` | `[]` |
| `Receive(Ack(1))` | `[10]` | `{Ack(1)}` | `[Ack(1)]` |

For this log, `Replay` returns the final row’s state, `Valid` checks the premises for persistence, sending, and receiving, and `Obs` returns `[Ack(1)]`.

If `SendAck(1)` is recorded immediately in the empty state, `apply` can still compute a state containing that acknowledgment. But `enabled` is false, so `Valid` is false. The record cannot explain a valid execution.

### 1.4 The spec and the overall goal

The spec defines initial states with `InitS(s)`, valid actions with `NextS(s,a,s')`, and the complete observation sequence through state `s` with `obsS(s)`. Environmental behavior, including request arrival and message delivery, is also described by spec steps.

Split the current actual log into:

```text
H = F ++ U
F: the certified closed prefix
U: the open tail
```

Closing is itself recorded. The effect type `E` includes `Close`, which changes no state, produces no observation, and is always enabled (`apply(x,Close)=x`, `enabled(x,Close)=true`). Closing positions are derived from the log:

```text
boundaries(H) = [0] ++ [ i+1 | H[i] = Close ]
```

This sequence is nonempty, starts at 0, is strictly increasing, and contains no position beyond `len(H)`. These properties follow from the definition; they are not separately maintained conditions. Let `b=boundaries(H).last()`, so `F=H[..b]` and `U=H[b..]`. The raft-rs ghost log follows this approach: `Close` and persistence marks are log records, with no second history outside the log.

**Interface difference recorded 2026-10-16.** The core’s `last_boundary` handles one additional case: a `Mark` immediately following a boundary extends the closed prefix. Such marks represent host events, including a Ready handed out by raft-rs. A certificate uses the prefix before the Ready mark. For logs containing only Close boundaries, the two definitions agree.

**What “the sole history” means (clarification added 2026-10-16).** `H` is a node’s *certified explanation* of its execution, not a literal record of every write. Its connection to the code is governed by four obligations, rather than a requirement that every record occur in the exact order of its corresponding concrete effect:

1. *State.* Maintain `Couple(c,H)` at the agreed access boundaries. For a direct representation, this may be `Replay(s0,H)=view(c)`; with fine-grained concurrency, each owner restores the relation for its protected part (§3, §12). The interface determines whether the whole log must be closed (§5.3). Recording times must respect these boundaries and the observation contracts: raft-rs records during execution; Mako appends a whole group at the end of a call and proves its shape; Kad records routing-table maintenance at the next entry point that accesses the table (`catch_up`, the deferred-recording rule in §8.1).
2. *Outputs.* Every message the code actually emits corresponds to a `Send` in the log, with equal contents under the message view (raft-rs `wire_ok`, Mako `sends_recorded`, Kad `queue_ok_seq`). This implication is one-way. The log may contain sends never physically emitted: Mako records one reply per batch component but sends only the last. The composition theorem’s causal premise requires only that actual deliveries be a subset of recorded sends; the extra sends are never delivered.
3. *Inputs.* Every message consumed by the code corresponds to its segment’s `Recv`, or to the payload in its `Close` label, with equal contents under the message view. Inbound axioms such as KG2 provide this correspondence.
4. *Intermediate states.* Logical intermediate states introduced by batch expansion, and additional `Send` records, belong to the explanation. They need not each occur as concrete execution states or sends.

Read “ordinary events record actual effects” in §3 through these four obligations. Items 2 and 3 bind parameters and contents; item 1 binds state. Ordering is interpreted at segment granularity.

Initially `H=[]` and `boundaries([])=[0]`. After discharging the `Close` contract, append a `Close` record to `H`; `boundaries` gains one position. Ordinary effect records are not `Close`, so appending them does not change the boundaries.

The goal is for the entire log `H` to faithfully describe the code’s current protocol state and effects, while the closed prefix `F` can be organized into a valid spec execution. Complete action boundaries establish the state correspondence and preserve observations. If the final spec state is `s`, then:

```text
Obs(F) = obsS(s)
```

The open tail `U` may contain unfinished actions. It must still maintain coupling and local effect conditions, and its actions must be justified when it closes. The base framework does not require completing every open tail into a full spec execution.

This conclusion concerns `F`. Boundary contracts connect the current execution to it at external interactions, recovery, and other agreed boundaries; see §5.

## 2. The two main obligations and their contracts

```text
Concrete program state c
    │ ① Faithful recording and state coupling
    ▼
Entire actual log H = F ++ U
    │ ② Certify closing intervals and compose the closed portion
    ▼
A valid spec execution corresponding to F
```

Both relations take a log and the corresponding state:

```text
Couple      : C × Seq<E> → bool
MatchesSpec : Seq<E> × S → bool
```

The implementation defines `Couple(c,H)`, relating concrete state to the log. The framework defines `MatchesSpec(H,s)` uniformly as `Replay(s0,H)=s`. The following sections explain how the two obligations establish and preserve coupling and closed-prefix validity. Section 5 combines them into the `Inv` maintained by implementation operations.

The basic interfaces are:

| Contract | Required guarantee |
|---|---|
| `Couple` | Implementation state corresponds to the entire actual log; relevant functions maintain the relation together |
| `Exchange` | Adjacent events meeting the commutation condition remain valid when swapped and produce the same replay state |
| `Segment` | A complete effect segment implements a valid spec action or a stutter |
| `Close` | Use segment evidence, plus exchange evidence when needed, to close the current open tail and append a `Close` record |

`Close` combines the local rules into an implementation-facing closure interface. A directly implemented complete action may need no exchange; a batched implementation may certify several action segments in one closure.

Code proofs, existing lemmas, or declared environment contracts must establish every premise. The implementation must also show that its agreed interface boundaries meet the corresponding closure and publication conditions. Completing open prefixes is an optional extension in §7.

## 3. First obligation: the coupling contract

`Couple(c,H)` is a Boolean predicate relating concrete state `c` to the entire actual log `H`. Establish it initially and preserve it at agreed access boundaries: function handoffs for exclusive code, permission handoffs for concurrent code. The framework is parameterized by this predicate; each implementation supplies its definition:

```text
Couple : spec fn(C, Seq<E>) -> bool
```

The relation covers state that affects protocol behavior, including ordinary fields, compacted representations, storage evidence, and pending outputs. It can refer to past log records and describe intermediate states of unfinished actions.

Use one main `Couple` for a system, maintained by its relevant functions. Its definition can use views, auxiliary predicates, and phase cases. In raft-rs, for example, the core relation is `state_view(c)=Replay(s0,H)`; additional predicates express the representation and provenance needed for snapshots or recovery. The concrete data structures and interfaces determine these relations.

Ordinary log events record actual effects; `Close` records a completed proof and asserts no new runtime effect. Each exclusive or atomic append establishes `H'=H++Δ` and restores the corresponding coupling relation. Other threads may append during the enclosing critical section (§9). Actual code and component contracts determine the parameters and results in `Δ`, including allowed success, error, and failure outcomes. Precision follows the four obligations in §1.4: record `Receive(m)` for an actual receipt of `m`; bind each actual output to a content-equal `Send`; treat within-segment write order and batch-expanded intermediate records as part of the explanation. Equality of final states alone cannot establish accurate I/O recording, which is why §5.3 includes output binding.

Prove the affected parts of the relation and reuse preservation lemmas for the rest. For example, a term-only update can reuse the snapshot relation when the concrete snapshot, replayed logical log, and referenced version evidence are unchanged. Such reuse must follow from the actual dependencies of the predicate.

**With fine-grained concurrency, ownership determines which part of coupling a thread maintains.** For an exclusively owned partition `R`, write its local relation as `Couple_R(c_R,H)`. For a direct representation, at permission handoff boundaries:

```text
Couple_R(c_R,H) ≜ view(c_R) = Replay(s0,H)|R
```

`|R` projects the replay state onto partition `R`. All threads still use the same complete log; the local proof compares its protected data with the corresponding part of that replay. If permitted actions by other threads leave this part unchanged, the exit relation can also be established by replaying this step’s `Δ` from the local logical state at entry. `Δ` alone does not supply that initial state.

Partition permissions and the shared-log invariant organize the overall coupling relation. A thread restores only the part it opened; another thread may still be modifying its own partition, so not every concrete field must equal replay at that instant. Shared fields and cross-partition relationships must also be protected and preserved. Disjoint memory alone does not discharge those obligations. Section 12 gives a concrete decomposition using row permissions.

The common interface is `Couple` and its preservation obligation. The implementation supplies the predicate and its maintenance lemmas.

The code must also establish and preserve `Valid(s0,H)` and an auxiliary history predicate `I(H)`:

```text
I : spec fn(Seq<E>) -> bool
```

`Valid` checks `enabled` for each effect in its replayed pre-state. `I` records provenance and identity relationships within the log, such as which request an output answers or which installation record identifies a version. Supply `I` as needed; it may be `true` when no additional history conditions are required.

`I` examines only the log. Guarantees about current RAM, operating modes, actual storage contents, and recoverable versions still belong to `Couple(c,H)` and component contracts. This first layer preserves coupling and accurate recording over the entire log, including any open tail.

## 4. Second obligation: close intervals and compose action segments

### 4.1 `MatchesSpec`: equality of replay and spec state

Both replay results and spec states have type `S`, so the framework defines:

```text
MatchesSpec(H,s) ≜ Replay(s0,H)=s
```

Applying the log’s effects in order produces exactly `s`. The definition is generic in event type `E`, state type `S`, and effect function `apply`; it does not require a separate state-comparison predicate for each protocol.

In a closure proof, `H` is a closed prefix or an interpretation prefix formed by complete reordered segments. The state `s` is constructed from the spec’s initial state through valid actions. `MatchesSpec` checks state equality; `InitS/NextS` establish that the spec execution is valid.

Replay and the spec use the same observation function, so state equality immediately gives:

```text
MatchesSpec(H,s) ⇒ Obs(H)=obsS(s)
```

An open tail can produce an `S` value with partial updates, still described by `Couple`; the base framework does not require it to be the endpoint of a valid spec execution. Intermediate states between complete reordered segments also have type `S`, but the code need not have visited them.

### 4.2 `Exchange`: reorder effects before closing an interval

At closure, if the recorded effects interleave action boundaries, use `Exchange` to reorder them before splitting them into complete action segments. If they already form valid segments, close directly with an empty exchange plan. Overlapping critical sections alone do not determine whether exchange is needed. `Exchange` is a generic proof template instantiated by event type; `P` is the interpretation prefix preceding the two adjacent events being swapped.

`TypedEvent` provides `encode()`, embedding a typed event into the common log type `E`. `ExchangeWith<E2>` extends that interface with a `can_swap` condition and a `prove_exchange` method for a pair of event types. The method must satisfy the same preconditions and postconditions as the template:

```text
proof fn Exchange<E1: ExchangeWith<E2>, E2: TypedEvent>(
    P: Seq<E>, e1: E1, e2: E2,
)
requires:
    Valid(s0,P ++ [e1.encode(),e2.encode()])
    E1::can_swap(P,e1,e2)

ensures:
    Valid(s0,P ++ [e2.encode(),e1.encode()])
    Replay(s0,P ++ [e1.encode(),e2.encode()])
        = Replay(s0,P ++ [e2.encode(),e1.encode()])
{
    E1::prove_exchange(P,e1,e2);
}
```

The protocol supplies and verifies rule instances for the relevant event-type pairs. At closure, the proof connects the typed events to the two actual records, establishes the premises, and calls—for example—`Exchange::<PersistEvent,SendAckEvent>(P,persist,ack)`. The template is written once; type parameters select a verified instance. Each call must still prove `can_swap` for its concrete prefix and arguments.

Different locks or keys do not by themselves imply commutativity. Check the events’ full effects and enabledness conditions, including observation order. Two events might update different rows but both append to one ordered reply sequence; swapping them would change replay. The event semantics determine both whether reordering is needed and which exchanges are valid.

If `E` is an enum, ghost wrappers for its event variants implement the typed interfaces; the log remains `Seq<E>`. Implementations sharing an event model can reuse its rule instances and the common composition proof.

For several exchanges, the implementation supplies a finite plan `p` that reorders interval `R` into `K`. Each step establishes the `Exchange` premises in the interpretation prefix at that point. Shared lemmas compose these calls.

Write `Reorder(P,R,p,K)` for this reordering evidence. Whenever the original log `P++R` is valid, it guarantees:

```text
Valid(s0,P++K)
Replay(s0,P++K) = Replay(s0,P++R)
```

The closure proof can therefore partition `K` and relate the resulting spec state back to the actual order `R`. Exchanges are confined to the interval being closed and produce only a proof-side interpretation sequence. The actual log and its certified prefix remain unchanged.

The premises for exchange and segmentation come jointly from provenance facts in the actual log `H` and the replay state of the current interpretation prefix `P`. Rules connect them by event or version identity and prove the needed relationships. Equal replay states do not automatically turn `I(H)` into `I(P)` for a reordered prefix.

**Implementation note, 2026-10-17.** The library’s deployed form of `Exchange` is at **segment granularity** (`src/protocol/ghost_log_defer.rs`). A `Seg` describes its opener, writes, sends, and label. `seg_holds(s, a)` requires the action to hold from `s`, its label to match the opener, and its send destinations to be valid. `commute(a, b)` requires their composed writes to agree in either order from every state, and each segment to hold after the other exactly when it held before—in effect, neither reads what the other writes. `lemma_swap_segs` implements the exchange rule for adjacent segments. Iterating it gives `lemma_defer`, the deferred-recording rule: if segment `d` actually precedes `segs` but is recorded afterward, and commutes with every segment in `segs`, then `log ++ d ++ segs` and `log ++ segs ++ d` yield the same certificate and replay state. Record-level `swap`/`reorder` remain at the end of the core, but this instance uses segment-level exchange. The first instance is Kad routing-table maintenance (§8.1, rule 2; `src/protocol/Kademlia/defer.rs`).

### 4.3 `Segment`: return a certified effect segment

After using `Exchange/Reorder` to arrange the effects, the closure proof selects a complete fragment `g`. `Segment` is instantiated by label type and returns a `CertifiedSegment` containing `events:Seq<E>` and a common `label` (`Act(a)/Tau`). Here `P` is the interpretation log preceding the segment, and `s` is its corresponding spec state.

Each label type implements `SegmentLabel`, supplying its premise `pre`, a method `prove` that establishes the action or stutter guarantee, and a label mapping `to_label()`. The instance proves validity; the common template constructs the returned segment:

```text
proof fn Segment<L: SegmentLabel>(
    P: Seq<E>, g: Seq<E>, s: S, label: L,
) -> (seg: CertifiedSegment)
requires:
    MatchesSpec(P,s)
    Valid(s0,P++g)
    L::pre(P,g,label)

ensures:
    seg.events=g
    seg.label=label.to_label()
    match seg.label {
        Act(a) => ∃s'. NextS(s,a,s') ∧ MatchesSpec(P++seg.events,s'),
        Tau    => MatchesSpec(P++seg.events,s),
    }
{
    L::prove(P,g,s,label);
    CertifiedSegment { events: g, label: label.to_label() }
}
```

The returned `seg` preserves the input fragment’s order. Its postcondition establishes a valid action or stutter in the given context `P,s`. Certification is a proved fact in that context; constructing a `CertifiedSegment` value alone does not certify it. Replay determines the state after the segment. `Close` still requires every segment to meet its guarantee at its own interpretation prefix before composing them.

The label type selects the proof instance; action parameters remain values supplied on each call. For example:

```text
AppendLabel(v,k) → Act(Append(v))
QueryLabel(q,n)  → Act(Query(q,n))
CompactLabel(j) → Tau
```

For example, `AppendLabel::pre` checks matching `Persist` and `SendAck` effects for one request, the request’s validity, and the index relationship. The protocol verifies the rule instance. A closure site establishes its concrete premises and calls `seg=Segment::<AppendLabel>(P,g,s,label)`, reusing the template and segment-composition proof.

Snapshot and recovery steps that preserve spec state are represented here as `Tau` segments, each with a label type supplying its premises and proof. In the shared core, they are recorded directly as `Mark` entries and do not form segments (§8). If recovery changes a spec field such as the node’s role, it corresponds to the appropriate recovery action instead.

### 4.4 `Close`: compose the evidence and advance the closed boundary

`Close` is a common composition template parameterized by the protocol’s events, state, and spec interface. It combines verified exchange and segment proofs without requiring separate instances for each event or label type.

Consider log `H` with last boundary `b=boundaries(H).last()`. `LogInv(H)` states that its closed intervals are valid (§4.6), and `s` is the spec state for the previous closed prefix. Closure covers the entire current open tail:

```text
F = H[..b]       // Previous closed prefix
R = H[b..]      // Nonempty interval to close
```

The implementation supplies an exchange plan `p` and a segmentation `G`. `G` contains the objects returned by `Segment` instances at their respective interpretation prefixes, with common event and label types. `flatten(G)` concatenates their `events`. Define the replay states at segment boundaries as `states[i]=Replay(s0,F++flatten(G[..i]))` for `0<=i<=len(G)`.

`Actions(G)` extracts the actions from `Act(a)` labels in segment order, omitting `Tau`. The relation `NextSeqS(s,actions,s')` means that the sequence of spec actions is valid from `s` and ends in `s'`. It is derived uniformly from `NextS`:

```text
NextSeqS(s,[],s')          ≜ s'=s
NextSeqS(s,[a]++rest,s')   ≜ ∃t. NextS(s,a,t) ∧ NextSeqS(t,rest,s')
```

`Close` has the following fixed contract. Its conclusions concern `H' = H ++ [Close]`; the caller subsequently appends that record to the actual log. Each call closes a nonempty open tail, hence `b<len(H)`. With no new effects, there is nothing to close.

```text
proof fn Close(H,p,G,s)
requires:
    LogInv(H)
    b < len(H)
    MatchesSpec(F,s)
    Valid(s0,H)
    Reorder(F,R,p,flatten(G))
    ∀i. 0 <= i < len(G) ⇒ match G[i].label {
        Act(a) => NextS(states[i],a,states[i+1]),
        Tau    => states[i+1]=states[i],
    }

ensures:  // For H' = H ++ [Close]
    boundaries(H') = boundaries(H) ++ [len(H')]
    NextSeqS(s,Actions(G),states[len(G)])
    MatchesSpec(H',states[len(G)])
    LogInv(H')
```

`Reorder` establishes valid reordering while preserving every record of `R`; an empty plan is the identity. The per-segment premises are the action or stutter guarantees established by the `Segment` instances. The implementation supplies these premises. The template inducts over the segments to derive `NextSeqS`, then uses replay equality to establish the state correspondence for `H'`, since `Close` does not change replay. Appending `Close` preserves the old adjacent intervals and adds only `H'[b..]`, whose action sequence has just been proved valid. This yields the new `LogInv`; observation correspondence follows from `MatchesSpec`.

For one `Act(a)` segment, `Actions(G)=[a]` and the execution guarantee is `NextS(s,a,states[len(G)])`. Several action segments yield a valid action sequence. If every segment is `Tau`, the spec state is unchanged.

The caller then appends `Close`, leaving concrete state unchanged. The marker’s `enabled/apply` definitions establish that `Valid` is preserved and replay is unchanged. The implementation must additionally preserve its own `Couple(c,H)` and `I(H)`. Replay equality suffices if they depend only on replay; if they inspect positions or records, they need corresponding preservation lemmas. Together with the new `LogInv`, these facts restore the full `Inv`.

Direct closure of a single action uses an empty exchange plan and one segment in `G`; multiple actions use the same template. The result concerns the new closed prefix. Subsequent implementation operations continue recording effects accurately and maintaining coupling over the full log.

### 4.5 Closure conditions owed by the implementation

The implementation must establish these premises at every actual `Close` call and declare the closure requirements at each interface boundary. For example:

- A helper may return with an open tail that its caller closes after completing the work.
- An interface returning a node certificate requires the certified interval to be closed.
- Publication, recovery, and cancellation each need explicit boundary conditions.

These conditions must cover the permitted code paths and environment interactions. Showing that one complete example can be reordered does not establish the closure contract for every argument and path admitted by the interface.

The base framework neither requires every open tail to close immediately nor guarantees eventual closure.

### 4.6 The second-layer invariant: `LogInv`

`LogInv` is a Boolean predicate requiring each closed interval to correspond to a valid sequence of spec actions, starting and ending at the replay states of that interval’s boundaries.

`boundaries(H)` supplies the intervals directly: interval `k` runs from `boundaries(H)[k]` to `boundaries(H)[k+1]`. Their structure follows from the definition, so the predicate only checks action validity:

```text
LogInv : spec fn(Seq<E>) -> bool

LogInv(H) ≜
    ∀k. 0<=k<len(boundaries(H))-1 ⇒
        ∃actions. NextSeqS(
            Replay(s0,H[..boundaries(H)[k]]),
            actions,
            Replay(s0,H[..boundaries(H)[k+1]])
        )
```

**For every closed interval, a valid action sequence connects its initial replay state to its final replay state.** The sequence may contain several actions; stuttering uses an empty sequence. Adjacent intervals share a boundary replay state, so their action sequences compose.

Initially `H=[]` and `boundaries([])=[0]`. There are no adjacent intervals, so `LogInv` holds. Each `Close` retains the old boundaries and adds an interval whose validity has been proved. Appending an ordinary effect leaves the boundaries and every old interval’s slice unchanged, preserving `LogInv`.

The second obligation thus establishes and preserves validity of the closed portion. The open tail’s action validity is proved when it closes.

## 5. The overall invariant, composition theorem, and external boundaries

### 5.1 Combining the two layers into `Inv`

The first layer maintains `Couple` between the code and the entire log; the second maintains `LogInv` for the closed portion. Their conjunction is the core of the overall invariant. Including effect validity and auxiliary history facts gives:

```text
Inv(c,H) ≜
    Couple(c,H) ∧ LogInv(H)
    ∧ Valid(s0,H) ∧ I(H)
```

**The framework rests on invariant preservation and accurate log extension.** A step with valid access permission that can commit its effects exclusively or atomically uses the following contract. Here `c,H` are its entry state, `c',H'` its exit state, `input/result` its actual arguments and result, and `Δ` its appended records:

```text
exec fn Step(input) -> result
requires:
    Inv(c,H)
    Pre(input,c,H)

ensures:
    Inv(c',H')
    ∃Δ. H' = H ++ Δ ∧ Effect(input,result,c,c',H,Δ)
```

`Pre` and `Effect` are instantiated for the operation. `Pre` gives its application-specific preconditions. `Effect` binds the actual input, return value, and effects—including parameters, results, and I/O—to `Δ`, under the recording semantics of §3. It is not enough to find some log that explains the final state. A call asked to write 10 might write and record 20 while preserving `Inv`, yet violate that call’s `Effect`. The equation `H'=H++Δ` also establishes append-only growth.

In sequential code, a step is usually a function. A critical section can also be one step when one lock protects all state and the log. With fine-grained locks, each append still meets this contract, while `Couple` is maintained through the permission decomposition in §3 without acquiring other partitions’ memory. Other partitions may append while a lock is held, so the whole critical section restores its protected part of `Inv` and accurately records its own effects (§9). Even if it appends its entire `Δ` at unlock, the log growth from entry to exit may include other threads’ records. Returning from the function does not imply continued exclusive ownership of all shared state.

Effect recording maintains `Couple/Valid/I`. For the closed portion, there are two cases:

- Ordinary effects leave `boundaries(H')=boundaries(H)` and the closed intervals unchanged, so the previous `LogInv` remains valid.
- A call to `Close` establishes §4’s segmentation premises and any needed exchange premises, appends `Close`, and extends `LogInv` through the closure proof.

Together, these preservation proofs establish `Inv` on exit. Low-level helpers may use local contracts that callers compose. Intermediate states need not satisfy the full `Inv` wherever the access permissions permit it. Synchronization determines that region; it cannot extend across a boundary at which another thread may access the shared state.

Initialization separately establishes `H=[]`, `Inv(c,[])`, an empty observation sequence, and correspondence with the spec initial state. The adjacent-interval condition in `LogInv` is then vacuous.

### 5.2 Composition of the closed portion

Fix `InitS(s0)`, and let `b=boundaries(H).last()` and `F=H[..b]`. The shared composition theorem gives:

```text
Inv(c,H) ⇒
    ∃actions. NextSeqS(s0,actions,Replay(s0,F))
```

Maintaining `Inv` therefore establishes a valid sequence of actions from the spec initial state to the replay state of the closed prefix. Setting `s=Replay(s0,F)` also gives:

```text
MatchesSpec(F,s)
Obs(F) = obsS(s)
```

The proof inducts over adjacent intervals in `boundaries(H)`. The first boundary is 0, whose replay state is `s0`. For each subsequent interval, `LogInv` provides a valid action sequence. Concatenating these sequences constructs a spec execution for all of `F`. Each interval’s exchange and segmentation obligations were already discharged at `Close`; the composition theorem reuses those results.

The theorem provides both state and observation correspondence for `F`. It does not automatically establish either correspondence for the entire `H`.

### 5.3 Connecting current execution to external interaction

At an agreed boundary, relating the observations of the entire current execution to that spec execution additionally requires:

```text
Obs(H) = Obs(F)
```

Together with faithful recording, this establishes agreement between actual and spec observations at that boundary. `U=[]` is sufficient: then `H=F`, and current coupling connects directly to the closed state correspondence.

Actual interfaces or environmental discipline must enforce these boundaries. Requiring closure on function return does not by itself cover a client delivery that already occurred inside the function. Nor may messages in an open tail be published as certified outputs without the corresponding proof.

If new external observations are allowed while the tail is open, provide an additional observation-interpretation contract or use the open-prefix extension in §7. The base theorem does not complete those effects on its own.

For multiple nodes, message provenance, identity, and causal scheduling must further compose their closed interpretations into a valid system execution. Each node satisfying its closure contract does not automatically establish network composition.

### 5.4 From a run to a schedule (A18, 2026-10-30)

The shared composition theorem (`theorem_compose`) takes the node certificates and a schedule of their
segments, with two premises over the whole schedule: every step names a node with a segment left
(`sched_ok`), and every step is admitted by the state it runs from (`causal`; in most cases, the packet
the segment consumes is in the model's network). Nothing in the theorem says that a real run has such a
schedule. `ghost_log_run::theorem_run` derives both premises from contracts about one call or one packet.

A run is described by the nodes' logs, taken at call boundaries (a call in progress counts to its end),
and by a *stamp* for each closed segment: the real time at which the call that opened the segment began.
That call starts after the packet the segment consumes has arrived, and before any packet the segment
emits leaves. The trusted contracts (`run_ok`) are:

- **C1, one segment at a time.** Along one node's log the stamps do not decrease.
- **C2, the network.** Every packet a segment consumes was emitted, to that node, by a closed segment of
  some node whose stamp is smaller: no forgery, no misrouting, delivery after sending. Loss, duplication
  and reordering stay allowed.
- **The case's scope** (`node_scope`), a condition on one node's own log; for example TCP's single open
  per endpoint, or Kademlia's `timely` (a packet consumed within Δ of its sending).

The schedule is the stamps' order, merged node by node with ties to the smaller node id. It runs every
closed segment exactly once. A packet a segment consumes was emitted at an earlier step, because the
stamps would otherwise have chosen the emitting segment first. A protocol supplies `RunProtocol`: the
packet a segment consumes, the packets it emits, membership in the model's network, and three lemmas (an
emitted packet is in the network after its step; the network keeps its packets; a segment whose packet is
in the network, of a node within the scope, is admitted). This needs a grow-only network, which Raft,
RaftOR, Kademlia and the TCP model have. A network that consumes its messages needs its own argument over
the stamps' schedule (`stamp_sched`, `lemma_stamp_sched`); Timely's progress queues have one
(`Timely/run.rs`: the fold's queues are the updates sent and not yet received).

C2 asks one thing of the implementation: the segment that records a packet must be closed by the end of
the call that sends it; a node that crashes between the send and the record leaves that packet
unexplained. This has two halves. Inside the verified code, every case's IOMatch contracts prove that at
every call boundary each message handed out is a recorded `Send` in a closed segment. Outside it, the host
or transport sends only what was handed out, at the time its contract names; that is a host contract, of
the same kind as the others. How each case meets it:

| Case | Why a sent packet's segment is closed |
|---|---|
| raft-rs | messages leave after `ready()` hands them out in a closed certificate, and the host persists the Ready before it sends (B23, B45); a crash truncates the log to the persisted certificate, which still holds every sent message's `Send` |
| Mako | the shell sends a reply's messages after the call that recorded them returns |
| Kademlia | the `SendRequest` segment closes at the poll that builds the request; the handler encodes it later (KG20) |
| OpenRaft | the Engine's commands run after its handler returns; a held reply leaves after the settle that releases its ticket; F-O1's message is the known exception (finding row 3) |
| smoltcp | since A18-2b `dispatch_send` appends the segment before `emit` and takes it back on `Err`, so no point of a run has a packet on the wire without its closed segment (a record whose packet never left reads as a loss) |
| Timely | progress updates under `fifo_ok`; the operators' and the parent's contracts (G5, G16, the capability pool) stay premises over the run's schedule |

**Logs whose order is not the order of the calls.** Two cases write a segment's place in the log
differently from the order the code ran in, and C1 still holds:
- OpenRaft composes its certified log (`gcert`), in which an action whose records span several calls is
  placed at its ticket, and tickets are issued in opening order (`ghost_log_tickets.rs`). The stamp is the
  start of the call that opened the action, so the stamps follow the log. The certified log is not
  append-only (a late `Close` inserts its group at its ticket's place), so logs taken at two points of a
  run need not be prefixes of each other; the theorem holds of each.
- Kademlia logs a deferred table-maintenance step at the next entry point that touches the table, after
  segments the code ran later. Its stamp is the start of the call that logs it, so C1 holds, and the step
  neither receives nor sends (one write of the table, `Kademlia/defer.rs::maint_seg`), so C2 is unaffected.

What remains trusted after the run theorem is C1, C2, each case's scope and, for Timely, the interface
contracts. These are statements about one call, one packet or one component boundary, not about a whole
schedule.

### 5.5 C1 and C2 from the physical world (A20, 2026-11-11)

C1 and C2 mention segments, closed logs and stamps, so part of what they assume is about the verified code:
that a segment's records come in the order of the calls, and that a packet a segment consumes was emitted by a
closed segment that began earlier. A20 (`protocol/ghost_log_exec.rs`) proves both from what the code's step
contracts already guarantee and three properties of the physical world, which are all that stays trusted:

- **P1, one call at a time:** a node's calls do not overlap.
- **P2, the network:** a message handed to a node was addressed to it and left its sender before it arrived.
- **P3, the host:** a call's input arrived before the call began, and the host sends a message only after
  the call that handed it out has returned.

The model describes a node's run by its call boundaries: the ghost log, the messages handed out so far
(`sent`) and the messages handed in so far (`recvd`), with each call's start and return time. The code
guarantees (`node_ok`): the log and both records only grow; at every boundary every handed-out message is
recorded in the log (IOMatch's send half) and every `Recv` reads a message handed in by then (its receive
half); a fresh node has been handed nothing. P1 is `timing_ok`; P2 and P3 enter as one premise, `net_ok`:
every message handed to a call of node `i` is addressed to `i`, and some node's call handed it out and
returned before the receiving call began.

A segment's stamp is the start of the call that recorded its first record that is not a mark (`first_pos`).
Not the segment's first position: a boundary's marks may have been recorded by an earlier call (a `Ready` mark
before the receipt that opens the next segment), and stamping there would put the consumer before its packet's
sender. C1 follows because first records grow along the log and so do the calls that recorded them. C2: a
consumed packet's trigger sits at or before the first record (W1 puts an opener at a boundary, after the marks
that open the segment); the receive half says it reads a message handed in no later than that call; `net_ok`
gives the call that handed it out, returning before; the send half puts its `Send` in the sender's log by then,
inside a closed segment whose first record is no later. The cyclic pair of logs (A received `b` then sent `a`,
B received `a` then sent `b`) is therefore not merely outside `run_ok`'s premise: no run under P1–P3 produces
it, and that is now a theorem.

A protocol supplies the bridge between the wire messages its hosts carry and its packets (`ExecBridge`): what a
`Recv` reads, what recording a handed-out message means, where it goes, and that a recorded message read by a
consuming segment is emitted by the sender's closed segment holding its `Send`. For raft-rs
(`ports/raftrs/exec_bridge.rs`): a reading is always a recorded component of the message (A20-2 restricts the
commit-position reading to the vote messages that carry one); a direct send goes by its recorded destination
(a read answer by its origin); `RequestVote` and `CommitInfo`, whose recorded destinations are free, are sent
only by the broadcast labels (`lemma_bcast_kinds`). `theorem_exec_raftrs` then states cluster safety for every
run of fresh `RawNode`s whose calls are wrapped steps, under P1–P3, with no `run_ok` and no premise over a
schedule. OpenRaft, whose segments stay open across calls, is an instance since A20-7 (the log the model reads
is the sequential view; `theorem_exec_openraft`). raft-rs's crash runs have their own theorem
(`theorem_crash_run`, B45).

**Runs with restarts (O13, 2026-11-13; `protocol/ghost_log_crash.rs`).** A restart does not grow the log: it
keeps some entries of the crashed incarnation's log, in their order, and records its own after them. The model
therefore gives every call the positions of the old log it keeps (`keep[c]`: all of them for an ordinary call,
the restart's certificate for a restart; `kept_ok`), and every entry a birth call (`born`), traced back through
the restarts. A segment's stamp is the start of the call that bore its first record. C1 holds because kept
positions increase, so births do not decrease along a log. C2's receiving side is unchanged: a `Recv` stood in
the log right after its birth call, where the receive half reads a message handed in by then. C2's sending
side is no longer the send half at one boundary. It is the **exposure rule**, a premise of the library theorem
(`exposed`, inside `cnet_ok`): the message a call handed out and the network delivered is recorded in the
sender's *final* log among the entries born no later than that call. Membership is not enough here: if the
record through which a message left were dropped and a later record of the same message kept, the receiver's
segment could be stamped before the only emitting segment left. A protocol proves exposure from its restart's
contract. For OpenRaft (`theorem_exec_openraft_crash`, `ports/openraft/exec_bridge.rs`): a step keeps every
position; a restart keeps `keep_pos` (the kept prefix and the released early tickets' groups,
`coupling/kept.rs`), and `theorem_out_kept` shows that every *out* position holding a `Send` (in the certified
log, or in an open ticket whose sends are recorded) is one of them. What is assumed at a crash, beside P1-P3:
(R1) an open ticket that claims durability and whose sends are out is covered by the durable io; the residue
row by position (no ticket beyond the kept prefix is out, has sends, and is neither claiming, plain nor early);
and (R0) a message that left the node stood, at some call boundary after the call that handed it out, at an out
position born no later than that call. R0 is the host's sending rule (a held reply leaves only after the flush
report that releases its ticket) and mentions no crash: that an out position stays out through every later
step is proved (`outs_stay`, a clause of the step contract's `raw_grows`), and a restart keeps it in the new
incarnation's certified log.

**The other cases (A20-7 to A20-9, 2026-11-13).** OpenRaft is an instance since A20-7 (the run model reads the
view `glog`, which is certified at every boundary and grows by prefix; `ports/openraft/exec_bridge.rs`). Three
more cases were connected on 2026-11-13:

- *libp2p-kad and smoltcp* (`ports/kad/exec_bridge.rs`, `ports/smoltcp/exec_bridge.rs`). Their segments carry the
  packet they consume in the `Close` label, not in a `Recv` opener, so the bridge gained a receipt position of its
  own (`is_rcv`, `rcv_pos`) and a second way to place it before the stamp: where receipts are read at the `Close`
  (`at_close`), the log must be closed at every call boundary, so the call that recorded the `Close` is the call
  that recorded the segment's first record (`lemma_closed_cut`). Both ports' invariants have `fully_closed`.
  Neither port keeps a record of what it hands out and in (and what the receiver is handed is not what the sender
  handed out: libp2p's handler, smoltcp's two sequence-number bases), so the wire is the model's packet and both
  records are read off the log (`picks`): the two halves of IOMatch hold by construction, and `net_ok` says that a
  packet a call consumed was recorded as sent by a call that had returned before. What ties the records to the
  host's events stays the step contracts (`sent_ok` and `recv_ok` at kad, `consumes_seg` and `rec_sends` at
  smoltcp). So for these two cases A20 removes C1 as a premise and restates C2 over calls instead of over stamps;
  it does not reach the host's own messages, as it does for raft-rs.
- *Timely* (`protocol/Timely/exec.rs`). The progress channels are FIFO queues, not a grow-only network, so the
  instance is of A18-6's FIFO theorem, not of `theorem_exec_run_ok`: an event's stamp is the start of the call
  that recorded it, `stamps_ok` follows from P1, and `fifo_ok` from its counterpart over calls (`net_fifo`).
  `iface_t` stays a premise.

Not instances: TiKV (its composition has no network; a segment is admitted by evidence about the other stores,
`ev_ok`), Qdrant and delta-rs (the nodes meet through a replicated log or an object store, not through messages),
Mako (no step contracts). They would need a run model over shared state, which is not built.

The relay example (`examples/relay.rs`) checks the cyclic pair in Verus. Two nodes run one function each,
`on_msg`: handed the other node's letter, it records the receipt, the send and the close, and hands its own letter
out. The function is verified alone: its contract keeps the log certified and both halves of IOMatch, and mentions
no other node. The two cyclic logs are each certified (`lemma_cycle_certified`), so no per-node check can reject
them. Taken together they are rejected by the run model: `theorem_no_cycle` proves that no run of fresh nodes whose
calls are `on_msg`, under P1–P3, ends with them, because C2 (now derived) would put each segment's stamp below the
other's. Nothing reports an error about the pair; it simply cannot satisfy `net_ok`. What would produce it is a
dishonest function, and that is where Verus fails: a variant that hands its letter out before recording the segment
breaks only `sends_recorded`, and a variant that records the relay segment when handed nothing breaks only
`recvs_read`.

## 6. Three examples under one spec

This section uses a design example to explain the contracts’ division of work, retaining request identity, partial compaction, and storage versions. The verified `contract-example` implements a simplified instance; §8 lists the differences. Not every detail in this section is covered by that experiment’s verification.

### 6.1 Shared spec and observations

The append service has these actions:

```text
Append(v):   L := L ++ [v]; emit Ack(len(L))
Query(q,n):  emit Reply(q,n,n >= len(L))
Deliver(m):  deliver an emitted message m and append it to the observation history
```

Actions are bound to actual requests and their identities. The effect traces below omit request records; the combined trace in §6.5 draws `Close` records as vertical bars. A concrete proof must still preserve request provenance and observation correspondence.

`L` is the logical sequence with a durability guarantee. Requests and client deliveries are observed; the network permits delayed, lost, and duplicate deliveries, while physical send times are hidden. Every actual receipt needs an actual-send justification. Each append request commits once in this example, and each Ack is physically sent at most once. An implementation with retransmission needs additional segment rules.

Protocol state `S` contains `L`, a cumulative message set, a logical request view, and the full observations. Delivery does not remove a message from the cumulative set. The request view records identities and arguments of received and committed requests.

`Ack(k)` and `Reply(q,n,result)` are messages. Their sending effects are written `SendAck(k)` and `SendReply(q,n,result)`; `SendAckEvent` and `SendReplyEvent` are the corresponding typed wrappers.

Let `D(H)=Replay(s0,H).L` be the full logical sequence described by the log. `Couple` relates it to RAM and storage evidence. The log-to-spec relation uses the common definition `MatchesSpec(H,s) ≜ Replay(s0,H)=s`, comparing the entire protocol state.

All three examples use `image=(base,sum,tail)`: the first `base` entries are summarized by `sum`, while `tail` retains the rest. Define:

```text
ImageRep(image,D) ≜
    0 <= image.base <= len(D)
    ∧ image.sum = sum_of(D[..image.base])
    ∧ image.tail = D[image.base..]
```

During normal execution, `ImageRep(c.image,D(H))` is the data component of `Couple`. Other components cover messages, requests, observations, and storage evidence. Recovery uses mode cases of the same `Couple` (§6.4). Each example below expands the parts affected by the operation and proves the remaining parts unchanged.

Every example uses §5’s `requires Inv / ensures Inv`. In the closure sketches, `b=boundaries(H).last()`, `F=H[..b]`, and `s=Replay(s0,F)` is the spec state corresponding to the old closed prefix.

### 6.2 Batching: decompose the effects at closure

Starting with empty data, the code persists two values, answers a query, and sends two acknowledgments, producing:

```text
P1=Persist(10); P2=Persist(20); Q=SendReply(q,1,false)
A1=SendAck(1); A2=SendAck(2)
```

First preserve `Couple`. Successful persistence changes `image` from `(0,0,[])` to `(0,0,[10,20])`. Appending `P1,P2` likewise changes `D(H)` to `[10,20]`, establishing `ImageRep`. The query and send functions record their actual reply and acknowledgments while maintaining the message, request, and observation relations. The verified code writes an entire batch in one `persist_batch` call; `batch_effect` proves that its result agrees with replaying the individual effects for arbitrary batch length. The operation’s interior is not exposed to other accessors, so the intermediate replay value `[10]` need not be an observable storage version. Persistent storage is still modeled as a successful synchronous in-memory operation.

A complete `Append` segment contains matching `Persist` and `SendAck` effects. After only `P1 P2 Q`, `Couple` already describes the current data and messages, while `LogInv` still constrains the old closed prefix. Each function maintains `Inv`, leaving this interval open. Once all effects are present, the closure proof reorders them:

```text
P1 P2 Q A1 A2
    → P1 A1 P2 A2 Q
    → [P1 A1] [P2 A2] [Q]
    → Append(10); Append(20); Query(q,1)
```

The reordering uses two instances, `Exchange::<SendReplyEvent,SendAckEvent>` and `Exchange::<PersistEvent,SendAckEvent>`. Each call proves `can_swap` at its current prefix; together they form plan `p`. Then call `Segment` on each reordered fragment:

```text
g1 = Segment::<AppendLabel>(F, [P1,A1], s, AppendLabel(10,1))
g2 = Segment::<AppendLabel>(F++g1.events, [P2,A2], s1, AppendLabel(20,2))
g3 = Segment::<QueryLabel>(F++g1.events++g2.events, [Q], s2, QueryLabel(q,1))
Close(H,p,[g1,g2,g3],s)
```

`s1` and `s2` are the replay states after the preceding segment. Each append segment checks the `Persist`/`SendAck` match and action premises; the query segment checks its reply against the data at that point. `Close` composes the three segments to establish `Append(10); Append(20); Query(q,1)`. The caller then appends `Close`, extending `LogInv`. The actual effect records retain their original order.

If the client receives the query reply before closure, the base closed-prefix theorem does not yet explain that new observation. It needs §7’s completion rule or an observation-boundary contract. The verified small experiment permits delivery only at closed boundaries.

Extending this exchange-based proof to arbitrary batch length requires constructing the corresponding exchange plan and segment sequence, then calling the same `Close`. Section 10 uses another verified route: inductively construct an action path and pass it to the same closure contract. Request and delivery records also need their own segment rules.

### 6.3 Snapshot: close a representation-preserving stutter

Starting from a closed `D=[10,20]`, compaction changes the representation and records `Compact(2)`:

```text
image: (0,0,[10,20]) → (2,30,[])
D:     [10,20]      → [10,20]
```

First preserve `Couple`. Assume the old representation satisfies `ImageRep(old,D)` and compact `j` tail entries, where `0<=j<=len(old.tail)`. The code must establish:

```text
new.base = old.base+j
new.sum  = old.sum+sum_of(old.tail[..j])
new.tail = old.tail[j..]
```

Sequence-splitting lemmas then establish `ImageRep(new,D)`. Preservation lemmas retain the message, request, observation, and storage relationships, yielding the updated `Couple`. These representation lemmas are the compaction function’s concrete proof of the common coupling contract.

Next discharge the closure conditions. Here `Compact(j)` records only a representation change, so its effect preserves the entire `S`: `apply(x,Compact(j))=x`. After matching the event and establishing validity, the `CompactLabel` instance of `Segment` proves `Tau`. No exchange is needed:

```text
seg = Segment::<CompactLabel>(F, [Compact(j)], s, CompactLabel(j))
Close(H,[],[seg],s)
```

`Close` derives `NextSeqS(s,[],s)` and incorporates this stutter interval into `LogInv`. The representation proof has preserved `Couple`; together they establish `Inv` on return from compaction.

The history supplies the full `D`, allowing the representation proof to check directly that `[10,20]` has summary `30`. An incorrect summary of `999` violates `ImageRep`. Even though `Compact` still replays as a stutter, coupling fails.

Appending `30` after compaction uses the original append-segment rule and produces representation `(2,30,[30])`. Summation is a minimal example. An application snapshot needs its own execution function and equations; this example does not establish verification of raft-rs application snapshot payloads.

### 6.4 Recovery: restore the representation of a closed state

Begin with closed `D=[10,20]`, whose image has been successfully installed as durable version `v`, with no pending writes. The code then stages an uncommitted value, crashes, and recovers:

```text
Closed D=[10,20]; successfully install image=(2,30,[]) and record InstallDone(v)
→ Stage(30) in a cancellable private buffer
→ Crash; RAM is lost
→ Load(v)
→ Restore(v)，RAM=(2,30,[])
```

First maintain `Couple` through every phase. Its common part retains evidence that the image was actually installed and requires every permitted recovery version to represent the currently committed `D(H)`. Its data relation varies by mode:

| Mode | Data relation within the same `Couple` |
|---|---|
| Ready | `ImageRep(c.image,D(H))`: RAM represents the full logical data |
| Down | RAM is lost; persistence evidence guarantees that every permitted recovery version still represents `D(H)` |
| Loading | The read is complete but RAM is not yet restored; the loaded image comes from the selected durable version and satisfies `ImageRep(loaded,D(H))` |

A successful installation binds the object, version, contents, and log position, and provides the stated durability guarantee. The read interface guarantees that the returned contents come from that version. The code uses these contracts to establish `ImageRep(loaded,D(H))`; Restore copies the image into RAM and establishes the Ready-mode relation. The interface contracts and representation lemmas maintain `Couple`, including while the program is Down or Loading.

Canceling the private buffer must also preserve committed data, required outputs, and dependencies of other committed operations. Message, request, and observation relations remain valid. Each path thereby establishes `Couple/Valid/I`.

Next prove closure. In this instance, `InstallDone(v)`, `Stage(30)`, `Crash`, `Load(v)`, and `Restore(v)` all preserve the entire protocol state `S`. Their `Segment` instances—`InstallLabel(v)`, `StageLabel(30)`, `CrashLabel`, `LoadLabel(v)`, and `RestoreLabel(v)`—prove stuttering. No exchanges are needed. For example, Restore closes as follows:

```text
seg = Segment::<RestoreLabel>(F, [Restore(v)], s, RestoreLabel(v))
Close(H,[],[seg],s)
```

Each `Close` adds a stutter interval to `LogInv`. Combined with the mode-specific preservation of `Couple`, this restores `Inv` at each function’s exit. Allowed failure paths and repeated crashes must also establish the corresponding coupling and segment premises. Network delivery uses its own action segments.

The history retains actual events, including private updates and crashes. Canceling the buffer is justified by the concrete update and frame proof, not by deleting log entries. The ghost history need not be persisted; restart code still obtains its data from actual storage.

If recovery changes a spec-relevant field such as the role, close it as the appropriate recovery action rather than `Tau`. A crash interrupting an open protocol action, or a write whose outcome is unknown, needs the additional rules in §7 and is not covered by this example.

### 6.5 Combining the three patterns

Vertical bars denote `Close` records. The five batching effects close as one interval after the exchange and segmentation proofs:

```text
P1 P2 Q A1 A2 | Compact(2) | InstallDone(v) |
Stage(30) | Crash | Load(v) | Restore(v) |
```

Each part follows the same process. Implementation functions accurately record effects and preserve `Couple`; closure proofs establish the required `Exchange/Segment` premises; the shared `Close` extends `LogInv`. The same overall `Inv` holds before and after.

| Pattern | Implementation-specific proof | Rule instances at closure | Actions for the new interval |
|---|---|---|---|
| Batching | Persistence results, query replies, and Ack provenance agree with the log | Ack exchange rules, `AppendLabel/QueryLabel` | Two Appends and one Query |
| Snapshot | Compaction preserves `ImageRep` and the other coupling clauses | `CompactLabel`, empty exchange plan | Empty action sequence: a stutter |
| Recovery | Durable-version provenance, read binding, and representation in each mode | Labels for the recovery steps, empty exchange plan | Empty action sequence: a stutter |

The implementation-specific work lies in maintaining `Couple` and establishing rule premises. The `Segment` interface, `Close` composition proof, and `LogInv` definition are shared. Batching uses `Exchange`; snapshot and recovery use empty plans. This combined trace closes the batch before compaction and recovery, retaining `D=[10,20]`. Crashes during an open action are addressed in §7.

## 7. Optional extensions: observations on open prefixes and mid-action crashes

### 7.1 `Complete` for interpreting open prefixes

If the target requires interpreting the whole log while an action is still open and observations have already occurred, add a completion rule:

```text
Complete(H,Hc) ≜
    Hc preserves every actual record and their relative order
    ∧ inserted effects only complete existing unfinished actions, with matching identities and evidence
    ∧ Valid(s0,Hc)
    ∧ Obs(Hc)=Obs(H)
```

Completion constructs a witness only. It neither appends to the actual log nor promises that the code will later execute the missing effects. Proving exchange and segmentation for `Hc` then gives a spec interpretation of the open prefix.

For example, suppose the query reply has been delivered after `P1 P2 Q`. Under the selected network model, a proof can insert `SendAck` effects while leaving those acknowledgments undelivered, preserving the existing observations. If the program is Down, completion must insert them at a justified position; it cannot require an actual send while Down.

This is a stronger proof target. The protocol and implementation must separately show that every required open prefix meets the completion, exchange, and segmentation conditions. The base framework does not impose this obligation or derive it from eventual closure.

### 7.2 Crashes during an action and cancellation

A crash may leave an open tail. The entire log must still accurately record changes to RAM, storage, and outputs, while the old closed-prefix certificate remains valid. That certificate does not automatically explain effects already produced by the open part, nor does it permit arbitrary history truncation.

Canceling or resuming this work after recovery requires explicit cancellation rules, recovery actions, or a rule connecting to a durable prefix. Previously sent messages and observations must retain their justification, including messages that may be delivered after recovery.

For example, a system might persist only `[10]`, send `Ack(2)`, and read back `[10]` after recovery. The storage contents may be correct, yet acknowledgment provenance and recovery compatibility still fail. If a write’s outcome is unknown, consider each outcome allowed by the fault model.

## 8. Reuse and implementation status

| Layer | Reusable assets | Instance obligations |
|---|---|---|
| Framework | Replay, MatchesSpec, append-preservation lemmas, exchange-context lemmas, boundary advancement, action/stutter composition | Prove the generic theorems once |
| Protocol effect library | Effect semantics, action-segment rules, and exchange rules | Protocol meaning of requests, guards, messages, and historical provenance |
| Representation and storage adaptation | Representation lemmas and patterns relating objects, versions, and contents | Concrete layout, encoding, storage API, and fault model |
| Implementation | Organization of invariant-preservation and closure proofs | Couple and its maintenance lemmas, faithful effect recording, Inv preservation, Close premises, and required boundary conditions |

With the same protocol and effect interface, changes in function decomposition or batch size should mainly affect implementation proofs. New representations, fault semantics, or interleavings may require new adaptations and rules; report that work explicitly.

Recorded artifacts and scope:

| Code | Existing structure | Relation to this design |
|---|---|---|
| [ghost_log_core](../../../src/protocol/ghost_log_core.rs) (`raft-rs` branch, 2026-10-14) | Shared library: `LogProtocol` (state, field, value, label, message, and mark types; `init`, `apply`, `enabled`, `action_holds`, `init_ok`, `next`, and two proof obligations), `Entry<P>`, `replay`, `valid`, Close-derived `boundaries`, opaque `refines`, `log_inv`, push/close/prefix/restrict lemmas, the entry theorem, and exchange module | The implementation defines `Couple`; `Segment` is `action_holds`; `Close` is `lemma_log_inv_push_close`, with one action per Close; `LogInv` is `log_inv`; `Tau` is `Mark`. It does not use a multi-action-per-Close `LogInv`; composition must iterate within the interval |
| [ghost_log_toy](../../../src/examples/ghost_log_toy/) (same branch) | This append service instantiated over the core: batching, snapshot, and recovery in one implementation, with no exchange because each action closes its own segment; physical transmission, storage, and crash events are `Mark` records | 35 items verified; all five negative controls in `scripts/ghost_log_toy_negatives.py` rejected. raft-rs is another instance of the same core (mapping table in `docs/ghost-log/raftrs/coupling.md` §5b) |
| [Raft ghost_log](../../../src/protocol/Raft/ghost_log.rs) | The Raft instance of the core: `Entry` is `Entry<RaftP>`, and segment predicates and lemmas delegate to the core. Raft supplies `wf` (labels and triggers), `routed`, certificates, and read-output witnesses, corresponding to `I(H)` here | An instance of the base closed-prefix target; `enabled ≡ true`, with local conditions in `I(H)` |
| [raft-rs coupling](../../../src/ports/raftrs/coupling.rs) | `inv_mid` couples the full log; `inv` adds `fully_closed`; `close_seg` checks an action and appends Close | Reference for implementation-side invariant preservation and closure proofs |
| [Mako coupling](../../../src/ports/mako/core/src/coupling.rs) (`work/mako-raft-log-refinement` branch, 2026-10-15) | A second implementation of the same Raft instance. `ginv` couples the full log through `replay == state_view`; spec fields absent from concrete code are read from replay, and `g_log_` is the sole ghost state. Each core call has a log-shape function and a ginv-preservation lemma. Closure uses the library’s proof-mode `lemma_group_open/set/send/close` operations (`ghost_log_local`). Entry point `step` additionally ensures `sends_recorded`: every message the shell emits from its return value—the (rank, message) pair extracted by `reply_send`—is a Send recorded by that call, corresponding to raft-rs `wire_ok` | A second implementation reference, showing whole-segment construction in ghost code. Segment/Close/LogInv and composition come from the library; Valid is vacuous as in raft-rs. Output binding is proved, rather than inferred by reading shell code |
| Two libp2p-kad log layers (2026-10-14/15): the lookup log (the first-cut `src/ports/libp2p_kad/ghost_log.rs`, only on `libp2p-kad-fixes`, removed from main), and the [node log](../../../src/protocol/Kademlia/ghost_log.rs) (the K line, on main) | The lookup log instantiates the library’s segment-list encoding `ghost_log_segs` (`SegProtocol`: writes, steps, state invariant, enabled); Close is the library’s `close`, LogInv is `log_wf`, and Valid is vacuous. Since the evening of 2026-10-15, the node log directly uses `Entry<KadNodeP>`; Open payloads moved into Close labels and the translation route was retired. Its `log_inv` uses `group_ok_from`, and its two segment lemmas use library group operations. Six node-port ghost caches became replay queries; every entry point ensures `log_grows`, replacing three existential log substitutions with explicit extensions (H). Since 2026-10-16, `inv` includes `queue_ok_seq`: each wire-bound NotifyHandler corresponds to a Send from this node to that peer, with contents related by `transport::says`. `poll_k3` guarantees that events returned to the swarm are recorded, corresponding to raft-rs wire_ok and Mako sends_recorded | The first non-Raft instance; both encodings (segment lists and the translated record stream) connect to the same core. Node-level distributed composition (`protocol/Kademlia/compose.rs`, 2026-10-15) also instantiates the common theorem: one segment combines a clock step and a node step, with clock and deadline premises. Lookup-level conditional composition (`composition_*.rs`) is separate and remains Kad-specific |
| [Timely worker log](../../../src/protocol/Timely/ghost_log.rs) (refactored 2026-10-16; R7 moved it to the protocol layer that day, leaving a bridge in the port’s `glog.rs`) | Fourth instance: `TimelyP<T>`, with worker-view state (`temp`, `prop`) and one worker action per segment (`action_seg`, via group lemmas). Recv opens a segment; sender and FIFO position appear in the label. Couple is `replay == lview` within the gate. Output coupling uses Told marks (`told_at`); Valid is vacuous. The four former histories—views, seg_ends, told, trace—became log queries or witnesses (H) | The second non-Raft instance. Since 2026-10-16, composition instantiates `ComposeProtocolEnv` (`src/protocol/Timely/ghost_log_compose.rs`). Combined-model environment steps outside worker actions (`RecvCap`, `Deliver`) become **environment marks**, written by two trusted boundary hooks (`extract_progress` consumeds and `harvest_inputs` input counts). `eadmits` states all trust in that unverified code. The model’s RecvUpd init guard follows from certificates, not an environment assumption (`theorem_compose_timely_t`) |
| [Shared composition theorem](../../../src/protocol/ghost_log_compose.rs) (2026-10-15) and [Raft instance](../../../src/protocol/Raft/ghost_log_compose.rs) | Fold node certificates into distributed state according to a schedule, with environment premises for each segment. The theorem applies to any ComposeProtocol: the protocol supplies distributed state, the segment fold step, next relation, fold invariant, environment premises, and a one-segment/one-step lemma. Raft’s packet sets, history variables, and action reasoning stay in its instance | Interface for publication and network composition, retaining the names used by raft-rs and Mako. Since 2026-10-16, ComposeProtocolEnv/theorem_compose_env additionally schedule **environment marks**: Mark records selected by the protocol’s is_env, written by trusted boundary hooks, representing model steps of components outside the verified region. They use estep/eadmits, and certificates add env_ok, requiring environment marks at closed points. Timely uses this for RecvCap/Deliver |
| [storage](../../../src/ports/raftrs/storage.rs) and [raft_log](../../../src/ports/raftrs/raft_log.rs) | Relation between history and compacted representations | Concrete evidence for representation and recovery provenance |
| group-commit log_refines: `experiments/ghost-log/group-commit-comparison/ghost_log.rs` | Action witnesses and complete receive observations for arbitrary valid prefixes | Evidence for §7’s optional open-prefix extension, not the base target |
| shared-pattern framework: `experiments/ghost-log/shared-pattern-framework/framework.rs` | Exchange, segment composition, and optional completion checks | Reuses composition machinery while separating completion and closure interfaces |
| [contract-example](../../../experiments/ghost-log/contract-example/README.md) | Typed Exchange/Segment, a common Close, the LogInv composition theorem, and concrete Couple/Inv preservation; sequential and concurrent code share arbitrary-length action-path construction and closure rules | Feasibility experiment with its own framework implementation; ghost_log_toy is the corresponding shared-core instance |

The group-commit and shared-pattern entries record historical local prototype results; their source files and verification scripts are not yet included in this repository. Their READMEs preserve the results and scope, but reproducing them requires the prototype sources. `contract-example` contains executable sequential and concurrent instances verified with `--no-cheating`; its README records the latest verification, execution, and negative-test results.

The sequential driver `batch_scenario(server, batch, limit)` in `examples.rs` chooses a whole-batch write, one query, per-entry acknowledgments, and closure. Batch length, contents, query arguments, and prior closed history are arbitrary, subject to Inv, closed history, Ready mode, and sufficient capacity. It reuses `persist_batch/reply/ack`, proves the exact log and message sequence step by step, and closes through the shared sequential/concurrent `normalize/close_complete` rules in `rules.rs`. This order belongs to the example client; other callers may choose different orders under the operation and closure contracts. The acknowledgment status of old entries follows from the spec path for the closed history, without an extra Ack premise. The full example also compacts and recovers after batch closure, with client delivery restricted to closed boundaries. Sections 10–11 extend it to concurrency.

The mathematical interfaces are represented in code as follows:

| Definition in this document | Representation in contract-example |
|---|---|
| `s0`, `apply`, `NextS` | Initial state model::init(), effect function Model::effect; deterministic action functions encode NextS(s,a,t) as action_enabled(s,a) ∧ t=action(s,a) |
| `MatchesSpec(P,s)` | Direct replay(s0,P)=s; segment/close compute s internally rather than taking it separately |
| Exchange/Segment rule premises | The design permits premises to inspect all of P; the implementation’s can_swap/pre take only replay(s0,P), which suffices for these rules. Interfaces for rules depending on historical provenance remain future work |
| Reorder and per-segment conditions | Encoded as plan_valid plus equality to the reordered result, and groups_ok; the latter checks segment_ok at each segment’s actual interpretation starting state |
| Close | Returns (), ensuring that H.push(Close) satisfies LogInv/Valid, replay is unchanged, and the entire tail is closed. The caller appends the mark. Boundaries are derived, not separately stored. couple_close preserves this instance’s coupling under the appended mark, and I(H)=true |
| Obs | Service::observe returns the full received sequence. Generic Model permits arbitrary observation types; the cumulative, append-only discipline is not yet a trait proof obligation |

The three pattern instances also differ from the design example in the following ways:

| Design example in §6 | Verified instance |
|---|---|
| Request identity q, request view, and request observations | Inputs are direct call arguments; state contains only entries/sent/received, observations contain only client deliveries, and I(H)=true |
| Write several records, then send acknowledgments | Sequential and concurrent instances share persist_batch for arbitrary batch sizes. The sequential batch_scenario driver follows it with a query and individual acknowledgments, then uses the general closure rules |
| Compact(j) compacts part of the tail | Compacts the whole tail, j=len(tail); the Compact event has no argument |
| Bind object, version v, contents, and historical installation position | One synchronous durable image, maintaining disk.rep(D(H)) directly; no version selection or historical installation-position contract |
| Loading and recovery | load enters Loading after the copy completes, then permits another crash; crashes inside the read loop are not covered |

These differences delimit the experimental evidence. The quantified LogInv definition, preservation under ordinary appends, closure of the entire open tail, and composition of closed intervals are verified for general parameters. Request provenance, storage failures, crashes within open actions, and adaptation to production systems remain future work.

The small experiment connects arbitrary-size batch recording, Inv preservation, closure composition, and subsequent snapshot/recovery. Sections 10–11 reuse the same operations and closure rules concurrently. Further work is to introduce real request and storage interfaces and connect the target system’s publication and failure boundaries, adding the open-prefix extension when a stronger scope requires it.

Acceptance has two criteria: concrete proofs at each closure and required boundary; and reuse of existing action and composition theorems when a new pattern changes representation, provenance, or local premises. Completing arbitrary open prefixes is not an acceptance requirement for the base framework.

### 8.1 Implemented interfaces and target design (2026-10-16)

Section 4 describes the target interfaces. The three production instances considered here—raft-rs, Mako, and the Kad node port—use some of those interfaces directly and reach the remaining guarantees through simpler constructions. This historical comparison distinguishes unimplemented design elements from interfaces that were merely unused.

| Interface | Design (§) | Implementation status | Difference |
|---|---|---|---|
| Segment (typed segment object) | §4.3 | The library has `ghost_log_segs::Segment<Q>` (`SegProtocol`), used by Kad’s lookup log on `libp2p-kad-fixes`. The three production node logs use core group lemmas (`lemma_group_open/set/send/close`, Kad’s full_seg), one action per segment | Production code constructs no segment object; the Close label identifies the segment’s action |
| Exchange/Reorder | §4.2 | The record-level swap module at the end of the core (`ExchangeWith`, `Exchange`, stated over valid_from) had no users. **Since 2026-10-17, the segment-level ghost_log_defer (`Seg`, `commute`, `lemma_swap_segs`, `lemma_defer`) has one user**: Kad routing-table maintenance (`Kademlia/defer.rs`, table_free steps commute with maintenance, theorem_deferred_maintenance) | Production code still does not reorder at closure. It uses §4.2’s rule for deferred recording, as in rule 2 below |
| Replay and observations | §1.2 | Core replay_from folds only Set; sends are projected through seg_sends and Send records | Replay equality does not imply equal send observations; input/output bindings provide the I/O side (§1.2, obligations 2 and 3) |
| End of the closed prefix | §1.2 | Core last_boundary includes Marks immediately following a boundary | This document’s boundaries(H).last() considers only Close records |
| Multi-action Close | §4.4 | Core Close certifies one action per segment; action_holds examines one label | A call closes several actions by appending several consecutive segments: Mako fae_groups uses one per entry, as does raft-rs batching |
| Output binding at the publication boundary | §5.3 | raft-rs wire_ok; Mako sends_recorded for step’s return value, with tick payloads read from AppendSend.cmds_/terms_/entry_term_ and bound by payload_ok (2026-10-16); Kad queue_ok_seq in inv and on poll_k3’s returned events, with replies tied to the request_id-named stream_rpc and recorded publisher/TTL shape (2026-10-16) | Since K3-10 on 2026-10-16, Kad application GenerateEvent binding is also a theorem: query results (records/providers found, closest peers, publication results) correspond to logged outputs through ports/kad/outputs.rs event_ok, queue_ok_seq, and poll_k3. Request-side stream identity remains in KG2, where the handler tags streams by query. Since R8 on 2026-10-16, Timely also proves Subgraph::logs_core’s spec_sent() == sends_of(log), relating the transport’s record to the log’s Send sequence; this fixed a vacuity risk from recording SendUpd without sending it (timely/roadmap §10 R8). **Since 2026-10-17, ghost_log_bind unifies these interfaces**: an output is witnessed by a record (`witnessed`/`bound`, with growth, extension, and dequeue lemmas), or equals the Send projection (`sends_of`). Kad sent_ok/queue_ok_seq/event_ok and Timely sends_of instantiate it. raft-rs wire_ok (ghost_log_wire) and read outputs (ghost_log_outputs) are earlier special cases of witness binding. Mako’s separate crate has not adopted it |
| Host boundary | §5.3 | raft-rs Ready/Persisted marks; Mako host-contract.md | A Verus host carrying durable certificates and Mako S1 remain future work |
| H (§1.2) | §1.2 | Each of the three instances has a single ghost history; Kad also proves append-only log_grows | The clarification in §1.2 describes its meaning: a certified interpretation, not a literal write trace |

**Two adaptation rules used in practice in place of closure-time exchange.**

1. *Batch expansion.* When a call processes a batch—several log entries or several AppendEntries sends from one tick—it does not exchange records of a single action spanning the batch. Instead, it closes consecutive single-action segments within that call, each with its own Set, Send, and label. Outputs are projected from the segments: the physical reply is the final segment’s Send (Mako ae_log/lemma_ae_log_send), and each component has its own segment (send_segs). This route never requires a premise that adjacent effects commute.
2. *Deferred catch-up.* An effect occurs before it is recorded and is later appended as a segment. Kad maintains `live_ok`: the difference between the live routing table and the logged table consists exactly of valid maintenance steps. The next entry point touching the table uses `catch_up` to record those steps. **Since 2026-10-17 this is a proved general library rule**, `ghost_log_defer::lemma_defer`: if the deferred segment commutes with every intervening segment, the actual and recorded orders yield the same certificate and final state. This `commute` premise is the Exchange premise of §4.2. Kad’s instance in Kademlia/defer.rs proves that maintenance reads and writes only table/manual and that all steps except four table-reading steps and nine routing steps leave them untouched (`lemma_table_frame`, `lemma_free_frame`), establishing `lemma_maint_commutes`. One port-side discipline remains a convention rather than a theorem: entry points touching the table must first call catch_up. This ensures that maintenance is deferred only across table-free segments, as the theorem requires.

Like the three patterns in §6, neither adaptation changes Close or LogInv. They constrain how the implementation organizes effects into segments.

### 8.2 The step contract across the cases (2026-11-06)

The paper states one contract for every code step: `StepInv(c, io, H)` before and after, and `H ⪯ H'`
(`Reflex/Figure/framework-template.tex` (b)). raft-rs now carries it literally (A19, `raftrs/roadmap.md` §3):
one macro writes it at each of `RawNode`'s 24 steps, and `wf` holds IOMatch over the node's lifetime. The other
cases state the same contract in their own vocabulary, so the paper's claim "the contract sits at every code
boundary" is checked by a script rather than by one macro: `scripts/locality/step_contracts.py` reads the VIR and,
for every `&mut self` entry point whose premise names the case's invariant (a *step*), asks the postcondition for
the invariant, the log's growth, and IOMatch's two halves (reached through the definitions it unfolds). The gate
runs it (`audit_surface_check.sh`, the rolling job): a gap not listed in its `KNOWN_GAPS` fails the gate.

| case | steps | invariant | growth | IOMatch send | IOMatch receive |
|---|---|---|---|---|---|
| raft-rs | 24 (`RawNode`) | `wf` | `log_grows` | `sent_ok` in `wf` (lifetime); the four steps that return a `Ready` / `LightReady` state that its messages are recorded (`comps_recorded_in`, `light_certified`) | `recvd_ok` in `wf` (lifetime); `step` and `step_checked` state that the message joins `recvd` |
| Timely | 1 (`Subgraph::step`) | `wf`, `logs` | `is_prefix_of` inline | `outputs_ok` in `logs` | `received` |
| smoltcp | 8 (TCP socket: the API calls, `process`, `dispatch`) | `node_inv` (until 2026-11-20 `coupled`) | `app_recs` / `grows_by` | strict since A24 (`smoltcp/coupling.md` §13): `sent_gains` (`process`, its reply; `dispatch`, what `emit` took), `sent_same` (the API calls). Before: the log-level `reply_sends`, `wire_ok`, `app_recs`; until 2026-11-20 `rel_send`, a StateMatch clause every step reached through its invariant (§12.6) | strict since A24: `recvd_gains` (`process`, its segment), `recvd_same` (`dispatch`, the API calls). Before: `consumes_seg`, `no_recv`, `app_recs`; until 2026-11-20 `rel_recv` |
| Kademlia | 17 (`Behaviour`) | `inv` | `log_grows` | per call at `poll_k3`, the only place messages leave (accepted) | `recv_ok` in `inv` |
| TiKV, sequential host | 4 (`Host`: `arrive`, `run_next`, `effect`, `deadline`) | `host_inv` | `extends` at `effect`; the store unchanged at the other three (accepted) | `io_out` in `host_inv` | a premise on arrival (`cmd_ready`, `cmd_ticketed`; accepted) |
| TiKV, concurrent host | `CHost`: critical sections, not function boundaries | the atomic invariant (§9, §10) | — | `io_out` in the invariant | — |
| Mako | 2 (`step`, `step_checked`) | `inv`, `ginv` | **not stated** at the step | per call (`sends_recorded`) | per call (`recvs_from_input`) |
| openraft | 28 (17 `Engine` entry points, 11 carrier methods) | `inv`, or `inv_owed` after an append (its commit step is owed, O10-13) | `log_grows` (since O11-1: `gcert` grows, sends stay recorded) | `recorded` (the reply) | **stated on the append path only** (`recvs_of`) |
| quinn | 29 (`StreamsState`'s entry points, the application handles, `Chunks::next`) | `wf` / a handle's `ok` / `Chunks`' `inv`, with the coupling as `coupled_live ==> coupled_live` (it starts at `set_params`) | `logged_*` (one record per step) or `gsame` (no step) | per call at the two frame writers (`wire_of`), the only place frames leave (accepted) | per call at the six reception handlers (`recv_rec`); application calls state their own data and results (accepted) |
| Qdrant | 2 (the host: `apply_entries`, `apply_normal_entry`) | `node_inv`, `events_inv`, each kept as an implication (`old(self).inv() ==> final(self).inv()`) | `is_prefix_of` inline (the history, the event log) | `reads` in `node_inv` (lifetime: the responses and the history agree segment by segment) | `entry_ops` (the loop: the history gains the queued entries' operations), `spec_entry_op` (one entry) |

Mako is a crate of its own and is not in the crate's VIR; its row is read by hand from `core/src/event.rs`.

What each step asks of its caller beyond the invariant (the gate and the host contract) is listed from the code
in `step-premises.md` (`scripts/locality/step_premises.py`; 177 premises over the eight cases, 2026-11-21).

**Qdrant's implication form (2026-11-10).** Qdrant's steps keep the invariant as an implication instead of requiring
it, so that they are total: a step called outside the invariant claims nothing and still returns. The checker reads
this form for the case (`inv_form='implication'`): a step is a `&mut self` entry point with a clause
`old(self).inv() ... ==> final(self).inv()`, read from the source, and the invariant counts only when the clause
restates the same one. The step contract follows by the same induction over the calls: from a state where the
invariant holds, every step leaves it holding. Both steps carry all four columns, with no gap.

**Two forms of IOMatch, both sound.** A lifetime record kept in the invariant (raft-rs, Timely's `logs`, TiKV's
`io_out`) states the paper's `IOMatch(io, H)` directly. A per-call clause (smoltcp, Mako, Kademlia's `poll_k3`)
states it for what one call hands out or takes in; with `H ⪯ H'` at every step the lifetime statement follows by
induction over the calls. Growth is therefore what the per-call form cannot do without.

**IOMatch through the invariant is not IOMatch at the step (2026-11-21).** The checker looked for IOMatch's names
in the closure of the whole postcondition, the invariant included. Where the lifetime form sits in the invariant,
every step that restates the invariant reached them, so the two columns repeated the `inv` column and checked
nothing of the step: raft-rs (24 of 24 steps, both halves), TiKV (send, 4 of 4), Qdrant (send, 2 of 2), OpenRaft
(send, 24 of 28), Kademlia (receive, 17 of 17). smoltcp's row was worse, its names (`rel_send`, `rel_recv`) being
StateMatch clauses (found while its StateMatch was restated, `smoltcp/coupling.md` §12.7 item 7). No proof was
wrong. What the columns did not check is the other half of the lifetime form: that the I/O a step actually does
is what the record gains. A new step that handed a message out without recording it would have kept the
invariant and passed.

The checker now reads the two columns off the postcondition's clauses other than the invariant (or a clause of
the contract's text). A name reached through the invariant only is printed `(inv) name` and does not meet the
column. What a step owes depends on whether it does I/O in that direction: a case lists the steps that hand
messages out (`emit`) and take them in (`take`); those must state it themselves, and any other step, which does no
I/O in that direction, is `no-io`. A step whose signature returns or takes the case's I/O types (`io_sig`) and is
not listed is a new gap, so the lists cannot fall behind the code silently.

- *raft-rs* is classified: `ready`, `advance`, `advance_append`, `advance_checked` hand out, `step` and
  `step_checked` take in. One gap was found and closed: `step_checked`, the entry point the certificate covers,
  did not say what its message does to `recvd` (`step` did). It now states that the record is unchanged (a refused
  message) or gains the message. The other 18 steps are `no-io`.
- *What is still not stated in raft-rs*: the steps that return a `Ready` state that its messages are recorded in
  the log, but not that they are what `sent` gained (`hand_out` says so inside; the step's contract keeps only
  `grows(sent)`). The run model reads a call's hand-outs off `sent`. Not changed here.
- *TiKV, Qdrant, OpenRaft, Kademlia* are not classified yet: their `(inv)` cells are listed as open gaps
  (`unclassified`, 46 cells), shown by the gate without stopping it. Each needs its `emit` / `take` lists and the
  names of what those steps state.

**The open gaps.**
1. *openraft, growth.* Closed by O11-1 (`openraft/roadmap.md` §0.4): every step states `log_grows` over the
   certified log `gcert` (the view `glog` shows open tickets as if closed, so it is not the `H` the run theorem
   reads).
2. *openraft, receive half.* The five message handlers (`handle_vote_req`, `handle_pre_vote_req`,
   `handle_vote_resp`, `handle_pre_vote_resp`, `handle_install_full_snapshot`) do not state which receipt they
   record; the spontaneous steps (`elect`, `startup`, `trigger_*`, ...) do not state that they record none; the
   carrier's steps neither (O11-2, open; not pursued for now: the recording sites build their opener from the
   entry's parameter and are read one by one, `openraft/roadmap.md` §0.4).
3. *Mako, growth (2 steps).* `step` states IOMatch per call but not that the log grows; `recvs_from_input`
   speaks of the entries past the old length, which presumes it. Not pursued (decided 2026-11-06).
4. *quinn, growth (2 steps, 2026-11-06).* `zero_rtt_rejected` and `retransmit_all_for_0rtt`: 0-RTT is outside
   quinn's coupling (`quinn/coupling.md` §5); the two keep the structural invariant only.

The accepted entries and their reasons are in the script (`KNOWN_GAPS`). raft-rs's A19 measured what closing such
gaps costs: the growth is one clause per function that can write the log, chained by three broadcast lemmas; a
receive clause like raft-rs's is about as large again.

### 8.3 Ghost state beside the log across the cases (2026-11-09)

**The question.** Batching, pipelining and deferral, crash recovery, and code that forgets spec state each call
for auxiliary state in a direct refinement: a pending list, a durable marker, a history variable per forgotten
component, sometimes a prophecy. The ghost log claims one history serves them all. If it does, a port should need
no ghost state beside the log except what any refinement needs anyway. This census counts what the ports actually
keep.

**The check.** `scripts/ghost_fields_lint.py` (raft-rs only until now, A14 H) covers every case. It parses each
port's structs and lists every ghost field: a field in `ghost` or `tracked` mode, or of type `Ghost<..>` or
`Tracked<..>`. Every field must have a kind in the script's `TABLE`, or the lint job fails. raft-rs keeps its
stricter rule: only the log, constants, message content and the I/O record. The fields of a struct that is itself
`ghost` or `tracked` are parts of a ghost value (a view, a token's content, a step record), so they are not counted:
78 such parts, 76 of them in TiKV. `--report` prints the table below, and `--list` prints every
field with its kind and reason.

| Kind | Meaning | Bears on the claim |
|---|---|---|
| H | the history: the log | it is the claim |
| IO | the I/O record that IOMatch compares the log with | no: every method needs the observations |
| K | a constant, or the state the replay starts from | no |
| MSG | ghost content a message carries (raft-rs's `Snapshot::prefix`) | no: a direct refinement needs it too |
| MIRROR | spec state the code does not keep, held as a field although the invariant fixes it by the log | yes: redundant, a function of the history |
| AUX | auxiliary state outside the log and not fixed by it | yes: this is what the claim says should not exist |
| LOCAL | proof bookkeeping of the code's own data structure (an iterator's cursor, a starting snapshot) | no |
| CONC | a concurrency resource: a token, a ghost-variable half, an invariant, a location | no: any concurrent proof needs it |
| COMP | the model of a trusted component's state | no |
| PREMISE | a flag the theorem is conditioned on: a premise held so far, or the coupling has started | no |
| IN | an input reading held across an entry point's helpers (a clock reading), recorded in the segments it closes | no: any method needs the environment's inputs |

**The census.** Seven cases on main at `044f7734`. The three cases still on their own branches were read from
the branch tips with `--root`: delta-rs at `f79aca67`, quinn at `d94c201e`, Qdrant at `0ccfcdc2`.

| Case | H | IO | K | MSG | MIRROR | AUX | LOCAL | CONC | COMP | PREMISE | IN | Total |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| raft-rs | 1 | 3 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| Mako | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| OpenRaft | 1 | 0 | 2 | 0 | 11 | 2 | 0 | 0 | 0 | 0 | 0 | 16 |
| TiKV | 1 | 2 | 0 | 0 | 0 | 1 | 0 | 16 | 5 | 0 | 0 | 25 |
| smoltcp | 1 | 1 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| Kademlia | 1 | 1 | 1 | 0 | 1 | 2 | 3 | 0 | 0 | 0 | 1 | 10 |
| Timely | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 7 | 0 | 9 |
| delta-rs | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| quinn | 1 | 0 | 2 | 0 | 1 | 0 | 3 | 0 | 0 | 1 | 0 | 8 |
| Qdrant | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| **All** | 11 | 9 | 12 | 1 | 13 | 5 | 6 | 16 | 5 | 8 | 1 | 87 |

Notes on the rows:
- TiKV's store keeps its history, view and run behind the `Engine` trait's spec accessors (`surface/store.rs`), not
  in fields. Its one H field is `ECell::st_half`, the ghost-variable half that holds the store's state, history
  included. Its 16 CONC fields, and 73 of its 76 uncounted parts, are the concurrent scheduler's resources (§9).
  Since TG-1 (2026-11-19, `tikv/coupling.md` §4.41) the history is also behind the library's log handle: a second H
  field in the sequential host (`Host::glog`), and in the concurrent host a part of the atomic invariant's content
  (`SchedGhost::glog`, among the uncounted parts). The table above is the census as taken; the lint's `--report`
  prints the current one.
- Qdrant's row is updated at its merge (2026-11-10; it had no ghost field at the census). Its three fields came with
  the host (QD5b to QD5d): the history of applied operations and the event log of the paper's §4 (H, two logs:
  `node_inv` reads the first, `events_inv` the second), and the results handed to the notifier (IO). Nothing beside H
  and IO.
- Mako's single field is the A14 H discipline applied there on 2026-10-15: the votes and match/next tables are
  read from the replay.

**Reading.**
1. *One history per case.* Every case that has a ghost log has exactly one history field. No case keeps a second
   history: no pending list or per-component history variable beside the log. Crash recovery (raft-rs A11,
   OpenRaft S8), batching, pipelining and compaction add no history field. Persistence certificates are positions
   found by marks in the log (raft-rs), or tickets inside the log value (OpenRaft's `TLog`). The only durable
   markers, OpenRaft's `durable_g` and `sent_g`, mirror fields of its spec, where S8 put durability.
2. *Most of the rest is neutral.* 56 of the 77 fields beside H are kinds any refinement method needs: the
   observations, constants, message content, the code's own data-structure bookkeeping, concurrency resources,
   trusted-component models and premise flags.
3. *MIRROR: 15 fields, removable.* OpenRaft's eleven (`log_g`, `voted_g`, ..., `served_g`: `alpha` reads them and
   `coupled` is `replay(glog) == alpha`), Kademlia's three (`grec`, `gqueries`, `glearned`: `inv` has
   `replay(glog) == node_view`) and quinn's `g` (`g == replay(g0, glog)`) are caches of the replay. raft-rs had five
   such fields and removed them in A14 H (net +190 lines, the gate unchanged; `raftrs/roadmap.md` §3 A14). They
   are a residue of writing the coupling as "α reads ghost fields" rather than "α reads the replay", not a need of
   the method.
4. *AUX: 5 fields, all deferral or naming.*
   - Kademlia's `gtab` and the bucket's clock reading (`GhostNat`): the deferred catch-up of §8.1. The application's
     walks maintain the table outside every entry point, and the next entry point logs that maintenance. The
     ghost keeps the code-level table at the log position and the reading the maintenance ran at.
   - TiKV's `InFlight::v`: the view a command's snapshot read, which its certificate is computed at once the
     command's effect lands (read now, certify later).
   - OpenRaft's `next_ctx_g`, a fresh-name counter (a function of the history, which the invariant does not tie to
     it), and `rkeys_g`, which maps each spec read context to the code instant its read was queued at.

   The deferral fields are what the tokens of `log-abstraction.md` §6.4 would carry: a position in the log, or the
   state there. Each case built its own today.

**What the census does not show.** It measures the ghost-log side only. It locates the auxiliary state the log
does not absorb (deferral snapshots and naming) and shows no second history anywhere. It does not measure what a
direct refinement of the same code would keep. That comparison is §9.6 of `log-abstraction.md` for one example.

**Corrections and removals since the census (branch `ghost-mirrors`, 2026-11-09).**
- Kademlia's `Behaviour::gnow` was listed as DEAD ("set to 0 at construction, read once, never written"). It is not:
  every entry point that reads the clock sets it (six writes), and the segments it closes carry it as their
  label's `now`. It is the entry point's input reading, the new kind IN. Commit `218aa450` (2026-10-15) had already
  called it an input. No field is DEAD.
- Kademlia's `grec` (the stored records' origin and hops) is gone. `grec_of()` reads them from the replay's store,
  beside the six replay views of `218aa450`. A step computes its `Store` field with a local provenance `g2` and
  logs it, and `lemma_grec_of` carries the view across the log's growth. Seven helpers state that their segment
  leaves it, as they already did for the six. `ports::kad::behaviour` 219 verified (218 before; the lemma is new),
  the other kad modules 386, 0 errors; the audit surface's views gain `grec_of` (index regenerated).
- Kademlia's `gqueries` (the spec's query records) is gone too: `gqueries_of()` is the replay's queries. The field
  held more than the log fixes: for a query still in the pool, its candidates, paths, owner and acknowledgements
  were read from the pool by the view (`queries_view`) and free in the field. The replay holds them as the pool reads
  them, so the invariant now says that the replay agrees with the pool there. Where the pool moves and a segment
  catches up (`log_advanced`, `log_removed`, `log_sent`, `log_request_failed`, the response arms), the segment's
  lemma gives the replay as the new pool's reading of the old records, and `lemma_gqueries_norm` (the reading is
  idempotent, `lemma_queries_view_idem`, and keeps the queries' invariant, `lemma_query_inv_norm`) carries the
  invariant over. The six segments that update one record already state the replay's queries, so their field writes
  just go. 168 reads renamed, 9 writes and 9 frame clauses gone; `catch_up` states that its segment leaves the
  queries. All kad modules 610 verified (605 before; five lemmas are new), 0 errors, no trigger notes; the audit
  surface's views gain `gqueries_of`.

- Kademlia's `glearned` (inside the disjoint-paths iterator) is fixed by the replay where it matters (the union
  view's domain), but the iterator has no access to the node's log: its own step lemmas use the set's evolution.
  Removing it means passing the log-derived set into the iterator's abstraction. Not done.
- OpenRaft's eleven are not only caches (branch `ghost-mirrors-or-wip`, not merged). Removed mechanically
  (`GhostState::st()` the replay, 82 writes, 95 contract items, 352 reads), 1,134 of 1,142 items verify. Five of the
  eight failures show a second use: the proofs build hypothetical states by setting the mirrors and keeping the
  ticket log (restart's durable view `dv` and `gs_of_view`, the follower's cut state `acc_b1`, the snapshot
  install's `q`) and apply the coupling's predicates to them (`mem_ok`, `log_ids_agree`, `gate_log`, ...), which read
  the spec state through the mirrors. In every reachable state the mirrors are the replay's, so the classification
  stands, but removing them takes a change of interface: the 59 predicates that read them take the spec state as an
  argument. The other three failures are rlimit (`ghost_read_request`, `ghost_read_answer`, `ghost_vote_req`).

**Follow-ups, not started.**
- Remove the remaining MIRROR fields: OpenRaft's eleven (the predicates take the spec state, then the WIP branch),
  Kademlia's `glearned` (the iterator's abstraction takes the learned set), and quinn's `g` once quinn merges.
- Give the deferral snapshots one representation (the §6.4 tokens), so that the AUX row becomes a library kind
  rather than per-case fields.
- When delta-rs, quinn and Qdrant merge, the lint checks their fields against the rows already in `TABLE`. A field
  added on a branch after this census fails the lint until it has a kind.

### 8.4 StateMatch in one format (2026-11-20)

The ten cases write StateMatch in ten ways, so a reviewer cannot read them the same way. They are moving to one
format, by changing the definitions themselves (no wrapper). OpenRaft is in it (`openraft/coupling.md` §2: the
field table, generated; §2.15: how it was reached), and so is smoltcp (`smoltcp/coupling.md` §2). So is raft-rs
(`raftrs/coupling.md` §1.2), quinn (`quinn/coupling.md` §2.0, §9; it needed the extensions at the end of this
section), libp2p-kad (`libp2p/coupling.md` §2, §20; with one recorded exception, below), Qdrant
(`qdrant/host.md` §9: every field of its views is code, so it has no tie), delta-rs (`delta-rs/coupling.md` §6:
the opposite, every field is the replay's and every tie `true`), Timely (`timely/roadmap.md` §12: no tie, as
Qdrant; its equation's condition reads premise flags), and TiKV (`tikv/coupling.md` §4.45: maps mixed by key, the
working relation kept as quinn's, below). This section is the format.

```text
StateMatch(c, H)        :=  view(c) == replay(H)
replay_fields_inv(c, s) :=  tie_<f1>(c, s) && tie_<f2>(c, s) && ...   (one tie per field `view` takes from the replay)
```

A reviewer reads two definitions, `view` and `replay_fields_inv`.

**The rules.**
1. *Top level.* StateMatch is the one equation `view(c) == replay(H)`.
2. *Every field of `view` has one source*, marked where it is defined:
   - `[code]`: computed from executable fields. The K-kind ghost constants of §8.3 (the spec constants, a static
     universe and the ranks over it) count as code: they are fixed at construction, and raft-rs and OpenRaft both
     read node ids and terms through them.
   - `[replay]`: the field of the same name of the replay, `replay(H).f`, directly or through an accessor whose
     body is exactly that. For a field the code does not determine.
   - `[mixed: ...]`: only for a sequence (the log), by ranges of positions, each `code`, `replay` or `msg` (ghost
     content a message or a snapshot carried, §8.3's MSG). The annotation names the ranges.
   - Never a ghost field assigned on its own (§8.3's MIRROR), and never AUX or IN state.

   In hand-written code the mark is a trailing comment on the field's line (`// [code]`, `// [replay]`,
   `// [mixed: ...]`). In a generated view (raft-rs) it is a key of the field's schema entry, which the generator
   writes out as the same comment.
3. *The ties.* For every `[replay]` field, and every non-code range of a `[mixed]` one, exactly one spec function
   `tie_<field>(c, s)`. `replay_fields_inv(c, s)` is their conjunction, in the order of the spec state's fields, in
   the same file as `view`. A tie is the conjunction of the existing clauses that connect the field to the
   executable state, moved there unchanged. Its doc comment states, per clause, when it holds (`always`, a role, or
   another condition) and the relation (`eq`, `subset`, `le`/`ge`, `bound`, `window-eq`: equality over a range of
   positions). A field no clause connects gets `true` and a `reason:`.
4. *What counts as a tie.* A clause is a tie when it mentions an executable field, its condition included (a
   role). A clause that mentions only replay fields, K constants and AUX ghost state constrains the replay's own
   shape: it stays out of `replay_fields_inv`, as a predicate of its own, or as a lemma where the replay's
   invariant already implies it. A clause about several replay fields is split by field. One that cannot be split
   goes under its main field, and the other fields' ties name it.
5. *The spec state is an argument.* Every tie, and every predicate that reads a replay field, takes the spec state
   as an argument instead of reading the replay itself. The node invariant passes `replay(H)`. A proof about a state
   the log does not describe (a restart's durable view, a follower's cut log) passes that state. This is what the
   mechanical removal of OpenRaft's mirrors (§8.3) lacked. Its predicates read the spec state through the mirrors,
   and its proofs built such states by setting the mirrors and keeping the log.
6. *One place.* The node invariant reaches the ties only through `replay_fields_inv`. A clause that holds only
   between steps, not in the middle of one, is the exception. It stays in the between-steps invariant, and the
   field's tie names it (OpenRaft's `noop_in`).
7. *The table.* A script reads the spec state's fields, `view` and `replay_fields_inv`, checks rules 2, 3 and 6,
   and prints each case's field table: field, source, tie, its clauses, when, relation.

The name `replay_fields_inv` is kept. No existing name covers it: raft-rs's `role_inv` and OpenRaft's `inv_g1` hold
other clauses as well.

**What quinn added (2026-11-22).** quinn's spec state is nested, its StateMatch holds only while the connection is
open, and it was a relation, not an equation. Four extensions; the other cases need none of them.
- *Nested records.* A field that is a sequence of records (quinn's `Rx`, `Tx`) is `[mixed]` and maps every position
  through a view function of the record. That function carries the marks per sub-field. The record has one tie
  (`tie_rx`), whose doc comment has an item per non-code sub-field, with `when:` and `relation:`. The sequence's own
  tie applies it at every position, plus the clauses over all positions (a sum of the parts against a code counter).
  The lint checks a record as its own row (`quinn-rx`, `quinn-tx`).
- *`[mixed]` by the code's state.* Besides ranges of a sequence, a sub-field may take its source by a condition on
  the code's state: `hw` is the code's until a reset and the replay's after. The annotation names the condition.
- *A condition on the equation.* quinn's top level is `g().closed is None ==> state_match(..)`. After a stream-layer
  error the code's state is not compared, and the host closes the connection.
- *The working relation kept.* The proofs still use quinn's relation `rel`. A lemma (`lemma_rel_format`) proves it
  equal to `ep_view == g && replay_fields_inv && code_inv`, and the definition of the coupling states the latter.
  `code_inv` holds the clauses of the code alone, as in smoltcp (rule 4 on the code's side).

**kad's exception (2026-11-22).** One MIRROR stays: `ClosestDisjointPeersIter::glearned`, the peers a disjoint lookup
learned from recorded replies. It lives in a code object of the query pool, which does not see the log, and `queries`
reaches it through the pool's reading of a lookup (`ucands`), not by name. Removing it means passing the replay's
query into the iterator's spec functions (45 uses of `ucands`); the user chose to keep it for now (`libp2p/coupling.md`
§20.3, G1). The lint names it in kad's forbidden pattern, so the view cannot read it directly. kad also moved one
field off AUX state: `table` read the logged table `gtab`; it now reads the replay, and the equation moved into
`tie_table` (rule 2).

**delta-rs, the degenerate instance (2026-11-22).** A writer keeps none of its node's state: what it learned, what it
sent and what it told all crossed its I/O. So its view is the replay (every field `[replay]`), its three ties are
`true`, and the clauses that tie the node to the loop are IOMatch's (`wl_io`, `delta-rs/coupling.md` §6). Its
StateMatch is empty, and says so in the format's terms. Qdrant is the other end: every field code, no tie.

**TiKV (2026-11-22).** A store's projection keeps per-key maps (`locks`, `installed`, `mins`, `pess`) of which the
store's MVCC state determines only the keys it hosts. They are `[mixed]` by key: the code's on the hosted keys, the
replay's on the others (the analogue of a sequence's ranges), with a `true` tie for the other keys. A plain `[code]`
map would need the replay to hold no other store's key, a fact about the history the old relation did not state. As in
quinn the proofs keep the relation (the Couple), and `lemma_couple_format` proves it equal to the format (`coupled`).
One more step was needed: TiKV's audit index has eight certificate lemmas among its roots, and their statements named
the Couple, so it would have stayed on the surface beside the format. Their statements now take and give `coupled`
(bodies unchanged); the Couple and the equality lemma are internal. Clauses on a hosted key read the code-sourced
fields from the code, so each clause is placed by what it then mentions (rule 4).

### 8.5 The I/O boundary across the cases (inventory 2026-11-21; state 2026-11-24)

The statements about messages (IOMatch, the run theorem's network premise) are over the log or over ghost I/O
records, not over the real messages. The design meant one thing to connect them: an I/O wrapper. Every real send
and receive goes through it (it forwards a call to a network interface, or it is the point where a queue or a
return value crosses to the host), and its contract says the record gains exactly what crossed.

This section has three parts: the state now; the inventory of 2026-11-21 that started the work (kept as found); and
the record of each case's change (the "as built" paragraphs, here and in §8.6).

#### The state on `main` (`4fc4af85`, 2026-11-24)

Put together from each case's "as built" paragraph and the two checks' own tables (`scripts/io_boundary_lint.py`:
who may extend a record; `scripts/locality/step_contracts.py`: what each step states), not re-read line by line.
Every case but Mako keeps both records as the library's `IoRec`; a record is extended only in the functions listed
as its wrappers, which the gate's lint checks. "Step, against the log" is §8.6's column: *equal* (the record's
gain, read as the log reads messages, is what the log gained, in order), *among* (every message handed out is
recorded; every receipt the log gained reads a message handed in), *within* (TiKV's receive: a receipt reads a
message handed in at this call or an earlier one).

| Case | Messages leave by | Records | Send wrappers | Receive wrappers | What stays trusted, or past the wrapper | Step, against the log (send / receive) | Run model reads |
|---|---|---|---|---|---|---|---|
| raft-rs | an internal queue, returned in `Ready` / `LightReady` | `RawNode::sent`, `::recvd` | `hand_out` (the queue leaving for a `Ready`) | `step` | `RawNode::raft` and `Raft::msgs` are `pub`, as upstream: a host that reads the queue or calls `Raft::step` directly goes past both (a host contract) | among / among, at the six steps that do I/O (`sent_step`, `recv_step`) | the records |
| OpenRaft | a command queue the host drains; returned replies; stream requests; heartbeat events | `EngineOutput::gsent`, `::grecvd`; `StreamProtocol::gsent` (each entry a component, its other end, and the physical message it belongs to) | `hand_out` (the queue); the returned vote replies; `hand_heartbeats`; `next_request` (a stream) | the handlers that are handed a message, `handle_notification`, and the two readings of a request past the Engine's step (`ghost_learn_commit`, `ghost_ae_echo`) | as on 2026-11-21, the queue's exit and the snapshot send are host code not in the port; `heartbeat_handle.broadcast` is a forwarding call; five readings that depend on the receiver's own state rest on boundary rows (the lint lists them, `ANN`) | among / among (`sent_step` with the gain closed under payload readings, `recv_step` with `read_ok`) | the records; the network premise is on physical messages |
| Kademlia | a queue the host drains through `poll`; requests parked for a dial, given to the new connection's handler | `Behaviour::gsent` (peer, event, and the log's packet), `::grecvd` (peer, event) | `hand_out` (the queue); `park_recorded` (a proof function, at the parking site) | the handler entry, once, at its top | `preload_new_handler` (gives a handler the parked requests) is outside the verified region (KG20); the lint keeps it the only such caller. The parking site and its `park_recorded` are tied by reading, not by a statement. The record says "put on a way out", not "left" | among / among (`sent_step`, `rx_step`) | `sent` from the record; `recvd` off the log |
| smoltcp | `dispatch` calls the host's `emit`; `process` returns a reply | `SocketGhost::sent`, `::recvd` (the packet as it crossed, with its reading) | `emit_recorded`; `process` (its reply) | `process` | none known; the old premise on the host's closure is gone | equal / among (the converse, "the segment handed in was consumed", stays beside it in `consumes_seg`) | the records |
| quinn | bytes written into the host's buffer | `StreamsState::gsent`, `::grecvd` | the six `send_*` | `couple::glog_rec` (a proof function: the frame is recorded where the log records the segment that consumes it) | a STREAM frame's payload is copied after its header by the caller, its bytes proved the frame's; BLOCKED frames (outside the spec) are not claimed | equal / equal | the records |
| Qdrant | a call to the host's notifier | `ConsensusManager::responses`, `::recvd` | `notify_operation` (verified, around the forwarding call `host_notify`) | `apply_normal_entry` | `host_notify` is a forwarding call; upstream's configuration change answers an `AddPeer`'s submitter itself (R1, out of scope: the steps state their I/O with no configuration change in range) | equal / among (with the case's equation beside it) | the records |
| TiKV | the client's callback | `Host::outs`, `::ins`; in the concurrent host `SchedGhost::outs`, `::ins`, inside the atomic invariant | `execute_recorded`; in the concurrent host `execute_recorded_c` and `read_get` (through `ghost_store_hand_over`) | `arrive`; in the concurrent host the arrival event (`ghost_store_arrive`) | the forwarding call to the client; the two proof-function crossings may be called only where the message crosses (the lint's `callers`). What the verified slice leaves out is listed in `tikv/coupling.md` | sequential host: among / within (a request is handed in at `arrive`, its segments recorded by a later `effect`). The concurrent host's steps are critical sections, outside the step table | the records, in both hosts' run theorems |
| Timely | a call to the progress channel | `Progcaster::gsent`, `::grecvd` | `Progcaster::send` | `Progcaster::recv` | `channel.push` / `channel.pull` are forwarding calls (the lint keeps each inside its wrapper); data messages between operators have no record (outside the progress protocol's spec) | equal / equal at `Subgraph::step`, under the bindings' guard (`io_bound`) | the log (open: `timely/roadmap.md` §14) |
| delta-rs | a call to the object store | `StoreView::puts`, `::recvd` (an answer with the history the writer then knows) | the `put_opts` shim | the `put_opts`, read and replay shims; the entry (the prepared snapshot crosses as the store's first answer) | the forwarding calls to the store; the entry's one host contract (`entry_ok`); `IntoFuture::into_future` is unverified glue that only calls the entry | equal / among at the one step, a commit (`into_future_entry`) | the records |
| Mako | the return value of `step` | none | none | none | as on 2026-11-21 (out of the main set) | not on the forms | no record (`run_ok` over the logs) |

What the 2026-11-21 inventory found, and where each point stands:

1. *"No case has the wrapper as designed."* Nine have: the library's `IoRec`, extended by `cross` only, and the four
   predicates of a crossing. The step's statement against the log is the library's too (§8.6).
2. *"Sends are in better shape than receives."* Every case has a receive wrapper. Three state the receive half as
   an equation at the step (quinn, Timely under its guard, and Qdrant beside the library's form); the others
   *among* or *within*, with the reason in each case's paragraph.
3. *"'Only through the wrapper' is nowhere enforced by a check."* The lint enforces it for the records (`.cross(`
   only in listed wrappers; for OpenRaft, Kademlia and Timely also the raw hand-over calls). It does not see a
   host that reaches a `pub` queue (raft-rs) or code outside the verified region (Kademlia's `preload_new_handler`).
4. *"The equation rarely reaches the step."* It does in every case: the strict check asks each step for both
   records' change, and each step that does I/O for its statement against the log.
5. *"Four cases' run models do not read an I/O record."* Two are left: Timely reads the log, Kademlia reads its
   receipts off the log (its sends are from the record). Mako is unchanged.

#### The inventory of 2026-11-21 (before the work; kept as found)

What each case had, read from the code of `208409e2` by three read-only surveys (not re-checked line by line; each
survey's own "not determined" items are kept below). Nothing here is a wrong proof. It is a list of where the
connection was proved, where it was a stated assumption, and where it was missing. Later notes inside a cell
("Since ...") were added as cases changed; the table above is the current state.

| Case | Messages leave by | Send record | Send wrapper and its contract on the record | Paths past the wrapper | Receive record | Receive entries and what they say | Run model's `sent` / `recvd` |
|---|---|---|---|---|---|---|---|
| raft-rs | an internal queue, returned in `Ready` / `LightReady` | `sent` (`GHist`) | `hand_out`, verified, private: equation `sent' == sent + out`. Not exported: the steps state `grows(sent)` and "recorded in the log" | none in verified code; `raft` and `msgs` are `pub`, nothing forbids the host reading the queue | `recvd` (`GHist`) | `step`: equation. `step_checked`: nothing (closed 2026-11-21). `Raft::step` / `Raft::step_checked` (reachable through the `pub` field): no record | the records |
| OpenRaft | a command queue the host drains; return values; stream requests; heartbeat events; snapshot by host code not in the port | none | `EngineOutput::hand_out`, verified: equation on the real queue only. `next_request`: "recorded", on a trusted row. `broadcast`: trusted, a premise only | the queue's exit is host code not in the port; the snapshot send has no interface | none | every handler states `log_grows_in` (the new receipts are within the given set, an upper bound); an equation on the log's receipts on the append path only | free parameters `ins` / `outs`, tied by the step contracts: every out is recorded, every new receipt reads an in. Not: every out left, every in was handed in |
| Mako | the return value of `step` | none | none | the handlers are `pub` beside `step` | none | `step`: the receipts appended are among the event's (upper bound), under `ginv && coupled` | none (`run_ok` over the logs) |
| Kademlia | a queue the host drains through `poll_k3` | none | `hand_out`, verified: requires the `Send` in the log; equation on the real queue. `poll_k3`: "recorded in the log" | `preload_new_handler` (outside the verified region) hands parked requests straight to a handler | `ginputs` (host events the log consumed) | `on_connection_handler_event_k3`: `inv` and growth only; three arms and one early return record nothing; the token is assumed by the shell | read off the log |
| smoltcp | `dispatch` calls the host's closure; `process` returns a reply | `Context::wire` (`GHist`), the closure's path only. **Since A24 step 1:** `SocketGhost::sent` (`IoRec<TcpIo>`) | `emit_recorded`, verified: equation on `wire`, forwarded from an assumed contract of the host's closure. **Since step 1:** `emit_recorded` (`sent_gains` on `Ok`) and `process` (its reply), no closure premise | `process`'s reply never enters `wire`; `wire` is a `pub` field. **Since step 1:** none | none. **Since step 1:** `SocketGhost::recvd` | `process`: on the log, the segment consumed is the argument. **Since step 1:** `recvd_gains` with the segment, beside the log clause | read off the log. **Since step 1:** the records |
| Timely (on the library since 2026-11-23, timely/roadmap.md §13: the records are `Progcaster::gsent` / `grecvd`, crossed in the verified `send` / `recv`; `push` / `pull` are forwarding calls) | a call to the progress channel | `sent()` on the trusted channel | `push`, trusted: equation. `Progcaster::send`, verified: equation, conditional | none found for progress messages; data messages between operators have no record | `received()` on the trusted channel | `pull`, trusted: equation. `recv`, verified: equation | none (its run model has no `sent` / `recvd`); a lifetime equation record == log's sends inside `logs()`, guarded |
| TiKV | the client's callback; a read's value by return | `outs` (replies the spec observes) | `execute_recorded`: no clause on the record; the record is pushed at separate proof sites | `read_get` returns the value recorded at `read_snap`; the `drive_*` helpers; four trusted functions with the callback | none (`CHost`: a token map of arrivals) | `arrive`: nothing (a premise, `cmd_ready`); `CHost::arrive` has no `ensures` | not instantiated |
| Qdrant | a call to the trusted notifier | `responses` (`GHist`). **Since A24 step 1 (QD14):** an `IoRec` | `notify_operation`, trusted: requires the close recorded last; equation, assumed. **Since QD14:** verified, around the trusted forwarding call `host_notify`; the equation proved | one site; `pub` function and field. **Since QD14:** in scope none; out of scope (R1) upstream's configuration change answers an `AddPeer` itself | none. **Since QD14:** `recvd` (`IoRec<QIo>`: the entry and its reading) | `apply_normal_entry`: equation on the log; `apply_entries`: conditional. **Since QD14:** `recvd_gains` at both (`apply_entries` in scope) | `responses` / read off the log. **Since QD14:** both records |
| quinn (on the library since A24, 2026-11-21) | bytes into the host's buffer | `gsent` (`IoRec`) | six verified `send_*`: require the frame last in the log; `sent_gains` with the bytes written | the STREAM payload is copied after its header by the caller, its bytes proved the frame's (`wire_of`); BLOCKED frames (outside the spec) are not claimed (`is_prefix_of`) | `grecvd` (`IoRec`), extended by `glog_rec` only | the `received_*` handlers: `recvd_gains(.., seq![f])`, under the peer premises (the gate) | the records |
| delta-rs | a call to the trusted `put_opts` | `StoreView.puts` (`GHist`) | `put_opts`, trusted: requires the put last in the log; equation, assumed; re-exported by `commit` | `write_commit_entry`, `abort_commit_entry`, `object_store()` carry no record; the real entry (`into_future`) is unverified glue that makes the ghost arguments | `WLog.recvd`, extended by a ghost "learn" at two points, not at the reads | the read shims: growth and membership of the store view, nothing on `recvd` | the records |

What the table says:

1. **No case has the wrapper as designed.** Every case wrote its own; the library supplies the container (`GHist`)
   and `picks`, not a wrapper or its contract. `sent_last` is defined three times (Delta, Qdrant, quinn).
2. **Sends are in better shape than receives.** Eight cases have a send wrapper of some kind, six with an equation
   (three of those assumed, in a trusted function). A receive wrapper exists in Timely only; elsewhere the entry
   points record, and what they state ranges from an equation (raft-rs `step`, quinn and Qdrant on the log) to an
   upper bound (OpenRaft, Mako) to nothing (Kademlia, TiKV).
3. **"Only through the wrapper" is nowhere enforced by a check.** Where it holds, it holds by a single call site,
   a private function or an invariant on the queue. Record fields are `pub` and `GHist::push` is public, so the
   record itself is protected by convention.
4. **The equation rarely reaches the step.** Where a wrapper has it, the public step usually keeps only growth or
   membership (raft-rs, Kademlia, TiKV, Timely). smoltcp's `dispatch`, Qdrant's `apply_normal_entry` and delta-rs's
   `commit` do export it.
5. **Four cases' run models do not read an I/O record** (Kademlia, smoltcp read the log; Timely and Mako have
   none), and OpenRaft's reads free parameters. Reading the log is sound when IOMatch holds at the boundary in
   both directions; the step contracts give "what left is recorded" more often than "what is recorded left".

Real paths past the wrapper, to decide case by case: Kademlia's `preload_new_handler`; smoltcp's reply from
`process` (it is stated on the log, not in `wire`); quinn's STREAM payload; TiKV's `read_get`; delta-rs's
store calls without the record; OpenRaft's snapshot send.

Found on the way: in `src/ports/openraft/engine/engine_impl.rs`, `handle_install_full_snapshot`'s clause
`out_frame_but_last(old(self).output, self.output)` stands after a `//` on its line, so it is a comment and not
a postcondition. Not changed here.

Not determined by the surveys: every `queued_events` push site of Kademlia one by one; whether smoltcp's host
sends `rst_reply` outside `process`; Timely's data-channel pushers; what OpenRaft's host does when it drains the
queue; whether anything restricts access to `raft.msgs` in raft-rs.

**The plan to close it (2026-11-21, proposed; not started).** What "closed" means, per case and per direction:

- *S (send).* The wrapper's contract is an equation, `sent' == sent + what left`, it requires what leaves to stand
  in the log as a `Send`, and the public step that hands the messages out states the same equation in terms of
  what it returns.
- *R (receive).* The entry's contract is an equation, `recvd' == recvd + what was handed in`, and every `Recv` the
  step records reads one of those.
- *N (no way past).* A check, run by the gate, that the I/O types cross only through the wrapper: the record
  cannot be extended elsewhere (the handle is private, as `guarded_resource!` makes the log), and an entry point
  whose signature carries an I/O type is one of the listed ones.
- *T (trusted).* What stays trusted is named and is a forwarding call only; an assumption on a host (a closure, a
  shell, a channel) is written as a contract of that call.

Steps:

0. *The interface, once, in the library* (with raft-rs as the first instance). An I/O record handle with a private
   extension: `out(msgs)` (requires each message recorded as a `Send`; ensures the equation) and `in(m)` (ensures
   the equation); `sent_last` moved to the library; a macro clause for the step's export. The no-way-past check.
1. *Cases where a clause or a visibility is missing* (about half a day to a day each): raft-rs (export the
   equation; close the `pub` queue and record fields or state why not), quinn (the STREAM payload through the
   wrapper; the branches where a peer premise fails), smoltcp (the reply of `process` into the record; `wire`
   private), Qdrant (the record and the notifier's visibility; the entries that record nothing).
2. *Cases where a record or an entry contract is missing* (one to two days each): Kademlia (a send record; the
   receive entry's contract; `preload_new_handler` either verified or a named host contract), Timely (the records
   into its run model; the data messages' scope stated), delta-rs (the real entry: `into_future`'s glue as a
   contract instead of `assume_new`; the reads against `recvd`).
3. *Cases where the boundary itself is not modeled* (two to three days each): OpenRaft (an I/O record at the
   queue's exit, `ins` / `outs` read from it instead of free; an interface for the snapshot send; the commented
   clause), TiKV (the callback wrapper's contract on `outs`; `arrive`'s record and postcondition; the read's
   value; its run model).
4. *The checker, strict*: every case with `emit` / `take` lists, no `unclassified` cell left, the no-way-past
   check in the gate.
5. *The trusted base, restated per case* from what steps 1 to 3 leave.

**Step 0 as built (A24, 2026-11-21).**

- *The library* (`src/protocol/ghost_log_io.rs`). `IoRec<M>` is the I/O record: a tracked handle with a private
  sequence, made empty by `new()` and extended by `cross(ms)` only; it has no rollback (a message that left cannot
  be unsent). The contract every case uses, as four predicates: `sent_gains(sent0, sent1, out)` and
  `recvd_gains(recvd0, recvd1, inp)` (the record gained exactly these, in order), `sent_same` and `recvd_same` (it
  is as it was).
- *No way past* (`scripts/io_boundary_lint.py`, in the gate's lint job and the workflow). `.cross(` is called only
  in the functions a case lists as its wrappers, `IoRec::new(` only in the constructors it lists, and a field of
  type `IoRec` is declared only where listed. It was tried with a wrapper removed from the list, the constructors
  removed, and a field removed: each is reported.
- *raft-rs.* `RawNode::sent` and `RawNode::recvd` are `IoRec<Message>`. The wrappers are `hand_out` (send: the
  queue leaves for the `Ready`; `sent_gains(.., out@)`) and `step` (receive: the message handed in). All 24 steps,
  and the helpers `gen_light_ready`, `commit_ready`, `commit_apply`, now state each direction: `ready`, `advance`,
  `advance_append` state `sent_gains` with the messages of the `Ready` / `LightReady` they return, `advance_checked`
  the same on `Ok` and `sent_same` on `Err`; `step` states `recvd_gains(.., seq![m])`, `step_checked` that or
  `recvd_same` (a refused message); every other step `sent_same` and `recvd_same`. This closes the two things
  left open above: the equation now reaches the public steps, and `step_checked` says what its message does.
  No executable line changed.
- *The checker* (`step_contracts.py`, `strict_io`). For a case on the library's record every step must state each
  direction, and a step that does I/O must state the gain; silence is no longer read as "no I/O".
- *What stays a host contract in raft-rs*: `RawNode::raft` and `Raft::msgs` are `pub`, as upstream, so a host can
  read the queue without `ready`; `Raft::step` is reachable the same way. The certificate covers hosts that use
  `RawNode`'s entry points.

**smoltcp as built (A24 step 1, 2026-11-21; `smoltcp/coupling.md` §13).**

- *The records* are on the socket, `SocketGhost::sent` and `::recvd`, `IoRec<TcpIo>`: the packet as it crossed
  (`WireSeg`) and the segment the socket read it as then (the reading depends on SND.UNA, RCV.NXT and the ISNs at that
  moment, and the run model's packets are segments). `Context::wire` is gone: a `Context` belongs to the interface
  and is shared by its sockets, while the run model reads one socket's states.
- *The wrappers.* `emit_recorded` (send, `dispatch`'s one call of the host's `emit`): `sent_gains(.., [the packet])`
  when `emit` returns `Ok`, the record as it was on `Err` (the log's record is taken back there, A18-2b; the
  record has nothing to take back). `process` (send for its reply, receive for its segment): `process_io`, i.e.
  `sent_gains(.., reply_io(r))` and `recvd_gains(.., seg_io(ip_repr, repr))`, both crossed at each of its four
  returns.
- *The host contract* lost its clause "the closure records on `wire` what it sends": the closure gets
  `&mut Context` only and cannot reach the socket's records.
- *Every step, both directions* (strict): `process` both gains, `dispatch` `sent_gains` or `sent_same` and
  `recvd_same`, the six API calls `sent_same` and `recvd_same`; the setters and the closure forms `send` / `recv`
  (not steps) state both "as it was".
- *Records against the log* (`io_inv`, beside `node_inv`): the send record's segments are the log's `Send`s in order;
  the receive record and the log's consumed segments are the same set. Proved at every boundary of a run from the
  calls' own equations (`Socket::io_step`), not restated by each step.
- *The run model* reads `sent` and `recvd` off the records; `theorem_exec_smoltcp`'s text is unchanged, its `net_ok`
  premise is now over what crossed. `theorem_port_run` and `theorem_port_compose` are unchanged.
- *What it cost.* `process` and `dispatch_decide` (rlimit 60) went over their limits in whole-crate runs and now run
  in their own solvers; `process`'s I/O statement is one hidden predicate given at each return by a lemma. One exec
  change, in port scaffolding: `emit_recorded` takes the record as a tracked argument instead of `&self` (the
  packet borrows the transmit buffer across the call; `smoltcp/port-audit.md` §5.22).
- *Controls* (`scripts/smoltcp_negative_controls.sh`, 8 of 8 rejected): the crossing in `emit_recorded` removed;
  `process_io` with `sent_same` for `sent_gains`, and with `recvd_same` for `recvd_gains` (each fails where it is
  proved); a crossing outside the wrappers (it verifies; the lint reports it); and last round's four StateMatch
  controls. Gate on `1dd4763c` green, 10,414/0.

**Is the library's interface enough? (smoltcp's answer.)** Yes; nothing in it had to change for this case.
- *`IoRec` on the node, not in a passed-in context.* The library does not say where a record lives. smoltcp's was
  in the host's `Context`; it moved to the node, because the run model reads node states. The only friction was
  Rust's: the wrapper needs the record mutably while the packet borrows another field of the node, so the record
  is passed as `Tracked<&mut IoRec<_>>` from a field borrow. A case whose record sits in a host-owned context
  should expect the same move.
- *No rollback.* No difficulty for a synchronous send: the record crosses after the interface's result is known, and
  only the log, which records before the hand-out, is taken back. A case that hands a queue out (raft-rs) crosses at
  the hand-out. The window left is the one while the send is in flight, which the run model's P2 (the sending call
  returned first) keeps outside its runs.
- *The four predicates* sufficed. `dispatch` needed "nothing or one packet", a case-level disjunction of `sent_same`
  and `sent_gains(.., seq![io])` (`emitted`); a library form for an optional gain would save it. A step's I/O
  statement can be a named predicate whose body uses the library's names (the checker reaches them).
- *What each case writes by hand* is `io_inv` and the run-model lemmas that read it (here `lemma_io_inv_step`,
  `lemma_tcp_io`, `lemma_tcp_node_ok`): the library relates the records to nothing. A generic lemma, from
  per-call record equations and log growth to `call_ok` and `bound_ok`, would remove most of that from each case.
- *The lint* keys on the record's names (`sent`, `recvd`, `rec`) or `IoRec` on the line of a `.cross(`; a case
  naming its record otherwise would pass unchecked. Matching any `.cross(` would be safer.

**Step 1, quinn (2026-11-21, `quinn/roadmap.md` §10).** The library's interface was enough as it is. The records
are `IoRec`; the send wrappers are the six `send_*`, the receive record's one writer is `glog_rec` (it records a
segment with the frame it consumes). Every step states both directions through the growth predicate it already
stated (`logged_recv`, `logged_emits_io`, `logged_app`, ..., `gsame`), so the change at the steps was eight
predicate bodies, one lemma (`lemma_io_grows`) called by the two frame writers, and three contracts (`set_params`,
the two 0-RTT steps). quinn is strict in the checker and listed in the lint. Two things the format met that raft-rs
did not: a wrapper that is a proof function (the receive record is written where the log records the segment, at
the handler), and a frame whose bytes are written in two parts (the STREAM payload after its header).

**Qdrant as built (A24 step 1, QD14, 2026-11-21; `qdrant/host.md` §8).** The send record `responses` and a new
receive record `recvd` are `IoRec`s on the manager. `notify_operation` became the verified send wrapper around a
trusted forwarding call (`host_notify`, no contract), so the equation on `responses` is proved where it was
assumed. `apply_normal_entry` is the receive wrapper: each entry handed to the operation applier crosses, at the
function's returns, with the apply layer's message the peer read it as (`QIo`, as smoltcp's `TcpIo`: the reading
depends on the outcome). Both steps state each direction in the library's words; `apply_entries` with no
configuration change in range, because upstream's configuration change answers an `AddPeer`'s submitter outside
`notify_operation` (R1, out of scope). `rx_inv` ties the receive record's readings to the agreement log; the run
model reads both records. Controls `qd14-*` (five). For the library: the same answers as smoltcp; in addition, a
record the host builds needs no constructor in the lint, and a step whose I/O statement holds only in scope writes
it as an implication, which the strict checker accepts by name.

**delta-rs as built (A24 step 2, DL8, 2026-11-21; `delta-rs/roadmap.md` §10).** Both records are `IoRec`s on the
writer's view of the store (`StoreView::puts`, `StoreView::recvd`). The four store calls that were trusted are
verified wrappers around trusted forwarding calls whose contracts keep only the answer and the view's growth:
`put_opts` (send: the request with the history below its version, on every answer, since a put may land after an
error; receive: the answer), `read_commit_entry` and the snapshot's `try_new` and `update` (receive). A receive
record entry is the answer with the history the writer knows after it (`SAns`, as smoltcp's `TcpIo` and Qdrant's
`QIo`: the reading depends on the moment). The ghost record the log used to keep (`WLog::recvd`, extended by a
ghost "learn") is gone: IOMatch's receive half is now that every receipt of the writer's log is the reading of one
of the record's answers (membership, not equality: the log learns at its own points, so not every answer is a
receipt), and that the view is the last answer's. The real entry is verified (`into_future_entry`): it makes the
records, lets the prepared snapshot cross as the store's first answer, and asks the glue for one named host
contract (`entry_ok`) instead of building the ghost arguments with `Ghost::assume_new()`. No executable line of
the port changed (the wrappers' bodies were `unimplemented!` stand-ins). Controls `dl8-*` (seven, one a lint
control).

**Is the library's interface enough? (delta-rs's answer.)** Yes for the records and the four predicates. Three
things the case met:
- *A receive half by membership.* The log does not receive every answer; it learns a view at chosen points. The
  case writes "every receipt is some answer's reading" itself (`answered`, `lemma_answered_grow`,
  `lemma_answered_learn`). A library form of that relation (a record, a reading, the log's receipts), with the
  growth lemma, would serve any case whose node learns a summary of several answers.
- *Exits without a proof block.* An `.await?` returns the callee's error before any proof can run, so the growth
  lemma had to be a broadcast (at module level: inside a nested function it did not reach the exits).
- *The checker.* delta-rs has no row: its one host-facing step is the entry, by value, and the run model's steps are
  segments inside the commit loop. The wrappers state the gains; a row needs a notion of step the checker does not
  have yet (step 4).

**Step 3, OpenRaft (2026-11-22, `openraft/roadmap.md` §0.10).** The send direction only. OpenRaft has
raft-rs's shape (verified code builds a message and hands it to a network module that is not verified), with two
verified objects handing messages over: the Engine (its command queue, a returned reply, the heartbeat events) and
a replication stream. Each has an `IoRec`; four functions extend one. What the format met here that the earlier
cases did not: steps that cannot say statically whether they send (the tick, `startup`: an election may start), so
14 of the 28 steps state `sent_step`, "the record gained some messages and the log holds each", and the run
theorems read a call's sends as the record's gain between its two boundaries (`theorem_exec_openraft_rec`, with
restarts `_crash_rec`). Left as premises: the streams' requests are counted with a call that has recorded them (K
row 57), the host's draining of the queue, snapshots (host code), and the receive direction, which is read off the
log (a receive record would be the log's receipts again).

**OpenRaft phase 2 (2026-11-22, `openraft/roadmap.md` §0.10).** The last point was wrong, and the reason is worth
keeping. Read off the log, a receipt is whatever the receiver's contract allows (an upper bound), and the run
model's network premise asks that every receipt be in its sender's record; four kinds of reading were in none (a
Pre-Vote reply's share, a commit share learned from a request, a read probe, a read acknowledgement), so the
premise was one real runs do not meet, and no control could see it (a control checks that a wrapper records what
it says, not that the sender says all its receiver reads). Now the send records hold each message's full menu,
an `EngineOutput::grecvd` record holds the precise reading of what each entry was handed (one reading, not the
set a contract allows), every step states `recvd_gains` with `recv_step` or `recvd_same` (strict), and the run
theorems read `ins` off the record. What the library lacked here: a "the record gained some messages, and the log's
receipts are among them" form (`recv_step`), the receive twin of `sent_step`; and the lesson that a send record
and a receive record are only useful together when the two ends read a message with one function, which is the
next step (agreement of the readings).

**OpenRaft phase 2, step 3 (2026-11-22): the network premise on physical messages.** Each record entry is tagged
with the physical message it belongs to, and one function gives a physical message's payload readings, at both ends
(`coupling/wire.rs`). A sender's gain holds every payload reading of each message it hands out (`closed`, in
`sent_step`); a receiver's reading of a message is one of its payload readings (`read_ok`, in `recv_step`). Then the
run model's premise on components is a theorem from one on physical messages (authenticated, unchanged delivery)
plus named rows for the readings that depend on the receiver's state (`theorem_exec_openraft_pnet`). For the
library: a tag rides the frames a case already has, where a second, physical record would have needed a frame at
every step; and the rows are a list a lint can keep, so the line between "proved by construction" and "a host's
row" is visible in the code. The theorem with restarts keeps its premise on components (its clause that a
component left before a crash is about the component's ticket).

**TiKV as built (A24 step 3, TIO-1..4, 2026-11-22; `tikv/coupling.md` §4.42).** Both hosts, both directions, on
`IoRec`.
- *The sequential host.* `Host::outs` holds every reply handed to a client with its reading (`Some(r)` for a reply
  the spec observes, `None` otherwise), crossed by the reply interface (`execute_recorded`, forwarding to the
  client's callback) at the hand-over; the record reaches it through every reply path of the scheduler as a tracked
  argument. What a path hands out is `replied(o0, o1, rep)`: its own reply first, then the errors of the commands it
  wakes, the gain stated with `sent_gains`. `Host::ins` holds the requests, crossed at `arrive`; `rx_ok` (every live
  command was handed in) joins `host_inv`. The four steps are strict in the checker. Until TIO the status reply was
  pushed in a proof block before the hand-over, other replies were not recorded, and nothing recorded the requests.
- *The concurrent host.* The records are the atomic invariant's (`SchedGhost::outs`, `::ins`). The request crosses
  at the arrival event; IOMatch's input half joins the store layer of the fine invariant. A reply leaves after the
  engine's lock is released, so the record cannot be behind that lock: a reply the spec observes is recorded with a
  ticket (a pending entry in the invariant whose record is in the history), and the hand-over takes the ticket and
  crosses the reply inside the invariant (`ghost_store_hand_over`). A read's value leaves by `read_get`'s return,
  which crosses the read's reply (its two `?` exits spelled out, so that the error reply crosses too).
- *Controls* (`scripts/tikv/negative_controls.py`, `tio-*`, eight).

**Is the library's interface enough? (TiKV's answer.)** For the sequential host, yes, with one addition the case
writes itself: a step that hands out several messages, the last ones decided inside it (the woken commands'
errors), states its gain as the record's new suffix with a shape (`replied`), not as a list fixed in advance. For
the concurrent host the library has no form yet:
- *A record shared by threads.* `IoRec` is a single-owner handle; in `CHost` it lives in the atomic invariant, and the
  crossings open the invariant, so no step can state what its record gained. What keeps the record exact there is
  the record's content (TIO-4c): an entry is what was handed over (the callback's argument, the getter's return),
  written by the wrapper from its own argument, with the spec's reading checked against it; only the wrappers cross,
  and the lint checks who calls the two crossing proof functions. Until TIO-4c an entry was the caller's reading
  alone, checked one way, so an observed reply could be recorded as unobserved. A library form would give `IoRec`
  per-thread knowledge (a fractional view) for steps that want to state their gain.
- *Tickets for a send whose record is made before the hand-over.* The pattern (record under the lock, hand over
  after it, the ticket in between) is OpenRaft's ticket reading in another form; a library version would serve both.

**Kademlia as built (A24 step 2, KIO, 2026-11-23; `libp2p/coupling.md` §21).** Both records are `IoRec`s on the
behaviour. The send record's entry is the message with the packet the log records for it, entered where the
message is put on a way out: the swarm queue (`hand_out`) or the list of requests parked for a dial
(`park_recorded`). The receive record's entry is the event the handler handed in, crossed by the one entry from its
arguments (the shell's token is gone). All 17 steps are strict; the run model reads `sent` off the send record.
What the case met:
- *An event does not determine its packet.* Two requests that say the same to one peer are equal events with
  different packets, so "some `Send` of the log says this event" cannot build the record: the step that logs the
  `Send` hands its packet to the wrapper (`sent_new`). A case whose wire message is not the logged message should
  expect to carry the logged one to the wrapper.
- *"Some messages" again.* A poll hands out as many requests as queries ran: `sent_some`, OpenRaft's `sent_step`
  without the log clause (the invariant has it, `tx_ok`). A library form would serve both.
- *The receive record holds what was handed in, not what it was read as.* Which packet an event is read as is
  decided inside the step, after the point where the event crosses, so the run model's `recvd` stays the log's
  consumed packets, tied to the record by the invariant (`recv_ok`). TiKV's "record what crossed, check the
  reading against it" in another form.
- *Left as it was:* `preload_new_handler` (outside the verified region, KG20) gives a new handler the parked
  requests; the lint keeps it the only such call. Closing it, and tying the parking site to its record by a
  statement, needs one invariant over the pool's parked requests.

Mako is left as it is (out of the main set). Order: step 0 first, alone; then steps 1 to 3 can run in parallel,
case by case. The branches in flight touch the same files and go first or are merged in: `statematch-format`
(OpenRaft, raft-rs), `smoltcp-statematch`, `compact-statematch` (raft-rs).

### 8.6 IOMatch at a step, against the log (2026-11-23)

What a developer reads is the contract of a top-level function. For IOMatch that contract has two halves in each
direction:

1. *The record's change*: what the send (receive) record gained in this call, in the library's words (`sent_gains`
   / `sent_same`, `recvd_gains` / `recvd_same`, §8.5).
2. *Against the log*: how that gain stands to what the call wrote into the log.

After A24 every case but Timely and delta-rs states half 1 at its steps. Half 2 was stated in each case's own
words, or left to the invariant in its lifetime form (from which it follows, but the reader has to put it together).
Read from the code of `9061c3ea`:

| Case | Half 1 at the step | Half 2 at the step | Strength of half 2 |
|---|---|---|---|
| smoltcp | yes, the packet | yes: `emitted`, `process_io` (the packet is the log's new `Send`; the segment handed in is the one consumed) | equal |
| quinn | yes, the frames | yes: `logged_emits_io`, `logged_recv` | equal |
| Qdrant | yes | send: yes (`answers_since` of the two histories). Receive: no, the readings are tied in `rx_inv` | send equal |
| OpenRaft | yes ("some gain") | yes: `sent_step`, `recv_step`; three steps stated the gain without it (below) | among |
| TiKV | yes (`replied`, `recvd_gains`) | receive: `host_call` (the new segments claim only what a request handed in carries). Send: no, in `io_out` | receive among |
| raft-rs | yes, the real messages | no: `sent_ok`, `recvd_ok` in `wf` | — |
| Kademlia | receive yes; send "some gain" (`sent_some`) | no: `tx_ok`, `recv_ok` in `inv` | — |
| delta-rs | at the shims only | the entry states the run's result (`writer_ok`, `wl_done`), not a step | — |
| Timely | at `Progcaster::send` / `recv` only | `Subgraph::step` states `wf`, `logs`, growth | — |

**The library's form** (`protocol/ghost_log_io.rs`). `gain(r0, r1)` is what a record gained. Two strengths, each
with the case's own reading as a parameter:

- *Equal.* `sent_equal(s0, s1, view, new)`, `recvd_equal(r0, r1, view, new)`: the record only grew and its gain,
  read by `view`, is `new`, the messages the log gained in that direction, in order.
- *Among.* `sent_among(s0, s1, rec)`: the record only grew and every message it gained is recorded in the log
  after the step. `recvd_among(r0, r1, lo, l1, reads)`: the record only grew and every receipt the log gained from
  `lo` on reads a message the record gained.

*Among* is what a case can state when a send is recorded by an earlier step than the one that hands it out (a
queue the host drains: raft-rs's `Ready`, Kademlia's poll, OpenRaft's commands), so the step's gain is not the
step's new `Send`s. It does not say every recorded send is handed out.

- *Within* (receive only; added 2026-11-24 for TiKV, the mirror of `sent_among`). `recvd_within(r0, r1, lo, l1,
  reads)`: the record only grew and every receipt the log gained from `lo` on reads a message of the record after
  the step, handed in by this step or an earlier one. For a case where a message is handed in by an earlier step
  than the one that records its receipt (a request queued at its arrival and served later). `recvd_among` implies
  it. The check marks it `in record`.

**The check.** `scripts/locality/step_contracts.py`: a case marked `log_io` must have every step that does I/O in a
direction reach one of the four names from its own postconditions (not through the invariant). The table marks the
strength (`=log`, `in log`); a step without it is a `missing-log` gap, which stops the gate.

**OpenRaft as built (2026-11-23, branch `iomatch-step`).** `Engine::sent_step` is `sent_among` with the reading
"recorded in the log to its destination" (`recorded_to`), and the closure of the gain under payload readings;
`Engine::recv_step` is `recvd_among` with `rx_reads` (a `Recv` names the component's sender and the component), and
`read_ok` of the gain. The form the proofs work with (`sent_parts`, `recv_parts`: a named gain, `outs_recorded`,
`recvs_seq`) is proved the same (`lemma_sent_step_parts`, `lemma_recv_step_parts`), and the lemmas that opened the
old definitions call these, so the steps' proofs are as they were, but for one: `handle_install_full_snapshot` hides
`sent_step` (the new definition open in its context ran it out of its resource limit; it needs only the step
lemmas). Making `sent_step` opaque everywhere was tried and dropped: four steps prove it by unfolding a callee's. The check found three steps that stated the gain without half 2, each with the facts for it already
in its contract: `handle_vote_req` (the reply: `sent_from`), `append_entries` (the batch message map), and
`broadcast_heartbeat` (`wires_sent`). They now state `sent_step` / `recv_step`, which is also what the run model
asks of a call (`or_rec_call`), so every listed step's contract gives the run model's premise as written.

**quinn as built (2026-11-23, branch `quinn-iomatch-step`).** The first user of the *equal* forms. quinn's records
hold the log's frames themselves, so the reading is the identity (`as_is`, added to the library with
`lemma_sent_equal_as_is` / `lemma_recvd_equal_as_is`). `logged_recv` and `logged_recv_free` state
`recvd_equal(.., as_is(), recv_seq(r))` for the reception segment `r` the same predicate says the log gained;
`logged_emits_io` states `sent_equal(.., as_is(), rec_sends(rs))` for the records `rs` the log grew by. The
receive half costs no step a line: the one receive wrapper (`couple::glog_rec`) ensures it in the predicate's
words, so the eight handlers' exits prove it as they stand. The two writers call one lemma at their end. What the
shape asked for: `new` is named by the case (here the frames of the records the step's own predicate says the log
gained), not computed by the library from the two logs; a case whose step predicate does not name the log's gain
has to say it first. Controls 3 (restated), 6 to 8 in `scripts/quinn_io_negative_controls.sh`.

**Kademlia as built (2026-11-24, branch `kad-iomatch-step`; `libp2p/coupling.md` §22).** *Among* in both
directions. The send half is the cheap case: `tx_ok` in the invariant says every entry of the record is recorded,
so the gain is (`io::sent_step`, one lemma). The receive half is not derivable from the invariant: `recv_ok` says
a consumed packet reads *some* event of the record, and the step has to say it is the one handed in at this call.
That took a clause on thirteen helpers of the handler entry (five ensure `rx_new`, eight export the `quiet` they
already proved) and the event threaded through three lemmas; the entry then states `inputs::rx_step`. For the
cases left: a lifetime invariant of the form "every record entry is in the log" gives the per-step send half for
free; one of the form "every receipt of the log reads some record entry" does not give the receive half, and the
cost is a clause on every function between the entry and the log.

**raft-rs as built (2026-11-24, branch `raftrs-iomatch-step`; `raftrs/roadmap.md` A25).** *Among* in both
directions (`bindings::sent_step`, `bindings::recv_step`) at the six steps that do I/O. The send half is from
`sent_ok` in `wf`, as in Kademlia. The receive half cost nothing below the top: the core has stated `recvs_of`
(every `Recv` this call wrote reads the message it was handed) on `Raft::step` and its handlers since A19, so the
step's statement is that clause and the record's gain. The contrast with Kademlia is the point: a case whose inner
functions already state the per-call receive fact gets the step's half by one lemma; a case that kept only the
lifetime invariant has to add the clause all the way down.

**delta-rs as built (2026-11-24, branch `deltars-iomatch-step`; `delta-rs/roadmap.md` §11).** The degenerate
shape: one step, a commit, that makes its records and its log empty and returns them. The gain is then the whole
record and the step's statement is the invariant's at the return over a gain from the empty record
(`writer::io_step`): send *equal* (the puts, read as the writer's requests, are the log's sends, in order), receive
*among*. The step check took a case option for a step that takes its object by value (`by_value`).

**Plan for the other cases (2026-11-23; one session per case, in parallel).**

*Goal, the same for every case.* Every top-level function that does I/O in a direction states, in its own
`ensures` (not through its invariant): half 1, the record's change, in the library's words; and half 2, one of
`sent_equal` / `sent_among` (send) and `recvd_equal` / `recvd_among` (receive), directly or as the body of a
predicate the function names. Then the case is marked `log_io=True` in `scripts/locality/step_contracts.py` and
the check passes with no `missing-log` cell. Prefer *equal* where the case has it; state *among* where a send is
recorded by an earlier step than the one that hands it out. Do not weaken what a step states today: if the
library's form says less than the case's predicate, keep the rest of the predicate beside it (OpenRaft keeps
`closed` and `read_ok`).

*Starting point.* `origin/main` (the library forms, the check and OpenRaft are on it since 2026-11-23). Read: this section; `src/protocol/ghost_log_io.rs` (the
last block); OpenRaft's `sent_step` (`src/ports/openraft/coupling/view.rs`) and `recv_step`
(`coupling/recv.rs`) with their `_parts` lemmas, as the worked example.

*Method that kept OpenRaft cheap.* Redefine the case's step predicate as the library form; keep the old body as
a second predicate (`*_parts`) with a lemma that the two are the same; in every lemma that opened the old
definition, call that lemma. The steps' proofs then stay as they are. If a function runs out of its resource
limit with the new definition open, `hide` the predicate in that function before raising a limit. Run the step
check early (`scripts/locality/audit_surface_check.sh <verus> <dir>` dumps the VIR and runs it): in OpenRaft it
found three steps that stated the gain and not the log.

*Per case.*

| Case | Where | Today | To do | Expect |
|---|---|---|---|---|
| smoltcp | `src/ports/smoltcp/socket/tcp.rs`: `emitted`, `process_io`, `io_step` | half 2 at the step, in its own words; send equal (`io.seg` is the call's new `Send`) | restate the send half as `sent_equal`. The receive half is not an order-preserving equation (one segment is consumed by up to five records): try `recvd_among`; if the case also needs "every segment handed in was consumed" at the step, say so here before adding a third form to the library | half a day; the first user of `sent_equal`, so report whatever is awkward in its shape |
| quinn | done (above) | | | |
| Qdrant | `src/ports/qdrant/host/entry.rs` (`apply_entries`, `apply_normal_entry`), `host/agreement.rs` `rx_inv` | send: `sent_gains(.., answers_since(h0, h1))`, an equation already. Receive: `recvd_gains` with the record's own suffix, the tie to the agreement log only in `rx_inv` | send: `sent_equal`. Receive: state at the step what `rx_inv` gives over the step (the readings gained are the agreement log's new entries): `recvd_equal` if it holds per step, else `recvd_among` | half a day to a day; both steps are guarded by `no_conf_changes` (R1), keep the guard |
| TiKV | `src/ports/tikv/storage/txn/scheduler.rs` (`run_next`, `effect`, `deadline`, `arrive`), `surface/store.rs` `replied`, `io_out`; `host_call` | receive: `host_call` (the new segments claim only what a request handed in carries). Send: `replied` says which replies; that each observed reply is in the history is in `io_out` (invariant) | send: `sent_among` at the three reply steps with the reading "a reply the spec observes is matched in the history" (`reply_matched`; replies the spec does not observe are vacuous). Receive: restate `host_call`'s clause as `recvd_among` if its shape fits (it is over `ins`, the whole record, not the gain: say so if it does not) | a day; the sequential `Host` only (the concurrent `CHost`'s steps are critical sections, outside the step table) |
| raft-rs | done (above) | | | |
| Kademlia | done (above) | | | |
| Timely | `src/ports/timely/progress/subgraph.rs` (`Subgraph::step`, `outputs_ok`, `logs`), `progress/broadcast.rs` (`Progcaster::send` / `recv`) | half 1 at the caster's two methods only; `step` states `wf`, `logs`, growth; not on the strict check | first the strict check (half 1 at `step`: what the caster's two records gained), then half 2: the batch sent is the log's `SendUpd` (the lifetime equation is inside `logs`, guarded), the batches received are its `RecvUpd`s | 1 to 2 days; `timely/roadmap.md` §13 lists strict steps and the run model on the records as left |
| delta-rs | done (above) | | | |

*Rules for every session.* A fresh worktree and branch per case; never the main checkout; never `origin/raft-rs`.
No executable line changes (a rewrite Verus forces goes into the case's port-audit ledger). At most three Verus
runs at once on the machine; stop only your own processes, by PID. Explicit triggers on every new quantifier
(the gate allows no trigger note). Controls: at least the definition without half 2 and one step without the
statement (the step check must report it). Record what was built in the case's own doc and one "as built"
paragraph here. Gate on a clean pushed tree (`scripts/ci_local.sh --report format test lint rolling drift mako`,
`VERUS_ROLLING` set), logs copied to `~/gate-logs/`. No merge into `main` until the user asks. Report anything
the library's forms cannot say instead of bending the case to fit.

**smoltcp as built (2026-11-23, branch `smoltcp-iostep`; smoltcp/coupling.md §14).** `emitted` (at `dispatch`) is
`emitted_gain` (half 1) and `sent_equal` with the reading `io_seg` (a packet as its segment) against the call's new
`Send`s; the old body is `emitted_parts` with a broadcast equivalence, so no proof changed. `process` states
`sent_equal` (the reply) and `recvd_among` with `rx_reads` (a `Close` that consumed a segment reads the packet
handed in), from one lemma called at its four returns. First user of `sent_equal`: it fits; its `new` is named
through the case's records (`rec_sends(rs)` under `grows_by`), not through the two logs. The receive half's
converse (the segment handed in was consumed) stays in `consumes_seg`, beside the library's form: no third form
needed for this case.
**Qdrant as built (2026-11-23, branch `qdrant-iostep`; qdrant/host.md §10).** Send: both steps state `sent_equal`
with the identity reading against `answers_since` of the two histories (at `apply_normal_entry` unconditionally; at
`apply_entries` under R1's guard). Receive: `rx_step` is `recvd_among` against the agreement log's entries, with the
case's equation beside it (the readings gained are the log's new entries, in order). `recvd_equal` does not fit: a
record entry may have no reading, and the form's reading is total; a form with a partial reading would say the
equation in the library. Broadcast derivations did not fire at every exit of the large functions; explicit calls do.

**Merge gate (smoltcp and Qdrant).** Green on `61979016` (origin/main `5218a4f6` with both case branches merged), six
jobs: 10,602 verified, 0 errors, 0 trigger notes; step contracts no new gap. Logs: `~/gate-logs/iostep-merge-61979016`.

**TiKV as built (2026-11-24, branch `tikv-iostep`; tikv/coupling.md §4.46).** Both halves are clauses of `host_call`,
which each of the sequential host's four steps names. Send: `sent_among` with `out_rec` (a reply the spec observes is
matched in the history after the step), from `io_out` after the step. Receive: `recvd_among` does not fit (a request
is handed in at `arrive`, its segments are recorded by a later `effect`, where the record gains nothing), so the
library gained `recvd_within` and `host_call` states it with `seg_reads` (a segment's `Close` reads a ticketed request
that carries what its label claims). The case's older clause stays beside it (one request for all of a step's
segments, in the record before the step). The table's receive mark sits at `arrive`; the content is at `effect`.

**Timely as built (2026-11-24, branch `timely-iostep`; timely/roadmap.md §14).** `Subgraph::step`, the case's one
step, is now on the strict check: it states both records' gains (the sub-steps frame the caster; `send_progress` and
`Progcaster::send` state the send record's growth unconditionally), and, under the bindings' guard before and after
(`io_bound`), `io_step`: `sent_equal` and `recvd_equal` with the identity reading against the log's new `Send`s and
the messages of its new `RecvUpd` segments. The forms fit; the guard is the case's.

### 8.7 The ticket library's contract (2026-11-27)

The ticket library (`ghost_log_tickets.rs`, `ghost_log_tickets_bridge.rs`; OpenRaft uses it, Qdrant in one module) lets an
action's records spread over several calls and certifies the action later, at its ticket's place in the opening
order. This section states what the library itself guarantees and what a case that uses it must prove on its own. The
library's header states the same.

**Guaranteed by the library.**
- *The certified groups.* GroupValid and LogLegal (`ticket_ok`): the certified log is a legal closed log, so the entry
  theorem and the composition theorem apply to it. A `Close` may come any number of steps after its ticket opened: it
  inserts its group at the ticket's place and re-validates the groups after it (`close_ok`).
- *The pending effects.* The accounting (`accounted`): the raw replay is the certified state followed by the pending
  effects, each enabled where it stands. So a pending action can always be placed after the certified ones, or
  dropped.

**Not guaranteed.** Anything about a pending action as an action. Until its `Close`, the library checks its effects one
by one (`P::enabled`), not that together they form its labelled step.

**Owed by a case.** Only when the case exposes a pending action before its `Close`:
- a message the action sends: the case proves the send legal, for example from the certified state (OpenRaft's
  `ahead.rs`, `ahead_at`);
- a write that becomes durable: the case's restart certificate is computed from what is durable, not from what has
  closed (OpenRaft's `keep.rs`: `keep_log(tl, io)` counts the tickets the durable io covers).

Why nothing more is needed. A message may leave only for a certified action, and a `Close` is a certification. So an
action whose certification was forgotten, and with it its `Close`, sent nothing; if it also left nothing durable that a
restart keeps, it had no effect outside the node, and the accounting places it after the certified behavior. Closing a
ticket in the step it becomes certifiable (OpenRaft's `quiet`) keeps the certified log complete; it is a case's
choice, not a safety obligation.

**What OpenRaft adds, for itself.** Its tickets are complete when they open: `tl_group_open` takes the whole group
(opener, writes, sends, label) and requires it to be its action from the state before it (`segment_ok`); afterwards
only `sent` changes (`tl_release`). So its sequential view reads every open ticket as closed, `groups_ok` checks each
one as an action, and the run theorem without restarts reads the view (`theorem_exec_openraft`). It also states `quiet`
(in its operations' postconditions), the early sends (`ahead.rs`) and the restart certificate (`keep.rs`). A case
whose tickets are not complete when they open cannot read them as closed: until they close, their actions are checked
effect by effect only.

**`canonical` made opaque (2026-11-27).** The library's `canonical` (no `Set` after a `Send` within a segment) is a
two-trigger quantifier; left open, it was instantiated 1.7M and 2.4M times in two of OpenRaft's step contexts, and one of
them carried a local `hide`. It is now opaque. The three proofs that read its body reveal it: the library's
`lemma_canonical_append`, and OpenRaft's `lemma_tl_empty` and `lemma_next_group` (`coupling/tickets.rs`). The local
`hide` (`coupling/vote.rs`) is gone. Verified: the 188 modules of OpenRaft, its bridges, the ticket library and Qdrant, 1,890/0 as
before; gate green on `cd000698` (10,623 verified, 0 errors, 0 trigger notes; logs `~/gate-logs/tickets-contract-cd000698`).

### 8.8 The channels other than the network, across the cases (survey 2026-11-28)

§8.5 and §8.6 cover one channel, the messages exchanged with peers. raft-rs's A26 (`raftrs/roadmap.md`, planned on
branch `raftrs-io-channels`) asks for the others: every crossing of the node's boundary is to be a recorded I/O tied
to the log, or a query whose result is a stated projection of the replay, or excluded with a reason. This section
records where the other eight cases stand against A26's kinds of channel. It is a survey, not a plan: four read-only
surveys of `main` (`703e6597`) read the code and the case documents; their findings were put together here and not
re-checked line by line. Effort sizes are judgments.

The kinds: *persistence* (what the node tells storage to write; what it reads back, and the host's reports),
*application out* (what is handed to the application that is not a peer message), *application in* (its requests),
*queries* (accessors of node state), *direct access* (the public surface: `pub` fields, references into the node,
closures over internals). In a cell: *step* means the crossing is already a step or mark of the log with a statement
at the call; *record* an `IoRec` as in §8.5; *contract* a verified statement against the replay or the ghost state;
*trusted* a host trait, an `external_body` or a boundary row; *unbound* nothing.

| Case | Persistence | Application out | Application in | Queries | Direct access |
|---|---|---|---|---|---|
| OpenRaft | out: the storage commands leave by the command queue the messages use, **unbound** as a crossing (`push_command` states only `sent_same`); in: the flush report is a contract (`ghost_settle`: `released`, `quiet`) on trusted rows; the state machine's apply report unbound; restart trusted (K rows 41, 42, 54) | the write reply unbound (the responder queue is drained by host code not in the port); the read reply a step of the log on trusted rows, no record | contract (`inv`, `log_grows`); the step does not say which entries a payload became | unbound | every field of `Engine`, `RaftState`, `EngineOutput`, `CoreProtocol` is `pub` (made so for the contracts, T13); about 30 `&`/`&mut` accessors |
| smoltcp | none | `recv_slice` a step (`Step::Read`, the bytes stated); `peek`, `peek_slice` and `recv(f)` unbound | `send_slice` a step; `listen`/`connect`/`close`/`abort` keep the invariant without naming their step; `send(f)` unbound | `is_open`, `may_send` against the code's state; the rest have no postcondition | `Socket`: 40 fields, none `pub`; what leaks is `peek` (a reference into the buffer) and the two closure entries |
| quinn | none; the host's ack and loss reports are trusted premises (`ack_ok`, `lost_ok`) | bytes read are a step (`logged_read`, `read_matches`); stream events (`poll`) and `accept` unbound | steps (`logged_app`) | unbound | `StreamsState`: 37 fields, none `pub` |
| Kademlia | the record store is in the view (StateMatch; `tie_store` is `true`); stores other than `MemoryStore` on a trusted trait contract (KG5); a persisted store at start out of scope (KG11) | five kinds of event under a contract (`event_ok`); `RoutingUpdated`, `InboundRequest` and the others unbound; dial requests unbound | contract (`surface/app.rs`); `set_mode`, `QueryMut::finish` unverified (KG34) | mostly unbound | `store_mut` hands out `&mut` the store, past the log; `MemoryStore::retain(f)`; `Behaviour`'s fields are `pub(crate)` and the port is a module of the one crate |
| Qdrant | out: a write is already an event of the log (`Event::Act`), its execution trusted (`apply_action`, C1); the apply cursor trusted (C3); in: the reload (`read_cluster_state`) trusted, no event; no start or restart in the port | the reply to the submitter a record (§8.5); `apply_entries`' "stop" result unbound | not in the port (premises on the proposer) | `state()`, `context()` without a postcondition | `ConsensusManager`: 7 of 7 fields `pub` (QT-H5); `apply_action`, `apply_with_state_machine` are `pub` |
| delta-rs | the puts and the reads are records (§8.5); `get_latest_version` and `conflict_read_set` are trusted reads outside the record | the returned version is in the log (`told`, `wl_finish`), not on the record form; `PostCommit.data` unstated | one trusted entry contract (`entry_ok`) | constants | fields private but for `PostCommit`, `CommitData`; `into_future_body`, `put_opts` are `pub` |
| TiKV | out: the write batch is tied only in the trusted `Engine` trait's precondition (`store_inv` of `view_after`), **no record**; in: a snapshot is a projection already (`mvcc_view() == view()`), the host's reports (refusal, applied, table loss) trusted trait events; no restart | replies records (§8.5); the transaction status cache and the concurrency manager are trusted side holders of state | records (§8.5) | unbound | `Host` 7 of 7 fields `pub`, `SchedGhost` 17 of 17; the port is a module of the one crate |
| Timely | none; construction trusted (G11, G13 to G15) | to the children: a contract (`outputs_ok`) beside a `Told` mark; to the parent: `internals` under `scope_out_ok`, `consumeds` and `produceds` **unbound** at the write | the children's reports an existential statement, no record; the parent's frontier a logged action on a trusted read (G16) | constants | `Subgraph` private but for `path`; `SharedProgress` 4 of 4 fields `pub`; `Tracker` hands out `&mut` batches |

What the table says:

1. **The kinds fit every case, with very different weight.** Persistence exists in five cases (OpenRaft, TiKV, Qdrant,
   Kademlia, delta-rs); smoltcp, quinn and Timely have no storage and exclude it.
2. **Several crossings are already steps of the log and lack only the common form**: smoltcp's and quinn's reads and
   writes by the application, Qdrant's `Event::Act`, delta-rs's `told`, Timely's `Told` mark. These are small.
3. **Three large gaps.** OpenRaft's storage commands have no record (every handler's frame changes, and its solver
   budgets are tight). TiKV's write batch has no record (three write paths; in the concurrent host the record lives in
   the atomic invariant). Kademlia's `store_mut` lets a host change the store with nothing logged, which breaks
   `replay == node_view` silently.
4. **Queries are unbound almost everywhere.** Most need one postcondition, the result as a projection of the replay.
   smoltcp's `state()` is the exception: it has eleven values and the view only `open`, so it needs a relation.
5. **Direct access comes in two kinds.** smoltcp, quinn, Timely and delta-rs keep their fields private. OpenRaft, TiKV
   and Qdrant made theirs `pub` for the contracts and need spec accessors, as raft-rs's A26-2. Kademlia and TiKV are
   modules of the one crate, so `pub(crate)` does not keep other code of the crate out.
6. **Start and restart rest on trusted premises** in Qdrant, TiKV, Timely and Kademlia, which have no restart model;
   the likely outcome there is an exclusion with its reason.

Not determined by the surveys: where OpenRaft's host drains its command and responder queues; Kademlia's 28 event
sites one by one; TiKV's cursor contract and whether the lint stops in-crate code from calling the engine directly;
whether Timely's lint restricts the callers of `Progcaster::send` and `recv`; the upstream visibility of the fields the
ports made `pub`.

## 9. A common concurrency contract: preserve each step, justify dependencies as needed

**Every step preserves `Inv` and records its effects accurately. Additional cross-step reasoning is needed only when a later operation depends on an earlier fact.** This section defines the common interfaces. Section 10 verifies one writer with queries; §11 verifies multiple writers and on-demand Resume; §12 verifies row locks and a shared ghost log, committing records in the atomic unlock operation. Atomic operations here use sequentially consistent memory ordering (`SeqCst`) only.

### 9.1 One step contract, different access boundaries

The `Step` contract in §5.1 is the common proof unit. It may record partial effects without completing a spec action or calling Close. The LogInv and external-observation requirements remain those of §§4–5.

| Execution model | Where Inv is acquired and restored |
|---|---|
| Exclusive ownership or an exclusive partition | Apply the sequential function contract to the owned state and log; transfer the relevant state, history, and proof evidence at handoff |
| One lock protects all state and the log | Acquire the current Inv with the lock and restore it before release; a critical section can compose several ordinary functions |
| Partition or row locks share one log | Each lock transfers its part of the invariant and permissions; each append atomically coordinates the shared log, either as a whole group at unlock or through incremental recording |
| Sequentially consistent atomics | Acquire and restore the shared Inv within one atomic operation and its ghost update |

Fix a shared state and its authoritative log `H`. Ownership, locks, or atomic-invariant mechanisms grant permission to modify them; possessing a log value alone grants no authority to change shared history. Read access does not permit state or log updates. A query that appends to the shared log needs the corresponding update permission; the queries in §10 use a write lock.

Threads with exclusive ownership of separate partitions or actor states can use local contracts and then connect their histories through the composition layer of §5.3. Alternatively, partitions may share one authoritative log and coordinate appends through a shared ghost-resource protocol (§12). Separate local logs cannot simply be treated as the same H, and holding one lock says nothing about the stability of state protected by another.

For a critical section holding permission for partition `R`, the outer contract has this common shape:

```text
On entry: Inv_R(c_R,H) ∧ Pre
On exit:  Inv_R(c'_R,H') ∧ H ⪯ H'
          This operation’s Δ is recorded accurately and in order within the suffix added to H' after H
```

`Inv_R` is the part of Inv transferred with that permission, including the local coupling from §3. The log-resource protocol maintains shared components such as log validity. H and H' are boundary snapshots of the same complete log. Δ may be a noncontiguous subsequence of the new suffix, interleaved with other threads’ records. The operation’s Effect binds every record’s arguments, results, and ownership; finding an event with equal contents is not sufficient. Exact appends and their composition establish this relation.

At each append, §5.1’s equation H_after=H_before++Δᵢ still holds. Whole-group recording uses one Δᵢ=Δ. With incremental recording, Δ concatenates this operation’s individual Δᵢ in order. Section 9.6 discusses the choice.

### 9.2 Boundary contracts for locks and atomics

The following interface assumes one lock protects both state and log. It provides the protected state and invariant and ties release to the lock and history actually acquired:

```text
acquire(shared) -> (c,H,guard)
ensures:
    Inv(c,H)
    guard belongs to shared and records the acquired history H_acq = H

release(guard,c',H')
requires:
    guard matches the shared object being returned
    Inv(c',H')
    H_acq ⪯ H'
```

`⪯` denotes a log-prefix relation. The guard binds H_acq to the actual history acquired by this call; the caller cannot substitute another snapshot. It stores no independent protocol state. Release guarantees invariant restoration and history extension. Operations inside the critical section must still satisfy Step’s exact Effect contract; checking a prefix relation alone does not establish accurate recording.

Atomics use the same Step contract, but the permitted invariant-opening scope covers only one atomic operation and its ghost update:

```text
Within the scope permitted by the atomic-invariant rule:
    obtain current Inv(c,H) and establish this step’s Pre
    perform the atomic operation and append Δ according to its actual result
    prove Effect(input,result,c,c',H,Δ) and Inv(c',H++Δ)
```

The state and log updates belong to one atomic proof step. Verus provides this mechanism through [atomic_ghost](https://verus-lang.github.io/verus/verusdoc/vstd/atomic_ghost/index.html); ordinary ghost assignments do not synchronize threads. A load → compute → CAS sequence needs a proof for each atomic operation rather than being treated as one step. Inv must admit states another thread can observe between those operations, which may require adapting the predicate used for a lock-based implementation.

### 9.3 Cross-step contracts used on demand

If the next step depends only on current state, establish its Pre directly from the current Inv and checks. If it also depends on an earlier result—for example, continuing work on an entry persisted earlier—use this common proof interface:

```text
proof fn Resume<Rule: ResumeRule>(ctx, H0, c, H)
requires:
    Inv(c,H)
    H0 ⪯ H
    Rule::Past(ctx,H0)
    Rule::Check(ctx,H0,c,H)

ensures:
    Rule::NextPre(ctx,c,H)
{
    Rule::establish(ctx,H0,c,H);
}
```

A concrete application dependency instantiates ResumeRule with three predicates and an establish proof meeting the contract above:

| Parameter or predicate | Meaning |
|---|---|
| ctx | The operation’s identity and prior results, such as a request ID, entry index, or value read earlier |
| H0 | The actual history snapshot at which the previous phase established its fact |
| Past(ctx,H0) | A fact proved by the previous phase |
| Check(ctx,H0,c,H) | Additional conditions needed now, established through proved stability or a current runtime check |
| NextPre(ctx,c,H) | The next operation’s precondition, instantiating its Pre |

Resume is a proof function. It executes no application operation and adds no global invariant. Each rule instance proves that these premises imply NextPre; the common template forwards that proof. The values ctx and H0 retain existing information, while phases, progress, and other protocol facts remain derived from the log.

Call Resume after reacquiring permission and before relying on the earlier result:

```text
Earlier phase: prove Past(ctx,H0), retain trusted evidence of that history, then return access permission
Later phase: acquire current Inv → establish Check → call Resume → execute the next Step
```

The histories must belong to the same shared object. Its history tokens and append discipline establish H0 ⪯ H; saving a Ghost<Seq<E>> alone does not. Use NextPre within the current protected scope. After returning permission or crossing another step where interference is possible, reestablish the required premises. If the solver derives the next-step condition directly, the lemma call can be inlined or omitted.

### 9.4 Two ways to justify cross-step relationships

**Prove stability.** Choose the needed fact P(ctx,H) and an allowed history relation R(H0,H), then prove:

```text
proof fn Stable(ctx,H0,H)
requires:
    P(ctx,H0)
    R(H0,H)
ensures:
    P(ctx,H)
```

Applying this rule requires three kinds of evidence:

1. **Local compliance.** Every potentially intervening operation’s effect contract satisfies the relation, or an explicit component contract guarantees it.
2. **Composable interference.** The relation is reflexive and transitive, or its reflexive transitive closure is used, covering zero or any finite number of intervening steps.
3. **Stability of the fact.** Prove the required Stable instance to transfer the earlier fact to the current history.

Prove these only for relationships that are actually needed. History-prefix reasoning and transitivity are reusable. Stronger relations, such as query-only interference, need support from permissions or operation contracts; callers cannot assume them freely. If Inv, H0 ⪯ H, and Past already imply NextPre, Check can be true. Otherwise, include the additional relation—or the current fact derived from it—in Check and establish it at the call site.

**Check the current state.** For a condition that is not stable, reread, compare, or check it within the current protected scope, and prove that a successful check establishes Check. Verify the retry, abandonment, or error path when it fails. The Resume contract is unchanged; its premise comes from a current check instead of an assumption that the old value stayed fixed.

For a service with append-only logical entries, a persist-then-ack operation can instantiate the interface as follows:

| Item | Instance |
|---|---|
| ctx | Entry index k and value v |
| Past | The previous phase proved that entry k durably contains v |
| Stable relation | Permitted appends neither delete nor rewrite existing logical entries, so entry k still contains v |
| Check | Ack(k) has not yet been sent |
| NextPre | The current entry k may be acknowledged |

Other threads may append new entries; the whole data sequence need not stay unchanged. If another thread can also acknowledge k, the unsent condition needs a current check or exclusive acknowledgment permission. A past Persist record alone cannot establish it. Similarly, a shared timestamp updated only by fetch_max can preserve max_ts ≥ t, but generally not max_ts = t.

### 9.5 Composition, module boundaries, and existing code

After initialization establishes Inv, step preservation and accurate recording keep the states at each handoff related to one history. Each Close satisfies the original closure contract, and §5’s theorem continues to explain the closed portion. Publication still meets §5.3’s observation requirements. Synchronization boundaries do not inherently require the entire log to be closed.

A module can first be verified under explicit external contracts. A transaction core, for example, may assume an accurate snapshot and access guarantees for the relevant keys, then prove its output batch and result. The surrounding code subsequently establishes those premises during calls and application, connecting commit, apply, and reply correctly. Assumptions should describe concrete guarantees provided by external mechanisms; the module’s own conflict checks and generated effects remain code obligations. Once the surrounding proof meets the original contracts, the core proof can be reused.

In [concurrent_framework.rs](../../../experiments/ghost-log/contract-example/concurrent_framework.rs), operation expresses exact recording of this step’s events after permitted interference; operations composes multiple appends within one or several critical sections. The query_interference predicate in [concurrent_rules.rs](../../../experiments/ghost-log/contract-example/concurrent_rules.rs) is a concrete stability instance. Section 10’s single-writer design uses history tokens to restrict interference to queries and thereby recover earlier data and Ack facts. That is the relation chosen by this implementation, not a framework requirement that every concurrent program preserve those fields.

### 9.6 Whole-group and incremental recording

**Fine-grained concurrency does not necessarily require event exchange.** First choose recording boundaries that respect access and observation contracts, then determine how to close the recorded work:

| Recording strategy | Relationship between critical sections and the log | Log-to-spec proof |
|---|---|---|
| Append all of Δ at unlock | Critical sections may overlap, but other threads’ records cannot appear inside this Δ | If Δ already consists of valid action segments, partition and close it directly, then compose in append order |
| Append effects incrementally during one operation | Other threads may record between appends, producing interleaving | If action segments need rearrangement, establish Exchange premises and reuse Segment/Close after reordering |

Whole-group recording applies when intermediate changes remain exclusively owned by the thread and have not been observed by other threads or externally. At unlock, use the current complete log as the starting point and prove that Δ is valid, matches the concrete data and results, and respects I/O and dependency order. The single-row exchange operation in §12 uses this approach. The code still executes concurrently; the proof need not record every write inside the critical section separately.

If intermediate effects have become visible through messages, shared data, or return values, record and explain them at the relevant boundaries. Restoring coupling at the end alone does not cover those observations. An operation spanning multiple critical sections must restore its local relation at every handoff; dependencies between steps continue to use §§9.3–9.4.

Appending a whole group only prevents outside records from appearing inside Δ; it does not establish that Δ is a complete action. A batch may still need decomposition or reordering internally. Incremental recording does not automatically require exchange either. When exchange is needed, use §4.2’s rules and prove commutativity at each concrete prefix. The recording strategy changes neither the two main obligations nor the LogInv composition theorem.

## 10. Verified concurrent instance: one writer and query threads

**Ordinary functions preserve the original `Inv`; the lock provides it on acquisition and restores it
on release. History tokens constrain interference between writes, allowing later operations to recover
the facts they need from the log.**

### 10.1 Keep the original function contracts

The concurrent instance uses the `Server` in
[implementation.rs](../../../experiments/ghost-log/contract-example/implementation.rs) directly. The
original `Inv`, persist/reply/ack/deliver operations, snapshot/recovery code, and shared closure and
composition proofs are unchanged. [batch.rs](../../../experiments/ghost-log/contract-example/batch.rs)
adds `persist_batch` for arbitrary batch sizes to the same Server, with the same contract shape:

```text
requires Inv(c,H) ∧ operation preconditions
ensures  Inv(c',H') ∧ H' = H + events of this operation
```

The entire batch is persisted in one call under the lock. Each Ack then acquires the lock separately.
Queries may run between critical sections but cannot observe a partially persisted batch.

### 10.2 One LockInv and a common release contract

[concurrent_lock.rs](../../../experiments/ghost-log/contract-example/concurrent_lock.rs) places the
Server in an `Arc<RwLock<…>>`. Let H be the current full log and L the full history recorded at the
writer's previous lock release:

```text
QueryInterference(L,H) = L ⪯ H
                         ∧ only SendReply/Close records follow L in H

LockInv(c,H,L) = Server::Inv(c,H) ∧ Ready(c)
               ∧ QueryInterference(L,H)
               ∧ the paired history tokens belong to this shared object
```

`Ready` retains the original precondition for normal service operations; this concurrent example does
not include crash/recovery. Every `Close` must still be certified by the original framework. `LockInv`
adds no constraint on Ack order and does not prescribe when the log must close.

```text
acquire: obtain the current c, H, and LockInv
execute: call ordinary implementation functions and append their effects
release: restore LockInv and prove acquired_H ⪯ H'
```

All threads use the same release contract. The guard keeps the history observed on acquisition,
`acquired_H`, and the underlying lock handle in private fields. Callers cannot replace that history to
bypass the prefix requirement.

### 10.3 No separate ThreadInv

The cross-lock tokens use vstd's `GhostVarAuth<Seq<Event>>` and `GhostVar<Seq<Event>>` directly, with L as
the value of both. The lock holds the authoritative half; the writer's `Session` holds the other half.
Updating their value requires both resources. There is no custom resource algebra or separate record of
protocol progress.

Queries append only query records, leave L unchanged, and restore `LockInv` through transitivity of
`QueryInterference`. After acquiring the lock, the writer uses the standard `agree` operation to
establish that the paired values agree, obtaining `QueryInterference(L,H)`. Before releasing the lock,
it advances both values to the current H'.

There is no separate `ThreadInv(L)`. The `query_interference` lemma derives that the data sequence, Ack
set, and receive sequence are unchanged from `QueryInterference(L,H)`. This follows from event replay
and needs no additional `Valid(L)` premise. The lock's `Inv` still establishes event validity and the
correspondence between concrete state and history. The automatic type invariant on `Session` checks
only that the paired token belongs to the shared object; it contains no protocol, progress, or closure
condition.

The operations in [concurrent.rs](../../../experiments/ghost-log/contract-example/concurrent.rs) that
use one critical section follow a common template:

```text
requires operation preconditions
ensures  service identity is unchanged
         operation(L,L',delta,queries)
         return-value constraints, if any

operation(L,L',delta,queries)
    = ∃H. QueryInterference(L,H) ∧ L' = H + delta
```

For persist, the precondition is sufficient capacity and `delta` is `PersistEvents(batch)`. For ack, the
precondition is the original one: the entry has been persisted and has not yet been acknowledged;
`delta` is `[SendAck(index)]`. The acquire/release interfaces supply and restore `Inv`. Callers do not
need to maintain `Valid` or `LogInv` for their snapshots, or an additional progress predicate.

The `persist_effect` and `ack_effect` lemmas derive changes to entries, the Ack set, and `received` from
the history relation when a caller needs them. These are separately proved consequences, not repeated
exec postconditions or additional ghost state.

Functions spanning several critical sections use the sequential composition
`operations(L,L',steps,queries)`. Allowed interference may precede each step, while that step's own events
remain contiguous. For `Session::append`, `steps` consists of the batch's Persist records followed by a
separate step for each Ack. `operations_one` and `operations_push` compose these steps; `append_effect`
derives the data and acknowledgment results from the resulting history. The proof neither assumes
that all Acks occur consecutively nor treats the entire function as one critical section.

A query holds no writer history token. Its effects follow from the original `reply` contract under the
lock, and it satisfies the same release obligation. `finish` is the final observation boundary and
continues to relate the complete outputs directly to a spec execution.

### 10.4 Choose Ack and Close policies independently

`Session::append` sends Acks in order in its local loop, but the loop invariant is not part of `LockInv`.
The public ack interface permits any legal order. `out_of_order_ack_witness` verifies a complete
execution containing `Ack(2)`, a query, and `Ack(1)`.

Ordinary operations may leave an open tail even after all Acks have been sent. Once all threads have
joined, `finish` passes the current tail to `close_complete`, then reuses the original
`deliver/certificate` operations to deliver the actual send queue and construct a spec execution.
Messages are not delivered before closure, preserving the original example's observation discipline.

`normalize(s,U)` still constructs an action path for a valid effect sequence of any length. Persist
corresponds to Append, SendReply to Query, and Receive to Deliver; SendAck introduces no additional
action. If all entries present at the start have already been acknowledged, x is the actual replay
state, and t is the witness's final state, then:

```text
t.entries  = x.entries
t.received = x.received
t.sent     = x.sent ∪ { Ack(i) | 1 ≤ i ≤ len(x.entries) }
```

Once the actual Acks are complete, these states agree, and `close_complete` passes the path to the
existing `close_with_path`. This proof does not depend on Ack order, enumerate query positions, or
require closure at every unlock.

### 10.5 Overall guarantee and verification

The common release contract preserves `Valid/LogInv` and log growth across any finite sequence of
handoffs. [concurrent_framework.rs](../../../experiments/ghost-log/contract-example/concurrent_framework.rs)
proves the shared composition theorems for prefixes, allowed interference, and schedules.

`run` starts one writer and two query threads. The completed Session returns through join, and the main
thread delivers the actual message queue after all joins complete. The postcondition still relates the
full input, concrete image, complete receive sequence, valid spec execution, and Acks for all input
entries. No additional failure branch has been introduced into normal operation. `batch_sequence`
also proves that one Server can process any number of batches of different sizes in succession.

This instance retains the original in-memory storage/network model and delivery-after-closure rule.
Section 11 extends it to multiple writers. Operations spanning separate lock-protected objects, I/O
outside the lock, atomic memory ordering, and liveness remain outside this instance's verified scope.
Reproduction commands and recorded results are in the experiment's
[README](../../../experiments/ghost-log/contract-example/README.md).

<a id="multiwriter-instance"></a>

## 11. Verified multiwriter instance: prefix tokens, Resume, and completion after join

[multiwriter.rs](../../../experiments/ghost-log/contract-example/multiwriter.rs) extends the same Server,
retaining the sequential code and the single-writer instance from §10. `run(left,right,rounds)` starts
two append threads and one query thread. Each writer persists a batch of arbitrary size while holding
the lock once, then reacquires it for each acknowledgment. Writers and queries may interleave freely
between critical sections. Empty batches and batches with identical contents are supported.

### 11.1 The base contract is unchanged

Ordinary functions still preserve `Server::Inv` and record their effects accurately. Threads obtain and
restore it through the common acquire/release interface, using the same `operation` contract:

```text
operation(L,L',Δ,any_event)
    = ∃H_acq. L ⪯ H_acq ∧ L' = H_acq ++ Δ
```

`any_event` does not restrict the event types other threads may append. The lock's `Inv` still guarantees
that the current state is valid; this relation does not authorize arbitrary state changes or fabricated
events. L and L' are history snapshots held by this caller. Other threads may advance the shared log
before the function returns.

| Operation | Preconditions | Exact effect Δ | Result |
|---|---|---|---|
| `persist(batch,credits)` | Capacity permissions for this object equal to the batch length | `PersistEvents(batch)` | The allocated interval and its history token |
| `ack_if_needed(past,index)` | past belongs to this object and already contains the entry | `[SendAck(index)]` if this call sends it; empty if it was already sent | Whether this call sent the Ack |
| `append(batch,credits)` | Same as persist | persist and conditional Acks composed through `operations` | The batch's interval, contents, and completion history |

Persist takes its starting position from the current state after acquiring the lock, rather than the
entry count in the thread's old snapshot. The append loop tracks only the acknowledged part of its own
batch. It does not require other batches to finish or the entire shared sequence to remain unchanged.

### 11.2 Duplicable prefix tokens

[history_resource.rs](../../../experiments/ghost-log/contract-example/history_resource.rs) wraps vstd's
persistent set resources in a generic history interface:

```text
snapshot(authority(H)) -> Prefix(H)
duplicate(Prefix(H0))  -> Prefix(H0)
advance(authority(H),H') requires H ⪯ H'
resume(authority(H),Prefix(H0)) ensures H0 ⪯ H
```

The authoritative set is exactly the set of prefixes of H; a token is a persistent singleton resource
from that set. Extending the log only adds prefixes, so old tokens can be duplicated and passed to other
threads. On reacquisition, their association with the same authority establishes the prefix relation.
An ordinary ghost sequence cannot stand in for such a token. This wrapper reuses vstd's resource
implementation and adds no trusted assumptions.

[multiwriter_lock.rs](../../../experiments/ghost-log/contract-example/multiwriter_lock.rs) supplies `Inv`
and the current authoritative history on acquisition. Release checks `Inv` and that the acquired history
remains a prefix, advances the authority, and returns a new prefix token. Writers and queries use the
same interface; the lock invariant has no query-only restriction.

### 11.3 Stable facts and checks against current state

[concurrent_framework.rs](../../../experiments/ghost-log/contract-example/concurrent_framework.rs)
implements the generic `ResumeRule` and `resume`. Associated types accommodate different states, events,
and operation contexts. Each instance implements `establish`, proving that Past, Check, the current Inv,
and the history-prefix relation imply NextPre.

[multiwriter_rules.rs](../../../experiments/ghost-log/contract-example/multiwriter_rules.rs) supplies the
service-specific instance:

- `stable` uses the event semantics to prove that existing logical entries are not overwritten and sent
  messages are not removed. A history-prefix relation alone does not imply these state properties.
- `stable_batch` carries the batch contents and completed Acks into an extended history, allowing other
  threads to append any number of entries and Acks.
- For `AckRule`, Past says that the entry already existed, Check says that its Ack has not yet been sent
  in the current state, and NextPre is the original precondition of `Server::ack`.

`ack_if_needed` scans the actual send queue under the lock. If the Ack has not been sent, it calls
`resume::<AckRule>` and then the original ack operation. Otherwise, it neither sends again nor appends a
SendAck. Both branches restore the same Inv and record their actual effects. Writers have no exclusive
Ack permission; another thread may help acknowledge the same entry.

`contended_ack` starts two threads competing to acknowledge the same entry, so the example exercises
the current-state check rather than relying only on disjoint batches. It also produces a full spec
execution certificate. A runtime test additionally checks that exactly one call reports sending the
Ack and the other skips the duplicate.

### 11.4 Derive global completion from the joined batches

Each writer returns `Completed`, guaranteeing only that its own interval has the right contents and all
Acks for that interval have been sent. These facts remain true as other writers append. After reacquiring
the lock, `finish` combines them to establish global completion; individual writers neither require
nor promise it.

The proof must also establish that the intervals cover all entries. The example uses two permission
resources, neither of which maintains independent protocol progress:

1. **Interval ownership.** The lock's vstd `GhostISetAuth` represents exactly
   `[0,len(replay(H).entries))`. Each persist extends this set and returns an exclusive token for its new
   interval, making different batches' intervals disjoint. This token supports ownership and aggregation;
   it does not restrict who may send an Ack.
2. **Capacity permissions.** [entry_credits.rs](../../../experiments/ghost-log/contract-example/entry_credits.rs)
   implements a bounded additive partial commutative monoid (PCM). The service initially allocates `usize::MAX` credits. Callers split
   off each batch's share and retain the unused credits. The used count held by the lock always equals
   `len(replay(H).entries)`. Persist transfers its share into the lock and proves that the current length
   plus the batch length cannot overflow.

At the end, the retained unused credits bound the entry count by the combined batch lengths. The two
disjoint intervals have that total length, so they cover every entry. `joined_complete` combines this
coverage with each interval's completion facts to establish global completion and prove that the
final sequence is either `left ++ right` or `right ++ left`.

These resources express linear permissions for capacity and intervals. Their corresponding state values
are derived from H; there is no separate progress variable, phase flag, or Ack counter. Capacity and
coverage support this example's claim that all input has completed. They are not extra conditions that
every use of Resume must carry.

### 11.5 Closure, outputs, and scope

After combining the completion facts, `finish` calls the ordinary function `publish`. It preserves the
original Inv and reuses `close_complete`, `deliver`, and `certificate` to relate the full actual receive
sequence to a valid spec execution. The successful postcondition of `run` covers the concrete image,
all input entries, every Ack, and the complete observation history, permitting either batch order.
Apart from thread-join failure, there is no normal failure branch that abandons the proof when a check
fails.

The history resource, lock interface, persist, and conditional Ack support multiple writers. The current
end-to-end harness and coverage lemma are specialized to two batches. The storage/network model and
delivery-after-closure rule are unchanged. This batching instance still uses one lock; §12 gives a
separate instance with row locks and a shared log. Reproduction commands, recorded verification results,
and negative tests are in the experiment's
[README](../../../experiments/ghost-log/contract-example/README.md).

<a id="fine-grained-concurrency"></a>

## 12. Verified fine-grained concurrency: row locks and one shared log

**Data protection and execution history need not have the same granularity.**
[table.rs](../../../experiments/ghost-log/contract-example/table.rs) implements a table of arbitrary
length with fixed membership, one lock per row, and one authoritative ghost log for the whole table.
Two threads may hold different row locks simultaneously. There is no table-wide runtime lock or extra
global atomic counter for the log.

### 12.1 Transfer row permissions and log permissions separately

At runtime, a row contains an ordinary `u64` value and a `SeqCst` lock bit. The lock is implemented and
verified using vstd's `PCell` and atomic operations, without new trusted wrappers.

In the proof, each row lock holds the row's memory permission and an exclusive token for its logical
key. A shared `AtomicInvariant` holds `HistoryAuth` and a `GhostMapAuth`, with:

```text
GhostMapAuth.value = replay(initial, H).rows
```

This map is the authoritative view of a permission resource. Its contents are determined entirely by
the log; it cannot advance protocol state independently.

While the row is unlocked, its concrete value agrees with its token. After acquiring the lock, a thread
may update the data while the token temporarily retains the previously committed value. Only the lock
holder can access the uncommitted value. Other threads may commit other rows, but without this row's
token they cannot change its committed interpretation.

`Couple` is therefore distributed across the shared log, row locks, and permissions held by threads.
Acquiring a row lock opens only its part of the relation. The shared log invariant must still be restored
each time it is opened atomically; a row's critical section does not permit arbitrary violations of the
entire `Inv`.

At the acquisition and return of row permissions, these resources together establish
`view(c[k])=replay(initial,H).rows[k]`. The holder proves the relation only for that row. Records from other
rows may extend the full log without changing the key it owns. The comparison uses one row of the full
replay state, not `replay(Δ)` without an initial state.

### 12.2 Append the entire Δ at unlock

This instance appends `Δ=[Exchange(key,old,new),Close]` in the store that releases the row lock. `old`
comes from the concrete value read after acquisition, and `new` from the row's concrete contents before
release. The proof first establishes the old value by agreement between the row token and authoritative
map, then updates the token and shared log, and finally returns the row resources.

This recording strategy works because the critical section modifies only the exclusively held row,
other threads cannot see intermediate values, and the return value is exposed after the append.
Critical sections may overlap, but each one's Δ occupies a contiguous part of the log. The code remains
concurrent, and other threads need not stop executing.

The common interface is:

```text
acquire(k) -> guard
    obtain access to row k, its invariant, and a history-prefix token H_acq

read / write(k, guard)
    access only row k and preserve the guard's identity; local changes are uncommitted

release(k, guard) -> receipt
    obtain the current authoritative history H_commit at the atomic unlock
    use the token to prove H_acq ⪯ H_commit
    use permissions to prove the row's old value still agrees with replay(H_commit)
    preserve Inv, append exactly Δ, and prove this Close
    return a valid prefix receipt with H_receipt = H_commit ++ Δ
```

The outer contract reuses `operation` from §11:

```text
operation(H_acq, H_receipt, Δ, allowed)
    = ∃H_commit.
        Interference(H_acq,H_commit,allowed)
        ∧ H_receipt = H_commit ++ Δ
```

Other rows may commit freely. The row token establishes agreement for the current key without
enumerating the code of other threads. The returned receipt certifies a prefix at commit time. Other
threads may append before the function returns, so the receipt need not describe the full global
history at return time.

Every shared-log append needs an actual synchronization operation or a verified logically atomic
interface to support it. This instance uses the unlock store. An implementation that records several
times within one critical section can compose those appends with `operations`, as in §9.6. The current
table instance appends one whole segment per unlock.

### 12.3 One history explains the threads' actual results

The spec in [table_model.rs](../../../experiments/ghost-log/contract-example/table_model.rs) performs an
exchange on a key and returns its previous value. Each commit records one exchange exactly and reuses
`framework::close_with_path` to close it. `LogInv` and the closed-prefix composition theorem are unchanged.

Each Δ already represents a complete spec action, so append order directly yields a valid serial
execution; this proof does not call swap. `Exchange` here is an event name. It also appends a result to
the ordered `replies` sequence, so even two complete events on different keys cannot simply be swapped.
The model preserves the recorded order without changing reply semantics to accommodate the proof.

`checkpoint` reads the shared ghost history during an atomic load of a lock bit, without acquiring any
row lock. `HistoryAuth::resume_all` establishes that each history certified by any finite collection of
supplied tokens is a prefix of the checkpoint history. The original composition theorem then yields one
valid spec execution containing records of all
the actual return values.

[table_examples.rs](../../../experiments/ghost-log/contract-example/table_examples.rs) separates the
verification harness from the table API. `run` starts two actual threads, with either equal or distinct
keys. `overlapping` holds two different row locks simultaneously and commits one row while the other
remains locked with local modifications. Both prove that their actual return values appear in the same
certified history. The API and initialization proof support any number of rows; two threads are simply
the size of the current harness.

### 12.4 Reuse and scope

This instance reuses invariant preservation, exact recording, `Close`, log composition, and prefix
tokens. It adds partitioned permissions and an atomic commit protocol connecting local updates to the
shared log. The data-structure instance still supplies its own domain invariants and `Couple`; changing
the locking layout need not leave the predicate unchanged.

The instance verifies fine-grained coupling and a valid spec execution obtained by recording a whole
segment when each overlapping critical section unlocks. It does not verify multiple effect records
from one critical section interleaving with records from another and then being regrouped through
swap. The batching instance verifies the reordering rules, but the two have not yet been combined in
one fine-grained table instance.

The scope is single-row operations on a table with fixed membership. Transactions across rows, shared
indexes, dynamic deletion, and memory reclamation need their own permission and dependency proofs;
they do not follow from the single-row invariant. The lock proof establishes safety, not freedom from
deadlock or starvation. Together with the batching/snapshot examples, this instance exercises different
parts of the framework; it does not combine all those optimizations into one table implementation.

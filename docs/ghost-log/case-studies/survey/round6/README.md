# Greenfield verified-performance case study (2026-09-30)

## 1. Revised question

This case study should demonstrate a different use of ghost-log refinement from the existing-code case
studies:

1. start from a published, implementation-independent protocol specification;
2. use the transpiler to obtain a simple verified implementation;
3. manually develop a substantially faster Rust implementation with batching, pipelining and compact data
   structures;
4. use ghost logs to prove that the optimized implementation refines the same specification; and
5. compare it with the paper authors' unverified implementation under matched semantics and workloads.

Raft is excluded because the paper already has too many Raft examples. The existing RSL specification is
also excluded as the semantic source: it was developed together with its implementation and has accumulated
implementation-shaped detail. Rewriting a specification is acceptable, but its meaning must be anchored in
an independent publication and its distance from the implementation must be visible to reviewers.

## 2. Recommendation

**First choice: an independently specified MultiPaxos implementation, using three independent artifacts.**

| Role | Artifact | Why it is used |
|---|---|---|
| Semantic authority | Chand, Liu and Stoller's [TLA+/TLAPS MultiPaxos specification and proof](https://arxiv.org/abs/1606.01387), with sources in [DistAlgo/proofs](https://github.com/DistAlgo/proofs) | Published abstract protocol and machine-checked, parameterized per-slot agreement proof |
| Practical design and primary performance target | [MultiPaxos Made Complete](https://arxiv.org/abs/2405.11183) and its [Replicant artifact](https://github.com/psu-csl/replicated-store) | Detailed pseudocode for election, accept, commit, failure detection and trimming; unverified Go/gRPC implementation used in the paper's evaluation |
| Same-language secondary target | [Summerset](https://github.com/josehu07/summerset) | A recent Rust MultiPaxos implementation with a reusable benchmark harness and modern optimizations |

This split is a strength, not an inconvenience. The specification authors did not write the performance
implementation, and the implementation authors did not shape the specification we verify against. A
refinement proof connecting our Rust implementation to the former is therefore evidence against the claim
that the specification was reverse-engineered from the code.

The Summerset SMR-style TLA+ model must **not** be the primary semantic source. Its own documentation says
that it closely models a real implementation. It is useful as a feature checklist, model-checking oracle and
same-language performance control, but using it as the top-level specification would recreate the problem
we are trying to avoid.

### Why this is feasible

The published Chand specification is genuinely abstract. Its protocol state consists essentially of the set
of messages, proposer ballots, acceptor promises, and accepted `(ballot, slot, value)` triples. It has the
five expected protocol actions (phase 1a, 1b, 2a, 2b and preemption), and proves that two values cannot be
chosen for the same slot. It deliberately omits clients, learners, failure detection, reconfiguration, state
reduction and log compaction; the paper explicitly identifies these as implementation concerns or extensions.
That is exactly the separation this case study needs.

The current `DistAlgo/proofs` version has 665 lines for the improved MultiPaxos module, including the full
TLAPS proof. The actual transition system and safety statement are only the front part of that module; most
of the file is proof. It is small enough to rewrite in the transpiler's input language without borrowing any
RSL code.

The Replicant artifact is also manageable. Excluding vendored JSON, tests and build files, its C++ protocol,
log, client and KV-store implementation is on the order of 1,500 source lines; the Go protocol and log are
about 800 lines. The repository contains C++, Go, Java and Rust variants, although the paper evaluates the
Go/gRPC variant. The paper reports nearly 60 Kops/s on YCSB workload A on three AWS `m5.2xlarge` replicas,
versus 10--25 Kops/s for its etcd and TiKV configurations. These historical numbers are context only: all
systems must be rerun on the same current machines before making a comparison.

## 3. Specification architecture

The new case study should have three explicit layers.

### Layer A: published consensus safety

Use the Chand model as the semantic authority:

```text
Chosen(slot, v1) and Chosen(slot, v2)  implies  v1 = v2
```

Its machine-checked theorem is valuable, but it proves only per-slot agreement. It does not by itself prove
client-visible linearizability, reply correctness, duplicate suppression, durable restart or state transfer.
We must not describe it as proving those properties.

### Layer B: our abstract executable SMR specification

Write a new, compact specification in the transpiler's language. It should remain organized by protocol
actions rather than Rust functions and data structures:

- start or preempt a ballot;
- promise and report previously accepted values;
- propose values for slots after a phase-1 quorum;
- accept a proposal;
- learn a value from a quorum;
- apply a contiguous learned prefix and return its result to the client.

This is a semantic translation, not a syntactic one. The published TLA+ model uses unbounded naturals,
set-valued messages and `CHOOSE` to select fresh ballots and new slot/value proposals. An executable spec
must turn those choices into explicit inputs or bounded data operations. Each such rewrite needs a
simulation argument back to the published action; transpiler acceptance alone is not evidence that the two
specifications mean the same thing.

The relationship to Layer A must be checked separately. The preferred result is a refinement mapping from
Layer B to the published model, or a small parameterized proof that Layer B preserves the same `Chosen`
predicate and invokes only safe proposals. TLC model checking is useful during development but is not a
substitute for this unbounded argument.

The client-facing part should refine a separate atomic log/KV specification. This closes the gap between
per-slot agreement and the benchmark's observable contract: a successful response means that the operation
is chosen and applied in a single global prefix. Request identifiers and duplicate suppression belong here
if clients retry.

### Layer C: two implementations of Layer B

The transpiler first produces the direct implementation. It may use sets and maps literally, process one
logical message at a time, and send one value per protocol message. This implementation is the correctness
and performance baseline.

The hand-developed implementation uses normal Rust data structures and a single-threaded `&mut self` core.
Networking, timers, serialization and disk I/O remain in the host. The core consumes one event and emits a
list of effects, so no atomics, `unsafe` or cross-thread shared protocol state is needed.

The Replicant baseline takes a different route: its evaluated design runs many client replication handlers
concurrently and protects protocol/log state with locks. Our host may run concurrent sockets, but slot
allocation, ballots, quorum decisions and application order must all pass through the sequential verified
core. Matching or exceeding Replicant therefore requires pipelining and amortized event processing, not
moving protocol decisions into an unverified concurrent wrapper.

This structure establishes two different claims:

```text
published abstract MultiPaxos
              ^
              | semantic refinement
our executable protocol specification
          ^                    ^
          | generated          | ghost-log refinement
simple verified Rust      optimized verified Rust
```

## 4. Which optimizations test ghost-log refinement

The case study should distinguish protocol-level batching from transport-level coalescing. This avoids
quietly putting every desired optimization into the specification.

| Optimization | Abstract treatment | What the proof must show |
|---|---|---|
| Vectors, slot-indexed arrays and bitmaps instead of mathematical maps and sets | No spec change | Representation invariant and quorum equivalence |
| Incremental ack counters instead of retaining all replies | No spec change | Counter/bitmap represents exactly the distinct abstract voters |
| Pipelining many slots | No spec change: the abstract model already permits actions for different slots to interleave | Each concrete event contributes the corresponding abstract action at the right slot |
| One network frame carrying many logical `Accept` or reply messages | No spec change | Decoding or emitting one frame corresponds to a sequence of abstract sends/receives in the ghost log |
| A commit watermark representing a chosen contiguous prefix | No protocol batching in the spec | One concrete watermark step corresponds to a sequence of abstract learn/apply actions |
| Reusing buffers and avoiding copies | No spec change | Bytes decode to the same abstract messages; ownership changes have no semantic effect |
| Batching several client operations into one Paxos value | The value domain must allow finite operation sequences, or a proved flattening layer must be added | Applying the chosen batch has the same client history as applying its members in order |
| Sending only a recovery suffix instead of all accepted triples | Usually needs an explicit stable-prefix summary in the representation relation | Omitted entries are fixed, recoverable from a checkpoint, and cannot affect future choices |
| Log trimming and snapshot/state transfer | Needs an explicit abstract checkpoint or a separate refinement theorem | Forgotten protocol evidence is replaced by enough durable information to preserve safety |

The best first demonstration is **transport coalescing plus pipelining**. A concrete handler can consume or
produce many logical messages, while the published protocol still speaks only about individual phase
messages. The ghost log records the sequence of abstract actions. This isolates the method's value more
cleanly than defining an `AcceptBatch` action in the specification.

Client-operation batching can be added after this. Unlike transport coalescing, it changes the value agreed
by consensus and therefore cannot honestly be hidden unless a flattening refinement is proved.

Adaptive trimming from MultiPaxos Made Complete should be the last optimization, not the first. It is an
excellent systems result but introduces checkpoint, catch-up and durability obligations that the Chand
specification deliberately omits.

## 5. Evaluation design

The primary performance comparison should contain four systems:

1. the transpiler-generated verified implementation;
2. the optimized ghost-log-verified Rust implementation;
3. the authors' unverified Replicant Go/gRPC implementation;
4. Summerset MultiPaxos as a same-language secondary control, if its externally visible semantics can be
   configured to match.

The authors' C++/TCP Replicant variant is an optional fifth point. It follows the same architecture but was
not the implementation used for the paper's headline performance result, so it must be labeled separately.

Reuse the MultiPaxos Made Complete workload where possible: three and five replicas, 23-byte keys,
500-byte values, one million preloaded keys, a 20-second warm-up, three-minute runs, Zipfian YCSB A, and a
closed-loop concurrency sweep. Report median and tail latency, throughput, CPU, allocations and network
bytes per completed operation. At least five repetitions should report distributions or confidence
intervals rather than selecting one run.

Fairness requires matching these semantics before comparing numbers:

- whether a reply is sent after quorum acceptance, after local apply, or after durability;
- whether client retries are deduplicated;
- in-memory, RAM-disk or durable storage mode;
- command and reply sizes;
- batching delay and maximum batch size;
- transport, serialization and connection count;
- failure and restart assumptions.

The main graph should be a throughput/latency Pareto frontier, with separate ablations for pipelining,
coalescing, compact quorum tracking and operation batching. A protocol-core event benchmark is useful for
explaining costs, but it cannot replace the end-to-end distributed experiment.

“Beat the authors' implementation” is a good hypothesis, not a sound selection condition. The publishable
claim should survive any of these outcomes:

- **Best:** the verified optimized implementation has higher throughput at matched tail latency.
- **Still strong:** it is within roughly 10% of the strongest matched unverified implementation while being
  much faster than the generated version.
- **Useful diagnosis:** it loses for a specific trusted-host cost, such as gRPC or serialization, while the
  verified protocol core is competitive; report both levels and fix the host if possible.

A large speedup over the generated implementation is essential. Without it, the case study does not
demonstrate why ghost-log refinement is needed in addition to generation.

## 6. Scope and claims

The first complete version should prove:

- per-slot agreement for arbitrary cluster and execution length;
- only safely proposed values can be learned;
- learned entries are applied in slot order;
- successful replies correspond to applied operations;
- request deduplication, if retries are in the workload;
- absence of panics and bounds failures in the verified core.

It should initially assume a fixed membership, crash-stop nodes without restart, authenticated node
identities, and a host that faithfully transports and stores bytes according to written contracts. A crash
and restart claim requires stable promises and accepted values; it cannot be inherited from a model whose
variables are simply assumed to survive crashes.

Failure detection and leader-election convergence are liveness concerns. They may be implemented and
evaluated, but should not be listed among the proved safety results. Likewise, throughput stability during a
partition is an experiment, not a theorem from this method.

## 7. Alternative academic targets

### 7.1 Tempo: best ambitious follow-up, not the first target

[Tempo (EuroSys 2021)](https://arxiv.org/abs/2104.01142) has an excellent high-level source specification:
the paper states Validity, Ordering and Liveness for partial SMR, then presents a leaderless timestamp-based
protocol and a detailed correctness argument. Its [Fantoch artifact](https://github.com/vitorenesduarte/fantoch)
is Rust, includes a common framework for Tempo, Atlas, EPaxos, Caesar and FPaxos, and reproduces real and
simulated geo-distributed experiments.

It is a more novel case than MultiPaxos and its protocol core is compact enough: `tempo.rs` is about 1,548
physical lines. However, the performance-oriented `TempoAtomic` configuration stores per-key protocol
clocks in `Arc<SharedMap<_, AtomicU64>>`, which is outside this paper's single-threaded verification scope.
The artifact also contains an explicit `todo!("recovery not implemented yet")` in the Tempo recovery path
and comments identifying unresolved recovery/partial-replication interactions. A sequential configuration
exists, but beating the atomic implementation while verifying only a sequential core would mix the effects
of the method and parallelism.

Recommendation: retain Tempo as the stretch target after MultiPaxos establishes the workflow. A reduced
full-replication, sequential-core version may become viable, but its comparison must use the corresponding
sequential Fantoch configuration.

### 7.2 Rabia: strong artifact and proof, awkward fit for a safety-only paper

[Rabia (SOSP 2021)](https://github.com/haochenpan/rabia) is unusually attractive on paper: it has a
reproduced artifact, a Go implementation and machine-checked Ivy/Coq proofs for the weak multivalued
consensus core. The protocol implementation plus ledger and queue is about 1,290 physical Go lines.

The mismatch is substantive. The proof covers the weak multivalued consensus core, not the complete Go SMR
implementation. The code uses goroutines, channels and locks, and its comments say that the implementation
mixes old and new pseudocode and assumes several timing situations do not occur. Most importantly, Rabia's
main novelty is randomized progress, while our method proves safety rather than termination or expected
round complexity. We could prove agreement and validity, but that would leave the protocol's defining claim
outside the theorem.

Recommendation: use Rabia later if the paper needs a bug-finding case around proof-to-code drift. It is less
suitable for the first “generated baseline to high performance” result.

### 7.3 EPaxos and OmniPaxos: tempting but high-risk

The original [EPaxos artifact](https://github.com/efficient/epaxos) includes Go code and a TLA+ model, but
[a later correctness paper](https://doi.org/10.1016/j.ipl.2019.105901) found a safety problem in both the
model and implementation, and later work reports that the available descriptions, recovery model and code
are not fully aligned. Starting from a repaired specification could produce a strong story, but recovery and
dependency execution make it too risky for a few-month primary case study.

[OmniPaxos](https://github.com/haraldng/omnipaxos) has a well-packaged Rust library and a reproducible
EuroSys'23 artifact, including batching and reconfiguration experiments. No independent machine-checkable
abstract specification was found in this survey, and its main value is partial-connectivity liveness and
reconfiguration. It is also another Paxos-family case without the unusually strong independent semantic
anchor available for classic MultiPaxos.

## 8. Pilot and stop conditions

Run the MultiPaxos pilot in this order:

1. Translate only phase 1, phase 2 and learning into a fresh abstract spec. Model-check small instances.
2. Establish the connection to the Chand `Chosen` predicate before optimizing any code.
3. Generate and run a three-node in-memory baseline with replies after local apply.
4. Verify one representation optimization (bitmap/counter quorum tracking).
5. Verify one trace optimization (a frame containing multiple logical phase-2 messages, recorded as multiple
   ghost-log actions).
6. Reproduce the Replicant Go benchmark under the same harness and semantics.
7. Add pipelining, then client-operation batching, and only then consider recovery suffixes and trimming.

Stop or rescope if any of the following occurs:

- the transpiler requires the spec to expose Rust control-flow state rather than protocol actions;
- Layer B cannot be related cleanly to the published `Chosen` semantics;
- a fair baseline requires durable restart or dynamic membership before the common path can run;
- transport coalescing cannot be expressed as a sequence of abstract effects without adding a batch action;
- the optimized single-threaded core is dominated by a required multithreaded protocol data structure.

The first two conditions protect the theoretical claim. The last three protect the schedule and the fairness
of the performance result.

## 9. Evidence snapshot

Repository observations above use these local survey snapshots:

| Artifact | Commit | Commit date |
|---|---|---|
| `DistAlgo/proofs` | `fb4a727ed8fab39197d9a20ed066d21abbb83573` | 2019-11-04 |
| `psu-csl/replicated-store` | `fda5994722af7a474a504f6491d95890c896e375` | 2024-01-03 |
| `josehu07/summerset` | `ccb59a55c299cb3b813ea15708c3dfade33bf4fa` | 2026-09-07 |
| `vitorenesduarte/fantoch` | `aea6e324fdce7802976cbafa88a516ed40609ce9` | 2022-05-24 |
| `haochenpan/rabia` | `bcc5545fde5e57bb39e0657cdfe92e6159beccd5` | 2023-03-16 |

Line counts are physical lines at these commits and are intended only for scoping. Generated files, tests,
vendored dependencies and shared runtime code make raw repository totals misleading, so each count above
states the subset it describes.

## 10. Bottom-line assessment

The proposed academic-work direction is stronger than reusing RSL. The best concrete project is not “the
MultiPaxos Made Complete spec,” because that paper provides detailed pseudocode rather than a machine-checked
abstract specification. It is the following independently sourced construction:

```text
Chand–Liu–Stoller abstract MultiPaxos
        -> fresh transpiler input spec
        -> generated verified baseline
        -> ghost-log-verified optimized Rust
        -> comparison with Replicant Go and Summerset Rust
```

If successful, this case study supports a claim that none of the existing-code audits can support: starting
from an independently published mathematical protocol, ghost-log refinement allows developers to move far
from generated code toward a competitive systems implementation while retaining a code-level proof against
the original abstraction.

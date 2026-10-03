# REFLEX: abstract and introduction

<!--
版本对照说明：旧版是重构前的 Fourth cut，新版是随后按新 flow 重写的 Idea draft。
按主题交叉放置：中文修改说明 + 注释中的旧版原文 + 可见的新版正文。
旧版全部正文均保留；Question、Insight、Idea 合并对应新版 insight 段。
预览只显示新版。旧图中的 ASCII 箭头末尾 > 写作 &gt;，避免提前关闭 HTML 注释；
提取旧版时将 --&gt; 还原为两个连字符加大于号即可。

旧版版本说明：
Fourth cut, 2026-10-02. Follows the flow of `story.md`: background → motivation → question → insight
→ idea → method → impact. Written to be read by other researchers for feedback; not yet a submission.
-->

Idea draft, 2026-10-02. Organized around impl freedom, abstract specs, and
verified execution witnesses.

## Abstract

Refinement is a powerful way to verify a distributed system: prove the desired properties of an abstract, TLA-style spec, then show that every behavior of the impl has a legal counterpart in it.
Direct refinement proofs rely on one impl call corresponding to one spec action.
Production systems break this correspondence for performance, packing several actions into one call or spreading one action over several (batching, pipelining, deferred effects).
This makes refinement hard to establish or even break the refinment.
The challenge is to keep the spec abstract enough to verify and the impl flexible enough to optimize, and still connect the two.

We present REFLEX, which bridges this gap with a ghost log. The key insight is that an impl's execution and its correctness witness need not share the same structure. The ghost log is this witness: a proof-only record of the impl's protocol-relevant effects, such as state changes and messages, with the code's shape erased. The record can be rearranged into a serial sequence of spec actions; we call each action's portion of the log a segment. REFLEX establishes three machine-checked guarantees over the log: (1) the log faithfully reflects the code; (2) every segment is a legal spec action; and (3) the nodes' logs agree on every message, so together they form a legal execution of the distributed spec. The impl and the spec are thus formally connected without sharing a structure. The log is ghost state, erased at compile time, and adds no runtime overhead.

In practice, REFLEX supports both verifying existing optimized systems and developing high-performance systems from specs. We instantiate it in Verus for Rust and apply it to raft-rs, the consensus library of TiKV.
Reflex proved raft-rs refines an abstract Raft spec and inherits its safety properties.

## Introduction

In distributed systems development, we usually start with a TLA spec and implement the system according to it.
These two layers have different requirements.
The spec should be small and abstract, making the protocol's correctness understandable and amenable to proof.
The impl, meanwhile, must deliver high performance through optimizations that the spec usually does not describe.

Refinement connects the two layers by showing that all impl behaviors have legal counterparts in the spec. In a refinement-guarded workflow, such as those used in IronFleet and AutoMan, a distributed protocol spec is itself proved to refine a single logical state machine—the
service abstraction presented to users. A code-level refinement proof then connects the
impl to that protocol, forming a refinement chain (Figure 1a).
This workflow separates the argument that the protocol provides the right service from the argument that the code implements the protocol correctly.

[Figure 1: (a) the conventional refinement chain; (b) REFLEX inserts the ghost log between the spec and the impl. TikZ source: `Reflex/Figure/refinement-chain.tex`]



In this workflow, impls are developed to mirror the spec's structure: each spec action has a top-level impl function that carries it out. This alignment makes refinement
straightforward to establish: with an abstraction function α that maps each impl state to a spec state, it suffices to prove that the function's pre- and post-states, mapped through α, together with
its outputs, satisfy the action's constraints.

In production systems, however, code and spec actions rarely line up neatly.
A single function may perform several actions, while one action's updates may be spread over a chain of nested function calls, each of which performs only part of it.
Moreover, optimizations such as batching further break the correspondence, and in a way that no choice of α can repair.
Consider group commit (Figure 2). In the spec, one action, A(e), persists an entry e and acknowledges it. The impl, to save I/Os, persists three entries in one flush and then acknowledges them one by one. Before the first acknowledgment, another request arrives whose answer depends on the log's contents (B; for instance, a vote request from a candidate with a shorter log, which the follower must now refuse because e1..e3 are in its log).

[Figure 2: group commit with an intervening request defeats direct refinement. TikZ source: `Reflex/Figure/group-commit.tex`]

After the flush, three actions are each half done: the entries are persisted, but no acknowledgment has been sent. The spec has no such state, since A persists and acknowledges in one step, and no choice of α can hide it. Mapping c1 back to s0, as if nothing had been persisted, makes the next step illegal: at s0 the log is empty, so the spec would answer B differently. Mapping c1 forward to s3 claims three acknowledgments that were never sent. Direct refinement is stuck.
<!-- A proof matching one impl function call to one spec action therefore has nothing to say about the flush or about any single acknowledgment.  -->
One response is to enrich the spec with impl details; another is to
constrain the impl to follow the spec's structure. Both compromise the
separation between a protocol model designed for verification and code designed for performance.
Then there is a question: Can the proof absorb these structural differences instead?

Our insight is that **an execution and its correctness witness need not have the same structure**.
REFLEX makes the witness explicit as a ghost log maintained alongside the code: a proof object checked by the verifier, not a runtime trace (Figure 3). The log records events such as
protocol state changes and communication in the impl code, in a form that can be replayed to reconstruct abstract states.
Its events are organized into segments, each corresponding to a spec action, with segment boundaries independent of function boundaries.
A function can leave a segment open
for its caller to finish, and a single call can open several segments at once. In the example, the
flush opens three segments, each recording the persist of one entry. B opens a fourth: its reply is justified by the state replayed from the log at that moment, which already holds e1..e3, and the segment closes at once. Each acknowledgment then closes its own segment.
Regrouping the events by segment, with the acknowledgments moved past B (a send commutes with B's events), yields three consecutive A actions followed by B (Figure 4), whose replay
passes through intermediate states that the impl never visits.

[Figure 3: the example of Figure 2: the spec actions A and B in TLA+, and the Verus impl with REFLEX's ghost instrumentation; the ghost lines produce the log of Figure 4. Source: `Reflex/Figure/instrumentation.tex`]

[Figure 4: the ghost log of Figure 2's execution, rearranged into four segments with the acknowledgments moved past B, replays to the serial spec execution. TikZ source: `Reflex/Figure/ghost-log.tex`]

The log connects the spec and the impl through three machine-checked proof obligations (Figure 1b).
First, **faithful recording**: every protocol-relevant state change, message send, and message receive
must appear in the log with its actual values. The log must neither omit an effect that occurred
nor record one that did not.
Second, **legal actions**: each completed segment must obey a spec action's rules. Any regrouping or reordering must preserve the relevant effects and observable ordering, so the segments together describe a valid spec execution.
Third, **distributed composition**: combining the nodes' logs while preserving each node's action order
and placing every receive after its matching send must yield a legal execution of the distributed spec.
Together, these obligations ensure that the implementation inherits the spec's safety guarantees.

The new chain in Figure 1b splits the proof work in two. The log ← impl step absorbs everything that depends on the impl, such as its data structures, batching, and call structure, through the coupling invariant and the construction of segments. The spec ← log step is independent of the impl: the spec keeps its abstract actions, and the proof that a well-formed log refines the spec is done once and shared by different impls. And since the log is ghost state, erased at compile time, none of this costs anything at run time.

Practical impact: REFLEX brings refinement-based verification to two kinds of systems that could benefit. Existing systems can be verified as they are: a developer writes an abstract spec for the protocol and connects the optimized code to it, without changing the code's logic. New systems can be developed from a spec: start with a straightforward impl of the spec, then optimize freely, proving each optimization against the same spec.

In both cases the result is a proof that settles correctness once and for all. Afterwards, the correctness of the system rests on a trusted base small enough to read and audit, usually tens of lines of code; everything else is checked by the verifier for every execution. This is a different position from testing-based assurance, where developers are flooded with bug reports, increasingly generated by LLM-driven tools, and must triage and reproduce each one, with no guarantee that the last report has been seen. We instantiate REFLEX in Verus and apply it to raft-rs, connecting the production consensus core of TiKV to an abstract Raft spec. More case studies are underway.

## Earlier versions of the introduction (kept in comments, for reference)

<!--
对照：Introduction / 需求与背景

中文修改说明：
新增系统需求作为第一段，再解释 refinement workflow，避免先讲一段工具背景。
保留用户强调的 abstraction 层，并将 one node 明确为 single logical state machine：
它是对用户提供的逻辑服务，不是集群中的某个副本。
行为对应取代“所有可达状态合法”的定义；liveness 的简短范围说明移到方法段。

旧版原文：
**Background.** Refinement is a powerful tool for proving distributed systems correct. The developer
writes a spec in the style of TLA+: an abstract state machine with a few atomic actions, each
a guard and a state update. Because the spec is simple and abstract, it is friendly to
verification: safety and liveness are proved on it, by model checking or by proof. The impl
is then shown to refine the spec, so that every state it can reach is a legal state of the
spec, and the properties proved above carry down to the code. The full chain is

```
    abstraction (one node)  ←  spec (distributed)  ←  impl
```

with a proof at each arrow.
-->

<!-- We instead want the proof to absorb this difference, so that the
spec and its correctness argument can be reused as the impl evolves. -->

<!--
对照：Introduction / 问题、insight 与 ghost log

中文修改说明：
将 Question、Insight、Idea 三段收束为一个核心观点：执行与正确性见证可以结构不同。
旧版强调“真实记录可以任意切分”；新版强调“构造中间状态并证明整体效果一致”。
这就是此前第三点的区别：一次具体 batch 写入并没有三个实际写入时刻，
所以不能仅靠切分忠实的操作记录得到三步；证明需要构造三步抽象见证。
开放片段用 helper 到 caller 的例子说明；swap 不再承担主线，留给后续技术章节。

旧版原文：
**Question.** Can we extend the refinement chain with a layer in between: concrete enough to reflect
faithfully what the impl does, yet free of the impl details that are irrelevant
to the protocol, so that it can be proved to refine the spec?

**Insight.** Such a layer must not be another model written by hand; that only adds a second
spec to keep consistent with the code. It should be a *witness that the impl
produces as it runs*, a record of what the code did to the protocol state and to the network. If the
record is kept faithful to the real state and the real messages, which a verifier can enforce, then it
is a trustworthy stand-in for the impl. And a record has a property no abstraction function
has: it can be cut anywhere. The boundaries of the spec's actions can be drawn on the record
wherever they fall, regardless of where the impl's functions begin and end. Function
boundaries and action boundaries are decoupled, and the shape of the code stops mattering.

**Idea.** REFLEX makes this witness a ghost log. Every protocol-relevant, externally visible event in
the code, a change to protocol state or a message sent or received, is recorded faithfully in the log;
the record is ghost, checked by the verifier and erased by the compiler. The entries of the log are
organized into segments, by composing consecutive events and, where executions interleave, by swapping
commuting ones, so that each segment holds exactly the events of one action of the spec. In
Figure 1, the one call produces a log that splits into three segments, one per `Append`, and the
states s1 and s2 reappear as the log replayed up to each segment boundary; in the split-action case,
the segment simply stays open across the return and closes in a later call. Refinement is then a
property of the log alone: if, in every log the code can produce, the start and end states of every
segment satisfy the transition of some spec action, then every behavior the code can
produce refines the spec, and every reachable state is legal.
-->

<!--
对照：Introduction / 证明义务与 refinement chain

中文修改说明：
把方法组织为忠实性、动作合法性、因果组合，并保留通向单一逻辑状态机的完整链。
将“实现结构不进入任何证明”改为“实现相关推理集中在 coupling 和 witness construction”，
自然说明分工，不额外展开防御。ghost erasure 对应无额外运行时工作。
关于 liveness：若完整行为 refinement 也保证公平性和进展要求，liveness 可以传递；
当前逐片段合法性本身不排除无限停顿，因此正文只用一句话说明进展另需论证。

旧版原文：
**Method.** The refinement chain becomes

```
    abstraction (one node)  ←  spec (distributed)  ←  ghost log  ←  impl
```

and every arrow is a machine-checked proof. Between the impl and the log, the verifier checks
that the code records faithfully: every write to protocol state is logged, and the log's replay always
agrees with the real state and the real I/O, so the log cannot lie. Between the log and the
spec, a theorem proved once, independent of any impl, shows that a log whose
segments are all legal transitions refines the spec. Between the spec and the
abstraction, the protocol's safety properties are proved as usual. The impl's shape, its
function boundaries, its granularity and its optimizations, enters none of the proofs. Nor does it
enter the spec: no batch action, no pending buffer, no host protocol leaks into it. The
spec remains the small, abstract, model-checkable object the protocol community already has,
and the same spec serves every impl of the protocol.
-->

<!--
对照：Introduction / 两种用途与案例

中文修改说明：
两种用途现在由同一个机制串起来：保持抽象协议作为共同参照，改变实现并证明其见证。
保留 generated baseline 到优化实现的开发路径，去掉对 AutoMan 能力的绝对判断。
删除“证明失败就定位到缺陷”的承诺；结尾回到实现自由与代码级验证这一中心价值。

旧版原文：
**Impact.** Two kinds of work benefit. Existing industrial impls can be verified: one writes
an abstract spec for the code, proves it refines a higher-level abstraction or model-checks it,
and proves through the log that the code refines the spec, without rewriting the code; where
the code deviates from the protocol, the proof fails at the deviation, so verification also surfaces
defects. And spec-driven development can be strengthened: pipelines that generate verified
impls from TLA specs, such as AutoMan, require the code to follow the spec
faithfully and cannot admit optimizations like batching; with REFLEX, the optimizations can be added
and proved against the same spec, giving systems that are both formally verified and
high-performance. We demonstrate REFLEX in Verus on tikv/raft-rs, the consensus library inside TiKV,
with the code left essentially unchanged and no run-time cost, and prove Raft's safety properties for
it.
-->

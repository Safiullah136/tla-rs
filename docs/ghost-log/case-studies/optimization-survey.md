# Optimizations behind the code-vs-spec divergences, and whether the log handles them better (2026-11-08)

`divergence-survey.md` lists where each implementation diverges from its spec. This note asks, for each
divergence: **where does it come from**, and, when an optimization causes it, **does the ghost log handle it better
or more easily than direct refinement?**

"Direct refinement" here means the IronFleet and AutoMan style. Each code step matches one complete spec action,
through an abstraction function of the current state, with history or prophecy variables added where needed.
By the Abadi–Lamport completeness result, both approaches are equally expressive in principle. The question is
what each optimization costs in each approach: spec changes, per-case auxiliary variables, proof machinery.

Sources: `divergence-survey.md`, `interleaving-survey.md`, the case docs, and `theory/log-abstraction.md` §4 and §9.6.
Verdicts on the direct side are *inferred*: no direct proof of these cases exists.

## 1. Where the divergences come from

| Origin | Examples |
|---|---|
| **Optimization** (performance, memory, latency) | §2 below |
| Feature beyond the base spec | pre-vote, check_quorum, ReadIndex, membership, snapshots (Raft); disjoint paths, bootstrap phases (kad); GC, pessimistic locks (TiKV); nested scopes (Timely) |
| Representation or wire format | 32-bit wrapping sequence numbers (smoltcp); `(T,N)` leader ids (openraft); CF bytes (TiKV); u64 ids and byte payloads; read contexts not on the wire (openraft) |
| API or code structure | `reset()` clears the tallies on a role change (raft-rs); one `vote` field in three roles (openraft); iterators handed to the application (kad) |
| Bug | the findings in each case |

Optimizations are one origin among several, but they account for most of the divergences that shape a proof.

## 2. The optimizations, by how they are handled

### 2.1 Structural optimizations: the log helps

An action's effects are merged with others, split over calls, or recorded over states the code never holds. Or the
code discards history to save memory.

| Optimization | Case | How the log handles it | What direct refinement needs | Verdict |
|---|---|---|---|---|
| Several entries per message (batch append) | raft-rs (BR1/BR2), openraft, Mako | k closed segments in one call, intermediate states ghost, code state matched at exit; no spec change. Done in 1 day against an estimate of 1–2 weeks | a step that maps to `Next*`, or a batch action in the spec (what IronFleet did); the same induction on k | **log moderately easier**: no spec change, reused lemmas; the core proof is the same |
| Persistence deferred to a batched flush, ack after it | raft-rs (`Ready`) | early certification: the ack is built in the step and recorded then; durability by certificates (A11) | a ghost outbox plus a durable-prefix history variable (§9.6: isomorphic for in-flight sends) | **about equal** |
| Pipelined appends: reply after an async flush, while other requests read the unflushed log | openraft | tickets: certify at the opening position, release at the io (O10-13) | dependency-aware outbox clauses that grow with dependency chains (§9.6 O4′), plus a reduction across calls | **log better**: the strongest case |
| Replication decoupled into async streams that build requests later | openraft | every message a stream could build is recorded at each leader step (eager sends); the stream is proved to send one of them | a ghost outbox of every possible message | **about equal**, the log slightly simpler: the Send records are the outbox |
| One-round-trip fast path (1PC) | TiKV | 2n+1 segments over virtual async locks the code never writes; no spec change | `Next*` over virtual states, or a 1PC action in the spec | **log easier** |
| Locks kept in memory instead of written through Raft | TiKV | effective view = the table over CF_LOCK; losing the table = one `PessimisticRollback` segment per lock | a view, plus `Next*` for the loss | **log moderately easier** (two 3b rows remain) |
| Concurrent workers under latches | TiKV | latch tokens, then the common composition; histories always fully closed | a Lipton-style reduction per command | **framework helps** (common composition); the latch reasoning is case-specific |
| History discarded to save memory | quinn (the send buffer keeps only unacked bytes); smoltcp (freed ring-buffer bytes; `remote_last_seq` rewinds on RTO); openraft (the Engine keeps only log ids); TiKV GC | the spec's history fields come from the replay, the same mechanism in every case | history variables designed per case | **log easier**: one base instead of a design per case. This is also where the bugs sit (`divergence-survey.md` §1.1) |

### 2.2 Scheduling and coalescing of outputs: no difference

The spec allows the outputs at any time, or a view absorbs the internal bookkeeping. Either approach handles them the
same way.

| Optimization | Case | How it is absorbed |
|---|---|---|
| Nagle, delayed ACK, piggybacked ACKs, congestion control, retransmission | smoltcp | one wide `Emit` action ("any segment the state allows") |
| Deferred flow-control credit (MAX_DATA after `finalize`), coalesced frames, retransmission | quinn | one action per frame; the relation counts the pending reads |
| No broadcast after a commit advance (`skip_bcast_commit`) | raft-rs | sends in the spec are allowed, not required |
| Lazy `ChangeBatch` compaction, buffered progress updates, `i64` deltas | Timely | the view folds the buffers; sticky `exact` flags |
| Optimistic put, snapshot advanced on retry, statistics pruning, retry count patched in the bytes | delta-rs | the code's check implies the spec's guard; contracts for pruning and the codec |
| Lazy routing-table maintenance inside the iterators | libp2p-kad | deferred recording (`catch_up`); the deferral is a verification-boundary artifact and could be logged at the borrow's end |
| Two facts in one write record (overlapped rollback); per-store `lock_min` | TiKV | views and lock marks |
| Lazy hash-map slots | quinn | view |

### 2.3 Optimizations that change abstract behaviour: the spec must change, and the bugs are here

No proof technique avoids these: the spec has to admit the optimized behaviour. They are also where most of the bugs
were found.

| Optimization | Case | Spec change | Bug found there |
|---|---|---|---|
| Stale-append shortcut: an append below the commit index gets success without a log check | raft-rs | new action `LFollowerStaleAppend` (H4) | with commit-by-vote: **Finding 4 / B26** (a stale leader gets a false ack; gated, judged not a defect without a mechanised proof) |
| Commit carried on vote messages (commit-by-vote) | raft-rs | `CommitInfo`, `LShareCommit`/`LLearnCommit` | as above |
| The leader sends unflushed entries and counts itself only up to its flush | openraft | S8: spec history variables `durable_len`, `sent_len`; `LFlush`, `LRestart` | **F-O2** (restore under the same leader id) |
| Membership used on append, not at commit | openraft | S9 eager membership, the largest change | **F-O4** (`change_membership` skips the own-term barrier) |
| `has_log_id`: any prev below the commit counts as present | openraft | S4 widening, proved to admit no new step | — |
| Rollback records collapsed to save space | TiKV | new `Collapse` action; `wf` weakened | **T-3v2, T-6** (a rolled-back transaction locks and commits again) |
| Async commit: the commit point is implicit, the timestamp not from the TSO | TiKV | async-commit actions, `DecideAsync` from a host hook | **T-4** (the async minimum computed from the request's `for_update_ts`) |
| Removes without `dataChange` ignored by the conflict checks, to avoid spurious conflicts with OPTIMIZE | delta-rs | read side: the spec follows delta-rs (decision B), P3 at the level of content | **D3** on the remove-vs-remove side (known, #4851) |
| Receive window shrinks while credit is outstanding | quinn | D8: MAX_DATA bound `window_hi + consumed` | **Q9** (6 MiB credited on a 1 MiB window) |

### 2.4 Optimizations left outside the gate, where the log could help

| Optimization | Case | What it would take | Log or direct |
|---|---|---|---|
| Leader sends entries before persisting them (B45, 3a) | raft-rs | commutation of a pending durable append past other nodes' actions, and a crash step that loses the leader's unpersisted suffix | the log's defer rule fits; direct needs the same commutation as a reduction (*inferred*) |
| Merging queued appends (`try_batching`, B30) | raft-rs | BR3 "modify-is-resend": record a fresh bundle of Sends at the merge | designed for the log, not built; direct would need an outbox rewrite |
| Reply at Raft commit, before apply (async-apply prewrite) | TiKV | the concurrency manager's in-memory lock and `max_ts` as the commit point | not attempted |

## 3. Summary

- **Most proof-shaping divergences come from optimizations**, but not all. Features, representation and API
  structure account for many as well.
- **The log helps where an optimization is structural.** One call does many actions, an action spans calls with
  readers in between, or a fast path passes through states the code never holds. It also helps where history is
  discarded to save memory.
  - The clearest wins are openraft's pipelined appends (tickets), TiKV's 1PC (virtual history, no spec change) and
    the uniform history base.
  - Batching and deferred persistence are moderate wins: the core proof is the same, but the log needs no spec
    change and reuses its lemmas.
  - For simple deferred sends, direct refinement with a ghost outbox is isomorphic (§9.6).
- **Output scheduling and coalescing make no difference**: the spec allows them, or a view absorbs them.
- **Optimizations that change abstract behaviour need a spec change whatever the method.** They are where the bugs
  are: Finding 4, F-O2, F-O4, T-3v2/T-6, T-4, D3, Q9. The log does not make them easier. What the method contributes
  there is the precise failing obligation, which any refinement with per-action guards would also give.
- **For the paper:** argue the log's advantage on §2.1, which is structural optimizations handled with no spec
  change and one history base. State §2.2 as handled by abstract specs. Present §2.3 as the bug-finding side,
  without claiming it for the log.

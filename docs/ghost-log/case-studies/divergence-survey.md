# Where the code diverges from the spec, across the case studies (survey, 2026-11-08)

The question: where does each implementation diverge from its spec, how does the proof bridge it, and what is
interesting enough for the paper? The survey was read-only, on `origin/main` `044f7734` and `origin/quinn`
`d94c201e`, by five parallel reviews and delta-rs from its own docs. Interleaving of action effects is in
`interleaving-survey.md` and left out here.

The cases are raft-rs, openraft, TiKV transactions, Timely, smoltcp, libp2p-kad, quinn-proto, delta-rs, and Mako
(not in the paper's set). kube-runtime and Qdrant have no spec or port yet.

Paths are as the reviews gave them. The case's own docs are under `docs/ghost-log/<case>/`. Rows marked
*(inferred)* rest on reading, not on a proof or a run.

**Classes:**

| Class | Meaning |
|---|---|
| R | representation: the code keeps state differently, or the spec keeps state the code does not |
| C | conservative code: the code does less than the spec allows |
| W | spec widened or changed for the code |
| E | extension: a feature the base spec lacks |
| A | assumption: covered by a contract, premise or gate row |
| B | the divergence was a bug |

## 1. Cross-case findings

### 1.1 The bugs sit in the history the code does not keep

The spec often keeps history the code discards. The ghost log's replay supplies it, and the obligations fail exactly
there:

| Case | History the code discards | Bugs that fail there |
|---|---|---|
| libp2p-kad | which request is outstanding: `pending`, `issued`, the step (code `handler.rs:1022`: "TODO: must check") | KAD-01, -02, -16, -18 (KAD-18 seen about 225 times a run on the IPFS DHT) |
| raft-rs | the served read contexts | Finding 9: a reused context lets a late echo confirm a later read; witnessed in TiKV |
| quinn | the high-water mark `hw` after a reset | Q8: the code moves `data_recvd` but not `end`, so a legal retransmitted RESET_STREAM closes the connection; predicted before instrumentation |
| smoltcp | the largest sequence number ever sent (`max_sent`, which never rewinds) | TCP-13: an ACK of unsent data |
| openraft | how much of the leader's log has been sent (`sent_len`) | F-O2: restore under the same leader id |
| delta-rs | whether a writer's own put landed (the commit's owner) | D1: a landed commit is retried as another writer's |
| TiKV | that an aborted transaction stays aborted (rollback records can be collapsed or overwritten) | T-3v2 and T-6: a rolled-back transaction locks and commits again |

A direct refinement over the current state has nothing to map from at these sites. It would need history variables
designed per case *(inferred)*.

### 1.2 The fix is the ghost state made real

Several fixes add to the code the very state the proof kept as ghost:
- **Timely D6-1:** the suggested fix is the verified version's ghost `pending` flag, made a real `bool`.
- **smoltcp TCP-13:** the fix adds SND.MAX, the spec's ghost `max_sent`.
- **delta-rs D1:** the fix writes a transaction id into the commit info, the spec's owner of a commit. A writer that
  loses an ambiguous put can then read the version back and recognise its own commit.
- **raft-rs F9:** reads are queued under ids the leader assigns, the spec's new `tag`. One value had been doing two
  jobs: the match key and the requester's tag.

This makes a clean paper point: verification names the state the code is missing.

### 1.3 Widening the spec is a dial: it admits real code, and it can hide bugs

The policy in several cases is "widen a guard no theorem needs". Widenings admitted legitimate behaviour, and several
cost something.

Widenings that hid bugs or weakened theorems:
- **kad FL#22** (the user): the lifetime theorem is now measured from the latest re-origination of a record, not the
  first publisher's deadline. The neighbouring sub-second branch of the same function is bug KAD-05 (a TTL under
  1 s floors to 0, which means "never expires").
- **kad FL#25** (the user): the provider-intent theorem drops the address equality, so KAD-04 C is no longer caught.
- **quinn D8** (the user): the MAX_DATA bound became `window_hi + consumed`, the largest window ever configured,
  which weakens P3. With the invariant `window + debt <= window_hi` it still caught Q9: 6 MiB credited on a 1 MiB
  window.
- **quinn D18** (the user): `Close` is allowed at any time, so every self-close refines. Q8 was caught only because
  its error code differs *(inferred)*.
- **smoltcp:** the spec lets a receiver take any text, so the window over-acceptance (TCP-05..08) is outside the
  refinement. Only the panic invariant `wf` flagged it.

Choices made the other way, to keep a bug visible:
- **kad FL#11:** the spec was strengthened (`theorem_reply_size`) so KAD-08 counts.
- **kad:** outputs are never widened, by the user's rule (FL#13, FL#16). The `RecvLate` widening was withdrawn and
  KAD-18 recorded as a bug.
- **openraft S9** (eager membership): Ongaro's barrier was made an explicit guard, so `change_membership` failed it.
  That became F-O4.
- **quinn D1/D10** became a premise plus finding Q7 instead of a widening; D5 is masked, not widened.

The abstraction also decides what is visible:
- **kad KAD-09** (duplicate address) cannot be seen, because the spec's addresses are a set.
- **quinn's D14** (the assembler keeps the first copy of a byte, the spec the last) was discharged by proving it from
  the two-endpoint model.

### 1.4 Code stronger than the spec exposes spec bugs; spec-to-spec checks catch more

- **raft-rs:** the heartbeat commit `min(matched, committed)` showed that the old spec let a follower commit an
  unchecked tail. A second round found two more holes, masked by the direction of the old safety check
  (`docs/ghost-log/spec/raft-spec.md` §3).
- **openraft:** the subsumption proof (the raft-rs spec refines RaftOR; about 2,700 lines, 126 items) found that S6's
  new field `accepted` passed openraft's coupling, yet was not a widening of raft-rs (the `LStepAside` reset).
- **openraft S2:** the leader ids `(T,N)` are encoded as `T·|U| + rank(N)`, proved order-preserving. This corrects an
  earlier survey claim that ElectionSafety fails in adv mode.

### 1.5 Two shortcuts, each correct, wrong together

- **raft-rs B26 / Finding 4.** Commit-by-vote on refusing a higher-term pre-vote, combined with the stale-append
  shortcut (`m.index < committed` gets a success reply without reading the log), gives a stale leader a false
  replication ack.
  - The verifier refused the step at spec level, and relaxing the guard broke `ResponsesAgree` exactly at the
    shortcut's branch.
  - The author kept the spec and gated the path (3a), then judged it not a defect by a quorum-intersection argument
    that is not machine-checked. Lifting the gate is estimated at 2–3 weeks.
- **raft-rs B31 → Finding 9** shows such rulings can flip: "not a defect" until etcd-io/raft#392.

### 1.6 Trusted rows and premises hide bugs; auditing them finds bugs

- **openraft:**
  - the contract audit found 25 of 27 O3 rows still trusted, although the docs called them discharged;
  - row 2 trusted exactly the fact an Engine bug broke;
  - row 1 was false, which is F-O5;
  - host row K49 hid F-O3.
- **smoltcp:** checking each premise against the code outside the proof gave six witnessed bugs (TCP-01, 03, 15–18).
- **TiKV:**
  - premise P-GC1 (writes check the safe point) was checked against a Verus model of TiDB and client-go, which fails
    under session lapse: T-1, witnessed as a resurrected row;
  - the 1PC premise `!cancelled`, checked against client-go, gave T-2 (known, client-go#2062).
- **Timely:**
  - with #360 re-injected (T-E3), the port still verifies, because the defect violates premise G16 of the
    nested-scope extension;
  - G18 masks D6-1 (3b).
- **quinn:** the same premise that discharges D1/D10 also masks #2650 (Q3).

### 1.7 One step, a virtual history

- **TiKV 1PC.** The spec has no 1PC action. One prewrite command is certified as 2n+1 spec actions: per-key
  `PrewriteAsync` over virtual async locks the code never writes (`onepc.rs:46`), `DecideAsync`, then per-key
  `ResolveCommit`.
- **TiKV `lower[t]`.** A global spec field no store holds is rebuilt from per-store `lock_min` records.
- **TiKV async commit.** It has no code event at its commit point. A host hook records `DecideAsync` at the primary.
- **raft-rs BR2** (one write for k appends) and **Mako** (BecomeLeader then StepAside in one call) are the same idea
  on a smaller scale.

### 1.8 Spec data that exists only as ghost

- **openraft reads.** The spec's read context is not on the wire. The host supplies it as a ghost argument (K36).
- **openraft eager sends.** The async replication stream builds requests later from watch channels, so after every
  leader step the log records every message a stream could build. That is a superset, sound for safety, with no
  executable counterpart. F-O1 fails exactly at the stream's commit read: witnessed 20/20, reported #2245.
- **raft-rs snapshots.** A snapshot carries a ghost log prefix, fixed to the sender's send at composition time, so
  no prophecy is needed.

### 1.9 Port behaviour changes, dead code, conservative code

- **Timely:**
  - the port refuses a graph with a zero-summary cycle where upstream only warns (#230/#231, chosen on purpose
    upstream). This is the port's one behaviour change;
  - `send_progress` sends all or nothing, so the spec's partial-send generality is never used.
- **delta-rs:** `can_downgrade_to_snapshot_isolation` never fires. It is passed the winning commit's actions where
  Spark passes the current transaction's.
- **kad:** nine counter-wrapping axioms were false as stated; the port now aborts instead.
- **Mako's verified core** is largely rewritten, not ported. B5's fix is a code change made to fit the proof: a
  fidelity caveat.

### 1.10 Where the specs come from, and how far they are from the code

| Case | Spec source | Changed for the code |
|---|---|---|
| raft-rs | Ongaro's TLA+, extended (H1–H8, CommitInfo, `LStepAside`, reads, membership) | many widenings and extensions, re-proved; human-reviewed for model-checkability, no model checker run |
| openraft | the raft-rs spec plus about 300–335 lines (S2–S11) | the largest change is eager membership (S9); S7 weakens `ReadyReadsOk`; one tightening (T1) |
| TiKV | Shuai Mu's Percolator spec (14 actions), extended by us to about 30 (Collapse, async commit, GC, pessimistic) | Collapse weakens `wf`; GC makes `installed` non-monotone; safety theorem unweakened; several 3b rows by the user |
| Timely | the Isabelle progress model, rewritten in Verus; nested scopes ours (route B) | two guards dropped, proof unchanged; nested scopes rest on G16 and H |
| smoltcp | RFC 9293, blind-reviewed before the port | never widened for the code; P4 (TIME-WAIT) kept as a deliberate deviation |
| libp2p-kad | ours, from the paper and the code | about 20 widenings, three weakening theorems |
| quinn | RFC 9000 streams, ours | D8, D18 widened; D1/D10/D5 kept strict |
| delta-rs | Spark's `ConflictChecker` and PROTOCOL.md | read-vs-remove follows delta-rs (decision B), with P3 proved at the level of content only |

## 2. Per case: the main divergences

### raft-rs
- R: `reset()` clears the vote tally and the match table, which the spec keeps; they are read from the replay.
- R: one `MsgAppend` stands for k spec messages (BR1).
- E→W: commit carried on vote messages became `CommitInfo` with `LShareCommit`/`LLearnCommit`.
- W: pre-vote replaced by `CommitInfo` (net −2 actions, −2 message types). The first judgment, "pure stutter", was
  wrong.
- E: the stale-append shortcut has its own action, `LFollowerStaleAppend` (H4).
- A/B: B26 / Finding 4 (§1.5).
- E→W: check_quorum and restart are the guard-free `LStepAside`; restart keeps the commit index, stronger than
  raft.tla.
- C: group commit returns a position ≤ the quorum index (`lemma_witness_weaken`).
- B: Finding 9 (§1.1).
- B: panic-freedom forced every abort to be justified: Findings 1–3 and 5–8.
- R+W: snapshots carry a ghost prefix (§1.8); two snapshot widenings.
- A: `try_batching` (B30), leader early send (B45), B23 under TiKV async writes (unconfirmed).

### openraft
- R: integer terms versus `(T,N)` leader ids (§1.4).
- R+A: the Engine keeps only log ids, the entries live in storage (`log_g`, K3).
- R: one `vote` field plays three spec roles.
- R+W: two committed ids; the leader counts itself only up to its flush (S8).
- R+A + B: eager sends and F-O1 (§1.8).
- W: the follower commit range (S6, new field `accepted`).
- W: the leader learns older leaders' commits (S10; first looked like a bug).
- W+A + B: reads (S7) and F-O3 (§1.6).
- E/W + B: unflushed sends, `LFlush`, `LRestart` with `sent_len`; F-O2.
- W + B: eager membership (S9), F-O4.
- A/B: the O3 rows (§1.6).

### TiKV transactions
- R: CF bytes map to locks, installed records and rollbacks.
- R: `lower[t]` rebuilt from per-store `lock_min` (§1.7).
- W: Collapse, at the root of T-3v2 and T-6 (§1.1).
- R: one write record carries another transaction's commit and this one's rollback flag.
- R/A: the async commit point has no code event.
- E: 1PC as a virtual history (§1.7).
- A/B: T-2 (1PC premise), T-4 (async min from the request's `for_update_ts`; fixed), T-3v1/T-3v2, T-6, T-1 (GC
  safe point via a model of the client), T-5 (in-memory table, 3b), T-7 (wait queues).

### Timely
- R: the antichains, `ChangeBatch` and `i64` deltas are behind sticky `exact` flags; the theorem is conditional on
  them.
- A: `results_in`'s `None` is argued harmless, not proved.
- R: the buffers are folded in the view.
- C: `send_progress` sends all or nothing.
- O: a `SendUpd` was once logged with no transmission, which made the composition's FIFO premise unsatisfiable: the
  theorem held of no real run until the R8 output binding.
- W: two non-emptiness guards dropped.
- E/A: nested scopes rest on G16 and H, and T-E3 hides in G16.
- B: D6-1 (G18).

### smoltcp
- R: 32-bit wrapping sequence numbers map to unbounded offsets; buffers ≤ 2^30; composition needs fewer than 2^31
  per MSL.
- R: the endpoint is stored as the log replay (spec history fields).
- R: `remote_last_seq` rewinds, `max_sent` does not.
- R: ring buffers and the assembler map to `rcvd`.
- W (declared): the window edge.
- C/W: one wide `Emit`.
- A: timers, with TCP-01 behind `axiom_rtt_sample_bounded`.
- B/A: P4 and `ng_tw` (§1.10).
- B: TCP-09, -10, -11, -12, -13, -14 as guard failures; TCP-05..08 in `wf`; TCP-15..18 from the premise audit.

### libp2p-kad
- R + B: the request history (§1.1).
- W + B: the TTL encoding (FL#22) next to KAD-05.
- R + W: the k-buckets, lazy maintenance and `JoinPending`.
- W: `bucket_size` ≠ `replication_factor` (FL#8: the spec had merged two "k"s); zero pending timeout (FL#10 drops the
  Kademlia paper's grace period).
- B/W: the reply shape, KAD-08 and KAD-14.
- E + B: bootstrap phases (`Continue`), KAD-02.
- E: disjoint paths, the largest extension; KAD-10.
- W + B: provider addresses (FL#25), KAD-15.
- R: KAD-09 is invisible (§1.3).

### quinn-proto
- R: lazy hash-map slots versus dense spec sequences; the send buffer keeps only unacked bytes.
- R: assembler views through erased `Ghost` arguments, because the derived `Debug` and `Default` rule out ghost
  fields.
- A: D14, discharged from the model (§1.3).
- B + A: Q7 (checks against internal limits).
- W + B: D8 and Q9 (§1.3).
- R + B: Q8 (§1.1).
- W: D18 (§1.3).
- B: Q4 (found while writing the spec), Q5, Q6.

### delta-rs
- R: file actions are integers and predicates are file sets; a commit's bytes map to a spec commit through `decode`.
- R: the writers' phase and told outcome are not kept; they are rebuilt from the store's history after the fact.
- W: decision B (§1.10), and `isBlindAppend` as a claim that must be true (O1: the code copies it from the
  application).
- C: the snapshot-isolation downgrade is dead code; statistics pruning over-approximates the read set.
- A: the store contract, replay, DataFusion and the closed world. Log cleanup and VACUUM delete history the model
  says only grows (3a).
- B: D1 (§1.1, §1.2), D2 (the creator that loses version 0 was never checked), D3 (known, #4851).

### Mako (not in the paper's set)
- A/B: B17 (the round end advances the commit without checking leadership; witnessed, not fixed); B16 (a slot with
  no value).
- W: patch S1 drops a guard of `LRejectAppendEntries`, argued sound, not in the shared spec.
- R: votes, match and next read from the replay.
- O: the core is rewritten, not ported (§1.9).

## 3. Judgment calls the paper should state

- **raft-rs:** Finding 4 judged not a defect without a mechanised proof; the spec simplifications judged
  model-checkable by human review (2026-09-24); B29, B30, B48 judged by reading.
- **smoltcp:** P4 kept as a deviation from RFC 9293's MUST-13 (2026-11-01). `ng_tw`, with `msl()` uninterpreted,
  comes close to assuming the guard itself *(inferred)*.
- **TiKV:**
  - 3b rows by the user (P-4/T-6, T-5, table over older CF locks);
  - `rb_fenced` trusted;
  - P-1 turned into a client contract;
  - P-GC1 kept as a premise, although T-1 shows the system does not establish it.
- **Timely:** route B for nested scopes, with G16 and H undischarged; the zero-cycle refusal as a port behaviour
  change.
- **kad, quinn:** the widenings that weakened theorems (FL#22, FL#25, D8, D18) were the user's.
- **delta-rs:** decision B, so P3 holds at the level of content, not files.
- **openraft:** `conf_committed` as spec state; K13 kept as a host row; the T1 tightening.

## 4. Candidate paper material

1. **"Verification names the missing state"** (§1.1, §1.2). Seven cases where the bugs sit in history the code does
   not keep, and four where the fix makes the ghost state real. Shared across cases, and new as far as we know.
2. **Widening as a dial** (§1.3). The same mechanism admits legitimate code and can hide bugs. The cases show both
   choices, with the reasons recorded. This is an honest limitations paragraph that also guides users.
3. **Premises and trusted rows are where bugs hide** (§1.6). Contract-exposed findings in openraft, smoltcp, TiKV and
   Timely. It supports counting them separately (already a paper category).
4. **Spec bugs found by code that is stronger, and by spec-to-spec refinement** (§1.4).
5. **Virtual histories for one-step fast paths** (§1.7): TiKV 1PC is the strongest "one code step, many spec
   actions" example.

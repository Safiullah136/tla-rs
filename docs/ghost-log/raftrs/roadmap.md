# The raft-rs line: claims, progress, remaining schedule

> Started 2026-09-06; rewritten on 2026-09-22 as "progress + remaining schedule". The process records
> of completed phases have been deleted, and their conclusions live in the respective ledgers (see the
> table in `../README.md` §6). Numbering uses the A line only.

## 0. Claims and the structure of the artifacts

**Project success criteria (user's ruling, 2026-09-06)**: a **complete proof** of raft-rs in Verus +
**performance on par** with raft-rs + **pluggable into tikv**. The runtime checker (③b) will not be built.

The claim for the first submission has two parts:

```
③c:     [the port] is proved to refine the core fragment of the community Raft spec  ← full-strength proof
bridge: port fidelity audit (static diff ledger + dynamic differential testing)     ← argues that the port and the original are the same implementation
```

End-state claim (depends on A9–A10): once feature coverage reaches what tikv needs, replace the raft-rs
inside tikv through an adapter shell and pass tikv-grade stress tests.

**Port ≠ rewrite**: structure, decomposition, call graph and statement order are kept as they are;
semantics-preserving mechanical transformations are made only where the Verus subset rejects the code.
The two diffs are recorded separately: diff-1 (the port diff, original code → compilable version, zero
ghost code) and diff-2 (the instrumentation diff, pure additions). The ledger is in `port-audit.md`.

**Two cuts that lighten the load** (scope statement):

1. **Send = enqueue**: the observation boundary is where a message enters `r.msgs`; the path from the
   queue to the wire belongs to the spec's asynchronous network model.
2. **Crash-free scope**: the spec has no crash model ⟹ the timing of persistence is unobservable ⟹
   deferring the HardState write to disk does not leave a debt across calls. crash-cut / persistence
   ordering is explicit future work (in the direction of Perennial).

## 1. Progress

| Phase | Content | Status | Key numbers |
|---|---|---|---|
| A0 | Three rounds of spec hardening + rebuilt safety proof (no assume) | Done 2026-09-08 | LNextAtomic 20 → 18 branches; proof 9,867 lines |
| A1 | Port compiles | Done 2026-09-07 | 20 modules, 10,001 lines, 98% kept verbatim |
| A2 | Exec obligations discharged | Done 2026-09-07 | 1742 items, 0 errors; 91% kept verbatim (the added lines are almost all specifications) |
| A3 | Instrumentation and coupling, 17 actions close | Done 2026-09-08 | Coupling layer 1,805 lines; differential tests 80/80; the port is 16–23% faster than the original |
| A4 | Composition theorem | Done 2026-09-08 | `theorem_compose_safety`: causal schedule ⇒ RaftSafetyInvariant |
| A5 | Panic-freedom + witnesses | Done 2026-09-22 | 1833 items, 0 errors; 2 trusted sites remain; 7 sites flagged by the verifier, 2 witnessed |
| A6 | Host + final ledger | **Done 2026-09-23** | Five-process TCP host: 5 nodes, 20 s, five identical logs; diff-2 lint in CI (0 unrecorded rewrites); measured burden in `port-audit.md` §10 |
| A7 | Cheap extensions outside the gate (five items: relaxing the rule for gated-out messages, pre-vote + priority, group commit, forwarding / transfer / check_quorum, batching; `batch_append` stays outside the gate, and `skip_bcast_commit` did until 2026-09-24, `port-audit.md` §6.9) | **Done 2026-09-22** | 3 sites flagged by the verifier (#511, commit-by-vote from a higher-term PreVote, the response to a lower-term leader); ledger in `port-audit.md` §6.2 |
| A8 | ReadIndex (Safe mode, the strong tier: linearizable reads proved) | **Done 2026-09-23** | The spec gains 4 actions and 3 messages; read-safety theorem `ReadsLinearizable`; six methods of `read_only.rs` enter the verified region; differential-test cfg 4; B31–B33 |
| A9 | Membership change + learners | **A9-1 single-node change: done 2026-09-27, three cuts** (since 2026-09-23, branch `a9-1-membership`): the spec, composition and safety proof (two sets of certificates, no assume) closed on 2026-09-24; first cut on the port (static configuration wired into the coupling layer, LoadConfig segment) in `port-audit.md` §6.7, second cut (proposal / apply / hup guards into the ghost log, diff cfg 5) in §6.8; the read-quorum re-check came with spec simplification item 2 (§6.11); third cut (a node's own removal, 2026-09-27) in §6.13: a follower's own removal is inside the gate, a leader's stays a host contract (B35), Findings 6 and 7 witnessed. **A9-1 done.** A9-2 joint consensus: the spec, composition and safety proof are done (2026-09-27, `spec/raft-spec.md` §8: `outgoing` half, `quorum_ok` over both halves, `EnterJoint` / `LeaveJoint`, learners read as demotions); the port's first cut (entering / leaving joint, the automatic leave, refused entries as no-op applies; `port-audit.md` §6.14) landed 2026-09-27, the second (learners, §6.15) 2026-09-28. **A9 done.** | |
| A10 | Snapshot | In progress since 2026-09-28: design in `spec/raft-spec.md` §9 (one message, two actions, one invariant; the prefix a ghost argument of the receive). A10-1, the spec and safety proof, done 2026-09-28 (`LNextAtomic` 26 branches); A10-2, the port, done 2026-09-28 (the storage's ghost entry history for compaction, `MsgSnapshot` at the boundary with the prefix riding on the snapshot as a ghost field, `restore` and the leader's snapshot sends and progress states verified, the Ready with a snapshot; two spec changes: a follower may decline any snapshot, the install reply's `success` is `commit_index' > 0`); `request_snapshot` outside, asynchronous log fetching not scheduled | |
| A11 | Crash-restart (the persistence boundary) | **Done 2026-09-28** (planned and built the same day): no spec action, restart reads as `LStepAside`; the persistence boundary lives in the port's certificates (`certs.rs`: the durable and pending certificates in `Raft::inv`) and the restart constructor `new_from_store` continues the persisted one; B45–B47 | Differential cfg 10 (crash and restart at run time) 16/16; ledger in `port-audit.md` §6.17 |
| A11-2 | The restart path's body: `Raft::new` and `confchange::restore` verified | **Done 2026-09-28** (the Changer's own arithmetic stays the trusted contract) | ledger in `port-audit.md` §6.18 |
| A12 | Apply-unpersisted (`max_apply_unpersisted_log_limit`) inside the gate: B44 lifted; the restart-time window `applied > committed` stays outside as B49 (the verifier's flagged sites became two upstream witnesses: the setter at a follower with a pending snapshot, and Finding 1 reached through the feature) | **Done 2026-09-28** | ledger in `port-audit.md` §6.19 |
| A13 | Audit fixes: close the four gaps of the 2026-09-30 audit (F1 wrong joint-change trusted contract, F2 local ReadState output not coupled, F3 LightReady output outside the persistence certificates, F4 false contract of the ungated `RawNode::new`), contract-conformance tests for trusted bodies, stale claims corrected | **In progress** (F1 first step, F4, F2 and F3 done 2026-09-30) | `audit-2026-09-30.md`; §3 A13; `port-audit.md` §6.20 |
| A14 | A templated, local proof over one history: the ghost log as the node's only history (H); a protocol-independent library, a bridge, a generator and a Raft lemma library for the templated part (T); goals that name only what each function does (L) | **In progress**: H1, H2, H4, L1, T1–T2 done 2026-10-13 (the five cached spec fields read from the replay; ghost-field lint; `refines` opaque, spec definitions visible behind a protocol-level contract 68 → 6; `ghost_log_core.rs` with Raft as its instance; certificates as `Ready`/`Persisted` marks of the log, `durable`/`pending` gone; the field part generated from a schema); L3 stopped at a measured ceiling; measured 2026-10-14: M1-full behind a protocol-level contract 223 → 175, templated part inside raft-rs ≈2,290 lines (T3 pending), reasoning part unchanged; H3 done 2026-10-14 (the storage's `hist` gone: the view reads compacted positions from the replay; H holds in full, 5 ghost fields); left: T3–T5, L2–L3, the controlled change | Baseline: implementation-side refinement proof ≈6,400 lines, of which ≈2,000 templated, ≈950 representation, ≈2,500 reasoning about the code; 218 definitions behind a protocol-level contract (median); outside the log, five cached spec fields and the certificates' copies of log prefixes; §3 A14 |
| A15 | raft-rs as an instance of the contract framework (`../theory/contract-framework.md`): one core for the framework's `Model`/`Segment`/`Close`/`LogInv` and A14's `LogProtocol`, with Raft and the toy service as its two instances; the port's proof unchanged | **Done 2026-10-14** (`9d6ebb49`; the docs step in the main checkout): the core carries the framework's `enabled`/`valid` and swap module; the toy service verifies on it (35 items, five negative controls rejected); the port is the other instance with no change | Audit in §3 A15: what maps directly, what the framework lacks (marks, composition), what Raft lacks (`Valid`, `Exchange`, `Tau`) |
| A18 | The run theorem: the composition's fold-level premises (`sched_ok`, `causal`) derived from per-call contracts, for every case | **In progress since 2026-10-30**, branch `run-theorem` (§3 A18): A18-1 (library), A18-2 (smoltcp), A18-3 (raft-rs, Mako), A18-4 (Kademlia), A18-5 (OpenRaft), A18-6 (Timely, the progress channels), A18-7 (documents) done | library 18 items; TCP compose 18, smoltcp socket 221; Raft compose 26, raft-rs bridge 8; Mako 413; Kademlia 101, kad port 218; RaftOR + openraft bridge 34; Timely run 15; 0 errors |
| A19 | The step template: the paper's code-step contract (`StepInv` before and after, `H ⪯ H'`) generated by one macro at every complete operation of `RawNode`; `H ⪯ H'` proved down the call tree; IOMatch over the node's lifetime (both halves) in `wf` | **Done 2026-11-06**, on main (§3 A19) | 27 methods wrapped; growth on 59 functions, receive clause on 56; gate at `2bf268d2` green (8,743 verified, 0 errors) |
| A20 | The run model: C1 and C2 of `run_ok` derived from the per-call facts and three properties of the physical world (one call at a time, the network, the host), so that the run theorem trusts nothing about the verified code | **A20-1 to A20-5 done 2026-11-11**, branch `run-model` (§3 A20); raft-rs instance `theorem_exec_raftrs`; gate green `54c84b12` (9,058/0) | library + raft-rs port + bridge 277, `raft` 138, Qdrant host 5; 0 errors |

The ordering principle from A5 (user, 2026-09-22) is recorded here because every later phase uses it:
**findings belong to the verifier; tests are only witnesses**. Deductive verification says "this site
needs precondition X, or it panics". As for whether ¬X is reachable, either the surrounding logic
proves X (not a bug) or it cannot (a candidate); turning a candidate into a confirmed
bug takes a witnessing execution, and only a hand-written test can supply one. So the order must be:
the verifier flags the site first, and the test is written afterwards. Relaxing a gate invariant we
added ourselves in order to "force" the verifier to flag a site (the self-removal probe) does not count:
reachability would still rest on judging the semantics outside the gate, which amounts to inventing a
later phase's conclusion ahead of time. That is why the unwrap in `maybe_commit` was left for A9.

## 2. The current scope and what it means

Inside the gate = leader election, replication and commit under raft-rs's default configuration, with
a single static configuration (the configuration-gate table is in `port-audit.md` §3.3; it loses a row
each time an item is opened, so it doubles as the progress bar for coverage). Features outside the gate
are not simply "not instrumented yet"; they come in three kinds:

1. The code is in the verified region, but the gate makes it a dead path (the branches for pre-vote,
   priority, forwarding, transfer, group commit): the verifier holds contradictory preconditions, so the
   obligations hold trivially. Opening the gate = lifting the precondition, and the refinement and panic
   obligations then appear automatically.
2. The whole function body is `external_body`, with only a contract (24 in raft.rs: snapshot 6,
   ReadIndex 1, confchange 3, group commit 3, transfer 1, batch 1, inflight tuning 3, and a number of
   constructors and wrappers; 6 in read_only.rs): the body has to be brought into the verified region,
   its exec obligations discharged from scratch, and then instrumented.
3. The whole module is not inside `verus!` (confchange/): that is A9's job.

Inside the gate is the trunk translated from etcd, the part of raft-rs least likely to contain a safety
bug (Specula found nothing here across hundreds of millions of states). The current conclusion, "the
Raft core of raft-rs refines Raft", is a correctness result, not a bug-finding result; the chances of
finding bugs lie outside the gate.

## 3. Remaining schedule

Ordering principles: first do what multiplies everything after it; first do what is cheap and
independent; anything that touches the foundations gets a phase of its own.

### A6: runnable host + final ledger (1–2 weeks)

| Item | Estimate | Notes |
|---|---|---|
| Runnable host (**✅ 2026-09-23**) | Half a day (actual) | `scripts/bench/raftrs/host{.rs,_common.rs,.sh}`: one process per node, TCP transport, hand-written encoding, persist before sending, comparison of the applied logs; `port-audit.md` §11 |
| diff-2 lint script (**✅ 2026-09-23**) | Half a day (actual) | `scripts/port_diff2_lint.py`, CI Lint job; the inventory found 7 rewrites missing their labels, which were then labeled, so the count is now 0; `port-audit.md` §7 |
| Final audit report + measured-burden ledger (**✅ 2026-09-23**) | Half a day (actual) | `port-audit.md` §10: line counts per layer, the inserted lines split three ways (records 219 / contracts 1,061 / proofs 1,298), mechanical ≈4,150 vs core ≈3,475, verification time, person-hours |
| ~~Upstream issues~~ | — | **Not filed** (user's ruling, 2026-09-22): findings are recorded only in our own `findings.md` and are not reported upstream |

### A7: cheap extensions outside the gate (3–4 weeks)

Each item touches only handler-local proofs and leaves the `c_bound` / `rank` foundations alone. The
work splits across four layers: the atomic spec, the coupling layer (`coupling.rs` + the ghost calls in
raft.rs), the method layer (`ghost_log.rs` / the composition theorem), and the safety proof.

| # | Item | Estimate | spec | Coupling layer | Method layer | Safety proof | Key points |
|---|---|---|---|---|---|---|---|
| 1 | **Relaxing the rule for gated-out messages** (a prerequisite shared by three items), **✅ 2026-09-22**: `wire_ok` now constrains only modeled types (`wire_msg_ok`), and `step` opens its Recv group by modeled type; the composition theorem needs no change (the network is built only from the log's Sends) | Half a day (actual) | Unchanged | Changed | Unchanged | Unchanged | `wire_ok` / E1 currently require every message in the queue to be of a modeled type; once the gate opens, the two pre-vote messages, the forwarded MsgPropose, MsgTransferLeader and MsgTimeoutNow will show up in the queue. Relax E1 to allow wire messages that are "zero-semantics messages" (k = 0 in BR1), and have the composition theorem's network view drop them |
| 2 | **pre-vote + priority**, **✅ 2026-09-22**: all three predicted flags appeared (ledger in `port-audit.md` §6.2); #511 → B25, higher-term commit-by-vote → B26 (the spec is not relaxed: relaxing it would break the argument for the H4 shortcut), the response to a lower-term leader → a view + a fourth guard on `LRejectAppendEntries` | 2 days (actual; originally estimated at 3–5 days) | **Changed**: two message types + three actions that do not change state (see the correction in `../spec/raft-spec.md` §1) | Changed | Changed: labels, E1, broadcast packets | Three branches added (only one more kind of packet) | The original judgment, "pure stutter", was wrong: a higher-term rejection makes the pre-candidate really step down (LStepDown is bound to the received packet), and raft-rs's `maybe_commit_by_vote` also consumes the commit position in pre-vote messages; both require the model to see these messages. α maps PreCandidate to Follower; priority only causes more vote rejections (B1). Expected verifier flags: #511 (at term 0, rejecting a low-priority PreVote ⇒ a response with term 0 ⇒ the `send()` assertion), the path that replies with AppendResponse to a lower-term leader under `(check_quorum ∨ pre_vote)` (the spec has no such send), and commit-by-vote on a higher-term PreVote (the `vote_term ≤ current_term` guard). All three are instances of "the verifier speaks first" |
| 3 | **group commit**, **✅ 2026-09-22**: proved (the tikv extension is proved safe; ledger in `port-audit.md` §6.3); B27 = the API contract `group_id > 0` | Half a day (actual; originally estimated at 2–3 days) | Unchanged | Changed: one lemma (as expected) | — | Unchanged | The `use_group_commit` branch of `maximal_committed_index` takes `min(m.index, quorum_index)`, which is no larger than the quorum position, so it should still satisfy the guard of LAdvanceCommitIndex; add one lemma next to A3's quorum-witness lemma. It is tikv-specific and decides the commit position, which makes it the best target for prove-or-find: a proof means "the tikv extension is proved safe", a failed proof means a candidate bug |
| 4 | **Forwarding / leader transfer / check_quorum**, **✅ 2026-09-22**: `LAbdicate` added to the spec and the safety proof (invariants.rs goes through automatically, branch by branch), two boundary conditions B28 / B29; ledger in `port-audit.md` §6.4 | 1 day (actual; originally estimated at 3–5 days) | **check_quorum needs one more action** | Changed | — | **One branch added** | Forwarding = a follower stutter + the leader's LClientRequest; transfer = a stutter when the leader sends TimeoutNow, after which the target node immediately does LTimeout (`CAMPAIGN_TRANSFER`). The check_quorum step-down is a leader turning follower **in the same term**, which the spec lacks (`LLoseElection` requires a Candidate, `LStepDown` requires a higher term), so `LAbdicate` must be added and this branch covered in the safety proof (no second leader can be elected in the same term, so the invariants are unaffected). The clock semantics of check_quorum itself is not proved |
| 5 | **batching**, **✅ 2026-09-22**: BR1 + BR2 done (`max_size_per_msg` brought inside the gate; zero changes to the spec / method layer / safety proof); BR3 not done, `batch_append` stays outside the gate (B30: `try_batching` produces packet shapes the spec does not have; harmless upstream, witness recorded); ledger in `port-audit.md` §6.5 | 1 day (actual; originally estimated at 1–2 weeks) | Unchanged | Changed | Changed a lot | Unchanged | The biggest gap between the gate and real deployments (tikv uses 1MB). Rules below |

**The three method-level rules for batching (BR1–BR3, set 2026-09-08).** The spec stays single-entry
(as raft.tla does); a wire message carrying k entries is the same atomic action executed k times in a
row:

- **BR1 bundle view**: one wire message ↔ k semantic messages (`msg_view` goes from a function to a
  relation; k = 0 is also allowed, i.e. gated-out messages). E1 generalizes to "one wire message
  corresponds to a bundle of semantic Sends"; on the sending side, `append_send_ok` changes from "at
  most one entry" to "a contiguous run starting at prev+1", and `ghost_emit` records k segments for one
  message.
- **BR2 ghost decomposition**: one exec write ↔ k spec actions. The follower's `maybe_append` writes
  only twice (one `truncate_and_append`, one `commit_to`), while the ghost log pushes k groups
  `(Recv_i, Set(RaftLog, first i entries), Set(CommitIndex, min(lc, prev+i)), Send(resp_i), Close_i)`;
  the intermediate views are pure ghost, and `coupled` is required only at the exit; the first k−1
  responses have 0 wire copies; when prev does not match, the first Recv closes `LRejectAppendEntries`
  and the rest are rolled back. Soundness: the trace consists of Closes that are each verified, so it
  is a spec execution; the exec state is required to equal the replay only at the exit.
  `lemma_follower_append_action` becomes an induction on k.
- **BR3 modify-is-resend**: `try_batching` rewrites a `MsgAppend` in the queue whose Send has already
  been recorded. At the moment of merging, a fresh bundle of Sends is recorded from the current state
  (each of them is then a legal `LSendAppendEntries`); the old Sends stay in the log with 0 copies;
  `wire_ok` becomes "every component of every wire message in the queue has a Send in the log".

None of the three triggers a swap. The criterion is not the order of the writes but **whether there is
an observable point in between**: interleaved writes on their own can all be pushed to the exit and
reconciled there (BR2); only when a message send sits in the middle of interleaved writes, pinning the
position of the Send so that ghost entries would have to move, are a swap and a mover argument needed.
raft-rs sends its response only once, at the end of the segment, so none is needed; when doing BR2,
first confirm that `try_batching` does not break this (this is exactly why BR3 re-records rather than
moves). Expected cost: the coupling layer + turning two lemmas into inductions, with zero changes to
the raft-rs code; B6 / B15 in `step_pre` are relaxed accordingly to "a contiguous run".

### A8: ReadIndex (1–2 weeks), ✅ 2026-09-23, the strong tier

What was done: the spec gains `LReadRequest` / `LSendReadProbe` / `LReadAck` / `LReadRecvAck` and
`ReadProbe` / `ReadAck` / `ReadIndexResp` (end of `spec/raft-spec.md` §1, and §4), LNextAtomic 22 → 26;
the distributed model gains three ghost histories (`read_snaps` / `read_blocker` / `ready_reads`), and
`ReadsLinearizable` is proved: every read index the leader hands out is no smaller than the length
committed across the cluster when the request arrived ("wait until applied catches up with commit,
then read" remains the host's obligation; the spec does not model applied). The port: the six methods
of `read_only.rs` enter the verified region (`VecDeque` uses the vstd specs, and `HashMap<Vec<u8>, _>`
relies on a T7 axiom that "`Vec<u8>` obeys vstd's key model"); the context on heartbeats/responses is
read as component 1 under BR1's bundle view; the `ReadOnly` queue is coupled to `pending_reads` through
view V4, and the contexts already answered are the ghost shadow `served_g`; the spec of `has_quorum`
becomes an iff (the quorum-counting loop becomes a snapshot loop); `MsgReadIndex` / `MsgReadIndexResp`
are no longer gated out. Boundary conditions: B31 (a context is used once per term, caller
precondition), B32 (the context is non-empty), B33 (LeaseBased is out of scope). The differential test
gains cfg 4 (random `read_index`, with read_states printed in Ready). Ledger in `port-audit.md` §6.6.

Not done: lease read (clocks); the read-queue cleanup in `apply_conf_change` goes with A9.

### A9: membership change + learners (3–5 weeks)

The most expensive and the riskiest phase: `servers` goes from a constant to state, the quorum guards
become joint, and `c_bound` is rewritten; **A4's `rank` index space assumes a static voter set and must
be redesigned as a dynamic subset of a static universe** (`servers == range(0,N)` in
`WellFormedRaftDistributed` has to change); the spec can be taken from upstream tla-rs, and the safety
proof has to be extended to dynamic configurations; the two confchange/ modules enter `verus!`.
Learners are bundled in here (a learner is a step of membership change anyway), and the gate's
`progress.dom() == voters` is relaxed to `voters ⊆ progress.dom()`. The `get_mut(self_id).unwrap()` in
`maybe_commit` (which forms a chain with Specula #3) is to be flagged here by the verifier under the real
semantics, as this phase's first output. (Flagged on 2026-09-27, in the third cut of A9-1: once the gate
admitted a node's own removal, that `unwrap()` and the one in `on_persist_entries` failed their
preconditions; Findings 5 and 6, both witnessed; the leader's own removal is the host contract B35.
The learner relaxation of the gate is still to come with A9-2.)

**Review of the upstream membership-change spec (2026-09-23)**: upstream tla-rs (2b35fd8b, PR #2) has a
joint-consensus spec (`protocol/Raft/membership.rs`, 367 lines, + `LAppendConfigurationEntry` /
`*WithMembership` in `raft.rs`) and a proof (`refinement_proof/reconfiguration.rs`, 4,351 lines, + 9k
lines added to `invariants.rs`). The proof is closed: there is no `assume` / `admit` / `external_body`
under `protocol/Raft/`; of the 103 lemmas (4,639 lines) reachable from the top-level induction lemma,
none puts the two explicit assumptions (`CertifiedBoundaryTransfersToVotedLeader`,
`LegacyCertificatesAreFixedMajorityCommitted`) in its requires (the 19 lemmas that carry them sit on
the retired static-majority chain, which the top level does not call); with the pinned Verus 0.2026.08.02
and `--rlimit 220`, every module passes (343 items, of which invariants 215 and reconfiguration 92). The
theorem is still "the committed log prefix is monotone", with a fixed universe `0..N` and members as a
dynamic subset, which matches A4's `rank` index space: **the foundation of the composition theorem does
not have to be torn down**. But it cannot be plugged in directly: it belongs to the lineage from before
the A0.5 hardening (no truncation, no heartbeat / vote rejection / commit by vote / pre-vote /
ReadIndex), and 12 lemmas on the main chain depend on `LogAppendOnly`. Its semantics differs from
raft-rs in four places: no single-node direct change (`Changer::simple`, Stable→Stable'), no learners,
no `auto_leave`, and the election quorum uses the latest configuration in the log whereas raft-rs uses
the applied configuration (the commit side agrees: a configuration entry is itself committed under the
old configuration, and commit stops at the configuration entry). A9's approach: carry over its phase
framework, its quorum predicates, its guards for one change at a time / commit stopping at the
configuration entry, and the idea of three ghost certificates; re-prove them in our truncating log
model; then add raft-rs's four semantic differences.

**A9 split into two steps (decided 2026-09-23)**: A9-1, single-node direct change (`Changer::simple`,
raft-rs's default path, where the candidate bugs are); A9-2, joint consensus (enter / leave /
`auto_leave`, with the upstream proof as a template). The two steps share a foundation: configuration
as state that takes effect when applied, a dynamic subset of the universe, one change at a time via
`pending_conf_index`, and one commit certificate per index. During A9-1, joint changes are handled by
the configuration gate (a change is inside the gate only when `enter_joint()` is None). The design is in
`spec/raft-spec.md` §7.

Placing it after A8 was a deliberate trade-off: it changes the foundations, so doing it early would let
the later proofs be done right the first time; but it is also the largest uncertainty, so the
independent items go in first, and even if it overruns, the earlier results are unaffected.

**Before A9-2: simplify the spec, keeping it abstract and in a shape that can be model checked
(decided 2026-09-24; scheduled after A9-1 and before the two items below).**

Scope correction (2026-09-24, user): **model checking is not actually run**, and no TLA+ generation /
CI pipeline is built; the spec is only simplified and kept abstract, and human review judges whether
each action is written in a shape a model checker can handle (finite, local guards and data that do not
depend on implementation details). Step 2 of the approach below is to be read in this light.

- Principle (a methodological requirement): the spec describes the protocol and does not cater to any
  one implementation. The details of how raft-rs is written stay on the code side and are absorbed by
  means of views, ghost state, "nothing happened" and one-to-many decomposition; raft-rs behavior that
  the spec must allow is covered by more general actions, not by a separate action for each
  implementation detail. It must be possible to hand the whole spec to a model checker and check the
  safety properties at small scale.
- Current state: the spec has 28 actions (raft.tla has about ten), and many of them correspond directly
  to how raft-rs happens to be written (the stale-log shortcut, advancing commit by vote, heartbeat as
  an action of its own, a read-request queue copied from `read_only.rs`, and so on). 13 of them are
  marked "refinement target only, not transpiled", so the existing model-checking pipeline does not
  cover them; `src/tla+/Raft/Raft.tla` was generated long ago and has only 9 actions.
- Approach:
  1. Classify each action: delete it (hand it to the code side), merge it into a general action, or
     keep it. The starting point is the items already known to be unnecessary: the term condition of
     B26; the three pre-vote actions (only their consequences are needed: stepping down on seeing a
     rejection with a higher term, and advancing commit from a rejection); the fine-grained modeling
     of read requests (the queue, the set of responders, the set of answered contexts); `LoadConfig`
     (the initial configuration can go straight into the initial state); "a leader that removes itself
     is still leader" (the port already blocks this with B35); `LoseElection` and `LAbdicate` (a
     candidate falling back to follower in the same term and a leader stepping down in the same term
     can be merged into one general "any node may turn back into a follower at any time without
     changing its term", since giving up leadership or candidacy is always safe). An example of
     merging: the several dedicated actions that advance commit (heartbeat, append entries, vote
     messages, read-request responses) merge into one "if there is evidence that a position is
     committed and your own log matches there, you may advance".
  2. ~~Make the whole spec model-checkable: bring every action into TLA+ generation, run the safety
     properties on a small configuration, wire it into CI~~. Changed to human review: check that each
     action's state, messages and guards can be unfolded under a small finite configuration and contain
     no data structure that makes sense only for one implementation.
  3. Keep the refinement passing: the correspondence on the code side (the coupling) and the safety
     proof are adjusted to follow; this is where most of the work lies.
- The first concrete design: minimal support for pre-vote (decided 2026-09-24). Pre-vote itself does
  not change any state the spec cares about (becoming a pre-candidate, sending requests, granting, and
  ignoring requests within the lease are all "nothing happened"; starting an election after a majority
  of grants is the existing `Timeout`; stepping down when a rejection carries a higher term is the
  existing `StepDown`). Only one thing cannot be avoided: on rejecting, a node advances its own commit
  using the commit position in the request. In original Raft, commit information comes only from the
  leader's append-entries messages, so the spec has no action that explains this, and a view does not
  help either (reading it as a real vote request would break the invariant "the sender has already
  bumped its term and voted for itself"). The fix is a general mechanism unrelated to pre-vote:
  1. a new message `CommitInfo { term, commit, commit_term }` (the sender's current term, the committed
     position it knows of, and the term of that entry);
  2. a new action `LShareCommit`: any node may send out its own `CommitInfo` at any time, with no state
     change;
  3. `LCommitByVote` is replaced by the general `LLearnCommit`: on receiving a `CommitInfo`, a node may
     advance its commit if the term of entry `commit` in its own log matches; drop the term condition
     (i.e. B26); keep "not a leader" (a raft-rs leader never takes this path);
  4. `StepDown` honors the term in a `CommitInfo`;
  5. delete the three actions `PreVote` / `GrantPreVote` / `RejectPreVote` and the two pre-vote
     messages, and also delete the `commit` / `commit_term` fields from real vote requests / responses
     (back to the shape of original Raft).
  Net change: 4 actions (the three pre-vote actions and `LCommitByVote`), 2 message types and 2 sets of
  fields removed; 2 actions (`LShareCommit`, and `LLearnCommit` replacing `LCommitByVote`) and 1 message
  type added: net −2 actions, as in the ledger below and `../spec/raft-spec.md` §1.
  Views on the code side: pre-vote request ↦ `CommitInfo` (term = message term − 1, since raft-rs
  always sends a pre-vote with "its own term + 1"); pre-vote rejection ↦ `CommitInfo` (the rejecter's
  term); pre-vote grant ↦ not modeled (raft-rs carries no commit when granting, which turns B24 into a
  view convention); real vote requests / responses and read-request responses ↦ the original message +
  one `CommitInfo` (one-to-many, the same device as a message carrying several log entries).
  On the proof side: a new invariant "every `CommitInfo` in the network is true" (generalized from the
  existing one that constrains the commit information in vote messages); with the term condition
  dropped, relax `ServerCommitPrefix` / `ResponsesAgree` as planned for B26 and add the quorum argument
  for a stale leader (the most laborious part); delete the proof branches for the pre-vote actions.
  Result: the two gate conditions B24 and B26 retire. Model checking would have to bound the number of
  `LShareCommit` steps, since it adds nondeterminism.
- Relation to the next two items: B26 is resolved together with the pre-vote change above, leaving only
  confirmation and cleanup for the next item; the new joint-consensus actions are written to this
  standard from the start.
- **Second item: read requests (done 2026-09-25).** Enqueueing, counting and answering are split into
  three actions, and answering is one general rule (`LReadAnswer`: once the acks of a pending read form
  a quorum of the current configuration, answer up to that read); raft-rs's three shortcuts are all
  this rule applied right after the preceding step. The part of B35 "the leader has pending reads at
  apply time" is thereby brought inside the gate (verified in `settle_reads`). The three pieces of data
  (the queue, the ack sets, the set of answered contexts) were judged necessary and kept (the reasons
  are at the end of the A8 paragraph in `../spec/raft-spec.md`). Ledger in `port-audit.md` §6.11.
  Action count +1 (26 → 27): the item adds one action (`LReadAnswer`) and removes the special cases
  inside the read actions (the three shortcuts that `LReadRequest` / `LReadRecvAck` used to carry as
  cases of their own), so what it makes smaller is the actions, not their number.
- **Ledger (2026-09-25)**: with both items done, LNextAtomic has 27 branches (including A9's three
  membership-change actions; the branch counts written in various places earlier left them out, and
  `raft-spec.md` has been corrected). The pre-vote item is net −2, the read item net +1.
- **Plan for further reducing the action count (decided 2026-09-25, in three tiers by how worthwhile
  each is)**:
  1. The two items already scheduled, net −2 (27 → 25): merge `LoseElection` + `LAbdicate` into "any
     node may fall back to follower at any time without changing its term" (giving up candidacy or
     leadership is always safe), **✅ done 2026-09-25** (`LStepAside`, no guard, 27 → 26; on the proof
     side the two arms already had the same shape); fold `LoadConfig` into the initial state,
     **decided against on 2026-09-25**. The reason: the replay base of the ghost log, `init_state()`,
     takes no constants, and `replay(log)` starts from a fixed empty state; the initial configuration
     is the node constant `c.init_config`, which the replay base cannot see, so the configuration can
     only be loaded by the first segment of the log, which is exactly why `LoadConfig` exists. Folding
     it into `LInit` would mean either making `init_state` / `replay` take `c` (`replay(` occurs 286
     times across protocol / port / the original implementation, `seg_state` 51 times) or rewriting the
     base case of the composition theorem (stating "the first segment of every node's log is
     LoadConfig" as a schedule precondition and taking the initial distributed state to be the state
     after that segment). Either route changes infrastructure to shave 1 off the count; and `LoadConfig`
     itself does not cater to raft-rs (every implementation has to load an initial configuration;
     raft.tla simply treats the configuration as a constant), nor does it get in the way of model
     checking (no guard, and it runs only once, at the very start).
  2. Read probes ride on heartbeats, net −2 actions and −2 message types: `ReadProbe` / `ReadAck` become
     an optional ctx field on AppendEntries / AppendResponse, and `LSendReadProbe` / `LReadAck`
     disappear with them. This is the shape raft-rs already has on the wire (the context field of a
     heartbeat), and the port's view already reads each heartbeat as two components.
     The cost is moderately high: the reasoning about echo packets in the read-safety proof (`ReadAcksOk`,
     `ReadsBlocked`) has to move onto AppendResponse with ctx, estimated at one to two weeks. This is
     the only tier that really makes the spec smaller. **✅ Done 2026-09-25**: 26 → 24 branches,
     message types 8 → 6 (the 25 → 23 written earlier assumed LoadConfig would also be folded in;
     "9 → 7" was a miscount, there were 8 types all along). The port changes only in its ghost parts;
     on the proof side one fact became weaker: a heartbeat can raise a follower's term, so all that is
     known about an echo's term is that it is no lower than the follower's original term; `ack_ok` is
     monotone in the term, so the argument goes through as before. Ledger in `port-audit.md` §6.12.
  3. Merge "the several outcomes of the same message" into one action, net −5 (24 → 19):
     `LGrantVote` + `LRejectVote`; `LHandleAppendResponse` + `LHandleAppendReject`;
     `LFollowerAppendEntries` + `LFollowerHeartbeat` + `LRejectAppendEntries` +
     `LFollowerStaleAppend`. This is how raft.tla
     writes it (several outcomes inside one HandleAppendEntriesRequest); they were split originally so
     that one ghost-log segment closes one action and the parameters are easy to bind. This tier is
     cosmetic: internally the same cases remain and the model-checking state space is unchanged; the
     benefit is matching raft.tla. It waits until the B26 question is settled: merging the
     AppendEntries handling is the natural moment to decide whether the stale-append branch (the root
     of B26) stays.
  - Further down the list: merge `LClientRequest` + `LProposeConfChange` into "the leader appends an
    entry" (−1), after A9-2 (the guard for appending a conf entry will still change). Left alone:
    `LShareCommit` / `LLearnCommit`, the three read actions (just split), `LTimeout` / `LBecomeLeader`
    / `LReceiveVoteGranted` (raft.tla has these three too), `LAdvanceCommitIndex`.
  - Taken all the way this is 27 → 19, or 18 with the "further down" item above (LoadConfig is not
    done, so 1 more than the original plan); raft.tla has about 10, and the remaining gap consists of
    things raft.tla does not have: ReadIndex, membership change, `ShareCommit` / `LearnCommit`,
    `LoadConfig`.
- Estimate: one to two weeks; the uncertainty is in step 3.
- **Progress (2026-09-24)**: steps 1, 2, 4 and 5 are done, step 3 half done (`LCommitByVote` replaced
  by `LLearnCommit`, with the term condition **kept**). The implementation departs from the design in
  two places: (a) the read-request response `ReadIndexResp` is not split into "the original message +
  `CommitInfo`" but still triggers `LLearnCommit` directly, because the leader sends several responses
  in a row within one `LReadRecvAck` segment, and `wire_ok` must hold midway through an action as well,
  so there is nowhere to record the second component; (b) B24 did not retire: leaving the grant
  response unmodeled (a zero-component message) rests precisely on the premise that "it carries no
  commit position", so this condition changes from a "boundary condition" into "the premise of a view
  convention" and remains in `step_pre`. B26 narrows by one notch (a pre-vote request is read as
  `CommitInfo{term − 1}`, so only terms higher by 2 or more are blocked). On the proof side,
  `VoteCommitInfoOk` → `CommitInfoOk`, the pre-vote branches are deleted, and three rlimit cliffs (all
  in unchanged lemmas, caused by the change in the shape of `StepKind`) are handled by splitting or by
  raising the limit. Ledger in `port-audit.md` §6.10, `coupling.md` §2.1 / §3 / §4 / §5, and the end of
  `../spec/raft-spec.md` §1.
- **Why dropping the term condition was not done at the same time**: before starting, the proof was
  worked through again, and it runs deeper than first estimated. Once a follower has learned a commit
  from a higher term, its H4-shortcut response to a stale leader is false (the stale leader's log does
  not have that entry there), and besides `ResponsesAgree`, `VotesAgree` / `AllVotesAgree` must also be
  relaxed (the votes this node casts afterwards carry this stretch of log). The argument that "a stale
  leader cannot gather a quorum" rests on temporal order: the false response necessarily happens
  **after** a leader was elected in the term that committed the entry, so the false responder is not
  in that election's quorum. But the existing commit-transfer induction recurses on term size
  (`decreases u` in `lemma_commit_transfer`), and an intermediate term can have its leader elected
  later (delayed election), so the induction hypothesis does not hold for it; the induction has to be
  on election order instead, which means adding a ghost history such as "election order" to ds. In
  addition, A9's `TermConfigOk` relies on "the configuration a candidate has applied was committed by
  an earlier term", which also rests on the term bound in `ServerCommitPrefix`. Changing all three
  together is estimated at two to three weeks, with the risk in Verus resources. **Decided 2026-09-25:
  deferred, not scheduled**; B26 stays as a gate condition (already narrowed to "the pre-vote request's
  term is 2 or more above this node's"), and the other spec-simplification items proceed as planned.

**Removing gate condition B26 (decided 2026-09-24; changed on 2026-09-25 to deferred and unscheduled, for the reasons given in "Why dropping the term condition was not done at the same time" under the pre-vote item above; the original analysis and the wrap-up checklist are kept here).**

- Problem: the spec's "advance commit by vote" (`LCommitByVote`) requires the message's term to be no
  higher than the node's own. This condition was originally written only for real votes (the term has
  already been raised before the message is handled, so it holds automatically); once pre-vote was
  added (A7) it came into play for the first time, and when raft-rs rejects a pre-vote it advances its
  own commit using a commit position from a higher term. The current handling drops such pre-votes at
  the entrance (B26, `valid_incoming`), which makes the port reject messages the original would handle
  normally, and it drops more than necessary (pre-votes that would be granted are dropped too).
- Assessment: advancing commit is correct in itself (both the position and the term are checked). The
  conflict is that the follower's "stale-log shortcut" (when the position the leader sends is below the
  follower's commit, reply that it has replicated up to commit without looking at the log) assumes
  "any leader that sends me a message has my committed log". Pre-vote breaks this assumption for a stale
  leader, which then receives a false replication response. Hand analysis: the stale leader cannot
  gather a quorum (old and new quorums intersect), so safety is unaffected; its replication to that
  follower stalls until it steps down, which does not affect the cluster. Conclusion: the spec is
  stricter than it needs to be; this is not a defect in raft-rs.
- Approach:
  1. Remove `vote_term <= current_term` from `LCommitByVote` in the spec.
  2. First run a small-scale model check (3–5 nodes, a few terms) to confirm that no safety
     counterexample can be found after the removal; if one is found, stop, upgrade the 4th finding to a
     real problem, and write a witness test.
  3. Change the safety proof: replace the auxiliary property `ResponsesAgree` (replication responses
     agree with the leader's log) with a weaker one: a response either agrees with the leader's log, or
     was sent only to a stale leader whose term is below the term that committed that stretch of log;
     relax "the term that committed this stretch of log is no greater than one's own term" in
     `ServerCommitPrefix` along with it; then prove that a stale leader, even counting the false
     responses, cannot gather a quorum for a conflicting commit (the argument that old and new quorums
     intersect).
  4. The port: delete the corresponding requires on `maybe_commit_by_vote` and the check in
     `valid_incoming`; B26 retires, and the pre-vote path becomes identical to the original.
  5. findings.md: move the 4th finding to the "flagged by the verifier but not a defect" table, stating
     that the cause was an overly strict spec and that it went away once the proof was completed.
- Estimate: two or three days; the risk is in Verus resource limits (the same stretch of code as the A9
  safety proof).

**Before A9-2: bring in `skip_bcast_commit` and two flow-control interfaces (decided 2026-09-24). ✅ Done 2026-09-24; ledger in `port-audit.md` §6.9.**

All three are performance / resource-management features that do not change protocol state, and none
is expected to require a spec change.

- `skip_bcast_commit` (after commit advances, do not broadcast specially; let the next log send or
  heartbeat carry it): sends in the spec are "allowed", not "required", so skipping a round needs no new
  action. The work is to remove `!skip_bcast_commit` from the gate, let it through the configuration
  gate, and check whether any proof relies on "commit advancing is always followed by a broadcast"; if
  one does, change only the proof.
- `adjust_max_inflight_msgs` (adjusts the in-flight message limit of one follower individually; 0 means
  pause) and `maybe_free_inflight_buffers` (frees the memory of the in-flight message buffers):
  currently `[A2 R1]` external_body, just a thin wrapper, while the underlying `Inflights::set_cap` /
  `maybe_free_buffer` are already verified. Approach: change `iter_mut` into fetching the keys and then
  calling `get_mut` (T3, as elsewhere); prove that only the buffers change and the replication progress
  does not, so the ghost state and the invariants are preserved; add the precondition
  `cap <= usize::MAX / 2` to `adjust_max_inflight_msgs` (the underlying `set_cap` already requires it).
- Updates on completion: `coupling.md` §7.3 / §7.5 / §7.6, the configuration-gate table in
  `port-audit.md` §3.3, and a differential-test configuration with `skip_bcast_commit` turned on.
- Estimate: under half a day.

### A10: snapshot / compaction + request_snapshot (2–3 weeks)

Original plan (2026-09-07): the spec gains a truncation action and InstallSnapshot; α already reserves an
offset shape (`base_index + entries`, which degenerates to base ≡ 0 without compaction, leaving the
existing accounting untouched); PortStorage must be able to compact; the safety proof adds "snapshot =
committed prefix". Depends on A9: a snapshot carries a ConfState, and `restore` must apply the
configuration.

**Switched to an approach with minimal spec changes (decided 2026-09-24, following the principle "keep
the spec abstract").** The log in the spec stays one complete sequence; no "snapshot + remainder"
representation is introduced.

- What can be absorbed without changing the spec:
  - the host compacts the log: the port adds a ghost field that stores the discarded entries, view =
    ghost prefix + remaining entries, and nothing happens in the spec;
  - a follower requests a snapshot, or the leader receives the result of sending a snapshot: these
    affect only replication progress, and `next_index` is already a ghost shadow;
  - the snapshot is not ready (`SnapshotTemporarilyUnavailable`): nothing is sent for now, so nothing
    happens;
  - a follower receives a snapshot and the term of its own entry n matches (the branch of raft-rs
    `restore` that only advances commit): this is just `LLearnCommit` (see the spec-simplification item
    before A9-2).
- Only one thing cannot be avoided: when the follower's log does not match, the whole log is replaced
  by the snapshot (the follower gets "the first n committed entries", entries it never had). The
  minimal spec change:
  1. one message type `Snapshot { term, index, snap_term, prefix }`, where `prefix` is the full content
     of the first `index` entries (spec messages are abstract and can carry a whole stretch of log);
  2. a send action: the leader packs its first `index` committed entries into a `Snapshot` and sends
     it, with no state change;
  3. a receive action: when the log does not match, the log becomes `prefix`, commit is set to `index`,
     and the membership configuration is recomputed from the configuration entries in `prefix`
     (depends on A9); when it matches, take `LLearnCommit`.
  The safety proof gains the invariant "the `prefix` of every `Snapshot` in the network is a prefix of
  the committed log"; the rest of the argument carries over largely unchanged.
- The hard part is at the level of the composition theorem: a real snapshot message has no `prefix`,
  and the receiver's view cannot compute it (the sender's can, since its ghost prefix has it). The
  intended solution is prophecy: each node's proof takes a ghost parameter `cp` ("the final committed
  log of this run"), and the receiver defines the view of a snapshot message as
  `Snapshot { .., prefix: the first index entries of cp }`; the node proof holds for every `cp`, and at
  composition time `cp` is instantiated to the actual committed log, which is then proved to agree with
  the sender's ghost prefix (a snapshot is a committed prefix, and the committed log only grows and
  never changes). This is an extension of the method framework (a node proof may take a ghost
  parameter that is fixed only at composition time), not a spec change; it is also the first real use
  in this project of prophecy as described in `method/failure-patterns.md`. The details have not been fully
  worked out, and the risk lies in how much the composition theorem has to change; the first thing to
  do when A10 starts is to settle the design of this layer. **Settled 2026-09-28: no prophecy variable
  and no change to the theorem. The prefix is a ghost argument of the receiving `step`, constrained by
  the wire message, and the composition instantiates it with the sender's payload, which is what
  `causal` already states (`spec/raft-spec.md` §9.4, `composition.md` §5).**
- Compared with the original plan: the spec change shrinks from "the log representation changes, and
  every action and proof that reads the log changes" to "one message type, two actions"; model checking
  still works on the "complete log" abstraction; the offset shape reserved in α remains useful (the
  port's log view has to handle the ghost prefix).
- Do in the same phase: asynchronous log fetching (`LogTemporarilyUnavailable` / `on_entries_fetched`),
  which, like compaction, changes the storage contract; doing them together means changing the contract
  only once and going through the affected proofs only once (suggested 2026-09-24). **Not done: A10-2
  (2026-09-28) left it out; the storage contract as rebuilt for compaction makes it a local change, and it is
  not scheduled.**
- **As built (A10-2, 2026-09-28; `spec/raft-spec.md` §9.5, `port-audit.md` §6.16):** the prefix rides on the
  snapshot as a ghost field rather than as an argument of `step`; the storage keeps a ghost history of every
  entry (`compact` keeps it, `apply_snapshot` resets it); `restore` closes the three outcomes itself with the
  reply recorded; the gate lost `uncompacted` and gained the host's hard-state contract (B42), the pending
  snapshot's admissibility (B40) and the snapshot records at `advance` (B43); `hup`'s scan produced
  Finding 8 (B39). `request_snapshot` stays outside (its progress state is not modeled and its replacement
  of a matching log is not in the spec).

### A11: crash-restart, the persistence boundary (4–6 weeks; planned 2026-09-28)

The last gap raft.tla's main line has and we do not (`../spec/raft-spec.md` §6). A10 laid the ground:
the storage's ghost entry history and `spec_snapshot_index` make a compacted, snapshot-reset store a
legal starting point of a `RaftLog` (`RaftLog::new` already asks that the store start right after its
snapshot), B42 pins the persisted hard state to what the node handed out, and B44 keeps applied at or
below persisted.

**Design principle (settled 2026-09-28).** Persistence is not an action of the spec, and restart is
not a new one either. raft.tla treats `currentTerm`, `votedFor` and `log` as durable the moment they
are written and lets `Restart` clear the volatile rest; we do the same, and raft-rs's restart (term,
vote, log, commit and the applied configuration back from storage; role Follower; votes, the match and
next tables and the reads gone) is field for field a `LStepAside`, which has been guard-free since
2026-09-25 (one state change, several reasons: a lost election, an abdication, now a crash; the match
and next tables it keeps are reset by `LBecomeLeader` before anyone reads them). We keep the commit
index (raft-rs restarts from `hard_state.commit`), a stronger choice than raft.tla's reset to 0, which
leaves the commit-monotonicity lemmas untouched. `LNextAtomic` and the safety proof do not change.

What *does* model the crash is where the node continues from, and that lives outside the spec:

- **Ghost log: a durable watermark.** A step records its segment as today; the host's `advance` /
  `on_persist_ready` moves the watermark up to it. The emission rule E1 gains one clause: a message
  put on the wire copies a `Send` below the watermark (raft-rs's "persist the Ready, then send its
  messages", made a contract). A crash truncates the ghost log to the watermark; nothing above it had
  an external effect (its messages were never emitted, and a `Recv` consumes nothing from the spec's
  network), so the truncated log is a certificate of its own. The next incarnation appends a
  `StepAside`-labelled segment and continues. A `Restart` label as a synonym of `StepAside`
  (`label_compatible`, as B18 does for `BecomeLeader`) keeps the certificate readable; the name
  `LStepAside` stays (it names the state change, which is exact for a restart).
- **Composition theorem: incarnations.** A node's behaviour is the splice of its incarnations' ghost
  logs, each truncated to its watermark at the crash and the next starting with a step-aside of the
  previous one's end state. The new incarnation's constructor takes that end state as a ghost
  argument, constrained by what the store says (hard state, entries, the snapshot's ConfState) and
  instantiated at composition with the actual one, exactly as the snapshot prefix is (§9.4 of the
  spec document).
- **Port.** `RawNode` carries the watermark; `ready()` hands out only messages below it; a
  `new_from_store` constructor (today `new_gated` refuses a non-empty store) verifies raft-rs's
  `Raft::new` path from a persisted store: `load_state`, `commit_apply(applied)`, the configuration
  from the ConfState (B41's contract, reused); the host's obligations become "persist the Ready in
  order, then send" (B23 and B42 already say most of it). Differential-test cfg 10: kill a node at a
  random point and rebuild it from its `MemStorage`.
- **Edges to watch.** The read states and committed entries a Ready hands to the application leave
  before the Ready is persisted, but they rest on a quorum-durable commit, so a crash cannot retract
  them; B44 (`max_apply_unpersisted_log_limit == 0`) must stay, or the state machine may have applied
  entries the truncation forgets. Once restart is in, B44 is the natural next probe: the roadmap has
  always said that only a model with restarts can expose apply-unpersisted.

Order: the ghost-log watermark and E1 first (coupling.rs), then the composition theorem, then the port,
then the docs (`spec/raft-spec.md` §1's Restart row becomes `LStepAside`, §6's gap closes).

**As built (2026-09-28; `port-audit.md` §6.17, `coupling.md` B45–B47, `composition.md` §6).** The watermark
became a chain of certificates inside `Raft::inv` rather than a field `RawNode` keeps: `Raft::durable` (the
certificate of the last Ready the host reported persisted) and `Raft::pending` (the certificates of the
Readies handed out since), each a closed certificate with its replayed state and hard state, each a prefix
of the next, the log above the last (`certs.rs`, opaque, one broadcast lemma for a push). Putting the chain
in `Raft::inv` is what lets every mutator keep it without a word: a chain kept by `RawNode` would have
needed every `Raft` entry point to promise the frontier unchanged. `ready()` pushes a certificate and ensures
every message it hands out has its `Send`s in it (B45); `on_persist_ready` pops by Ready number (no lockstep
invariant with the exec records is needed). `new_from_store` is the restart constructor: `prev` (the
previous incarnation's persisted certificate, a ghost argument as the snapshot prefix is) followed by one
step-aside segment, the store checked in exec (B46) and the configuration's consistency the host's (B47).
The composition theorem did not change: a node's log across incarnations is the spliced certificate, and
`causal` holds because every emitted message's `Send` lies in a persisted certificate (`composition.md` §6).
Upstream's leader-side early send stays outside (B45). Two hours from plan to green, because A10 had already
made a compacted, snapshot-reset store a legal starting point.

### A11-2: the restart path's body (about a day; planned 2026-09-28)

A11 verified the restart constructor *around* `Raft::new`, whose body has been trusted since A2 (`load_state`,
`confchange::restore`, `commit_apply(applied)` with the range check skipped, `become_follower`). So no abort
on the restart path has been examined by the verifier, which is why A11 produced no finding. This phase
shrinks the trusted part to the struct literal, so that every abort between a store and a running node
must be proved unreachable.

The obstacle is that the marked mutators the body calls require `inv`, and a node under construction is not
coupled to a ghost log yet. The pieces, each a `[port, T3]` rewrite where the call changes shape:

1. `confchange::restore`: verify its body (a loop over the `ConfState`'s entries through `simple_gated` /
   `enter_joint_gated`), dropping `restore_gated`'s trusted contract; add an exec `cs_shape_check` so a
   malformed `ConfState` is an `Err`, not a ghost premise.
2. `to_conf_state`: a contract (the output's views are the tracker's configuration), so the
   `fatal!("invalid restore")` after `post_conf_change` is provably unreachable.
3. `post_conf_change` at construction runs only its first two statements (the `ConfState`, `promotable`; a
   follower returns): a follower-prefix variant with a `wf`-level precondition.
4. `commit_apply_internal(applied, skip)` at construction is `applied_to_unchecked(applied)` (the
   automatic-leave branch is dead for a follower): call that.
5. The closing `become_follower(term, INVALID_ID)` is a `reset` at the node's own term on a fresh node: timers,
   `leader_id`, `pending_conf_index`, every progress's `next` at `last + 1`, the node's own `matched` at
   `persisted`; a `reset_at_start` with a `wf`-level precondition (`become_follower`'s contract already says
   the ghost log does not move in this case).
6. `Raft::new` loses `external_body`; its A11 contract stays. `load_state`'s abort is covered by the A11
   requires. `RawNode::new` (the ungated constructor the harness uses) stays trusted: it is not an entry of
   the certificate.

**As built (2026-09-28; `port-audit.md` §6.18).** All six items. `to_conf_state` already had its contract
from A10; `load_state` gained a frame contract; the constructors of the progress tracker and its
configuration promise emptiness; the restore runs at the interim next index the reset sets anyway, since
raft-rs's `last_index` is 0 on an empty store. Item 1, the body of `confchange::restore`, is verified as a
fold over the two slices it builds: the last change of each id in the concatenated runs decides what the
Changer's contracts leave, and the result is the `ConfState`'s configuration with a fresh progress for each
of its nodes. The trusted contract that remains on the restart path is the Changer's own arithmetic
(`simple_gated`, `enter_joint_gated`), as everywhere else.

### A12: apply-unpersisted inside the gate (2–3 days; planned 2026-09-28, after A11-2)

`max_apply_unpersisted_log_limit` lets a leader hand committed entries to its state machine before it has
persisted them itself, up to `limit` entries past `persisted` (`applied_index_upper_bound = min(committed,
persisted + limit)`); raft-rs resets it to 0 on demotion. Safe for the state machine because a committed
entry the leader has not persisted was persisted by a quorum of the others (its own match is `persisted`);
the cost is at restart, where the state machine may be ahead of the local log: raft-rs's own comment says
the invariant `applied <= committed` "can be broken after restart if `max_apply_unpersisted_log_limit > 0`,
but once the committed catches up with applied, it should never fall behind again", and `Raft::new` skips
the range check for that reason. The roadmap has always said only a model with restarts could expose it;
A11 is that model.

What changes: the configuration gate loses B44; `RaftLog::wf`, `gate_base` and `RawNode::wf` relax
`applied <= committed` (and `applied <= commit_since_index <= committed`) to the raft-rs shape;
`restart_store_ok` admits `applied > start_commit`. The spec does not change (`applied` is not spec state;
safety is about commits). One A10 proof rests on B44: `ready()`'s assertion that a Ready with a snapshot
carries no committed entries was proved from "every entry handed out is below `persisted`, which is below
a pending snapshot's end"; it needs another argument or it is the verifier's first flagged site.

Sites the verifier is expected to flag, to be confirmed by witnesses (the A5 order: the verifier first,
the test afterwards; a candidate read from the code is not a finding):

- after a restart with `applied > committed`, `RawNode::new` starts `commit_since_index` at `applied` and
  the first `advance` calls `advance_apply_to(commit_since_index)` unconditionally, which reaches
  `applied_to`'s `idx > committed` abort unless the commit index has caught up first (Finding 9 candidate);
- `ready()`'s snapshot assertion (above);
- `conf_applied_floor` / `apply_ok`: "every configuration entry up to the applied cursor is applied" has to
  be restated when the cursor may sit past the commit index.

Differential configuration 11: a leader with a non-zero limit, combined with configuration 10's restarts. (A13: a fidelity test
only, since its leader sends before persisting, which is outside the crash gate B45.)
Order: A11-2 first, since the expected abort lies between `Raft::new` and the first `advance`, which is only
in the verifier's view once the restart path's body is.

### A13: audit fixes (planned 2026-09-30, before any further widening)

An audit of commit `ba2f5197` (`audit-2026-09-30.md`, with runtime witnesses in
`scripts/bench/raftrs/audit_20260930/`) found four gaps in the proof chain. We checked each against the code, and
we re-ran the three runtime witnesses on the pinned upstream: all reproduce. None is a counterexample to Raft
safety. Each means a claim of the form "the proof chain inside the gate is closed" cannot be made yet. Trusted
contracts come first, because widening coverage on top of a wrong contract adds nothing.

1. **F1: the joint-change trusted contract is wrong.**
   - **The gap.** `enter_joint_gated` (`confchange/changer.rs`) promises that `last_map_change == Add` holds
     exactly when the id was not tracked before and its last change adds it.
   - **The counterexample.** A joint entry `RemoveNode(2), AddNode(2)` on a tracked learner 2 removes and
     recreates its progress. The result is `Remove(2), Add(2)` for an id that was tracked, and its `matched`
     resets.
   - **Why the gate does not stop it.** `gated_singles` only requires non-zero ids, and `enter_shape` does
     not deduplicate.
   - **Fix, first step.** Refuse repeated ids within one configuration entry at the boundary, as a new B row
     that `valid_incoming` and `propose_in_universe` check. Correct the contract to what the Changer does.
   - **Done 2026-09-30, without the B row.** The contract now says `Add` exactly when the node is no old voter,
     its last change adds it, and it had no progress or the entry removes it somewhere (`removed_in`). The
     B row is dropped: `confchange::restore` itself passes repeated ids to the Changer, and no proof needs an
     old learner's progress to survive, so refusing them would over-tighten the gate. One step of
     `apply_conf_change` used the wrong clause and now needs only "no `Remove`". The three Changer contracts
     are checked against the real code by `scripts/bench/raftrs/conformance/` (1,383 configurations, 5.2M
     calls, 0 violations; 9,456 with the old clause). Details in `port-audit.md` §6.20.
   - **Fix, second step.** Verify the Changer's `enter_joint` / `simple` fold over the change sequence, so the
     contract is no longer trusted.
2. **F4: the ungated `RawNode::new` makes a false promise.**
   - **The gap.** It is an `external_body` with no gate in its precondition, yet it promises `RawNode::wf()`,
     which includes the gate, the coupling and the certificates. The witness builds a node with
     `batch_append = true`.
   - **Fix.** Give it a true, weak postcondition, or take it out of what verified code can call. The harness
     keeps using it; only `new_gated` / `new_from_store` promise `inv`.
   - **Done 2026-09-30.** `external_body` dropped: the body verifies under `Raft::new`'s preconditions (plus
     `config.id != 0`), and it now promises only `Raft::wf()`, the id and an empty record queue.
3. **F2: the local read output is not coupled.**
   - **The gap.** `handle_ready_read_index` constrains nothing about the `ReadState` it pushes. Changing its
     index to 0 still verifies.
   - **Fix.** Add a postcondition on the pushed `(index, request_ctx)`, and a `read_states` coupling in `inv`
     that ties every entry to a completed abstract read (`ready_reads`). The relation must survive `Ready`
     extraction and the hand-off to the host.
   - **Acceptance.** The audit's mutation (`read-output-mutation.patch`) must fail to verify. The host
     contract "read the state machine only once `applied >= index`" enters §7.4.
   - **Done 2026-09-30.** `read_outs_ok` in every invariant bundle (`outputs.rs`). A local read is witnessed by
     the segment that answered it, a follower's by the `ReadIndexResp` it received. `ready()` promises the
     outputs it hands out are witnessed in its certificate log.
     - **Spec widening.** The atomic spec gains `LTakeReadAnswer` (take a read answer, no state change), so
       that an unadopted answer's receipt is closed rather than rolled back (`settle`). The safety proof only
       gained empty arms.
     - **Checks.** The mutation now fails (`scripts/bench/raftrs/conformance/read_mutation.sh`). §7.4 item 12
       is the host contract. Details in `port-audit.md` §6.20.
     - **Linked to the composition (same day).** `theorem_read_output` (`compose_bridge.rs`): a witnessed
       output is a ready read of the distributed state with `snap <= index`. The witness became a segment
       fact for it (`outputs.rs`), and `answer_reads` establishes it at its close. The received case's
       last fact (the receiving segment is a receive) became W2 of `wf` on 2026-10-01; the theorem now
       has no hypothesis beyond `theorem_compose`'s.
4. **F3: the LightReady output is outside the persistence certificates.**
   - **The gap.** `on_persist_ready` can commit and broadcast. Those Sends lie after the certificate of the
     Ready just persisted, and `advance_append` hands them out in the LightReady with no certificate covering
     them. The witness shows a LightReady carrying commit 2 against a certificate with commit 1.
   - **Choose one fix.**
     - **(a)** Push a certificate for the LightReady too (in `advance_append` / `on_persist_ready`) and extend
       B45 to its messages.
     - **(b)** Require that LightReady messages go out only after the next Ready is persisted, stated as a gate
       row, with the coverage claim narrowed.
   - **Also to close.** The bridge from host storage operations to `restart_cert_ok`: `new_from_store`
     currently takes the certificate as a ghost precondition.
   - **Done 2026-09-30, option (a).**
     - `advance_append` pushes a certificate for the LightReady, holding its commit index. `advance`,
       `advance_append` and `advance_checked` promise its messages are recorded in it (`light_certified`).
     - The host stores the LightReady's commit index before sending. This is the proof's own contract (B45
       extended), stricter than raft-rs, whose `LightReady` says the commit index need not be stored
       (§7.4 item 11). The runnable host now does so.
     - `on_persist_ready` retires every certificate up to the reported number.
     - Configuration 11 is labelled a fidelity test.
     - The bridge from host storage to `restart_cert_ok`: `lemma_restart_cert_of_store` (B46, B47 in storage
       terms). What remains is a host in Verus that carries the durable certificate and calls
       `new_from_store` through it; the runnable host and the harness restart through `RawNode::new`.
       Details in `port-audit.md` §6.20.
   - **Differential configuration 11.** It sends a leader's messages before persisting, which is outside the
     crash gate (B45). Either restrict it to the gate or relabel it as a fidelity test only.
5. **Contract-conformance tests for trusted bodies.** Differential tests run the same code on both sides, so
   they cannot catch a wrong contract. Every `external_body` whose contract says something non-trivial
   (Changer, Storage, codec, constructors) gets a test that checks the contract against the real code, in the
   style of the audit's witnesses. Start with repeated ids in configuration changes, the learner/voter
   lifecycle, pipelined Readies and crash cuts.
   - **Done 2026-09-30: Changer and Storage.** `scripts/bench/raftrs/conformance/run.sh` checks the three
     Changer contracts exhaustively (small scope) and the three trusted storage bodies by random walks. The
     storage walk found a missing precondition: `snapshot` panics on a store compacted past its commit. B42
     and the snapshot contracts now require the commit's term at hand (`port-audit.md` §6.20). The
     constructors are verified since A13 (F4), so they need no test; the codec's spec is uninterpreted, so
     there is no clause to test. Pipelined Readies and crash cuts are covered by differential configurations
     10 and 11 as fidelity tests; a contract test of the certificates against `restart_cert_ok` waits for the
     F3 bridge.
6. **Stale claims.** Update these to the current guarantees and entry points:
   - `coupling.md` §7.2 (restart "not supported", `set_max_apply_unpersisted_log_limit` "outside");
   - §7.4's "all of them are raft-rs's own requirements" (contradicted by §5.3);
   - `composition.md` §3 (static configuration);
   - README's scenario count;
   - **Done 2026-09-30, except README.** Done: coupling §7.2 (restart, the apply limit), the §7.4 intro,
     composition §3, and the differential-test description (`port-audit.md` §8). README's scenario count and
     its "byte-identical" wording wait: README has another session's uncommitted edits.
   - the descriptions of the differential tests (formatted traces, not wire bytes; the harness uses the
     ungated entry points).

**Order.** F1 and F4 first, then F2, then F3 (the largest), then items 5 and 6. Only after 1–4 are closed and the
new contracts re-checked can "the proof chain inside the gate is closed" be claimed again.

**Status 2026-09-30, end of day.** F1, F4, F2, F3, item 5 (Changer and Storage) and item 6 (but README) are
done: d5cf0f0a, fbafd74d, 63cccf8c, e6347e95, b53c5869, 2f09d964, f7b604b9. The audit's re-check of this
state is `audit-2026-09-30.md` §0; it agrees. What remains of A13, each with its design:

- **F2 residue: the received answer's segment is a receive. Done 2026-10-01.** W2 of the ghost log's
  `wf`: every spontaneous arm of `label_compatible` refuses a read answer's receipt as its trigger
  (`read_answer_trigger`), and `theorem_read_output` derives the fact from `node_cert`. The feared twenty
  port sites came to three preconditions (`become_leader`, `poll`, `share_commit_seg`:
  `no_read_answer_trigger`); the rest had the trigger in scope.
- **F3 residue: a host in Verus.** `lemma_restart_cert_of_store` says what a host must keep; a host written
  in Verus that carries the durable certificate across `on_persist_ready` and restarts through
  `new_from_store` would discharge `restart_cert_ok` instead of assuming it. Today the runnable host never
  restarts, and the differential harness's port side restarts through `new_from_store` with both ghost
  arguments supplied by `Ghost::assume_new()` (`vbench.rs`), i.e. the precondition is assumed, not shown
  (the audit's §0.3 states this correctly; an earlier line here said `RawNode::new`). The same host would
  also carry the read contract of §7.4 item 12 (`applied >= index` before serving).
- **F1 residue: the Changer fold.** `enter_joint_gated` / `simple_gated` / `leave_joint_gated` are still
  `external_body`; their contracts are corrected and tested (item 5), not proved. Verifying the Changer's
  fold over the change sequence removes that trusted base (the second step planned under F1 above).
  **Done 2026-10-01** (`port-audit.md` §6.20): stage A verified the change log's `contains`,
  `check_invariants`, the copy and `check_and_copy`; stage B the fold `apply` with its steps, the three entry
  points and the "more than one voter changed" check. The wrappers are plain calls; the change arithmetic
  is no longer trusted (two wrappers remain, `cc_error` and `extend_from`, see `port-audit.md` §6.20).
- **Item 6 residue: README. Done 2026-10-01** (192 scenarios, twelve configurations; identical formatted
  traces, not wire bytes).

With the F2 residue, the Changer fold and README closed, one stays open: a host in Verus (the host contracts
of §7.4 are stated, not discharged by a verified host), deferred to the TiKV integration experiment. Inside the gate, the port's own code
has no trusted contract left but the storage, the codec and the small wrappers of `coupling.md` §7.6; that
is the sense in which "the proof chain inside the gate is closed" can be said again, with §7.6 as its list
of what is still assumed.

### A14: a templated, local proof over one history (planned 2026-10-12, revised 2026-10-13; in progress)

**Goals.** One principle, and two aims built on it.

- **H, one history (the principle).** The ghost log is the node's only history. A ghost value that depends
  on what the node has done is a spec function of the log, never a field updated beside it. History that the
  specification itself needs, such as the served read contexts or the index of the applied configuration,
  stays in the spec state, and the replay supplies it. Three kinds of ghost state are not the node's history
  and may stay:
  - a component's own model, such as the storage's `hist`;
  - ghost content that a message carries, such as `Snapshot::prefix`, the prefix the spec's `Snapshot`
    message names;
  - constants, such as `c` and `universe`.
- **T, templates.** As much as possible of the implementation-side refinement proof is proved once in a
  library or generated from a schema. The reasoning that depends on raft-rs's code is small and explicit.
- **L, locality.** Each proof goal names only what its function does.

**How the goals fit together.**

- **H shrinks T.** With no cached fields, nothing has to be kept in step with the records: no second write
  at a recording site, and no frame clause about a copy. A generator then has records to produce and nothing
  else, and certificates become positions in the log instead of stored copies of its prefixes.
- **H shrinks L's frames.** Everything a function writes in the spec's vocabulary is a `LogField`, so the
  cached fields leave the set of port components that a contract has to frame.
- **T serves L.** Action legality and the bookkeeping move behind library lemmas, so a goal no longer
  unfolds them.
- **One tension.** A statement that reads a cached field today would read a field of `replay(log)`. The
  library gives each field an accessor with its own lemmas, so `replay` stays behind it. The first step of H
  measures what reading the replay costs the solver.
- **The order follows.** H's mechanical step comes first, so that the frames and the generator are designed
  for the ghost state that remains.

**Baseline** (main `080406fd`, measured with `scripts/locality/`).

*Size.* The implementation-side refinement proof is about 6,400 lines of code. This excludes ordinary
verification (panic freedom, overflow, data-structure contracts), which takes about 5,000 lines more.

| Part | Lines | What it is |
|---|---|---|
| Templated | ≈2,000 | Ghost operations 472; bookkeeping lemmas 895 (send records, certificates, read outputs, prefixes); recording lines in the port 268; boilerplate contract lines 229; mechanical proof lines 156 |
| Representation | ≈950 | Views 263; view algebra 682 |
| Reasoning about the code | ≈2,500 | Per-path action lemmas 372; protocol reasoning 468 (quorums, timeouts, reads, configurations); batching decomposition 433; the gate 140; path proofs in the handlers ≈820; other contract lines ≈280 |
| Not split | ≈890 | Other predicates 604; gate checks in exec code 137; the composition bridge ≈150 |

For scale, the log library that is proved once per protocol (`ghost_log.rs` and `ghost_log_compose.rs`) is
about 2,400 lines.

*Locality.* The proof goals are not local. Each protocol-level contract (125 functions) depends on 218
definitions (median), all 68 spec definitions among them. The direct baselines are 11 (the transpiled Raft)
and 45 (RSL); openraft's protocol-level contracts are at 19. Where the spec definitions come from:
- 62 of the 68 reach a contract only through the log's `refines`;
- the port's code never names `refines` or `action_holds`.

*Ghost state outside the log* (census of 2026-10-13):

| Ghost state | What it holds | What it is | Under H |
|---|---|---|---|
| `votes_g`, `match_g`, `next_g`, `served_g`, `conf_g` (`Raft`) | Spec fields that raft-rs does not keep | Caches. `coupled` states `replay(log) == state_view()`, and `state_view` reads these fields, so each already equals a field of the replay | Read from the replay. 148 lines name them, 34 of them frame clauses |
| `durable`, `pending` (`Raft`, `certs.rs`) | Certificates: a copy of a log prefix, its replayed state, its hard state, its Ready number | Copies of prefixes of the log (`certs_ok`), plus the Ready number, which the log does not record | Positions in the log, found by mark records. `certs.rs` (212 lines) and 54 other lines |
| `MemStorageCore::hist` | Every entry up to `last_index`, kept across compaction | The storage's own model, behind the generic `Storage` trait | May stay. Whether it goes is decision H3 |
| `Snapshot::prefix` | The log prefix a snapshot stands for | Ghost content of a message: the spec's `Snapshot` message carries the prefix | Stays |
| `c`, `universe` (`Raft`, `RaftLog`) | The spec constants and the static id universe | Constants | Stay |

**H, one history.**

1. **Read the cached fields from the replay.** Replace `votes_g`, `match_g`, `next_g`, `served_g` and
   `conf_g` with accessors on `replay(self.log@)`.
   - Their conjuncts of `coupled` become trivial, and the frame clauses about them go.
   - The invariants that tie them to raft-rs's own state stay, restated over the accessors. An example is
     `votes_g == votes_view()` while the node is a candidate.
   - The work is local to `raft.rs`, `coupling.rs` and `raw_node.rs`. The accessors are written in the port
     first and move into T's library later.

   **Done 2026-10-13.** The five fields are gone; `votes_g()` … `conf_g()` are open spec functions on
   `replay(self.log@)` (`coupling.rs`). The 15 assignment sites went with them, and `ghost_frame` lost its
   five clauses; the frame clauses that remain in contracts (32) now state what a function leaves unchanged
   in the spec state, which L2's frames absorb. Two proofs moved: `role_inv` reads the replay, so
   `new_from_store` asserts it after the restart segment and `ghost_emit` runs `lemma_emit` before the log
   changes; `commit_ready` frames the log itself, and its snapshot path states the window fact
   `stable_entries` needs instead of an equality of two quantified predicates (the rolling Verus,
   0.2026.10.12, stopped finding that equality once the contract read the replay). Net −20 lines in the
   port. Verification got faster: the five port modules (354 items) take 650 s of verify-time against 797 s
   before (`raft.rs` 542 s against 687 s, `raw_node.rs` unchanged, `coupling.rs` 22 s against 24 s; verus
   0.2026.10.04, five threads), so the decision point passed without opacity. The check of step 4 exists already: `scripts/ghost_fields_lint.py`,
   in the lint job, lists the eight ghost fields left and their kinds.
2. **Certificates as positions.** Two mark records join the log. Marks change no state and close no
   action, and segmentation skips them.
   - `Ready(n)` is recorded where a certificate is handed out: in `ready()`, and in the LightReady of
     `advance_append`.
   - `Persisted(n)` is recorded where the host reports persistence: in `on_persist_ready`.

   The durable certificate is then the prefix up to the mark of the last persisted Ready. The pending
   certificates are the later marks whose Readies are still in `records`. The replayed state and the hard
   state become functions of the prefix.

   A restart works as it does today: the restarted node's log is the durable prefix followed by the restart
   segment, so the marks past the durable point go with the Readies they named. `certs.rs` loses its stored
   copies, and its prefix lemmas become lemmas about positions. This step is part of T's prototype, because
   certificates belong to the core.

   *Design (2026-10-13).* The certificate at a `Ready(n)` mark at position `p` is the prefix `log.take(p)`;
   its state is the replay of that prefix, and its hard state is a function of that state and the id
   universe (term, commit, and the id of rank `voted_for`). The durable position is the last `Ready(n)`
   mark followed by a `Persisted(m)` mark with `n <= m`; the pending certificates are the `Ready` marks
   after it. Ready numbers restart at a restart, so a `Persisted` mark covers only the `Ready` marks before
   it, and a restart records `Ready(0), Persisted(0)` at the end of the previous incarnation's certificate
   before the restart segment. The records a new leader drops leave their marks uncovered, which nothing
   reads. The chain conditions of `certs_ok_of` collapse: every mark sits at a boundary (a clause of `wf`
   like the one for openers), and the prefix at a boundary of a log with `log_inv`, `wf` and `routed` has
   them too (restrict lemmas), so a certificate is closed, refining, well-formed and routed by
   construction.

   **Done 2026-10-13**, with two departures from the design. The mark carries the hard state the
   Ready reports (`LMark::Ready { number, term, vote, commit }`), because the hard state's vote is an
   id and the log's state holds its rank: deriving the id needs the vote to be a member of the universe,
   which no invariant states; recording what the node handed the host is the log's business anyway.
   And the certificates stay a quantified fact rather than a consequence of restrict lemmas:
   `certs_ok_of` says every `Ready` mark's prefix is a certificate, which any push but a `Ready` mark
   keeps (a broadcast lemma), and growth that adds none keeps too (`lemma_certs_grow`, with
   `emit_log` and `append_groups` shown to add none). What the core had to learn: a mark on a fully
   closed log extends the closed prefix (`is_boundary` and `last_boundary` see through marks,
   `lemma_marks_to_last_boundary`), so the segment after marks has several starts that agree
   (`lemma_log_inv_push_close`); `boundaries` keeps counting Closes, so its last entry is at or before
   the closed prefix's end (`lemma_boundaries_basic`), which `theorem_log_refines`, the composition's
   `lemma_boundaries_adjacent` and five witness lemmas in `outputs.rs` now allow for. The port:
   `durable` and `pending` are gone; `ghost_mark_ready` and `ghost_mark_persisted` record the marks in
   `ready`, `advance_append` and `on_persist_ready`; `new_from_store` records `Ready(0), Persisted(0)`
   after the previous certificate and shows the durable certificate is that certificate
   (`lemma_durable_pos_restart`); `restart_cert_ok` asks the host for `certs_ok_of(prev)` as well. The
   ghost frame gains `marks_kept` (the last certificate is unchanged), which the LightReady contract
   needs across the apply path. `certs.rs` is 300 lines against 212, and carries the definitions that
   were bookkeeping before. Six ghost fields remain, none of them history. The five port modules (364
   items now) verify in 761 s against 815 s before (verus 0.2026.10.12): no cost.
3. **The storage's `hist` (a decision).** `hist` is the storage's model, which H allows. It also holds the
   compacted entries, and the replay already has those, because the spec log is the whole log. If
   `log_view` takes the compacted positions from the replay, then:
   - the `Storage` trait's contract has to cover only what the storage holds and its snapshot metadata;
   - `hist` goes;
   - the proof can explain compacted entries through the replay.

   The change touches the trait that TiKV's host would implement (§4.1), so it is decided on its own, after
   step 2, with a spike.

   **Done 2026-10-14.** `hist` is gone. The design:
   - `RaftLog::log_view_over(base)` replaces `log_view()`. It reads the unstable window, a pending
     snapshot's prefix and the store's window as before; below the store's window (the *compacted floor*,
     `compacted_floor`) it reads `base`, except that at the store's snapshot position it takes the store's
     term over `base`'s entry (the store keeps that term "for matching purpose"). `Raft::base()` is
     `replay(self.log@).log`, and `Raft::log_view()` is the view over it. `coupled` is as before,
     `replay(log) == state_view()`, and its log conjunct now says only that what the node holds agrees
     with the replay: nothing is said about positions nobody holds.
   - The view is a fixpoint on views (`lemma_view_idem`, a broadcast lemma: the one correction it makes
     below the floor is the same made twice), so a `Set(RaftLog, v)` with `v` the view over the old
     replay leaves the view equal to `v`. That is what every log write relies on.
   - Lemmas name their base. A hypothesis of the form `s0.log == rl0.log_view()` became
     `s0.log == rl0.log_view_over(s0.log)`; a hypothesis of the form `replay(log) == LState { log:
     self.log_view(), .. }` became `log: self.r.raft_log.log_view_over(s0.log)`, since `self.log_view()`
     depends on the replay it would be describing (two fixpoints of the view need not agree).
   - `RaftLog`'s contracts quantify over the base: `append`, `maybe_append`, `stable_entries` and `restore`
     are uniform in it; `stable_snap` says "a base the old view reproduced is reproduced still" (the
     prefix's positions move below the floor, where the base answers, and the store answers the
     snapshot's term at its position).
   - Where a proof used `log_view()[p - 1].term == spec_term_at(p)` by definition, it now calls
     `lemma_view_term` (a position whose term the node knows: `term_known`) or `lemma_view_entry` (a
     position the node holds: from the first index on). `append_send_ok` records both facts for a
     leader's append (prev's term was answered, the entries were served from the window).
   - `Snapshot::prefix` is the spec's `Seq<LLogEntry>`, set by `RaftLog::snapshot` from the sender's view
     (a new ghost argument carries the base down from `Raft` through `send_append`,
     `send_append_aggressively`, `maybe_send_append`, `prepare_send_snapshot`); the receiver's `restore`
     installs it as its replay's log. The store knows no compacted entry, so it cannot provide the prefix;
     `Storage::snapshot` gives position, term and configuration only.
   - `Storage`: `spec_entry_term/data/type` are meaningful on the stored window, the term also at the
     snapshot's position; `MemStorageCore` defines them on its `entries` and `snapshot_metadata`. The
     contracts of `compact`, `append`, `apply_snapshot` and `snapshot` say what the store holds afterwards
     (the window, the snapshot's position and term), nothing about a history. `persisted_snapshot_matches`
     (the host contract behind `stable_snap`) says the store applied the pending snapshot: its position and
     its term.
   - Restart: `store_log_view(u, store)` (the whole log out of the store) became `store_log_agrees(u,
     store, lv)`: the certificate's log ends where the store does, the stored window reads as it does, and
     the store's snapshot position carries its term. The host contract B46/B47 asks that much and no more:
     the certificate has the compacted entries, the host never had them.

   What this buys. The `Storage` trait, which TiKV's host would implement (§4.1), now models only what
   a store holds; a store need not carry (and the host need not prove) the entries it has discarded.
   `log_view_over` now reads compacted entries directly from the replay. The gate keeps the dummy
   position's term known as before.

   Cost: the port ledger row H3 in `port-audit.md` §6.21 lists the proofs touched. The gate is green
   (2,668 items against 2,662; the trigger-note table empty); the five port modules (`raft`, `raw_node`,
   `coupling`, `certs`, `outputs`: 376 items against 364) verify in 722 s of verify-time against 761 s
   before (verus 0.2026.10.12, five threads). Net +190 lines over the port and its glue (+511 −321): the
   view's definitions and lemmas in `raft_log.rs` (+228 −68), the base threaded through `raft.rs`
   (+90 −70) and `coupling.rs` (+89 −56), and `storage.rs` smaller (+55 −96) without the history.
4. **Keep it so.** `scripts/ghost_fields_lint.py` lists every ghost field of the port and fails on one
   outside the allowed kinds (with `--list` it prints them with their kinds). It runs in the lint job, local
   and on GitHub. **Done 2026-10-13.** Five fields since H3: `log`, `c`, `universe` (twice), `Snapshot::prefix`.

**T, templates: a library, a generator and a Raft lemma library.**

1. **Extract a protocol-independent ghost-log core**, parameterized by the state, field, value, label and
   message types (`../theory/log-abstraction.md` §6.2; `../theory/rule-based-refactoring.md` R1–R3, R5). It
   contains:
   - entries, mark records, replay and segment boundaries;
   - an accessor for each field of the replayed state, with its lemmas;
   - the ghost operations (open, record, send, mark, close, settle);
   - the prefix and growth lemmas;
   - the send rule: queued messages are copies of recorded sends;
   - certificates as positions in the log;
   - outputs witnessed by segments.

   In-flight sends and outputs can be carried as tokens (`log-abstraction.md` §6.4).

   **Prototype 2026-10-13** (`src/protocol/ghost_log_core.rs`): a trait `LogProtocol` with the state,
   field, value, label, message and constant types and `init`, `apply` and `action_holds`; `Entry<P>`
   with the `Mark` kind; `replay`, the boundaries, `sends_between`, `segment_refines`, `refines` (opaque),
   `log_inv`, `fully_closed`; the push, close, prefix and restrict lemmas, their bodies the Raft library's
   with `::<P>` added; a counter instance. 17 items, 0.6 s. Raft's `Entry` is now the core's at `RaftP`
   and its `replay` the core's; the library (83 items) and the port (354 items) verify unchanged, in
   785 s against 793 s before on the same Verus (0.2026.10.12). The decision point passed: the generic
   encoding costs nothing.
2. **Bridge rather than rewrite.** Prove that raft-rs's `log_inv`, `wire_ok`, certificates and read outputs
   are the library's, instantiated. The existing proofs keep verifying through the bridge, and the port
   moves to the library's operations one module at a time.

   **Step 2026-10-13.** The bridge is definitional: Raft's ten segment predicates (`is_close` …
   `fully_closed`, `refines`, `log_inv`) forward to the core at `RaftP`, and fourteen of its lemmas are
   one call into the core's each; `ghost_log.rs` is 190 lines shorter. Nothing in the port changed, and
   it verifies in 815 s against 793 s before on the same Verus (+3%). Still Raft's own: `wf`, the
   triggers and `label_compatible`, `routed` and `dst_ok`, the `seg_*` views, `log_grows` and the
   dangling opener, `boundaries` and `theorem_log_refines`; the next ones to move are `log_grows`, the
   dangling opener, `boundaries` and the segment views, which name no Raft type.

   **Step 2026-10-13, later.** Moved into the core: `log_grows` and its lemmas (the broadcast push lemma
   included), `is_opener`, the dangling opener and its two lemmas, `group_trigger`, `boundaries` with its
   three lemmas, `trace_of`, `is_behavior` and the entry theorem `theorem_log_refines`. The theorem is
   generic through two more members of `LogProtocol`: the specification's initial predicate and
   next-state relation (`init_ok`, `next`), and two proof obligations, that the initial state satisfies the
   initial predicate and that every labelled action is one step of the relation (`lemma_init_ok`,
   `lemma_action_next`). Raft's instance forwards them to `LInit`, `LNextAtomic` and
   `lemma_action_refines_atomic`; the counter instance discharges them in two empty bodies. Raft's log
   module is 1,690 lines against 2,023 at the start of the day, the core 1,000. The port verifies
   unchanged (378 items in the three main modules, `raft.rs` in 514 s). Still Raft's own: `wf` with its
   trigger binding (`label_compatible`), `routed` and `dst_ok`, the segment views and their four
   `lemma_seg_*`, and the witness example.
   **Step 2026-10-14 (after H3).** Three more of the list are in the core, each a module generic over
   the protocol, with raft-rs's module as its instance and the port's names kept as one-line forwarders:
   - `protocol/ghost_log_certs.rs` (385 lines): certificates as positions. A `CertProtocol` says which
     marks are `Ready` (number and a durable summary: Raft's hard state) and `Persisted`, and what the
     protocol itself asks of a certificate (`cert_local_ok`: Raft's `wf`, `routed`, and the hard state's
     agreement with the replayed state); `Cert<P>`, `cert_at`, `last_cert`, `durable_cert`, `certs_ok`
     (opaque), `marks_kept` and the fourteen lemmas are the core's. `certs.rs` is 228 lines against 386.
   - `protocol/ghost_log_wire.rs` (188 lines): the send rule. A `WireView` says how many spec messages a
     wire message stands for, what each component reads as, where it goes and whether its recorded
     destination is free (a broadcast); `comp_recorded`, `comps_recorded`, the prefix and drop-opener
     lemmas, `emit_msg`/`emit_log` and their no-marks lemmas are the core's. The port keeps
     `comp_recorded_in`/`comps_recorded_in` in its own terms (its proofs show them from a witness) with
     two `iff` lemmas as the bridge; the send-rule region of `coupling.rs` is 135 lines against 147.
   - `protocol/ghost_log_outputs.rs` (440 lines): outputs witnessed by segments. A `Witness<P>` is a
     pair of predicates (on a closed segment's start and end states; on a segment's trigger);
     `seg_states_at`, `seg_trigger_at`, `out_at`, `outs_ok` (opaque, over any output type with a
     witness function) and the growth, push, drop-opener, closed-segment and trigger lemmas are the
     core's. `outputs.rs` is 230 lines against 476: the read witness (a leader holding the read, then
     serving its context; or the receipt of its answer) and forwarders.

   **Later the same day:** the send rule's second half. `ghost_log_wire.rs` gained `wire_msg_ok` and
   `wire_ok` (a modeled queued message is this node's and every component of it is recorded; the
   `WireView` says which messages are modeled and who sent them) with the lemmas for a prefix
   extension, a dropped opener, a queued message whose components the log records, and a
   one-component send recorded at the log's end. `Raft::wire_ok` keeps its own body; `lemma_wire_ok_iff`
   reads it as the core's, and the six `wire_ok` lemmas of `coupling.rs` are bridge, core lemma, bridge.
   Net −11 lines in the port (the bridges cost what the bodies saved); what it buys is that the send
   rule is now complete in the core, for the second implementation.

   **Later still (the common-library pass, at the user's request):** `protocol/ghost_log_local.rs`
   (411 lines): what a protocol states about its log's shape beyond `log_inv`. A `LocalInv` gives
   `label_compatible` (which labels a trigger justifies: what makes a label's parameters witnesses) and
   `dst_ok` (where an action's sends go); the module has `wf` (W1, W2), `routed`/`seg_dsts_ok`, the four
   bundled push lemmas (`lemma_push_plain/mark/opener/close`), the segment views `seg_state`/`seg_sends`/
   `seg_trigger` with `lemma_seg_open/set/send/close`, and the routing lemmas. Raft's `ghost_log.rs`
   keeps `label_compatible` and `dst_ok` as its instance and forwards the rest: 1,365 lines against
   1,619. What is still Raft's own there: the labels and `action_holds`, the two instance impls, the
   witness example, the composition's segment views. The other case studies each keep a hand copy of
   this shape (tikv's ghost log 269 lines, TCP's 131, libp2p-kad's 220, Timely's outputs 1,174): those
   are the next instances.

   **Common-library pass, item 2:** `protocol/ghost_log_node.rs` (180 lines): the ghost operations over
   a `LogNode` (its log, its constants, one primitive `push` that appends a record and changes nothing
   else, `set_log` for a rollback, and the frame those keep). `open_group`, `record_set`, `record_send`,
   `record_mark`, `close_group` and `settle` are written once over that and carry the core's facts
   (`log_inv`, `wf`, `routed` kept when it held, the replay, the segment views, the frame). `Raft<T>` is a
   `LogNode` in ten lines, and `open_recv`, `open_tick`, `ghost_set`, `ghost_send`, `close_seg`, the two
   mark operations and `settle` call the core's operation and then re-establish the port's own bundle
   (`wire_ok` by its push lemma; certificates, marks and read outputs by their broadcast lemmas). The
   port's contracts are unchanged; its bodies are six lines shorter net (+24 −30: the calls replace
   the lemma lists). What a new case study writes for
   its operations is now the `LogNode` impl and the bundle it adds on top.

   **First instance outside Raft (2026-10-14, on `libp2p-kad-fixes` after a scratch branch `kad-library` = `raft-rs` + `libp2p-kad-fixes`, fast-forwarded into it 2026-10-15):**
   libp2p-kad's lookup log (`ports/libp2p_kad/ghost_log.rs`; the first cut's, on `libp2p-kad-fixes` only since
   2026-10-15, when it left `main`) keeps its log as a *segment list*: each
   segment the writes it made and the action it claims, replayed from the lookup's own initial state;
   its executable writes need not be atomic records (a segment closes only after its replay is shown
   to be one action). That is a second encoding of the same theory, so the library gained
   `protocol/ghost_log_segs.rs` (228 lines; on `main` since 2026-10-15, without the kad instance, which stays on `libp2p-kad-fixes`): `SegProtocol` (state, write, action; `apply`, `step`, `wf`
   and the step-keeps-`wf` obligation), `Segment<Q>`, `replay`, `log_wf`, `close`, `behavior`,
   `is_behavior`, `lemma_segment_at`, `theorem_log_refines`, and `flatten` with `lemma_flatten_replay`:
   a segment list flattened to records (a tick, one `Set` per write, the close) replays, from the same
   initial state, to the same state under `ghost_log_core`'s `replay_from`. Kad's module is the
   instance (`KadLookup`) with its three lookup theorems kept: 167 lines against 220; its twenty port
   files are untouched. Two things the instance showed about the core: a run-specific initial state
   (a lookup's target, a node's id) has no place in `LogProtocol::init`, so the segment encoding
   carries it as a parameter and the flattening is stated with `replay_from`; and a state invariant
   (`wf` of the state, kept by every step) is part of what a protocol proves once, which the entry
   core leaves to `I(H)`.

   **The initial state as a parameter (same day).** The first finding above is now in the core:
   `replay` is `replay_from(P::init(), log)`, and the refinement theory is stated from any initial state
   (`segment_refines_from`, `refines_from` (the opaque one), `log_inv_from`, `trace_of_from`,
   `theorem_log_refines_from` with `P::init_ok(s0, c)` as its first premise, and the push, restrict and
   marks lemmas), with the old names kept as the wrappers at `P::init()`; `ghost_log_local` likewise
   (`seg_state_from`, the four push lemmas and the four segment lemmas). Nothing above the library
   changed: the wrappers are definitional, and the one `reveal(refines)` in Raft's composition reveals
   `refines_from`. A protocol whose runs start from a run-specific state (a node's id, a lookup's
   target) instantiates the `_from` forms with that state.

   **Kademlia's node-level log** (`protocol/Kademlia/ghost_log.rs`, 438 lines) was looked at as the
   next instance and left as it is. It is an entry stream like Raft's, but with three differences the
   core does not absorb cheaply: its opener carries a payload (the clock reading and the packet
   consumed, `Open { now, recv }`), which the core would put into the label and bind by
   `label_compatible`; its alternation is structural (an `Open` exactly where the previous record is a
   `Close`), where the core's W1 constrains openers only and lets the close's label do the rest; and its
   sends are a set. Its two consumers (`compose.rs`, `node_inv.rs`) match on its own `Entry` in some
   forty places, so making it the core's `Entry<P>` would rewrite them; a translation lemma (its
   `log_inv` implies the core's `log_inv_from` of the translated log) would show the instance without
   touching them, at about 150 lines, and is the way to do it if that log is ever reworked. Done
   2026-10-15 on `libp2p-kad-fixes` (`a337832e`): `protocol/Kademlia/ghost_log_bridge.rs` (370 lines, the
   translation, `lemma_translate_log_inv`, `theorem_node_log_behavior`); the segment encoding gained
   `enabled`/`Valid` the same day.

   Net: −390 lines in the port's glue (+257 −647), +1,013 generic lines in the core. Measured with
   `scripts/locality/`: the glue's bookkeeping lemmas are 690 lines against 1,040 (the rest of the
   split as before: ghost operations 520, views 265 + view algebra 682, action lemmas 384, protocol
   reasoning 474, batching 457, gate 140, other predicates 609), so the templated part inside raft-rs
   is about 1,960 lines (ghost operations 520, bookkeeping 690, recording 288, boilerplate contract
   lines 315, mechanical proof lines 151) against about 2,290 before this step. The gate is green
   (2,712 items against 2,668: the three generic modules; the trigger-note table empty). The port's
   proofs did not change (the bridge lemmas and the opaque `outs_ok`/`certs_ok` keep the shapes they
   see); `lemma_comp_guards` and `lemma_comp_after` sit near the rlimit and flaked once each on the
   way, passing on rerun. Still in `coupling.rs`: the ghost operations (on the `Raft` struct: a
   generic version needs a node trait over the log and the message queue), the action lemmas, the
   batching decomposition (T5), and the protocol reasoning (T4).

3. **Generate from a field schema** (`LogField` and the message kinds): the per-field writers and accessors,
   the skeleton of the views, and the boilerplate contract clauses. Verus checks the generated code like any
   other code.

   **Step 2026-10-13.** `scripts/ghost_log_gen.py` reads `src/protocol/Raft/ghost_log_schema.json` (the
   fourteen fields of `LState`: name, type, `LogValue` variant, initial value, and the accessor name for
   the five raft-rs does not keep) and writes two files, checked in and checked for drift in the lint job:
   `protocol/Raft/ghost_log_fields.rs` (`LogField`, `LogValue`, `init_state`, `apply_set`; 94 lines, which
   the Raft log module re-exports) and `ports/raftrs/ghost_fields_gen.rs` (the five accessors and a typed
   writer per field, `set_<field>`, each `ghost_set` at that field with the field's effect in its ensures;
   299 lines). The hand-written copies are gone. The 46 recording sites in the port still call the generic
   `ghost_set`; moving them to the typed writers is optional and changes no proof.
4. **Protocol reasoning in the spec's own vocabulary.** Move the reasoning that does not depend on
   raft-rs's data structures into lemmas over the spec's terms. Examples:
   - a quorum of matched indices is `quorum_ok`;
   - a vote tally is a majority;
   - read-index quorums;
   - configuration-change folds.
5. **A batching template.** The decomposition of a multi-entry append into segments becomes a library lemma,
   with the per-entry obligation as its premise (`rule-based-refactoring.md` R4).

6. **The composition theorem, generic (T6).** The skeleton of Raft's composition (the segments of a
   closed log, the schedule, the fold of segments into distributed states and its invariant, the theorem)
   stated once over a `ComposeProtocol` (`protocol/ghost_log_compose.rs`): a protocol supplies its
   distributed state, how one segment extends it, its step relation, its own fold invariant, the
   environment premise one segment needs, and the lemma that a certified segment is one step. Raft and
   Kademlia are its instances. Done 2026-10-15 for the library and Raft (below); Kademlia on its branch.

Targets:
- what remains templated inside raft-rs is the recording call sites and the instantiation, about 400–500
  lines instead of about 2,000;
- a second implementation, first Mako and then openraft, uses the library, and we report how much of its
  reasoning it no longer writes.

**L, locality.** This track makes each proof goal name only what its function does.

1. **Hide action legality behind the log.** Make `refines` opaque, and prove once the lemmas that the
   coupling and the theorems need. Expected effect: the spec definitions behind a protocol-level contract
   fall from 68 to a median of 6 (at most 10), and M1-full from 218 to about 153.

   **Done 2026-10-13.** `refines` carries `#[verifier::opaque]`; the six library lemmas that reason about
   segments reveal it (`lemma_empty_log_refines`, the two push lemmas, `lemma_refines_restrict`,
   `theorem_log_refines`, the composition's `lemma_seg_facts`); no port proof does. Measured on the 125
   protocol-level contracts after H1: the spec definitions visible behind a contract fall from 68 to a
   median of 6 (at most 10), M1-visible from a median of 212 to 147; M1-full stays at 223 by
   definition, since opacity changes what a statement exposes, not what it depends on. The log
   definitions visible stay at 22 (from 25): they are L3's business.
2. **Frames.** After H1, a function writes spec fields only through the log, so a frame covers `LogField`s
   and the port's exec components. Prototype two options on `reset`, `become_follower` and
   `handle_vote_request`, and pick by contract size, proof size and verification time:
   - generic frames: one `unchanged_except(old, new, F, K)`, quantified over `LogField` and over an
     enumeration of port components;
   - frame clauses written by a script, as openraft's seed pass does.
3. **Migrate the contracts of the inner protocol-level functions** (about 90). Each contract states:
   - the labels the function may close;
   - the spec fields it may write (F);
   - the port components it may change (K);
   - the invariant conjuncts it relies on.

   The 33 entry points in `raw_node.rs` keep `inv`, re-established through one lemma, `lemma_inv_local`. No
   port function reveals `inv` or `refines`.

Target: over the inner functions, the median M1-full is at most 40.

**Spike 2026-10-13 (L2, L3 on `reset`).** The frames question answers itself: the port's contracts
already frame with Verus's struct update (`self.r == RaftCore { the fields written, ..old(self).r }`,
`replay(self.log@) == LState { the fields written, ..replay(old(self).log@) }`), which is the generic
form; no `unchanged_except` is needed. What makes a contract wide is the invariant bundle it names:
`inv_core` reaches 172 definitions from `reset`. The L3 form on `reset`: the contract names the
conjuncts it touches (`wf`, `gate_base`, `coupled`, the log's three), and a caller derives the four it
leaves alone (the wire rule, the certificates, the read-output witnesses, the constants' binding) with
one lemma, `lemma_core_frame`, stated once for every function that leaves the queue, the id, the
constants and the read outputs alone and grows the log without a `Ready` mark. `reset`'s M1-full falls
from 172 to 148; its three callers are unchanged (one proof line each). The rest of the 148 is
`gate_base` (61 clauses) and `coupled` (every view), which `reset` does touch. Reaching the target of 40
would need the bundles split into footprint-sized pieces (the gate's clauses about the progress table
apart from those about the log), so that a function names the pieces it touches; the median would then
land near 100, not 40, since the handlers touch most pieces. The honest reading: the method removes the
bundle from the statement of a function mechanically, at one lemma per framed conjunct and one line per
caller, and the remaining width is what the function does.

**Order and decision points.**

1. **H1** (a few days). Decision point: does reading the replay instead of a field cost the solver? If the
   touched modules slow down by more than 10%, the accessors go behind an opaque `replay` before the rest of
   H1.
2. **L1** (a few days).
3. **A T prototype with H2** (about 2 weeks): the core with marks, accessors and certificates as positions,
   and the bridge for the send rule and the certificates. This is the decision point for the main risk of
   `log-abstraction.md` §6.3: does the generic encoding verify at a reasonable cost?
4. **L2–L3 together with T2–T3**, module by module, so that each function is touched once (3–4 weeks).
5. **H3 and H4** (about a week): the `hist` spike and its decision, then the ghost-field check.
6. **T4–T5**, when a second implementation needs them (1–2 weeks to start).
7. **T6**, the composition theorem generic, once a second protocol's composition exists to shape the
   interface (done 2026-10-15; Kademlia was the second).
8. **Measure** (2–3 days):
   - rerun `scripts/locality/` and the ghost-field census;
   - replay one controlled change on both the baseline and the refactored proof. Two candidates: the inverse
     of spec simplification 3 (`94b7f2f6` changed 5 port functions), and a new invariant conjunct of the kind
     A11 added.

**Acceptance.**

- The gate is green; diff-1 is unchanged and the diff-2 lint is 0; whole-crate verification time is within
  10% of the baseline.
- H: the port declares no ghost field outside the allowed kinds, and the check enforces it. Certificates are
  positions in the log.
- T: the templated part left inside raft-rs is at most about 500 lines, and the reasoning part is not larger
  than the baseline. Mako instantiates the core, at least the send rule and the certificates.
- L: over the inner protocol-level functions, the median M1-full is at most 40. The controlled change touches
  no more functions on the refactored proof than on the baseline.

**Result.** If the acceptance holds, a ghost-log refinement proof costs each implementation three things:
- recording call sites;
- a representation;
- the reasoning about its own code, stated function by function.

Its history is the log and nothing else; the common machinery is proved once. This is the reuse claim
that the acceptance criteria above are intended to support.

**The other case studies** (the same census, 2026-10-13). H carries over, and raft-rs goes first:
- openraft: 11 of its 13 ghost fields are caches of the replay; `next_ctx_g` is a count over the log;
  `rkeys_g` holds host clock readings, which the log does not record.
- libp2p-kad: every node-level ghost field is a cache, the same way.
- smoltcp: nothing outside the log; each record carries the whole post-state.
- Timely: new records are needed (outputs to children, segment ends, the initial pointstamps), and `views`
  stays a cache.
- TiKV 2PC: the log is not stored yet; each command yields a certificate that the top theorem chains.

**Measurement (2026-10-14, at `9d6ebb49`: after H1, H2, H4, L1, the L3 spike, T1–T2 and A15).** Rerun of
`scripts/locality/` (verus 0.2026.10.12; `protocol_level.py` added so the L numbers are reproducible) and
of the ghost-field census, against the 2026-10-12 baseline:

| | Baseline (2026-10-12) | Now | Acceptance |
|---|---|---|---|
| Ghost state beside the log | 8 fields: five cached spec fields, the two certificate copies, `hist` | 5 fields since H3 (same day), none of them a history (`log`, `c`, `universe` ×2, `Snapshot::prefix`); certificates are positions found by marks; the compacted entries are the replay's; `ghost_fields_lint.py` in the lint job | H holds |
| The 125 protocol-level contracts: M1-full, median | 223 | 175 | L (inner median ≤ 40): not met |
| M1-visible, median | 212 | 158 (147 after L1; the 11 that came back are the core's mark definitions: log definitions visible 22 → 33) | |
| Spec definitions visible behind a contract | 68 | 6 (at most 10) | |
| M2-closure, median | 230 | 185 | |
| Templated inside raft-rs | ≈2,020 (ghost operations 472, bookkeeping lemmas 895, recording 268, boilerplate contract lines 229, mechanical proof lines 156) | ≈2,290 (519, 1,040, 267, 317, 151) | T (≤ 500): not met; T3–T5 not done |
| Reasoning about the code, in the glue | action lemmas 372, protocol reasoning 468, batching decomposition 433 | 372, 468, 454 | not larger than the baseline: holds (the 21 lines are the no-marks lemmas for append groups) |
| Log library | `ghost_log.rs`, 2,014 lines, Raft only | `ghost_log_core.rs` 1,254 generic, Raft instance 1,619, generated 94 (and 299 generated writers in the port) | |
| Verification time, five port modules | 797 s (verus 0.2026.10.04) | 761 s (verus 0.2026.10.12) | within 10%: holds |

What the numbers say:
- H2 did what L1 could not. The M1-full of a protocol-level contract fell by 48 definitions because the
  certificate copies left the contracts: `durable`/`pending` carried a certificate struct, its state, its
  hard state and the predicates about them, while a position and a mark are a few definitions. L1 moved
  only what a statement exposes.
- The templated part inside raft-rs grew. T1–T2 moved the generic *definitions* (replay, boundaries,
  segments, the refinement theorem) into the core and generated the field part, while the templated
  *lemmas* (bookkeeping, now 1,040 lines with the mark and certificate lemmas) still live in `coupling.rs`,
  `certs.rs` and `outputs.rs`. T3 is what moves them; it waits for the second instance that needs them.
- The controlled-change replay was not run.

Left of A14 (H3 was done the same day, after this measurement): T3–T5 with the second instance, L2–L3 (L3
stopped at a measured ceiling: `gate_base`/`coupled` would have to split), and the controlled change.

**T6, the composition theorem generic (2026-10-15).** `protocol/ghost_log_compose.rs` (414 lines)
holds what Raft's and Kademlia's compositions shared: `node_cert_from`, the segment views of a closed
log and `lemma_seg_facts` (a segment of a certified log is one action, with a compatible label and
routed sends), the schedule's `count`, the fold `ds_at` with `ds_props` (every node's component is its
log replayed to the start of the segment it runs next), `causal` as the conjunction of a per-segment
environment premise over the fold, and `theorem_compose`. A protocol instantiates `ComposeProtocol`:
its configuration and per-node constants and initial state, its distributed state with the node
projection, `dinit`, `dstep` (one node runs one segment: the new node state, the packets, the history
variables), `dnext`, its own part of the fold invariant (`dinv`), the premise one segment needs
(`admits`), and two lemmas, `lemma_init` and `lemma_step` (a certified segment the environment admits
is one `dnext`). Raft's module (`Raft/ghost_log_compose.rs`, 1,012 → 944 lines) is the instance: what
stays is Raft's (the packet sets with the broadcast rule, the history variables, `lemma_seg_action`,
the routing of a segment's packets inside `lemma_step`), and every name raft-rs and Mako use is kept as
a wrapper, so neither changed (`compose_bridge.rs` calls one new lemma, `lemma_ds_props_node`, to read
the fold invariant in Raft's terms). Kademlia's instance is on `libp2p-kad-fixes` the same day (`890c3aca`),
over the node log (the core's records directly since `218aa450`): a timed model with two model steps per segment (`dnext` is a clock step
followed by a node step, `admits` the clock bound plus the consumed packet in the network in time); its
`compose.rs` dropped its own boundary lemmas, segment views and fold invariant (`../libp2p/first-cut.md`).

**The deferral (2026-10-17).** `src/protocol/ghost_log_defer.rs`: the framework's `Exchange` at the segment level, in
the one form a case study uses. A segment is what it records (`Seg`: opener, writes and sends, label); `seg_holds`
says it holds from a state; `lemma_push_seg` extends a certified, closed log by a segment that holds (through the
group lemmas); two segments `commute` when from every state their writes compose either way and each holds from the
state the other leaves exactly when it holds from the state before; `lemma_swap_segs` exchanges two adjacent
commuting segments, and `lemma_defer` moves a segment logged after a chain back to where it was performed: both
orders certified, same end state. The instance is libp2p-kad's routing-table maintenance (`Kademlia/defer.rs`:
`table_free`, the two frame lemmas, `lemma_maint_commutes`, `theorem_deferred_maintenance`), closing the gap §8.1
rule 2 of the framework recorded. The record-level swap module at the end of `ghost_log_core` stays as the
fine-grained form; no instance uses it.

**The output binding (2026-10-17).** `src/protocol/ghost_log_bind.rs`: an output the implementation hands out is
*witnessed* by a record of its log (`recorded`, `witnessed`; `bound` over a queue of outputs with `need: O ->
Option<Entry -> bool>`, so an output the protocol records nothing for needs nothing; `lemma_bound_grows` /
`lemma_bound_extend` / `lemma_bound_pop`), or the transport's record equals the log's sends projection
(`sends_of`, with the push and marks lemmas). Both are monotone under growth by construction (`extends`: a
witness is a position). libp2p-kad's `sent_ok` / `queue_ok_seq` / `event_ok` (K3-10) and Timely's `sends_of` (R8)
are its instances; raft-rs's `wire_ok` (`ghost_log_wire`, a `Send` per component of a wire message) and its read
outputs (`ghost_log_outputs`, a segment as the witness) are the earlier, protocol-shaped forms of the same idea. 11
lemmas, all instances re-verified unchanged.

**Environment events (2026-10-16).** Timely's Combined model has steps no worker's log can certify:
`RecvCap` (a data message reaches an operator and its capability changes hands) and `Deliver` (the parent
scope puts a record on a scope input) are performed by components outside the verified progress core.
`ghost_log_compose.rs` gained a second fold for such protocols (`ComposeProtocolEnv: ComposeProtocol`,
`theorem_compose_env`): the events of a log are its `Close` records and its *environment marks* (marks
the protocol's `is_env` selects; output and host marks stay passive), a schedule counts events, a Close
event runs `dstep` on its segment (`segno`, with `lemma_close_event_segment` tying the event to the
segment views) and a mark event runs the protocol's `estep` under its premise `eadmits`, which the
protocol's `lemma_estep` shows to be one `dnext` that moves no node's component. The certificate gains
`env_ok` (environment marks sit at closed points), so the fold's node state, the replay to `ev_lo`, is
the same at the end of one event and the start of the next (`lemma_ev_state`: only marks lie between).
The marks are written by a trusted hook at the boundary where the unverified component acts, as
raft-rs's `Ready`/`Persisted` marks are; `eadmits` is what that component is trusted for, in one place,
and the slot a verified version of it would fill with a certificate of its own. The existing
`theorem_compose` and its instances are untouched (31 items verified in the module; Raft's and kad's
instance modules re-verified). The Timely instance landed on `timely-1` the same day (`src/protocol/Timely/ghost_log_compose.rs`, protocol-side since R7, the two trusted hooks, and the discharge of the model's `init` guard from the certificates; `../timely/roadmap.md` §10.1).

**The second implementation (2026-10-15, branch `work/mako-raft-log-refinement`).** Mako's Raft core was moved from the
spec of `d7e04ed7` to `main` at `6ae41008`, that is, onto the common library: two edits in its coupling
(the spec's new `outgoing` field is empty, and the joint-configuration quorum rule reduces to the old
majority rule when it is), `387 verified, 0 errors` as before (`../mako/roadmap.md` §6). What the T
target asks of a second implementation, measured on its coupling (2,271 ghost lines): the library calls
are 4% (127 lines), the views 10%, the segment shapes 11%, the action proofs 64%, other 8%. Mako wrote
no library code of its own even before the move, since it consumed `Raft::ghost_log`'s names, which the
library kept as forwarders; so what the templates remove in a second implementation is the repeated
statements, about a seventh of the coupling, and the action proofs stay where they were. The T target
"how much of its reasoning it no longer writes" has the answer *none*: the reasoning was never
templated. T3 (moving the port's bookkeeping lemmas) stays open with no second instance that needs them:
Mako calls eleven library lemmas (the segment and routing pushes of `ghost_log_local`, through the
forwarders) and none of the port's.

The same day, Mako's proof was made an instance in full (`../mako/roadmap.md` §6): its four ghost-operation
wrappers became the library's `lemma_group_open/set/send/close` in `ghost_log_local.rs` (the proof-form
twins of `ghost_log_node`'s exec operations, for a node whose log is written in ghost code: the first T3
move, and the first library addition a second instance asked for), and its three ghost caches were
replaced by replay views (H1 for Mako; `g_log_` is its only ghost field, so H holds for both
implementations). Mako: 2,714 → 2,560 coupling lines, 383 items, 0 errors, negative controls all seven mutants rejected (B17, B5, B3, B16, B4 and the two relaxed variants, each failing on the named obligation; the baseline copy 383/0).

**Effort.** About 7–9 weeks: H adds about a week to the 6–8 weeks of T and L. H1, the T prototype and L1 are
the decision points.

### A15: raft-rs as an instance of the contract framework (planned 2026-10-14; nothing started)

**Goal.** `../theory/contract-framework.md` states the method as two obligations with named contracts
(`Couple`; `Exchange`/`Segment`/`Close` with `LogInv`), and `experiments/ghost-log/contract-example`
implements them generically in Verus for a toy append service (76 items, five negative controls). A14's
`ghost_log_core.rs` implements the same obligations for Raft under other names. A15 makes them one
library, with Raft and the toy as its two instances, and shows the raft-rs proof is an instance without
changing it. The goal is to show that the toy and raft-rs can establish refinement through the same
proof contracts.

**Audit (2026-10-14): the framework against the raft-rs proof.**

| Framework | raft-rs today | Fit |
|---|---|---|
| `E` with a `Close` record; `boundaries(H)` derived from the records | `Entry` with `Close(label)` and `Mark`; `boundaries`, `last_boundary` (mark-transparent) | Direct |
| `Replay`, `S`, `MatchesSpec(H, s) = Replay(s0, H) == s` | `replay`, `LState`, `coupled: replay(log) == state_view` | Direct |
| `Segment<L>`: `L::pre`, `L::prove`, `Act(a)` | `ActionLabel`; `close_seg`'s requires is `pre`, `action_holds` plus `lemma_action_refines_atomic` is `prove` | Direct, one label type per action |
| `Close` with one segment and an empty plan | `close_seg` plus `lemma_log_inv_push_close` | Direct |
| `LogInv(H)`: a legal action sequence per closed interval | `log_inv`: one action per interval | Raft is the special case; the composition indexes one action per segment |
| The composition theorem of §5.2 | `theorem_log_refines`, generic since 2026-10-13 (`init_ok`, `next`, two obligations) | Direct |
| The boundary contracts of §5.3, several nodes | `ghost_log_compose`, `compose_bridge`, host contracts such as B45 | raft-rs has what the framework leaves open |
| `Couple(c, H)`, the implementation's | `inv_mid` minus the log predicates: `wf`, `gate`, `c_bound`, `coupled`, `role_inv`, `wire_ok`, `promotable_ok` | Direct |
| `Valid(s0, H)` from a per-effect `enabled(x, e)` | Nothing: the local conditions are about the log's shape, not the replayed state (`wf`: a Close's label fits its group's trigger; `routed`: a segment's sends go to the trigger's source) | Raft's `enabled` is `true`; the conditions live in `I(H)`, which the framework allows |
| `I(H)`, the auxiliary history predicate | `wf`, `routed`, `certs_ok_of`, `read_outs_ok_of` | Direct |
| `Exchange`, `Reorder`, `Tau` | None. A multi-entry append is several Close records (`append_groups`); no verified proof swaps | Framework capabilities Raft does not use |
| Marks (`Ready`, `Persisted`), certificates as positions, the restart | None in the framework; the toy closes `Compact`, `Install`, `Stage`, `Crash`, `Load`, `Restore` as `Tau` segments | The framework lacks the host-boundary record kind; with marks, those toy events need no segment at all |
| `observe(s)`, `Obs(F) = obsS(s)` | None explicit: outputs are sends and read outputs, carried by composition | Trivial once `replay == s`; optional in the core |

Two readings of the framework's own batching example exist (`contract-framework.md` §6.2); raft-rs and the
group-commit experiment take the one without exchange, where each record closes its own segment.

**Steps.**

1. **One core.** Merge into `ghost_log_core.rs` what the example's `framework.rs` has and the core lacks:
   a protocol-supplied `enabled(s, e)` with `valid(s0, log)` (Raft: `true`); `Label { Act, Tau }` so that
   a Close may claim a stutter; the swap plan module (`swappable`, `reorder`, `typed_swap`,
   `reorder_correct`) as an optional module over `Entry<P>`; `close_with_path` for a Close that claims
   several actions, derived from the one-action Close by pushing one Close record per action. Keep the
   fixed entry shape (`Recv`, `Tick`, `Set`, `Send`, `Close`, `Mark`): every event of the toy maps onto it
   (`Persist` is a `Set`, the sends are `Send`s, `Receive` is a `Recv`, the storage and crash events are
   marks). Name the pieces as the framework does where the names differ (`Couple`, `Segment`, `Close`,
   `LogInv`, `I`), with the old names kept as aliases until the docs follow.
2. **The toy on the core.** Re-express `contract-example` as an instance of the merged core: the `Model`
   impl becomes a `LogProtocol` impl, the host events become marks (no `Tau` segment, no Close), the two
   batching readings both verified (the exchange one through the swap module). The five negative controls
   stay. This is the proof that one core serves both.
3. **raft-rs as the instance.** Nothing in the port changes; `RaftP` gains `enabled = true`. Prove the two
   bookkeeping facts the framework states and the core did not: `log_inv` is `LogInv` with one action per
   interval, and `close_seg` discharges `Close`. Record the mapping table above in `coupling.md`.
4. **Docs.** `contract-framework.md` §8 points at the core instead of the example's own framework; the
   framework gains the mark record kind and says which conditions live in `I(H)` for Raft.
   Use the framework's contract names consistently in the method description.

**Progress (2026-10-14).**
- Step 1: the core has `enabled` (a `LogProtocol` member) and `valid`, `replay_from`/`valid_from` and
  their concatenation lemma, and the swap module (`swap`, `swappable`, `reorder`, `plan_valid`,
  `lemma_reorder_correct`, `TypedEntry`, `ExchangeWith`, `lemma_exchange`, `lemma_typed_swap`), the
  example's `framework.rs` generalized to `Entry<P>`. Not taken over: the multi-action `LogInv` and
  `close_with_path`. A Close with several actions needs an interval whose actions are a witness
  sequence, which the composition would have to iterate; in the reading without exchange a batch is
  one Close per action, and that is what the toy and raft-rs do. `Tau` is not taken over either: the
  passive events it covered are marks. `RaftP::enabled` is `true`.
- Step 2: the toy is `src/examples/ghost_log_toy` (`model.rs`: `ToyP`, state, fields, labels, marks;
  `image.rs` copied; `server.rs`: the service with `couple`, `inv`, four recording helpers and the
  eleven operations; `path.rs`: the executable path). Each action closes its own segment (`Append` at
  the write, with the acknowledgement entering the specification's network; `Query` at the reply;
  `Deliver` at the receipt); the transmissions and the storage and crash events are marks. The coupling
  says the messages transmitted are among those emitted. 35 items, 0 errors, verified at the first run
  of each module. `scripts/ghost_log_toy_negatives.py` runs five negative controls on a scratch copy (a
  snapshot that loses the sum, a crash that erases the durable image, an inverted query answer, an
  acknowledgement for an entry never appended, a delivery of a message never transmitted): each is
  rejected with one semantic error.
- Step 3: `coupling.md` §5b carries the mapping table; the two bookkeeping facts turned out to need no
  lemma, since the core's `log_inv` is the framework's `LogInv` in the one-action form by definition.
- Step 4 (in the main checkout, `docs/ghost-log/theory/`): `contract-framework.md` lists the mark record
  kind among its objects, says its `Tau` segments are marks in the core, and points its §8 asset table at
  the core, the toy on it and Raft as the other instance. The method description uses the framework's
  contract names and identifies the library shared by both instances.

Steps 1–3 are commit `9d6ebb49` (2026-10-14).

**What this does not do.** It does not move the port's 2,500 lines of code reasoning (the action guards
are `Segment::pre`/`prove` either way), does not change `ghost_log_compose`, and does not adopt the
multi-action `LogInv` in raft-rs (the composition would have to iterate inside an interval for no gain).

**Acceptance.** The gate is green; the port's diff-2 is unchanged; whole-crate verification time within 10%
of the baseline; the toy verifies on the core with its negative controls; `coupling.md` carries the mapping.

**Effort.** About a week: 2–3 days for the core merge, 1–2 days for the toy, a day for the bookkeeping
lemmas and the docs.

### A16: the audit surface (planned 2026-10-17; steps 1–4 and 6 done the same day, 5 assessed, 7 subsumed by 1)

**Goal.** What a human must read to trust the raft-rs theorem is one directory and one generated index,
and it is about 400 lines of raft-rs's own definitions plus the Raft spec; everything else is machine-checked.

**Where the number comes from.** The *audit surface* of a case is the visible closure of its final
theorem (`Raft/ghost_log_compose::theorem_compose`, the port's `inv`, the compose bridge): every
definition the statement depends on, spec functions unfolded, opaque library predicates stopped at
(`scripts/locality/analyze.py::closure`, `stop_opaque`). Measured on `main` `b4c32b8c` for raft-rs:

| Part | Lines | Items | What it is |
|---|---|---|---|
| views (code values as the spec's) | ≈370 | ~60 | `msg_view` 94, `state_view` 18, `entry_view_at` 13, the log's `spec_term_at` / `spec_data_at` / … accessors |
| gate / scope | 144 | 8 | `gate_base` 62, `gate_role` 30, `modeled_msg_type` 17: which executions the theorem covers |
| coupling and certificates | ≈120 | ~15 | `inv` / `inv_mid` 17, `role_inv` 11, `conf_state_matches`, `snapshot_ok_*`, `certs_ok` |
| output / input bindings | 51 | 8 | `reads_ok` / `read_witness`, `wire_ok` / `comps_recorded` |
| trusted contracts (`external_body` ensures) | 219 | 70 | `storage::apply_snapshot` 19, `compact` 15, `snapshot` 9, `config::validate` 11, `try_batching` 9, the shims (sort, random, protobuf accessors) |
| **raft-rs's own, total** | **≈900** | | |
| structural well-formedness (`wf` of the data structures) | 89 | 9 | pulled in by `inv`; structural, not meaning |
| the Raft spec (visible) | 2,839 | 201 | shared with Mako; ≈2.4k hand-written (`raft.rs`, `read_index.rs`, `raft_composite.rs`, `raft_refinement.rs`), the rest generated accessors |
| the protocol-side instance (`Raft/ghost_log.rs`: labels, `action_holds`) | 62 | 18 | |
| the library (visible) | 213 | 44 | shared by the four cases, read once |

Against it: 3.8k port-side proof lines, 17.7k spec-proof lines and 7.3k ported code lines nobody reads for
correctness. The surface is small already; the plan makes it smaller, fixed in shape, and findable.

**Steps.**

1. **The index** (`scripts/locality/audit_surface.py`, half a day). Compute the closure per case, classify
   each definition (views / scope / coupling / bindings / trusted / structural / spec / instance / library,
   by module and a name table kept in the script), and emit `docs/ghost-log/<case>/audit-surface.md`: one
   row per item with its file and line, its category and the one-line doc comment. This is the reviewer's
   entry point. A budget per category goes into the lint job: the surface may not grow without the index
   being regenerated and the growth named in the commit.

   *Done 2026-10-17.* `scripts/locality/audit_surface.py funcs.json raft-rs|kad|timely` writes
   `raftrs/audit-surface.md`, `libp2p/audit-surface.md`, `timely/audit-surface.md` (roots: the composition
   theorem, the port's `inv`, the bridge lemmas; kad adds `poll_k3`, Timely the output theorem and
   `lemma_worker_cert_e`). The budget runs in the rolling job (`scripts/locality/audit_surface_check.sh`:
   a `--no-verify` VIR dump, about 2.5 minutes, then `--check` against the three indexes; a category that
   grew fails the job). The name table placed every item (the `other` row is empty for all three). First
   index, lines of each case's own: raft-rs 940 (views 387, scope 145, coupling 114, bindings 75, trusted
   219), kad 933 (views 162, coupling 110, bindings 170, trusted 491), Timely 742 (views 302, scope 69,
   coupling 25, bindings 45, trusted 301). The views row grew against the table above (387 vs ≈370)
   because the ghost-field accessors and the storage content model are now placed as views rather than
   left unplaced; the total is the same ≈900 plus structural 89.

   *Revised 2026-10-18 (A17, after the outside review of `13644fb5`).* The index as first written stopped
   unfolding at *every* opaque predicate, not only the library's, so a port's own opaque definitions
   (`query_inv`, `maint`, `pq_ok` in kad) and what they name were missing; it did not unfold the trusted
   contracts' names; it had no roots for the public entry points, so the host's obligations
   (`persist_storage_ok`, `apply_ok`, `headroom` on `RawNode`'s API) and the contracts of the traits a host
   implements (`Storage`) were absent; and its `--check` compared line totals only, so an empty function
   list or a new category passed. Now: unfolding stops only at `protocol::ghost_log_*`'s opaque predicates;
   the trusted items' contracts are unfolded; the `pub fn`s of the entry file (and named `_k3` bodies) and
   the method declarations of the host-implemented traits are roots, listed in two new sections with the
   names of their `requires` / `ensures`; a category `obligations` holds what those premises name; the
   check requires every root to exist and compares the definition sets per category (a new category or a
   changed item fails), reporting line deltas beside. The honest figures for raft-rs's own surface: 1,071
   lines (views 361, scope 75, obligations 292, coupling 94, bindings 80, trusted 169; 57 entry points,
   17 `Storage` methods), not 665; the 665 was the closure of the theorem and `inv` alone, which left the
   host's side of the contract out.

   *Second revision 2026-10-18 (A17b, after the review of `859d4c76`).* Three more gaps. (i) The closure
   stopped at the library's trait method *declarations* (`LogProtocol::action_holds`,
   `ComposeProtocol::cfg_ok`), so the protocol instance's implementations, what `RaftP` / `KadNodeP` /
   `TimelyP` say a segment is and what a configuration needs (`no_zero_cycle` in Timely's `cfg_ok`), were
   not indexed: a reviewer read the framework's interface and not the instance. Now each case names its
   instance type and a declaration reached stands for that type's implementation (`trait_impls`, matched by
   the impl's `Self` type in the VIR). (ii) The check compared the definition sets per category but not the
   two tables it had just added: deleting the entry-point or host-contract section passed. Now the tables
   are compared too, by name, file and the names of their `requires` / `ensures`. (iii) `Ready::messages` /
   `take_messages` / `persisted_messages` and `LightReady::take_messages` had no postcondition binding
   their result to the certified outbox (`spec_light_messages`), so a reviewer read their bodies; they now
   ensure it (`spec_messages`, `spec_persisted_messages`). Also: the trusted-manifest scanner now takes
   `assume(..)` in a proof body as a kind (Timely's D6-1 gate was unlisted), and the rolling CI job checks
   out the full history, which Mako's `verify.sh` needs (`git archive` of the frozen spec commit). The own
   figures: raft-rs 1,090 (the getters' contracts), kad 1,347, Timely 804, Mako 375 (the receiver's column).

2. **One directory** (`src/ports/raftrs/surface/`, a day). The semantic definitions move out of
   `coupling.rs` (4.7k lines, mostly proof) and the exec files into four files that hold nothing else:
   `views.rs` (the views and accessors), `scope.rs` (the gate), `couple.rs` (`inv` in the framework's shape,
   `Couple ∧ LogInv ∧ bindings ∧ wf`), `bindings.rs` (`wire_ok`, `reads_ok` with their `need`
   predicates). Proofs stay where they are and import. Pure moves and re-exports; the port re-verifies
   unchanged. `wf` stays with its data structure but is named in `couple.rs` as the structural clause.

   *Done 2026-10-17.* `src/ports/raftrs/surface/{views,scope,couple,bindings}.rs` (509 / 221 / 157 / 176
   lines, spec functions and the one axiom only). Moved by a script from the VIR extents: every spec
   function of the surface that lived in `coupling.rs`, `alpha.rs`, `rankidx.rs` or `outputs.rs`, plus
   `alpha.rs`'s remaining vocabulary (`gated_*`, `entry_view`, `ents_view`) and `outputs.rs`'s remaining
   definitions. `coupling.rs` (4,670 → 4,047 lines), `alpha.rs` and `outputs.rs` keep the proofs and
   re-export the names, so every existing path resolves; `rankidx.rs` is gone (its three functions are
   in `views.rs`; `certs.rs` imports from there). The proof-side invariant variants (`inv_core`,
   `inv_mid_no_outs`, `inv_but_wire`, the frames, `snapshot_applied`) stay in `coupling.rs`: they are
   steps of the proof, not the statement. Pure move: the index is unchanged in every category (940 own
   lines); the port re-verifies as it was (surface + `alpha` + `outputs` + `certs` 41/0, `coupling` +
   bridge 145/0 at rlimit 10). Where the surface now sits: views 293 of 387 lines in `views.rs` (the
   rest are the log and storage accessors with their structures, `raft_log.rs` 52, `storage.rs` 7, …;
   step 7), scope 144 of 145 in `scope.rs` (`synchronous` in `storage.rs`), coupling 77 of 114 in
   `couple.rs` (`raft.rs` 25: `store_hs_core_ok`, `wf_sans_promotable`, `promotable_ok`; `raft_log.rs` 7),
   bindings 75 of 75 in `bindings.rs`.

3. **Views from a schema** (one to two days). `msg_view` (94 lines of `match` over the protobuf message)
   and the entry / log accessors are generated from a mapping table, as `Raft/ghost_log_fields.rs` is
   generated from `ghost_log_schema.json` today (`scripts/ghost_log_gen.py`): a `view_schema.json` says,
   per wire message type, which spec message it is and which field reads as which (with the view function
   to apply: `rank_of`, `entry_view`, …). The table is what the reviewer reads; the generator is shared and
   trusted once. Expected: views ≈370 → ≈100 lines of table plus ≈50 of hand-written exceptions
   (`modeled_msg_type`'s shapes, the conf-change codec).

   *Done 2026-10-17 (first pass).* `src/ports/raftrs/surface/view_schema.json` (65 lines): the 14 fields
   of `state_view` (expression, raft-rs site, view convention) and the 9 readings of `msg_view` (the spec
   message each wire type reads as, its fields' expressions, a line of notes). `scripts/views_gen.py`
   writes `surface/views_gen.rs` (`msg_view`, `state_view`; 131 lines, the record literals verbatim, so
   the port re-verifies as it was) and `views.md` (47 lines: the two tables `coupling.md` §1 and §2.1 kept
   by hand, now from the same source as the code); `--check` in the lint job. In the index the two are
   `views-generated` (109 lines, read as the tables); hand-written views 387 → 275, of which 232 in
   `views.rs` (the codec and conf-change shapes ≈100, `msg_view_at` / `msg_view_count` / `ci_view` 42,
   the read views 20, the rank and id views) and 43 accessors with their structures (`raft_log.rs`,
   `storage.rs`, `ghost_fields_gen.rs`, `read_only.rs`; step 7). The case's own: 777 → 665, plus the two
   tables (93 + 47 lines). The schema is a table of expressions, not of field names with a fixed view
   function as planned: the field expressions are too varied (conditionals on entry presence, the
   snapshot's `Option`, the read context) for a column of view functions, and the gain is the same, one
   source read as a table. Not generated: `msg_view_at` (the i-th component) and the codec views; the
   entry / log accessors are step 7.

4. **The gate as a feature table** (half a day). `gate_base` / `gate_role` list the configurations and
   message shapes inside the gate as conjunctions; the same content, as a declared list of covered and
   excluded features with the B-row that explains each exclusion, generates the predicates. The table is
   also the paper's "what is outside the gate". Expected: 144 → ≈40 lines read.

   *Done 2026-10-17.* `src/ports/raftrs/surface/gate_schema.json` (59 lines): the 26 clauses of `gate_base`
   and the 6 of `gate_role`, each with an id, a kind (15 feature gates, 17 state invariants), its Verus
   expression verbatim, one line of explanation and the B row or item that explains it; the 10 modeled
   wire types with their reading, the unmodeled ones with why. `scripts/gate_gen.py` writes
   `surface/scope_gen.rs` (`gate`, `gate_base`, `gate_role`, `modeled_msg_type`; 119 lines, the
   conjuncts unchanged, so the port re-verifies as it was) and `gate.md` (93 lines: the clause tables,
   feature gates apart from invariants, and the message types); `--check` in the lint job. In the index
   the generated predicates are a category of their own (`scope-generated`, 90 lines, read as the table);
   hand-written scope is what is left in `scope.rs`, the shapes of a gated change and of a gated
   `ConfState` (32 lines, 5 items). The reviewer reads `gate.md` instead of the two predicates: 144 lines
   of conjuncts → a 32-row table plus 32 lines of shapes. The case's own, with the table counted as its
   93 lines: 890 → 777 + 93 = 870; the gain here is legibility (each clause named, classified and
   explained, the feature gates separable for the paper), not much size. The invariant clauses are step
   5's question: which of the 17 are consequences of `inv`'s core rather than conjuncts.

5. **Coupling slimming** (one to two days, the uncertain one). The clauses beside `replay == state_view`
   (`role_inv`, `conf_state_matches`, `snapshot_ok_*`, the `_sans_promotable` split, `conf_applied_floor`,
   `c_bound`) exist because the view reads ghost fields or because a fact of the code is needed at every
   boundary. For each: can it be a consequence (a lemma from `inv`'s core) or a clause of a view, instead
   of a conjunct a reviewer has to understand? Mako's `ginv` is the target shape: one equation plus the
   bindings. Expected: ≈120 → ≈40.

   *Assessed 2026-10-17; two reductions identified, both deferred.* The coupling row after steps 2–4 is
   114 lines in 20 items. Three of them were misplaced by the name table and are now where they belong:
   `store_hs_core_ok` (12 lines) is the body of the gate clause `store-hard-state` (B42), so scope;
   `wf_sans_promotable` / `promotable_ok` (13) are the structural `wf` split around `promotable`, so
   structural. What is left (89 lines, 17 items): `inv` and its two mid variants (21: the conjunction
   itself), `coupled` (3: the equation), `role_inv` (11), `c_bound` (6), the snapshot and configuration
   predicates (`snapshot_ok*` 17, `conf_state_matches` 8, `log_conf_free` 3, `conf_applied_floor` 5,
   `prefix_ok` 4, `dummy_term_known` 4, `compacted_floor` 3), `certs_ok` (4). Of these, two are
   conjuncts that could be definitions: (a) `c_bound` ties the ghost constants `c` to the universe;
   with `c` a spec function of the universe instead of a ghost field (the H line's direction: one ghost
   field fewer), `c_bound` is true by definition. About 190 `c@` uses to rename, 35 `c_bound` sites to
   drop; a mechanical half-day plus re-verification of `raft.rs`, `raw_node.rs`, `coupling.rs`. (b) The
   first two clauses of `role_inv` (a candidate's `votes_g` is the tracker's tally, a leader's `match_g`
   its match table) are the role-frozen views V1/V2 stated as equations; folding them into `state_view`
   (`votes_granted: if Candidate { votes_view() } else { replay.votes_granted }`) makes them consequences
   of `coupled`. Every proof that establishes `role_inv` (33 sites) and every unfolding of `state_view`
   changes; a day with rlimit risk. Together they would take the row to ≈70; the rest are definitions
   the views and the gate need, not conjuncts to argue away. Neither is started: the gain is 17 lines,
   and the proofs they touch are the port's largest. Mako's one-equation shape is not reachable here
   because raft-rs keeps the tally and the match table in the tracker in some roles and not others; the
   role-frozen views are that fact, wherever they are written.

6. **Shrinking the trusted contracts** (two days). Verify the bodies that are trusted only for lack of
   time: `storage::apply_snapshot`, `compact`, `snapshot`, `config::validate`, `try_batching` (their
   ensures then stop being trust and become theorems); keep a `trusted.txt` manifest as Mako's
   `verify.sh` does, checked by the lint job: every `external_body` / `assume` of the port is listed with
   its reason, and the list only shrinks. Expected: 219 → ≈100 lines, all of them shims or host axioms.

   *Done 2026-10-17 (first pass).* `src/ports/raftrs/surface/trusted.txt` lists every `external_body`,
   `assume_specification`, `uninterp` and `admit` of the port (77 items on 69 lines) with its reason;
   `scripts/trusted_manifest_lint.py` runs in the lint job and fails on an unlisted trusted item or a
   stale line. Verified: `storage::apply_snapshot`, `compact` (through a `vec_drain_front` one-liner),
   `snapshot` (the metadata built and set; `port-audit.md` §6.22) and `Config::validate` (its messages
   from a by-code helper, as `cc_error`; it now states the `election_tick <= usize::MAX / 2` bound its
   doubling needs, which `Raft::new` already required). `try_batching`, `request_snapshot` and
   `send_request_snapshot` stay trusted as paths outside the gate (`send_pre` requires `!batch_append`),
   named as such in the manifest. Trusted lines in the index: 219 → 169 (70 → 68 items); the case's own
   940 → 890. What remains is the protobuf codegen replacement (`eraftpb.rs`, 36 items, 81 lines: field
   accessors whose bodies are `mem::take` / `Option::take`), the shims (14 items, 36 lines), the two
   logger constructors, the `&mut`-returning accessors and the outside-gate paths. The ≈100 target needs
   the accessors modelled otherwise (step 3's schema could emit them), not more proofs.

7. **The spec's accessors apart** (half a day). The generated `arrow_*` accessors are listed separately in
   the index so that the spec's hand-written 2.4k is the figure quoted; the model-checkable twin
   (`spec/raft-spec.md`) is the spec's own audit aid and is out of this item's scope.

   *Subsumed by step 1 (2026-10-17):* the index has had `spec` (2,136 lines, 182 items, hand-written) and
   `spec-generated` (703 lines, 19 `arrow_*` accessors) as separate rows from the first run; the figure
   quoted is the hand-written one.

**Order.** 1 → 2 → 6 → 4 → 3 → 5. The index first, so every later step is measured; the directory next,
so the moves are done before the generators change what is in it; the trusted manifest third, because it
is a lint rule and catches regressions while the rest proceeds.

**Target.** raft-rs's own surface ≈900 → ≈350–400 lines, in `src/ports/raftrs/surface/` plus
`trusted.txt`, indexed by `docs/ghost-log/raftrs/audit-surface.md`; the same script run on Mako, kad and
Timely, whose surfaces (kad ≈466 + 491 trusted, Timely ≈611 + 301) get their own indexes, and whose
directories follow when raft-rs's shape has settled. *Mako followed the same day* (`../mako/roadmap.md` §7:
index, `core/src/surface/`, manifest, the gate and the state view from schemas; own 333 → 273 + two tables).

**What this is for.** The claim in the paper is not "nobody reads proofs" (any machine-checked proof gives
that) but "what a human reads is a fixed, small, findable interface: views, scope, coupling, bindings,
trusted contracts, and the spec". The index makes it measurable; the directory makes it findable; steps 3
to 6 make it small.

### A18: the run theorem (planned 2026-10-30; branch `run-theorem`, worktree `.claude/worktrees/run-theorem`)

**Why.** `theorem_compose` (`src/protocol/ghost_log_compose.rs`) concludes that N certified logs form a
behavior of the distributed model under any schedule with `sched_ok` and `causal`. Both premises are
stated over the whole fold, and nothing proves that a real run has such a schedule; that step has been an
argument in prose (`composition.md` §3, the A6 host). Two of the models also tie every node's clock
reading to one global clock: `sched_ok` in Kademlia and TCP asks the readings of all nodes not to decrease
along the schedule, and Kademlia's `timely` compares a receiver's reading with the sender's. The
implementations have no global clock: each node reads its own `Instant`, whose origin is arbitrary. So the
distributed results of those two cases hold only for runs whose clocks agree with the causal order.

**Goal.** Replace the fold-level premises by per-call contracts, and prove the rest. A run is described by
the nodes' logs, taken at call boundaries (a call in progress counts to its end), and, for every closed
segment, the real time at which the call that made its opening record began (its *stamp*, a ghost value
no node reads). That call starts after the packet the segment consumes arrived and before any packet the
segment emits leaves, whatever order the call gives the emission and the ghost records. What stays trusted is a statement about one call or one packet:
- **C1, one segment at a time.** Along one node's log the stamps do not decrease.
- **C2, the network.** Every packet a segment consumes was emitted, addressed to the consumer, by a closed
  segment of some node whose stamp is smaller: no forgery, no misrouting, delivery after sending. Loss,
  duplication and reordering stay allowed.
- **C3, the clock (timed models only).** A node's clock reading is the real time plus the node's own
  offset; a bound on the drift, if a theorem needs one.
- **C4, delay (only where a theorem needs it).** Delivery takes at most `delta` of real time. Today only
  Kademlia's record-lifetime bound uses it.

`theorem_run`: certified logs and a run with C1–C2 (C3–C4 where used) have a schedule that runs every
closed segment exactly once, with `sched_ok` and `causal`; `theorem_compose` then gives the behavior. The
schedule is the stamps' order, merged node by node (ties to the smaller node id). One implementation
obligation appears: for C2 to hold at every call boundary, the segment that records a packet must be
closed by the end of the call that sends the packet. A node that crashes between the send and the
record leaves that packet unexplained. Each case states how its code meets this.

**Steps.**
1. **A18-1, the library** (`src/protocol/ghost_log_run.rs`). `RunProtocol: ComposeProtocol` (the packet a
   segment consumes, the packets it emits, membership in the model's network, an optional node-local
   scope condition; three lemmas: an emitted packet is in the network after the step, the network keeps
   its packets, a segment whose packet is in the network and whose node meets the scope is admitted);
   `run_ok`; the merged schedule; `theorem_run`. Untimed.
2. **A18-2, smoltcp.** The two-endpoint model without the global clock: S1–S3 compare only one
   endpoint's own readings (`spec.md` records the change; S4 brings time back with C3). `TcpP:
   RunProtocol`, with "each endpoint opens once" as the node scope; `theorem_port_run`. Check where
   `dispatch` closes its segment relative to `emit`.
3. **A18-3, Raft: raft-rs and Mako.** `RaftP: RunProtocol`; restarts in the run (A11's certificates); the
   Ready messages and the persisted messages against the send-after-close obligation; Mako's host
   boundary.
4. **A18-4, Kademlia.** The real-time model: the global clock becomes real time, a node's reading is real
   time plus its offset (C3), `timely` is real delay (C4); the lifetime bound restated in real time (the
   wire carries a relative TTL, so the offsets should cancel; to be proved); the library theorem's timed
   variant (the stamps are the real times, so the clock clause of `admits` follows from the order).
5. **A18-5, OpenRaft.** `RaftOR` as an instance; the send-after-close obligation is the tickets' release
   condition; F-O1's finding row is the known exception.
6. **A18-6, Timely.** Environment marks stamped and merged with the segments (`ComposeProtocolEnv`); the
   nested-scope interface assumptions stay.
7. **A18-7, documents.** The composition sections of `contract-framework.md` and `verification-guide.md`,
   each case's composition notes, the trusted lists; a proposed rewording of the paper's
   `ValidSchedule` paragraph for the user.

**Gates.** After A18-2, A18-3, A18-4 and A18-6 (whole crate, default rlimit, empty trigger-note table).

**Progress.**
- *A18-1 done (2026-10-30, `7b703d98`).* `src/protocol/ghost_log_run.rs`: `RunProtocol`, `run_ok`, the
  stamps' schedule (`pick`, `merge`: at every step the node whose next segment began first, ties to the
  smaller id), `theorem_run`. Causality is proved step by step: the prefix before a step is a schedule the
  composition theorem accepts (`lemma_admitted_at`), and a consumed packet's sender segment ran earlier
  because the stamps would otherwise have picked it first. 17 items, 0 errors, no trigger notes.
- *A18-2 done (2026-10-30).* smoltcp: the two-endpoint model has no global clock (`dist.rs`: an
  endpoint's step carries its own reading; `stream.rs` and `compose.rs` follow, one model step per
  segment); `TcpP: RunProtocol` with "each endpoint opens once" as the scope (`opens_once`);
  `theorem_run_streams` and the port's `theorem_port_run` (two coupled sockets and `run_ok` give S1–S3
  both ways; `net_contract` is now derived). `dispatch_send` appends its segment right after `emit`
  returns `Ok` (on `Err` the log must stay as it was), so the call-boundary reading is the one that
  holds; a crash between the two lines is outside, as any crash is for smoltcp. TCP compose 18 items,
  smoltcp socket 221 items, 0 errors, no trigger notes. Gate at `676d5ab0`: format, lint, rolling (7,172
  verified, 0 errors, 0 trigger notes), test and drift pass (the test job raced on the fresh worktree's
  DPOR checker build and passed when rerun alone).
- *A18-3 done (2026-10-30).* `RaftP: RunProtocol` (the consumed packet is the trigger's, the emitted ones
  are `seg_pkts`, the network is the model's set, no scope) and `theorem_run_safety`; raft-rs's
  `theorem_run_read_output`; Mako's `theorem_mako_run_safety`, for which Mako's spec pin moved from
  `1bb2f142` to `2915cec7` (`../mako/roadmap.md` §8: the Raft spec files unchanged, both patches apply).
  C2 holds for raft-rs at every point of a run, crashes included, because a message leaves only after
  its `Send` is in a persisted certificate (`composition.md` §7); Mako's shell sends a reply's messages
  after the call returns. Raft compose 26, raft-rs bridge 8, Mako 413 verified, 0 errors. Gate at
  `19086ab7`: format, lint, test, Mako, drift pass; rolling verified 7,177 with 0 errors and 0 trigger
  notes but failed raft-rs's audit-surface check (the new root `theorem_run_read_output`), regenerated in
  `6459e08c` (all three indexes then match on the same VIR).
- *A18-4 done (2026-10-30), simpler than planned.* Kademlia's model loses its global clock as TCP's did:
  a node's step carries its own reading and a packet its sender's (`dist.rs`); every distributed proof
  passed the global `now` only to the per-node lemma, so they change only in name. `timely` stays as it
  was, as a per-packet contract of the run (`timely_log`, the node scope): the receiver's reading at the
  receipt is at most the sender's reading at the sending plus Δ, which on two real clocks bounds the delay
  plus the receiver's clock lead. The lifetime bound is then the mixed-clock statement it always was, and
  needs no offsets. The planned real-time model with per-node offsets would separate delay from skew
  (the TTL on the wire is relative, so the offsets should cancel); it is not needed for any current
  statement and is left as a refinement. `KadNodeP: RunProtocol`, `compose.rs::theorem_run`, the port's
  `Behaviour::theorem_port_run`. Kademlia protocol modules 101 items, the port's `behaviour` 218, 0
  errors, no trigger notes. Gate at `83fb9f65`: format, lint, test, rolling (7,178 verified, 0 errors, 0
  trigger notes, all three audit indexes match), Mako (413, verify ok), drift pass.
- *A18-5 done (2026-10-30).* `RaftOrP: RunProtocol` (as Raft's), `theorem_run_safety` in
  `RaftOR/ghost_log_compose.rs`, `theorem_run_openraft_read_output` in openraft's bridge. C2 is met by
  openraft's IOMatch (a sent message is raw-recorded in a closed segment by the time it leaves; a held
  reply after the settle that releases its ticket) except at F-O1's message, which finding row 3 excludes
  (`../openraft/roadmap.md` §0.3). 34 items, 0 errors. Gate at `b1f2ee4c`: format, lint, test, rolling
  (7,183 verified, 0 errors, 0 trigger notes, the three audit indexes match), Mako, drift pass.
- *A18-6 done for the progress channels (2026-10-30; the user chose this scope).* Timely's network is
  not grow-only: progress updates travel on FIFO queues and are taken once, capabilities sit in a pool
  and are consumed. `theorem_run` does not apply as it stands, so the library gained the stamps'
  schedule on its own (`stamp_sched`, `stamps_ok`, `lemma_stamp_sched`: it runs every item once, in each
  node's order, and an item with a smaller stamp than the one a step runs has run before that step), and
  `src/protocol/Timely/run.rs` proves over it that the fold's queues are the updates sent and not yet
  received, so a receive under the per-channel contract `fifo_ok` finds its update at the head.
  `theorem_run_timely`: the FIFO-head part of `causal_t` is derived; G5, G16 and the capability pool stay
  a premise over the run's schedule (`iface_t`), as the operators' and the parent's interface contracts
  (`../timely/roadmap.md` §0.2). Library 18 items, Timely run 15, 0 errors. Gate at `35b25718`: format,
  lint, test, rolling (7,199 verified, 0 errors, 0 trigger notes, the three audit indexes match), Mako,
  drift pass.
- *A18-7 done (2026-10-30).* `../theory/contract-framework.md` §5.4 (the run theorem, C1/C2, the
  send-after-close obligation and how each case meets it), `../verification-guide.md` (use `theorem_run`
  rather than leaving `sched_ok`/`causal` as premises; the library table), `../README.md` §2's library
  table. The paper's `ValidSchedule` paragraph is the user's to reword; a proposal went with the report.
- *A18-2b (2026-10-30).* smoltcp's `dispatch_send` records the emission before `emit` and takes the record
  back on `Err` (`../smoltcp/port-audit.md` §5.20), which closes the one crash window C2 had; the socket
  module verifies unchanged (221). `../theory/contract-framework.md` §5.4 gained the two halves of C2 (the
  IOMatch proofs, the host contracts) and why C1 holds for logs whose order is not the calls' order
  (OpenRaft's certified log in opening order, Kademlia's deferred maintenance).

**End state.** Every case's distributed theorem holds for every run that meets C1–C2 (and C3–C4 where its
statement uses time), with no premise over the whole fold. What is still trusted: C1, C2, C3, C4 where
used, and deployment facts such as a common initial configuration.

### A19: the step template (planned 2026-11-05, done 2026-11-06; built on branch `raftrs-step-template`, fast-forwarded into main the same day)

**Why.** The paper states one contract for every code step (`Reflex/Figure/framework-template.tex` (b)):
`requires StepInv(c, io, H)`, `ensures StepInv(c', io', H') && H.is_prefix_of(H')`, with `StepInv` the
conjunction of StateMatch, IOMatch and LogLegal, and it tells the auditor to check two things: the three
predicates, and that the contract sits at every code boundary. The port met it only in part. Every complete
operation of `RawNode` required and ensured `wf()`, which carries `Raft::inv`: StateMatch is `coupled`,
LogLegal is `log_inv` with `fully_closed`, and IOMatch is there for the outputs still inside the node
(`wire_ok` for the queue, `read_outs_ok`, `certs_ok`). But:
1. each method wrote the common clauses by hand, so "the contract sits at every boundary" was a reading of
   27 signatures;
2. no method stated `H ⪯ H'` (`log_grows`): no function of `raft.rs` above the ghost operations promised it
   (two did: `reset`, `become_follower`);
3. IOMatch stopped at the node's edge: once `ready` handed a message out, `wf` no longer mentioned it (only
   `ready`'s own postcondition did), and the receive half, "every recorded `Recv` reads a message the node
   was given", was in no contract at all; the body's `open_recv_if(.., msg_view(m))` was the evidence.

**Goal.** One macro writes the common clauses at every complete operation; `H ⪯ H'` is proved there; `wf`
carries IOMatch over the node's lifetime, both halves.

**What a step is.** A method that takes the node from `wf` to `wf`: the 24 public methods of `RawNode` that
do, and the three private ones `ready` and `advance` are built from (`gen_light_ready`, `commit_ready`,
`commit_apply`). Not steps: the constructors (they establish `wf`), the two methods outside `verus!`
(`propose_conf_change`, `apply_conf_change`: unverified, as before), and the handlers inside `Raft`. A
handler starts from `inv_mid` with its caller's group open (`handle_append_entries` and the rest), so
stating `inv` before it would be false; the handlers get the growth and receive clauses below, not the
template.

**Steps.**
1. **A19-1, the macro.** `step_contract!` (`surface/step.rs`, on the audit surface) wraps a method written in
   ordinary Verus syntax and puts `old(self).wf()` and `self.wf(), log_grows(old(self).raft.log@,
   self.raft.log@)` in front of the method's own clauses. A `macro_rules!` token muncher: it sorts the
   tokens after the parameter list into the signature's tail, the method's own preconditions and its own
   postconditions; the body is the last token tree; signature and body pass through unchanged. The crate's
   `recursion_limit` is 512 (one expansion per token tree; `ready`'s contract is the longest). The diff-2
   lint reads the wrapper lines as structure (`port-audit.md` §7).
2. **A19-2, the growth.** `log_grows(old(self).log@, self.log@)` on every function a step reaches that can
   write the log, down to the ghost operations, and in three loop invariants. Three handlers can drop
   their caller's empty opener (a pre-vote win, an ignored message), so their growth is stated from the log
   under it: `poll` and `step_candidate` from `l0`, `step_leader` from `l_entry` when the opener dangles;
   `settle` states it unless it rolled back. Proved by two broadcast groups in `protocol/Raft/ghost_log.rs`:
   `group_log_grows` (reflexivity, transitivity, a dangling opener's log grew from the one under it; for
   `raft.rs` and `raw_node.rs`) and `group_log_grows_push` (and a push grows the log; for `coupling.rs`,
   the only module that writes the log). The push rule is kept out of `raft.rs`: chained back along a long
   log it cost the large handlers their rlimit.
3. **A19-3, IOMatch's send half.** `RawNode.sent` (ghost): every message handed to the host, appended where
   the outbox leaves the node (`gen_light_ready`, which `ready` and `advance_append` share); `wf` gains
   `sent_ok` (`surface/bindings.rs`): each one's components are `Send`s of the log. Kept through every step
   by the growth (`lemma_sent_ok_grow_auto`, `outputs.rs`).
4. **A19-4, IOMatch's receive half.** `RawNode.recvd` (ghost): every message handed to `step`, recorded on
   entry; `recv_base`: where this incarnation's log began (a restarted node's log carries the receipts of
   its earlier life). `wf` gains `recvd_ok`: every `Recv` recorded since `recv_base` reads one of them
   (`recv_reads`: its source is the sender, its message one of the message's readings, `msg_view_at` or
   `ci_view`). Below `RawNode::step`, a second per-call clause: a function handed a message `m` states
   `recvs_of(u, old, new, m)` (every `Recv` it adds reads `m`, and none when `m` is not a modeled wire
   message: `recv_modeled`, moved to the surface); a function handed none states `no_recvs`. Five
   proof sites name a receipt: where a handler opens one (`step`, `handle_read_ack`,
   `maybe_commit_by_vote`) and where a handler starts with its caller's open (`step_leader`,
   `step_candidate`); `lemma_append_groups_recvs` covers the accept rewrite's per-component receipts. The other `RawNode` entries step only local messages (`propose`, `campaign`, `read_index`,
   ...), so they add no `Recv`: `recvd` stays as it was.

**The I/O record and A14's H.** A14 made the ghost log the node's only history: a value that depends on
what the node has done is read from the replay, not kept beside it (`scripts/ghost_fields_lint.py`). The
I/O record is the one exception, and a principled one: it is the side IOMatch compares the log with. Read
from the log, IOMatch would hold by definition. So `sent`, `recvd` and `recv_base` are allowed as a kind of
their own ("I/O record: what crossed the node's API"), and only two places write them: `RawNode::step` on
entry and `gen_light_ready` where the outbox leaves.

**Results (2026-11-06).** All four steps done. Verified with the rolling shim (`verus-1018`), module by module at
the default rlimit: `ports::raftrs::raft` 138 verified, 0 errors; `protocol::Raft::ghost_log`,
`protocol::ghost_log_wire`, `ports::raftrs::{coupling, outputs, surface::bindings, raw_node}` 306 verified,
0 errors; 0 auto-chosen triggers. Gate at `2bf268d2` (2026-11-06): format, test, lint, rolling (the whole
crate: 8,743 verified, 0 errors, 0 trigger notes), drift and Mako pass. The diff-2 lint and the ghost-field lint
pass (both with the rule changes
above); the audit-surface index is regenerated (bindings +3: `sent_ok`, `recvd_ok`, `recv_reads`; `log_grows`
joins the instance and library rows; the 24 entry points' clause lists change; kad, Timely and TiKV
unchanged).

What it cost, against the A18 tree (`git diff 0cf73915 -- src`, 679 lines added, 104 removed):
- the macro: 66 lines (`surface/step.rs`, half of it documentation), and per method one wrapper line and one
  closing line; the two common clauses leave 27 signatures;
- the growth: 59 functions state it (42 in `raft.rs`, two of which already did, 17 ghost operations in
  `coupling.rs`), three loop invariants, three handlers restated from the log under their caller's opener; three
  broadcast lemmas (reflexivity, transitivity, a dangling opener) and the push rule kept to `coupling.rs`;
- IOMatch's send half: one ghost field, one `wf` conjunct, one append in `gen_light_ready` with a 10-line
  proof, one broadcast lemma;
- IOMatch's receive half, the larger part: 56 functions state `recvs_of` / `no_recvs`, four loop invariants
  and five proof sites name a receipt, the library's emission lemmas and a new `append_groups` lemma say "no
  other receipt", twelve broadcast lemmas in `outputs.rs`. The two predicates are opaque, read through those
  lemmas: unfolded, `step_candidate` ran out at the default rlimit and at 30; opaque (and with `poll`'s clause
  fixed) it verifies at the default. Which of the two changes its rlimit needed was not isolated;
- rlimits: `handle_append_entries` 300 → 500 (fails at 300, passes at 400), `lemma_comp_guards` 30 (a known
  cliff, tipped by the module's larger broadcast set). Nothing else moved.

One existing contract was looser than its code: `settle` did not say that a closed log is left as it is, so a
caller could not rule out a rollback past its own records (`step_leader` and, through it, `Raft::step` ran out
of rlimit on that). It now says so. Not a code issue. (The `poll` fix mentioned above is ours: a first version
of its pre-candidate receive clause dropped the growth fact the chaining rules need.)

**What the template does not cover.** The constructors establish `wf` (they are not steps); the two methods
outside `verus!` carry no contract; the handlers inside `Raft` start from `inv_mid` and keep their own
contracts, with the growth and receive clauses added. The I/O record is written by ghost code at the API
boundary (`RawNode::step` on entry, `gen_light_ready`): that the record is the real I/O is what a reviewer
checks there, two lines, as the paper's IOMatch assumes of its I/O layer.

### A20: the run model (planned 2026-11-11; branch `run-model`, worktree `.claude/worktrees/run-model`)

**Goal.** A18's run theorem takes `run_ok` (C1, C2, the case's scope) as trusted. C1 and C2 mention segments,
closed logs and stamps, so part of what they assume is about the verified code. A20 derives C1 and C2 from
the per-call facts the step contracts already prove and three properties of the physical world, so that what
stays trusted is only:

- **P1, one call at a time:** a node's calls do not overlap (call `c` starts at `ts[c]`, ends at `te[c]`,
  and `te[c] <= ts[c + 1]`);
- **P2, the network:** a message handed to a node was addressed to it and left its sender before it arrived;
- **P3, the host:** a call's input arrived before the call began, and the host sends a message only after the
  call that handed it out has returned.

P2 and P3 enter the model as one premise (`net_ok`): every message handed in to a call of node `i` is
addressed to `i` and was handed out by a call of some node that ended before the receiving call began.

**The per-call facts** (proved per case, from the step contracts): the log, the handed-out record (`sent`)
and the handed-in record (`recvd`) only grow; at every call boundary every handed-out message is recorded
in the log (IOMatch, send half), and every `Recv` reads a message handed in by then (IOMatch, receive half);
a fresh node has handed in nothing.

**The proof of C1 and C2.** A segment's stamp is the start of the call that recorded its first record that
is not a mark (`first_pos`; not `seg_lo`, which may be a mark an earlier call recorded at the boundary). C1:
`first_pos` grows along the log, and so does the call that recorded it. C2: a consumed packet's `Recv` sits
at or before `first_pos` (W1 puts the trigger after the boundary's marks); it reads a message handed in by a
call no later than the stamp's; `net_ok` gives the call that handed it out, ending before; the send half puts
its `Send` in the sender's log by then, inside a closed segment whose first record is no later. A
protocol supplies the bridge between its wire messages and its packets (`ExecBridge`): what a `Recv` reads,
what recording a wire message means, where it goes, and that a recorded wire message read by a consuming
segment is emitted by the sender's closed segment that holds the `Send`.

**Steps.**
- **A20-1, library** (`src/protocol/ghost_log_exec.rs`): `first_pos`, the trigger position, `NodeRun`,
  `node_ok` / `timing_ok` / `net_ok`, the stamps of a run, `theorem_exec_run_ok` (`run_ok` holds) and
  `theorem_exec_run` (with A18's `theorem_run`).
- **A20-2, raft-rs per-call I/O facts:** the step template states that `sent`, `recvd` and `recv_base` only
  grow (today only `step` and `ready` say anything about them); `sent_ok` keeps the sender's id; `recvd_ok`
  keeps that the message read is modeled and that the reading is one of its recorded components.
- **A20-3, raft-rs bridge:** `ExecBridge<RaftP>` over the port's `Message` (reads = `recv_reads`, recorded =
  `comps_recorded_in` with the sender's rank, destination = the rank of `to`); the consumed trigger is a
  `Recv`; a component's `Send` lies in a closed segment that emits the packet (direct sends by destination,
  `RequestVote` and `CommitInfo` through the broadcast labels).
- **A20-4, raft-rs theorem:** a run of fresh `RawNode`s, each call a wrapped step, meeting P1–P3 has a
  schedule and is safe; no `run_ok` premise left. Crash runs (`raftrs-b45`'s `theorem_crash_run`) follow
  once that branch is merged.
- **A20-5, documents and gate:** `contract-framework.md` §5.4 (what stays trusted), the audit surface, this
  section's status.

**Status.** A20-1 to A20-4 done 2026-11-11, A20-5 documents done (`theory/contract-framework.md` §5.5; the raft-rs
audit index regenerated with `theorem_exec_raftrs` as a root: obligations +6 (the run's premises), bindings +4
(`ci_carrier`, `no_recvs`, `recv_modeled`, `sent_from`), library +9 (the run model)). Verified with the rolling shim
(0.2026.10.18) at the default rlimit, no trigger notes: the library, `raw_node`, `coupling`, `outputs`, `bindings` and
the bridge 277; the bridge alone 12; `raft` 138; the Qdrant host 5. **Gate green** at `54c84b12` (2026-11-11: format, test, lint, rolling 9,058 verified 0 errors, drift, mako; no trigger notes; logs `~/gate-logs/run-model-a20`). Merge is the user's decision.
- A20-2 as built: the step template also states `grows` of `sent` and `recvd`, the receive base, the node's constants
  `c` (which carry its rank; raft-rs's handlers keep `c`, not `r.id`) and its universe; `wf` gains `sent_from` (a
  handed-out modeled message names the node's rank); `recvd_ok` keeps `recv_modeled`; `recv_reads` takes a commit
  position only from a vote message (`ci_carrier`); `new_gated` and `load_config` state the fresh node (no receipt in
  its log, both records empty, the receive base at the log's end).
- A20-4 as built: `theorem_exec_raftrs(u, sts, ts, te)` over each node's `RawNode` states at its call boundaries
  (`rn_run_ok`: fresh, rank `i`, each call what the template ensures, P1) and `net_ok` across them; it derives the
  certificates from the last states' `inv` and calls `theorem_exec_run_ok` and A18's `theorem_run_safety`.
- **A20-6, the relay example** (2026-11-12, `src/examples/relay.rs`; asked for in the discussion of the cyclic logs):
  two nodes, one verified function each (`on_msg`: handed the other node's letter, send its own). Checked: the
  function alone keeps the log certified and both halves of IOMatch (`RelayNode::inv`, no reference to the other
  node); every run of fresh nodes under P1–P3 is a behavior of the distributed model (`theorem_relay_run`); the cyclic
  logs A = [Recv b, Send a, Close], B = [Recv a, Send b, Close] are each certified (`lemma_cycle_certified`), yet no
  such run ends with them (`theorem_no_cycle`: C2 puts each segment's stamp below the other's). 25 verified, 0 errors,
  no trigger notes, also at `--rlimit 3`. Negative controls (scratch copies, not committed): (A) `on_msg` hands its
  letter out without recording the segment: only `sends_recorded` fails; (B) a call handed nothing records the relay
  segment and sends: only `recvs_read` fails. Gate not rerun for this example yet.
- **A20-7, openraft as an instance** (started 2026-11-12, after O12 was merged into `main` at `46beb968`; `main`
  merged into `run-model` at `1b1423be`). The log the run model reads is the sequential view `glog` (the certified
  log followed by the open tickets in opening order), not `gcert`: it is the log the coupling reads, it is certified
  at every boundary (`lemma_node_cert` covers both), it holds every message of an open ticket, and the only writers
  of the ticket history are the settle (view unchanged), the two recordings (view extended) and the restart. `gcert`
  stays the log a restart reads (O12); a run without a crash never needs it. A message is handed out when the Engine
  queues it (a reply held on an io leaves later, which P3 allows). Steps:
  1. *Growth.* `RaftState::log_grows` gains `pre.glog() ⪯ post.glog()`, so every step and every function between a
     step and a ghost operation states it.
  2. *Send half.* Every message item of the output queue is recorded in `glog`: the vote requests by `wire_ok`, the
     queued replies by their bindings, the streams' messages by the eager recording (`sends.rs`). One statement over
     the Engine, from `inv`.
  3. *Receive half* (O11-2). Stated on the log, with no new ghost field (a record of the messages handed in was
     tried first and dropped: changing it would have to be shown to keep `inv`, whose opaque parts read the whole
     state). `log_grows` gains "the view records no receipt past the old length", so every step that is handed
     nothing states it through the existing chain; `log_grows_in(pre, post, allowed)` lets the new receipts be
     messages of `allowed`, each with its sender. The recording of one segment states it for its opener
     (`opener_reads`), and the functions from the thirteen recordings of a `Recv` up to their entry points state it
     for the readings of what the step was handed. The two open readings are decided as: a replication-progress
     notification for follower `f` at `mi` is the receipt of the `AppendResponse` `ack_msg(s, f, mi)` (the host's
     stream received it; a boundary row), and likewise a heartbeat acknowledgement is `ack_resp`.
  4. *Instance.* `ExecBridge<RaftOrP>` over spec-level wires `(src, dst, message)`, the bridge lemma as raft-rs's
     (the broadcast labels for `RequestVote` and `CommitInfo`), and `theorem_exec_openraft`.
  Not covered: runs with a restart (O12-3's certificate is the ingredient; the crash variant of the run theorem is
  on `raftrs-b45`).
  **Step 2, widened (asked 2026-11-12 through the O12 session, for the open "occurrences" item of
  `openraft/roadmap.md` §0.5).** The send half is to be stated by position, not by membership: each message item
  of the output queue corresponds to its own `Send` of `glog` (an injective map from queue items to log positions;
  order-preserving per destination if affordable), so that the code cannot send one recorded message twice. Known
  limits before starting: a held reply is recorded before it leaves (fine by position); the streams' messages are
  recorded eagerly as "every request a stream could build" and a stream may send one of them more than once (a
  retry, a heartbeat), so for them membership is what the recording means and the injective form does not apply
  without modelling each physical send. The form reached and what remains is to be recorded here.
  **Status 2026-11-13: steps 1 to 4 done; the occurrences item reached for the replies.** Whole crate, local invocation on 10.18: 9,192 verified, no trigger notes; the one failure is smoltcp's
  `Assembler::add_at`, which fails the same way on `main` with this invocation.
  **Gate.** At `6bae20b1`: rolling verified 9,193 / 0 errors with no trigger notes, and failed only on the
  step-contract check, which still listed openraft's receive half as a known gap. At `b84400f7` (the check updated:
  it reads `recvs_in` and lists no open gap for the case; no Rust source changed, so the build was up to date and
  the verification is the earlier run's): six jobs green (2026-11-13). Logs: `~/gate-logs/run-model-a207-1`,
  `~/gate-logs/run-model-a207`.
  With the send half, at `7783a66a`: six jobs green, rolling 9,199 verified / 0 errors, no trigger notes
  (2026-11-13; `~/gate-logs/run-model-a207-send`).
  - *Step 1.* `log_grows` states the view's growth at all 28 steps.
  - *Step 3, the receive half, all 28 steps, no new ghost field.* `log_grows` also says "no receipt past the old view"
    and keeps the index space and the constants; a step handed a message states `log_grows_in(pre, post, allowed)`
    with `allowed` the readings of its parameters: `vote.rs` (`vote_resp_reads`), `commit.rs` (`ack_reads`,
    `progress_reads`), `fcommit.rs` (`learn_recv`), `read.rs` (`ack_recv`, the echo), `snap.rs`, `follow.rs`
    (`ae_reads`: the request's first, entry-less and per-entry components), the Engine's handlers, and the carrier
    (`CoreProtocol::ae_request_reads`, `notify_reads`: one reading per notification kind). The eager sends and the
    leader's batch record no receipt (`quiet`).
  - *Step 4.* `ports/openraft/exec_bridge.rs`: `OrWire`, `recorded_to`, `lemma_bcast_kinds`, `ExecBridge<RaftOrP>`;
    `or_step` (the step contract: invariant, `log_grows_in`, the handed-out messages recorded) gives `or_call`
    (`lemma_step_or_call`, with the receipts the step recorded as the messages handed in, each a reading of
    `allowed`); `theorem_exec_openraft` from `or_call` at every call. 16 verified.
  - *Step 2, the send half (2026-11-13).* A recording states each send's destination and position
    (`record_segment_if`: `sent_from(glog, old length, d, m)` and `glog[len + 1 + |sets| + k]`). A step that hands a
    reply out states that the reply's view is a send to the requester *in the step's own suffix of the view*
    (`sends::sent_from(glog, the view's length before the step, d, m)`):

    | what is handed out | by | statement | to the bridge by |
    |---|---|---|---|
    | vote reply | `handle_vote_req` (returned) | `sent_from(.., the candidate, vote_resp_view(r))` | `lemma_sent_from_recorded` |
    | AppendEntries reply (lower vote, conflict, accept) | `append_entries`, `handle_append_entries`, the carrier's `handle_append_entries_request` (queued `Respond`) | `sent_from(.., the request's leader, ae_reply_view(..))` | the same |
    | snapshot reply (stale refusal, install) | `handle_install_full_snapshot` (queued `Respond`) | `sent_from(.., the request's leader, an AppendResponse of this node)`; the code's `SnapshotResponse` has no view yet, as before | the same |
    | pre-vote reply | `handle_pre_vote_req` (returned) | `recorded(glog, prevote_resp_view(r))`, a `CommitInfo`: a broadcast component | `lemma_recorded_bcast` |
    | vote request | the campaign steps (queued `SendVote`) | `wire_ok`, a clause of `inv`: `recorded`, a `RequestVote`: a broadcast component | `lemma_queued_vote_recorded` |
    | a stream's request | the host's stream (`next_request`) | `stream_sent(e, ..)` at a state `e` of the stream's vote (K row 57): each component `sent_to` the target | `lemma_stream_recorded` |
    | a heartbeat worker's request | the host's worker, from the event `broadcast_heartbeat` hands it | `hb_sent`: `sent_to` the target | `lemma_sent_to_recorded` |

    So every kind of message the node hands out has a record with its destination, and `or_step`'s
    `outs_recorded` is discharged kind by kind. There is no single `outs` function per step: the replies are
    stated at their steps, the vote requests by the invariant over the queue, the streams' and the workers'
    requests at the host's boundary.
  - *Occurrences (the open item of `openraft/roadmap.md` §0.5), the form reached.* For the replies the statement
    is positional: the reply a step hands out is a send in that step's own suffix of the view, and a reply step
    queues or returns exactly one reply (`out_frame_but_last`, or the return value). The suffixes of two steps do
    not overlap and follow the steps' order, so two replies handed out by two steps have two sends, in the order
    the steps ran: the map from handed-out replies to sends is injective and order-preserving. It is not stated
    as one invariant over the output queue (the queue forgets which step pushed an item and to whom a reply
    goes); it is the conjunction of the per-step statements. Remaining: the vote requests are still membership
    (`wire_ok`; one `SendVote` per campaign step, its record made by that step, but the freshness is not stated);
    the streams' and the workers' requests are membership by nature (a stream may send a request it built more
    than once).
  - *Two readings decided here (confirmed by the user, 2026-11-13):* a replication-progress report is the receipt of
    `ack_msg(s, f, mi)`; a learned commit is the receipt of the leader's `CommitInfo` at the follower's new commit
    (`learn_recv`), so one AppendEntries request is read as several components.
  - Notes: `Set::new` cannot be used on the 10.18 release (sets are built with `set!`, `range().map()`, `insert`); a
    function of the form "record, ghost fields, eager sends" needs its growth chain asserted link by link.

- **A20-8, libp2p-kad and smoltcp as instances** (2026-11-13; the user asked to connect every case that can be).
  - *Library* (`ghost_log_exec.rs`). Both cases record the consumed packet in the segment's `Close` label and
    open their segments with a `Tick`, so `lemma_consumed_trig` (the trigger is a `Recv`) cannot hold. The bridge
    now names the receipt record itself: `is_rcv(e)`, `rcv_pos(cfg, log, k)`, and `at_close()`.
    `lemma_consumed_pos` gives either the trigger (as before; raft-rs, OpenRaft and the relay set
    `rcv_pos = trig_pos`, `at_close = false`) or a record inside the segment with `at_close`. `bound_ok` asks
    `fully_closed` at every boundary when `at_close`; `lemma_closed_cut` then shows that the call that recorded the
    segment's first record recorded all of it, so the receipt's call is no later than the stamp's. `recvs_read`
    ranges over `is_rcv`. `picks`, with `lemma_picks_has`, `_from`, `_grows`, reads a record off the log.
  - *Kademlia* (`ports/kad/exec_bridge.rs`). Wire = the model's `Packet`. `kad_call` is what every entry point
    ensures (`inv`, `log_grows`); `kad_fresh` what `with_config` ensures (it now also ensures an empty log).
    `theorem_exec_kad`: `c.n` fresh behaviours, each call an entry point, P1 to P3 and `timely_log`, form a
    behavior of the distributed model. The node's rank and configuration are read at the last boundary, as in
    `theorem_port_run` (the step contracts do not state that a call keeps them; the bridge does not need it).
  - *smoltcp* (`ports/smoltcp/exec_bridge.rs`). Wire = (sender, model segment). `tcp_call` is `coupled` and
    `grows_by` or `app_recs`; `Socket::new` now also ensures an empty log. `theorem_exec_smoltcp`: S1 to S3 in
    both directions at the last boundaries.
  - *What it buys, and what it does not.* C1 is derived from P1; C2 is stated over calls (a consumed packet was
    recorded as sent by a call that had returned before the consuming call began). Both records are read off the
    log, because neither port records its I/O and the receiver is not handed what the sender handed out; so the
    two IOMatch halves of `node_ok` are true by construction, and the link to the host's events stays the step
    contracts (`sent_ok`, `recv_ok`; `consumes_seg`, `rec_sends`). The raft-rs instance is stronger: its records
    are the host's messages.
- **A20-9, Timely** (2026-11-13; `protocol/Timely/exec.rs`). The FIFO counterpart, over A18-6: `WRun` (a
  worker's logs at its call boundaries and the calls' times), `wrun_ok` (prefix growth, the step contract's
  `is_prefix_of`, and P1), an event's stamp = the start of the call that recorded it (`ev_call`, the library's
  `reach_from`). `stamps_ok` is derived (`lemma_wstamp_mono`); `fifo_ok` follows from `net_fifo` (the sending
  call had returned before the receiving call began). `theorem_exec_timely` has `theorem_run_timely`'s
  conclusions. `iface_t` stays a premise; the statement is at the protocol level, as A18-6's is (the port has no
  run theorem of its own).
- **Gate (A20-8, A20-9).** At `c4e96455`, 2026-11-13: format, test, lint, rolling, drift, mako pass; rolling 9,223
  verified, 0 errors, no trigger notes. The kad audit-surface index was regenerated (`with_config`'s contract).
- **Merged into main's line (2026-11-16, branch `io-record`).** `run-model` was merged after the send rule (A22),
  the crash runs (O13, B45) and the handles (A21). One adaptation: the crash-run library (`ghost_log_crash.rs`,
  written against the trigger-position bridge) now requires `!at_close()`, receipts read at the segment's trigger,
  which its one instance, OpenRaft, meets; kad and smoltcp, whose receipts are read at the `Close`, have no crash
  run theorem.
- **Not connected, and why.** TiKV: the composition has no network (`admits` is `ev_ok`, evidence about the other
  stores), so there is no packet for `net_ok` to speak of. Qdrant, delta-rs: the nodes meet through a replicated
  log or an object store. Mako: no step contracts (not pursued). quinn-proto: not on `main`.

### A22: certified before sent (2026-11-15, branch `raftrs-send`)

**The rule** (`openraft/roadmap.md` §0.7): for every message, (1) the segment it belongs to is certified, (2) its
`Send` is recorded, (3) it is handed out. The record interface guards (1) before (2), the send interface (2)
before (3). An action without a message is certified before its close, and the close shows nothing about the
action.

**Before.** raft-rs recorded event by event (`ghost_set`, `ghost_send`) and proved the action only at `close_seg`
(`action_holds` was the close's precondition). A send could be recorded, and in most handlers was queued
(`RaftCore::send`) one line before it was recorded, while its action was still unproved.

**The library** (`protocol/ghost_log_node.rs`). A permission `Perm { label, post, sends }`: the action, the state
it ends in, its messages in order. `certified(log, c, perm)`: from the open segment's start state, `perm` is its
label's action, and the label fits the trigger. It reads the log through the segment's start state and trigger
only, which no record inside the segment changes, so no ghost field is needed: once certified, certified until
the close. `record_send_cert` requires the segment certified and the message to be the next one `perm` permits
(`next_send`). `close_group_cert` requires the state reached to be `perm.post` and the messages sent to be
`perm.sends`; it has no action premise.

**State changes are compared at the close, not one by one.** A write is recorded without reference to the
permission; the close requires the replayed state to equal `perm.post`. A field may be written twice inside one
action, so an intermediate write is not "in" the end state; listing every write in the permission would make
each of the 42 `ghost_set` sites part of it. For legality the two are the same. Messages are checked one by one.

**The port.** `ghost_send_cert(_if)` and `close_seg_cert(_if)` (`coupling.rs`); the uncertified `ghost_send(_if)`
and `close_seg(_if)` are private to `coupling.rs`, so `raft.rs` and `raw_node.rs` cannot record a send or close a
segment without a permission.

| Sites | What changed |
|---|---|
| 15 recorded sends: the five `InstallSnapshot` replies of `restore`, `share_commit_seg`, `handle_heartbeat`, the two refusals of `step`, the grant and the refusal of `handle_vote_request`, the stale and the ordinary reply of `handle_append_entries`, the campaign of `poll`, the answers of `answer_reads` | certified with a permission before the send is recorded; the same permission closes the segment |
| of these, the sends that were queued before they were recorded (`step`, `handle_vote_request`, `handle_append_entries`, `answer_reads`) | recorded first, then queued: the message `RaftCore::send` will queue is `spec_sent(m)`, known before the call. Only ghost code moved |
| the vote grant | the vote is written after the reply is queued, so the permission names the end state (`has_voted`, `voted_for` set) before the write; `lemma_grant_vote_at` is `lemma_grant_vote` with the end state given |
| `answer_reads` | one action, several messages: certified once before the loop (the reads are popped and the state is written by then), and each answer is recorded as the permission's next message (`lemma_read_responses_take`) |
| 22 closes of segments without a message | `close_seg_cert` with the permission built at the close: certified right before the close |

**The send interface** (W-2, 2026-11-15). `RaftCore::send` is not where a message leaves: it fills `raft.msgs`,
which the host never sees. Messages leave at one place, when `gen_light_ready` takes the queue for the `Ready`;
that is now `RawNode::hand_out`, which requires `wire_ok` (every queued modeled message is recorded, component by
component) and appends what it takes to the I/O record `sent`. So rule 2 holds for every message, the leader's
appends and heartbeats included: `ghost_emit` records them, after certifying (`lemma_emit`), when their sender
returns, and no `Ready` is built in between. The order of a push into the internal queue and its record inside
one handler does not matter for the rule (the reply paths record first all the same).

**Status.** `raft`, `coupling`, `raw_node`: 359 verified at the default rlimit, no trigger notes; diff-2 lint: no
unregistered executable change. **Gate green** at `6c855553` (2026-11-15: format, test, lint, rolling 9,444 verified /
0 errors, drift, mako; no trigger notes; logs `~/gate-logs/sr-6c855553`). Not merged.

### A21: ghost resources behind an interface (2026-11-14 on branch `log-iface`; redone on main's send rule 2026-11-15, branch `log-handle`)

**Question (the user, 2026-11-14 and 2026-11-15).** Can the log, the tickets and the ticket map be protected:
changed only through an exposed interface, never assigned directly?

**State before.** In every case the log is a plain ghost field (`Ghost<Seq<Entry>>`, or a ghost structure holding
one) that the code assigns: kad 31 assignments, raft-rs 15, Timely 11, smoltcp 4, OpenRaft 5, Qdrant 1. That the log
only grows, and that a send is recorded only after its certification (A22, the send rule), is what each step's
contract and each recording function's precondition say; nothing stops a step from assigning the field around them.

**The mechanism** (`src/protocol/ghost_log_handle.rs`, the common library). Two handles (a third, `GHist`, a
sequence that only grows, came with Timely: A21-5). Both are `tracked`
structures with private fields: outside the module the value is read through `view` and changed only by the
handle's operations, and it cannot be copied and put back (a `Ghost` value can). `GLog` also carries a Verus
type invariant, so what its operations keep is a property of every value of the type, not of each step's contract.

- `GLog<P>`, the sequential log (one open segment at a time). Its invariant is the log-side invariant plus the
  send rule: the closed prefix refines and is well-formed, and **the open segment has recorded a `Send` only under a
  certification whose permission names it** (`handle_ok`). The operations: `open`, `set`, `mark` record freely (a
  write needs no certification); `certify(perm)` gives the open segment its permission; `send` needs the
  permission to name the message next; `close` needs the state reached and the messages sent to be the
  permission's, and proves nothing about the action; `extend_closed` appends whole closed segments shown legal
  together (a step that computes its segments as a value). The permission, `certified` and `next_send` are A22's
  (`ghost_log_node.rs`); the handle makes them unavoidable instead of one recording function's precondition.
- `guarded_resource!`, for any other ghost resource with its own rule. Given the value's type and three spec
  functions (`ok`: what a value must be; `step`: the changes allowed, in an environment the caller supplies, such
  as the constants; `before`: the points a rollback may return to), it defines a handle whose operations are
  `update`, `checkpoint`/`rollback`, `reset` (a restart) and `new`. It is a macro, not a structure generic over a
  rule trait, and it has no type invariant: either makes the datatype depend on the rule's functions, and a
  datatype of a node's state then closes a dependency cycle through whatever the rule reads. (Measured on
  OpenRaft: with `Guard<R: Guarded>` in the ghost state, `IOId`'s own `PartialOrd` proof failed, since the rule
  reads the order of `IOId` and Verus no longer unfolded it inside the cycle; with the rule's bodies emptied it
  passed.) The rule is therefore relative: `step` itself says the invariant held before and holds after.

Records are taken back only by `rollback`, to a checkpoint (tracked, private, consumed by its use) of an earlier
point. `spec_of` names the handle a value would have, in specifications only, so contracts can still state the
whole structure after a step.

**A21-1, smoltcp.** `SocketGhost::log` is a `Tracked<GLog<TcpP>>`. The three appends are `extend_closed` (smoltcp
records one closed segment at a time, shown legal by `endpoint_step`); `dispatch`'s Err arm is `checkpoint` before
the record and `rollback` after the failed `emit`; the reads gained one `@`; the contracts that build the
structure use `spec_of`; `hlog_inv` adds "the handle is bound to the TCP configuration" to the log invariant.
`process_payload` needed `rlimit(30)` (the log is read through the handle). No logic changed.

**A21-2, OpenRaft's ticket history.** `GhostState::tl` is a `Tracked<TlHandle>` (`coupling/tlh.rs`, a module
holding the rule and the macro's invocation and nothing else). The rule: every value is a well-formed ticket history for some constants (`tl_ok`: the ledger, the open tickets and
their groups, positions and dependencies); an allowed change keeps `tl_ok` for the node's constants and only grows
what the history holds: the sequential view and the certified log are extended, a recorded message stays recorded,
an owed message stays owed or is recorded (`tl_bounds_kept`), an out position stays out (`outs_stay`, O13-6). The
three writers (`record_segment_if`, `ghost_settle`, `ghost_extend`) are `update`; the snapshot refusal's
"no refusal, leave the history as it was" is `checkpoint` + `rollback` (the rule lets a rollback undo settling
only: the same view, no more certified than now); the restart is `reset` to the kept log's history. The ghost
state is no longer `Copy`: a linear handle cannot be, and a copy of the ghost state was a way to keep an old
history. `RaftState`'s derived `Clone` (unverified callers only) gets erased ghost fields.

**Negative controls** (`scripts/glog_negative_controls.sh`), each rejected by Verus. Around the interface: writing
a private field or building a handle with chosen contents (GLog, OpenRaft's TlHandle); using `spec_of` as a value; keeping a copy
of a handle and putting it back. Against the rule: a send in an uncertified segment; a send the permission does
not name; a close without certification; a certification of an action that does not hold; closed segments not shown
legal; a change outside a resource's rule; a rollback to a point the rule does not allow; a restart
from a value that is no ticket history. The script also checks
that the places installing a fresh or restarted handle are the three listed (the two constructors, OpenRaft's
restart).

**What it gives, and what it does not.**
- Gives: "the log refines, and no send is recorded before its certification" and "the ticket history only grows,
  legally" are properties of the types. A reviewer reads the operations and their preconditions, the rule
  (`handle_ok`, `tl_rule_step`), and the uses of `checkpoint`/`rollback`/`reset` (smoltcp one, OpenRaft two); not every
  assignment. Writes inside a step are constrained too, not only the step's two ends.
- Does not give: when a rollback is justified (nothing the records describe has left the node); that is the step's
  proof. A handle can be replaced by a fresh one (`new`), which the type cannot prevent: the step contract
  (`log_grows`) rejects it unless the old log was empty, and the script lists the callers. The step contracts
  therefore stay. The other ghost fields of a case (OpenRaft's shadow log, vote record, durable prefix; smoltcp's
  sequence-number origins) are still plain ghost fields tied to the log by the coupling invariant.

**A21-3, raft-rs (2026-11-16, branch `raftrs-handle`).** `Raft::log` is a `Tracked<GLog<RaftP>>`. raft-rs
records entry by entry, so it uses the handle's fine-grained operations, and A22's rule is now the type's:

- the 17 writes: openers are `open`; state writes are `set`; marks are `mark`; **a send is `certify(perm)` then
  `send`, a close is `certify(perm)` then `close`** (`ghost_send_cert`, `close_seg_cert` and their `_if` forms;
  the private uncertified `ghost_send` / `close_seg` now take the permission too, since the handle has no
  uncertified send or close); the leader's emission and a multi-entry append, which compute the log as a value,
  are `extend_to`; a dangling opener is taken back by `retract_opener`.
- the constants: `Raft::new` builds the handle on placeholder constants and `RawNode::new` rebinds it once the
  node's constants are known (the log is still empty); a restart builds it from the certificate (`from_log`).
  `hlog_inv` ("the handle is bound to the node's constants, and its records satisfy the log invariant") replaces
  `log_inv(self.log@, self.c@)` in the contracts.
- the library gained what raft-rs needed: `certify` may be repeated (raft-rs names its action at each send; the
  new permission must begin with the sends already recorded), `extend_to`, `retract_opener`, `from_log`. The
  handle's invariant no longer says "only an open segment holds a permission" (a raft-rs close of an empty
  segment is certified on a closed log); smoltcp states "no certification held" in its own `hlog_inv`.
- `ghost_log_node.rs` is reduced to the permission and its certification: the `LogNode` trait and its exec
  operations (raft-rs was the one user) are replaced by the handle's operations.
- the generated per-field writers (`ghost_fields_gen.rs`) come from the generator as before
  (`scripts/ghost_log_gen.py`: a port may state the invariant through its own predicate, `log_inv_pre`).
- rlimits raised where the extra view tipped a function over: `tick_heartbeat`, `answer_reads`,
  `RawNode::new_from_store` (40), `append_entry` (80, own solver), `become_leader` (60 to 120), `restore`
  (120 to 240, own solver); smoltcp's `lemma_data_sync` (30). No logic changed; no executable line changed.

**A21-4, kad (2026-11-16, branch `kad-handle`).** `Behaviour::glog` is a `Tracked<GLog<KadNodeP>>`. kad computes
each step's log as a value (closed segments appended to the log at entry), so its 33 writes (31 assignments and
two view-assignments inside proof blocks) are one helper, `glog_to` (`GLog::extend_to`: the new log extends the old
one, satisfies the node's log invariant and is closed). Two things were new:

- a kad node's log replays from **its own** initial state, `init_node(id)`, not from one state of the protocol.
  The handle therefore carries its start state (`start()`, fixed like the constants; `new_from`,
  `spec_of_from`), its invariant and its operations read the log from it (`log_inv_from`, `certified_from`), and
  the forms without a start state are the ones from `P::init()`. raft-rs and smoltcp state in their `hlog_inv`
  that their handle starts there.
- the invariant gained `glog_bound` ("the handle is bound to the node's configuration and starts from its
  initial state"), and the four ghost functions that take the log's invariant piecewise (`log_entry`,
  `log_closest`, `log_new_query`, `log_continue`) require it.

The send wrapper `hand_out` reads the same handle. No logic changed; no executable line changed.

**A21-5, Timely (2026-11-16, branch `timely-handle`).** `Subgraph::log` is a `Tracked<GHist<Entry>>`, the
library's third handle: a history, a sequence that only grows. Timely's log does not fit `GLog`, whose invariant
is unconditional legality from a fixed start state:

- its legality is conditional (`logs_core`: the log refines for a lawful timestamp type, inside the gate, while
  every buffer the view read was exact; the exactness flag is sticky and can drop);
- its start view reads `records`, which `inject_initial` sets after the log already holds the marks of the
  initial capabilities;
- its constructor is outside verification (the handle starts as `Tracked::assume_new()`, as the ghost field did).

So what the type keeps for Timely is the history property: the 12 writes are `extend_to` (nine segments computed
as a value, each shown to extend the log), `push` (the `Told` mark), and one `checkpoint` + `rollback`: the
provisional `SendUpd` record of SB-3 is taken back after the send and recorded again, with the view after the
send, when a batch went out. The child's `extract_progress` still takes the records as a value and returns the
extended value; the caller extends the handle to it. Legality and the send rule stay where they were, in the step
contracts (`logs`, and the proof before the transport is handed the batch). No logic changed.

**A21-6, Qdrant (2026-11-16, on the Timely branch).** The node's history (`ConsensusManager::log`, a `NodeLog`:
the view of storage where it starts and one segment per applied operation) and its event log (`events`, an
`EventLog`: the compared part where it starts and the writes, environment writes and closes) are
`Tracked<NodeLogH>` and `Tracked<EventLogH>`, two handles from `guarded_resource!` (`host/handles.rs`), its
second and third users after OpenRaft's ticket history. The rule of both: the start is a constant and the
sequence only grows; neither has a rollback (`before` accepts the current value only). The four writes (the
operation's segment; the window's events, twice; the close) are `update`. That the history refines and the
event log groups stay the node's invariants: they read storage, which the handles do not hold. The I/O record
(`responses`) is left a plain ghost field: the send interface (`notify_operation`) is what writes it. No logic
changed.

**A21-7, the I/O records (2026-11-16, branch `io-record`).** The I/O record of a case is what its send and
receive interfaces write (the send rule's third step: the wrapper maintains the record IOMatch reads). Where it
was a plain ghost field it is now a `Tracked<GHist<..>>`, so that the interface is the only writer by type, not
by convention:

| Case | Record | Written by |
|---|---|---|
| raft-rs | `RawNode::sent`, `RawNode::recvd` | `hand_out` (`extend_to`), `step` (`push`) |
| smoltcp | `Context::wire` | the interface's `emit` (its contract; no verified code writes it) |
| Qdrant | `ConsensusManager::responses` | `notify_operation` (its contract; no verified code writes it) |
| TiKV (sequential host) | `Host::outs` | the commit arm of the reply (`push`) |

Already not assignable: kad's input record (`InputLog`, tracked, since IOMatch-in), TiKV's concurrent host
(`GhostVarAuth`), Timely's channel records (uninterpreted functions of the transport), OpenRaft (its output is
the real command queue). `GHist`'s operations now state the records directly (`self@ == ..`). No logic changed.

**Status.** smoltcp and OpenRaft: merged into main `bbdb8f12` (gate green at `d5218975`, 2026-11-16: 9,471
verified / 0 errors, no trigger notes; logs `~/gate-logs/log-handle-d5218975`). raft-rs: **gate green** at `6d075e8d`
(2026-11-16: format, test, lint, rolling 9,464 verified / 0 errors, drift, mako; no trigger notes; the raft-rs audit
index regenerated; logs `~/gate-logs/raftrs-handle-6d075e8d`), merged into main the same day. kad: **gate green** at `c3e90d81`
(2026-11-16: 9,468 verified / 0 errors, no trigger notes; the raft-rs and kad audit indexes regenerated; logs
`~/gate-logs/kad-handle-c3e90d81`), merged into main the same day. Timely: **gate green** at `f613c1e3` (2026-11-16: 9,475 verified /
0 errors, no trigger notes; the Timely audit index regenerated; negative controls all rejected; logs
`~/gate-logs/timely-handle-f613c1e3`). Qdrant: **gate green** at `aef3a73a` (2026-11-16: 9,489 verified / 0 errors, no
trigger notes; negative controls all rejected; logs `~/gate-logs/timely-handle-aef3a73a`). Both merged into main
the same day. The I/O records (A21-7) and the merge of `run-model` (A20-8, A20-9): **gate green** at `9c556a3d`
(2026-11-16: 9,513 verified / 0 errors, no trigger notes; negative controls all rejected at `14ce76d5`, the same
sources but for the TiKV harness crate's module list; logs `~/gate-logs/io-record-9c556a3d`); branch `io-record`.

**A21-8, TiKV (2026-11-19, branch `tikv-glog`; `tikv/coupling.md` §4.41).** The store's history is a `GLog<TikvP>`
in both hosts: in the concurrent host it is part of the atomic invariant's content, recorded to (`extend_closed`)
in the two critical sections that grow it; in the sequential host it is a field. The engine keeps its own `log`
(a host trait); the handle is the verified side's copy, equal to it wherever the invariant holds.

**Not done.** The ghost fields that are neither logs nor I/O records: OpenRaft's mirrors (shadow log, vote record, durable prefix), smoltcp's
sequence-number origins; Mako was not part of this line (delta-rs and quinn took their handles with their own lines).

### A23: a host compaction keeps StateMatch (2026-11-20, branch `compact-statematch`)

**The gap.** Since A14 H3 the log view reads a compacted position (`idx <= compacted_floor()`) from the replay of
the ghost log, so `coupled` (`replay(log) == state_view()`) compares the replay with itself there and checks
nothing. Reading it that way is right if three things hold. F1: before an entry was dropped the view read the code
and agreed with the ghost log (it did: an entry enters through the unstable window, and `coupled` held at the end
of that call). F2: the view does not move at the moment of compaction. F3: afterwards no record rewrites the
replayed log at a compacted position (a `Set(RaftLog, v)` replaces the whole field, so "the ghost log only grows"
does not give this). F2 and F3 had no verified statement. raft-rs never calls `compact`: the host does, between
two calls of the node, and `MemStorageCore::compact`'s contract speaks of the store only.

**F2 (`src/ports/raftrs/compact.rs`, `storage.rs`).**

- `store_compacted(s, t)` (`storage.rs`): a compaction on the `Storage` interface, the raft core being verified for
  any `T: Storage`. The window's start may only move up; the log's end, every entry still stored, the snapshot's
  position and its term, the hard state, the stored configuration and synchrony are kept. It is tied to the
  verified body, not written beside it: `MemStorageCore::compacted(old, new)` is the same list on the core,
  `compact` now ensures it (one more `ensures` line, proved by the body that was already verified; the stored
  configuration is the one clause the contract did not have), and `MemStorage::lemma_compacted` turns it into
  `store_compacted` for the trait implementation. In the port a `MemStorage` holds its core as a plain field
  (raft-rs's `Arc<RwLock<..>>` is gone, T7), so "the node with a compacted store" is the node with that one
  field changed: `node_compacted(a, b)`.
- `lemma_compact_keeps_view(a, b)`: from `a.r.raft_log.wf()`, `a.coupled()`, `raft_compacted(a, b)` and the new
  window start at or below the unstable window: `b.log_view() == a.log_view()`, `b.state_view() ==
  a.state_view()`, `b.coupled()`. The proof is the case split of `entry_view_at`: a position compacted before
  reads the replay on both sides (and the snapshot position's term, which the store keeps); a position dropped
  now read the stored entry, which the coupling made equal to the replay's, and reads the replay now; a position
  still held reads the same entry. With a snapshot pending the floor is 0 on both sides and the store is not read.
  A compaction past the store's snapshot position needs no extra premise: `first_index - 1` is then an ordinary
  compacted position, read from the replay, and the snapshot position keeps its term.
- `theorem_compact_keeps_wf(a, b)`: from `a.wf()`, `node_compacted(a, b)` and `compact_host_ok`: `b.wf()` (the
  whole boundary invariant, not the coupling alone), the same ghost log, view and state view, and `rn_call(a, b)`.
  `lemma_call_then_compact`: a call followed by a compaction satisfies `rn_call`.
- **The host's side, `compact_host_ok`**: the window's new start `f` is unchanged, or `f <= applied` and
  `f <= ` the store's persisted commit index. Both are needed (controls 3 and 4) and both are the existing host
  contract (`coupling.md` §7.4 item 9: compact only up to the applied index; B42: the host applies after it
  persists, so what it applied is at or below the persisted commit). The first keeps the gate's confs-applied row
  (`conf_applied_floor` is the larger of `applied` and `first_index - 1`); the second keeps `store_hs_core_ok`
  (the persisted commit's entry is still stored, which `RaftLog::snapshot` reads) and, through it, `RaftLog::wf`
  (the window starts at or below the unstable window and the commit index).

**F3 (`src/protocol/Raft/committed_prefix.rs`, `compact.rs`).** What was looked into first: the property does
not follow from the step contracts (a recorded log value is whatever the action computes) but from the
specification's actions, and from their local conditions alone.

- `lemma_action_keeps_committed`: every labelled action (`action_holds`) keeps the committed prefix
  (`prefix_kept(s, s_)`: the commit index does not move back, every position below the old commit index keeps its
  entry), or it is `LInstallSnapshot` and the new log starts with the snapshot's prefix (`holds_prefix`). **The
  follower's append**: `LFollowerAppendEntries` carries `truncate_ok` as a conjunct, a guard on the node's own
  state (a conflicting entry may be overwritten only at `ae_prev_index >= commit_index`). So a truncation below
  the commit index is excluded locally, not by a global invariant; no extra single-node premise is needed
  (control 6 removes the guard and the lemma fails).
- **The exception, stated as it is**: `LInstallSnapshot`'s replacing branch sets the log to the snapshot's ghost
  `prefix`. Locally nothing ties that prefix to the entries the node had committed before (only the distributed
  invariant does), so the statement there is "the replayed log starts with the installed prefix", not "the old
  entries are kept". In the port a restore makes a snapshot pending, the floor drops to 0 and the view reads the
  pending snapshot's prefix until the host has applied it, so the coupling checks those positions again against
  what the node holds.
- `theorem_committed_prefix_kept(l1, l2, c)`: for fully closed `l1`, `l2` with `log_grows(l1, l2)` and
  `log_inv(l2, c)`: `prefix_kept(replay(l1), replay(l2))`, or a snapshot was installed in between and
  `replay(l2)` starts with its prefix (`installed_after`). Induction over the closed segments of the growth.
- `theorem_step_keeps_compacted(a, b)`: from `a.wf()` and `rn_call(a, b)` (any wrapped call): the replayed log
  of `b` has, at every position at or below `a`'s `compacted_floor()`, the entry `a`'s replay had
  (`kept_below`), or `installed_after`. The link is `RaftLog::wf`: the floor is a committed position.

**Negative controls** (`scripts/compact_negative_controls.sh`; each weakens one definition the lemma reads and
verifies the module holding the lemma). All six rejected (2026-11-20, each run
verifies the named lemma alone, so the error is in it; unchanged, each of the four lemmas verifies alone):

| # | Weakening | Lemma that fails |
|---|---|---|
| 1 | a compaction may change an entry it keeps (clause dropped from `store_compacted`) | `lemma_compact_keeps_view` |
| 2 | a compaction may change the term at the store's snapshot position | `lemma_compact_keeps_view` |
| 3 | the host may compact one past the persisted commit index | `theorem_compact_keeps_wf` |
| 4 | the host may compact past the applied index | `theorem_compact_keeps_wf` |
| 5 | `compacted_floor` one higher (a held position counted as compacted) | `theorem_step_keeps_compacted` |
| 6 | `truncate_ok` made `true` (the follower may truncate below the commit index) | `lemma_action_keeps_committed` |

Control 5 was also run against the two F2 statements, and both still verify: the F2 lemmas do not depend on where
the floor is. Under the coupling every position of the view equals the replay, whichever side of the floor it is
read on, so moving the floor is not a control for F2 (it was proposed as one); what the floor must not exceed is
the commit index, and that is F3's premise.

**Gate.** At `5ed68fee` (2026-11-20): format, test, lint, rolling, drift, mako pass; rolling 10,394 verified /
0 errors; the audit indexes match and no step-contract gap is new. One trigger note, not from this step
(`src/ports/qdrant/reshard.rs:511`, on main before it). Logs `~/gate-logs/compact-statematch-5ed68fee`. No
executable line changed: `compact` gained one `ensures` clause; the rest is spec, proof, script and documentation.
Branch pushed, not merged.

**Stale descriptions fixed with this step.** `coupling.md` §7.6 listed the storage's `compact`,
`apply_snapshot` and `snapshot` as trusted bodies: all three are verified since 2026-10-17 (A16). `port-audit.md`
§6.16 described a ghost `MemStorageCore.hist`: gone since A14 H3.

**A23-3, compaction in the run theorem: plan only, not implemented.** What `rn_run_ok` says of the store between
two calls today: nothing. `rn_run_ok` asks `rn_call(st[c], st[c + 1])` of consecutive boundary states, and
`rn_call` is a relation (the invariant after, the growth of the ghost log and of the two I/O records, the
constants kept): it names no method and no store. One state is both where a call ends and where the next begins,
so read literally the host does nothing in between; but since the relation does not look at the store, a boundary
state that already includes a compaction satisfies it (`lemma_call_then_compact`). The theorem is therefore
already true of runs with compactions; what is missing is that its statement says so. The change:

1. `exec_bridge.rs`: `rn_host(a, b)`: `b == a`, or `node_compacted(a, b) && compact_host_ok(a.raft, b.raft)`.
   `rn_run_ok` takes two state sequences per node, `pre` and `post` (`pre[0]` fresh, `rn_call(pre[c], post[c])`,
   `rn_host(post[c], pre[c + 1])`), or one sequence of twice the length; `rn_run` keeps reading the logs and
   records at the call boundaries (they are the same before and after a compaction).
2. `lemma_rn_kept` and `lemma_rn_node_ok`: one more case each, closed by `theorem_compact_keeps_wf`;
   `theorem_exec_raftrs` changes in its premise only. The run model (`ghost_log_exec.rs`) and the other cases are
   untouched. Estimate: 60 to 100 lines in `exec_bridge.rs`, the crash-run counterpart (`crash_run.rs`, B45)
   about as much again if it is to say the same, half a day with the gate.
3. Risks. (a) `compact_host_ok` becomes a visible premise of the top theorem: a host contract of the same kind as
   P1 to P3, already listed in `coupling.md` §7.4, but the statement grows. (b) The host's other store writes
   between calls (appending a Ready's entries, `apply_snapshot`, the hard state) are in the same position: the
   theorem does not name them, `advance`'s precondition (`persist_contract`) states their result. Naming
   compaction alone makes the statement more explicit about one of four writes; naming all four is a larger step
   (each needs its own "keeps `wf`" lemma, not written and not looked into here). A reviewer should be told which of
   the two is meant.
   (c) No proof risk is expected: the lemma the change rests on is proved.

### Explicitly left outside the gate (with the reasons stated in the paper)

> Since A16 (2026-10-17) the gate itself is generated from `src/ports/raftrs/surface/gate_schema.json`;
> the clause-by-clause table, feature gates with their B rows apart from the state invariants, is
> `gate.md`. The list below is the narrative behind it.

- **lease read** and **the clock semantics of check_quorum itself**: they depend on timing assumptions
  and cannot be proved in a clock-free spec.
- **apply-unpersisted** (`max_apply_unpersisted_log_limit`): **inside since A12 (2026-09-28)** at a running
  leader (B48). What stays outside is the restart from a store whose commit index is behind the applied
  index, the window the feature opens (B49): the plain `advance` loop aborts there (Finding 1), and the
  applied configuration can then sit past the persisted commit index, which the spec has no state for.
- **Restart (crash and restart)**: raft.tla's main line has this action; for tikv it was a real gap. Left
  outside through A10 because persistence ordering was out of scope along with crash-cut semantics; **inside
  since A11 (2026-09-28)**: no spec action, the persistence boundary as certificates in the node's invariant.
  What stays outside is raft-rs's leader-side early send (B45).

### Three rules of execution

- A7–A10 take about 10–15 weeks in total; once they are done, all of raft-rs except the items above is
  inside the gate.
- **Case studies are a parallel track**: trust-quorum (route B, the fastest to produce results) can
  start during A7; the RFC spec for smoltcp is the long pole, so the earlier it starts the better. See
  `../case-studies/slate.md`.
- **Rerun the three checks at the end of every phase**: full verification on pinned + rolling
  (0 auto-trigger notes), differential tests (whenever the gate widens, open the configuration on both
  sides in step), benchmarks.

## 4. End state: a tikv drop-in

Three rings: tikv unchanged / a thin adapter shell (the raft-rs API under the same names + protobuf
conversion in both directions) / the verified core. The barrier is feature coverage (A9 is the ticket
in), not architecture. Intermediate milestone: an existence proof of a drop-in for other consumers of
the `raft` crate (the A6 host is its prototype). Acceptance: a tikv cluster running on the verified core
passes the functional tests, and tikv-grade stress tests show performance on par with the original.

### 4.1 Verifying the host: TiKV raftstore v1 (scope analysis, 2026-10-05; nothing started)

Discussed with the user on 2026-10-05, after the round-7 survey ranked raftstore v1 high on bug potential
(`../case-studies/survey/round7/databases.md` §3.1, leads 3–4). Measured at TiKV master `c61d92c2`
(2026-10-02). raftstore is the host around raft-rs: one Raft group per region (multi-raft), the Ready loop
(persist to raft-engine, send, hand committed entries to `ApplyFsm`), region management (split, merge,
conf-change execution, snapshot generation and install, peer create/destroy) and the read paths (ReadIndex,
lease read, follower read). About 20K non-test lines (`fsm/peer.rs`, `peer.rs`, `fsm/apply.rs`,
`fsm/store.rs`, `peer_storage.rs`, `entry_storage.rs`).

**Threading shape.** raftstore v1 has no `async`. Each region's `PeerFsm` is polled by one batch-system
thread at a time; it migrates between pollers but is owned exclusively, so it matches the method's
single-threaded model. `PeerFsm`, `ApplyFsm`, the store write threads (`store_io_pool_size` defaults to 1, so
persistence runs on a separate thread and is acknowledged by message) and the snapshot worker talk through
messages. The problems are the shared state listed per layer below. The raw `unsafe` counts by grep (43 in
`fsm/peer.rs`) are mostly the name `unsafe_recovery`; real `unsafe` blocks are still to be counted.

| Layer | What is verified | Spec | Shared state it touches | In this paper? |
|---|---|---|---|---|
| 1. raft-rs host contracts | `PeerFsm` meets the caller contracts the raft-rs proof assumes (`coupling.md` §5, §7: B23, B31, B45–B47, B49, …): HardState durable before a vote is sent, LightReady commit stored before sending, read contexts not reused, applied ≤ stored commit on restart. Closes A13's open item (a verified host carrying the durable certificates) inside TiKV | Ours, existing: the Raft spec plus the B contracts. PingCAP's `Raft.tla` is Ongaro's raft.tla ported as-is (2018-02), nothing to add | Write threads: message passing, modelled as the IO boundary like Storage. Peer creation: `pending_create_peers` (`Arc<Mutex<HashMap>>`), to be an atomic step or a contract. Snapshot generation status: `Arc<AtomicBool/AtomicU64/AtomicUsize>` shared with the region worker (`peer_storage.rs`), trusted boundary | Yes |
| 2. Region-local linearizable reads | Apply order equals log order; ReadIndex and follower-read answers are linearizable at the KV level | Extend ours: A8's read actions and `ReadsLinearizable` plus a KV state machine linking the value read to what was applied. No external spec | ReadIndex goes through `PeerFsm`: in scope. Lease read runs in `LocalReader` on other threads via `ReadDelegate` in `StoreMeta` and `RemoteLease` atomics: contract only (lease reads are already out of scope for raft-rs, B33). The follower-read cache (#18570's fix): boundary | Yes, without lease read |
| 3. Split and merge | At any time each key is served by at most one valid leader; split and merge lose no data | PingCAP's `RaftMerge.tla` (538 lines): last changed 2018-03, two regions on the same stores, fixed leaders, quorum hacked to 1 for TLC; it predates the 2020 merge rewrite (#6481, after #6460), so it is stale. No split spec | `store_meta.lock()` at 25 sites in `fsm/peer.rs` (split, merge, snapshot overlap, create/destroy, reader delegates); merge hand-off through `WaitMergeSource(Arc<AtomicU64>)` | No: multithreaded follow-up (decision 2026-09-29) |

**Bug story inside layers 1–2** (all open upstream, all reported by others, none reproduced by us):
- #3572 / #9579: two leaders in one term. Confirmed at `c61d92c2`: `peer_storage.rs:1044-1050` skips
  `set_hard_state` when `last_index == 0`, so an uninitialized peer votes without a durable HardState. This
  breaks B23/B46; the layer-1 proof would stop here.
- #19421 (Jepsen, 2026): a restart assertion with applied > commit, the state of our Finding 1.
- #20000 (2026-08): `assert!(read.read_index.is_some())` at `peer.rs:3729` aborts when one
  `MsgReadIndexResp` is lost; Finding 9's family.

Novelty caveat: PingCAP runs Jepsen and Chaos Mesh continuously and, since 2026, an AI bug finder (15
issues). Our claim would be "the proof stops here and explains why", not "we found it". #3572 has been open
since 2018.

**Next step when this is picked up:** a layer-1 boundary study (1–2 days): which `PeerFsm` functions touch
raft-rs's Ready and persistence, which B contract each discharges, which shared state becomes a trusted
boundary, and a real count of `unsafe` blocks.

## 5. Non-goals and deferred items

- Automation (generator / macros / tooling for the completeness lint): follow-up; this stage is
  entirely manual, but the shape of the instrumentation is the output template for a future generator.
- Other languages (Go / C++): follow-up; see `../method/design.md` §8.
- Crashes / persistence ordering, multithreading, liveness: explicitly out of scope.
- ③b runtime checker: not to be built (2026-09-06); kept in `../method/design.md` as a lower-tier
  fallback at the methodology level.
- The membership-change spec from upstream tla-rs: not merged for the first submission; used as input
  in A9, and may end up rewritten along the lines of raft-rs's joint consensus. A door left open for it:
  α's `value_view` stays uninterpreted.

## 6. Risks

| Risk | Current state | Mitigation |
|---|---|---|
| SMT scale (the size of real handlers) | `step` is already at rlimit(120), `become_leader` at rlimit(60) | Split lemmas by handler; re-verify on rolling Verus every phase; handle cliffs by splitting, not by tuning rlimit |
| A9's foundation changes ripple into A4 | Known non-incremental points: `rank`, `c_bound`, `servers` | Do the independent items first (A7, A8); A9 gets a phase of its own |
| Attribution when an extension outside the gate cannot be proved | This is the intended design of prove-or-find | A failed proof means a candidate: first decide whether it is a bug in the mechanism or a spec abstraction that is too tight, then write a witness |
| Competitor timing | Specula (arXiv 2607.25333), 2026-07 | Our differentiators are unbounded proofs and negative results that mean something; bug counts are not our selling point |
| A14 changes proof search (fields read from the replay, a generic library, opaque legality, local contracts, frames) | Not started; `step` has run at rlimit(200) since 2026-09-24 | H1 and the T prototype come before any migration, and each is measured; split rather than raise rlimit; bridge the existing proofs instead of rewriting them; stop with a recorded result if the acceptance fails |

### A24: the I/O records behind the library's wrapper contract (2026-11-21, branch `step-contract-io`)

Why: IOMatch and the run theorem's network premise are stated over the records `sent` and `recvd`, not over the
messages the node really hands out and is handed. The step-contract checker had been reading IOMatch through the
invariant, so nothing checked that a step's real I/O is what the records gain; `step_checked` said nothing of
`recvd`, and the steps that return a `Ready` kept only `grows(sent)` (`theory/contract-framework.md` §8.2, §8.5).

What changed (no executable line):

- `RawNode::sent` and `RawNode::recvd` are `ghost_log_io::IoRec<Message>`, extended by `cross` in `hand_out` and
  `step` only (`scripts/io_boundary_lint.py`).
- Every step states each direction with the library's predicates (the table in §8.5): `sent_gains` with the
  returned messages at `ready`, `advance`, `advance_append`, `advance_checked`; `recvd_gains(.., seq![m])` at
  `step`, that or `recvd_same` at `step_checked`; `sent_same` / `recvd_same` everywhere else, the helpers
  `gen_light_ready`, `commit_ready`, `commit_apply` included.
- `step_contracts.py` checks raft-rs strictly (`strict_io`): each direction stated at every step, the gain where
  the step does I/O.

Verified: `ports::raftrs::raw_node` 71/0, `ports::raftrs_exec_bridge` 12/0, `ports::raftrs::compact` and
`protocol::ghost_log_io` 11/0, at the default rlimit. `theorem_exec_raftrs` and `rn_call` are unchanged (they read
`sent@@` / `recvd@@` and `grows`, which the gains imply).

Left as a host contract: the `pub` fields `RawNode::raft` and `Raft::msgs` (upstream's), through which a host
could read the queue or call `Raft::step` without the record.

### A25: IOMatch at a step, against the log (2026-11-24, branch `raftrs-iomatch-step`; theory/contract-framework.md §8.6)

A24 left the two halves of IOMatch against the log in `RawNode::wf` in their lifetime form (`sent_ok`, `recvd_ok`).
The six steps that do I/O now state them of the call, in the library's forms (`surface/bindings.rs`).

- *Send* (`sent_step`, the library's `sent_among` with `msg_rec`): at `ready`, `advance`, `advance_append` and
  `advance_checked`, the send record only grew and every message it gained in this call, if of a modeled type, has
  every component recorded as a `Send` of the log after the call. From `sent_ok` after the step and the gain
  (`lemma_sent_step`). *Among*, not *equal*: a message is recorded by the step that queues it and handed out by a
  later `ready` or `advance`.
- *Receive* (`recv_step`, the library's `recvd_among` with `rx_reads`): at `step` and `step_checked`, the receive
  record only grew and every `Recv` the log gained in this call reads a message the record gained in this call.
  The core already stated it per call (`recvs_of`, on `Raft::step` and every handler under it, since A19), so
  nothing was added below `RawNode`: `lemma_recv_step` is `recvs_of` and the record's gain, and
  `lemma_recv_step_none` covers the returns that leave the log as it was. *Among*, not *equal*: a message may be
  handed in and no `Recv` recorded.
- The three lemmas are broadcast in `raw_node.rs` (the predicates are opaque and appear in these six contracts
  only), so no step's proof gained a line.
- `scripts/locality/step_contracts.py`: raft-rs is `log_io`; the six steps are marked `in log`.
- Audit surface regenerated: bindings +4 (`msg_rec`, `recv_step`, `rx_reads`, `sent_step`), library +3 (`gain`,
  `recvd_among`, `sent_among`), the six entries restated.
- Controls: `scripts/raftrs_step_negative_controls.sh` (the send half without `sent_ok`; the receive half without
  `recvs_of`; a reading that asks more than the core states; the step check on `ready` and `step` without the
  statements).
- No executable line changed.
- *Gate* on `337ed72f`: all six jobs pass, 10,620 verified, 0 errors, 0 trigger notes; controls 4 of 4 rejected.
  Logs in `~/gate-logs/raftrs-iomatch-step-337ed72f`.

### A26: persistence and the application as I/O; no direct access (planned 2026-11-28, branch `raftrs-io-channels`)

**Why.** IOMatch is what a reader has to trust: the views of what crosses the boundary, and the records it is
compared with. StateMatch can then stay internal, because a wrong or even fabricated state view cannot change what
the node is seen to do. That holds only if IOMatch covers every channel through which the node's state reaches the
outside. Today it covers the network only. Three gaps let internal state out unchecked:
- what the host is told to persist: the hard state is tied to the replay by the Ready certificate
  (`certs.rs` `cert_local_ok`), but the entries and the snapshot only indirectly (through StateMatch and the
  restart contract);
- what the application is handed: `read_states` are bound (`read_outs_ok_of`), the `committed_entries` it applies
  are not bound at all, nor the soft state or `status()`;
- direct access: `RawNode::raft` is `pub` (as upstream), `Raft`, `RaftCore` and `RaftLog` have 7, 30 and 7 `pub`
  fields (part of them made `pub` for the contracts, T9), `Raft` derefs to `RaftCore`, `store()` and `mut_store()`
  hand out the store, and `status()` borrows the node. TiKV reaches past the API at about 290 sites
  (`../tikv/b2-survey.md`).

**Goal.** Every crossing of the node's boundary is either a recorded I/O whose step contract ties it to the log
(IOMatch), or a query whose result is a stated projection of the replay, or excluded with a reason. Nothing else is
reachable from a host written in safe Rust.

**Vocabulary.** The log's events become three pairs. `Send`/`Recv`: messages of the specification exchanged with
peers (as now). `Expose`/`Confirm`: interactions with the host, the storage and the application that are not
messages of the specification. `Expose(kind)` hands the outside the state as of this position of the log; it
carries no free data, its content is a function of the replay there, and the I/O record holds what really crossed.
`Confirm(kind)` is the outside reporting that something is done. `Set`/`Close`/`Tick` are unchanged. Both new
events are passive (they change no specification state and LogLegal ignores them), as the `Mark` they replace.
In raft-rs: `Ready{number, term, vote, commit}` becomes `Expose(Persist(n))` and `Persisted(n)` becomes
`Confirm(Persisted(n))`; new are `Expose(Deliver(i))`, `Confirm(Applied(i))` and `Confirm(Compacted(i))`.
The core's single `Entry::Mark` is split only in A26-6, because every case uses it.

**The channels and how each is closed.**

| Channel | Direction | Where in raft-rs | Event | Record and IOMatch |
|---|---|---|---|---|
| network | out / in | `Ready`/`LightReady` messages; `step` | `Send` / `Recv` | `sent` / `recvd` (A24, A25), unchanged |
| persistence | out | `Ready.entries`, `Ready.hs`, `Ready.snapshot`, handed out by `ready()` | `Expose(Persist(n))` | `stored` gains exactly what the Ready asks to persist; the entries equal the replay's log over the range since the last `Persist`, the hard state equals the replay's term, vote and commit, the snapshot's prefix equals the replay's log prefix |
| persistence | in | host reports (`advance`, `on_persist_ready`); `Storage` reads while running and at `new_from_store` | `Confirm(Persisted(n))` | the storage contract restated over the record: the store's view is the fold of the confirmed `stored` operations, less the host's compactions; a restart starts from the replay at the last `Persisted` |
| storage, host-side | in | the host compacts | `Confirm(Compacted(i))` | the A23 bounds (`compact_host_ok`) as the event's condition; this is A23-3 |
| application | out | `committed_entries` (`Ready`, `LightReady`, `take_committed_entries`) | `Expose(Deliver(i))` | `delivered` gains the entries handed out; their indices continue the last delivered one without a gap, none above the replay's commit, each equal to the replay's entry there; a snapshot handed to the application is delivered as its prefix |
| application | out | `read_states` | (unchanged) | moved into `delivered`, the existing binding kept |
| application | in | `advance_apply`, `advance_apply_to` | `Confirm(Applied(i))` | the applied index never passes what was delivered |
| application | in | `propose`, `propose_conf_change`, `read_index` | segment opener as now | `requested` (an `IoRec`); a `ClientRequest`, `ProposeConfChange` or `ReadRequest` reads a request handed in at this call or earlier (the library's *within*). Not a `Recv`: clients are not nodes of the run model |
| queries | out | soft state, `status()`, the accessors a host needs (term, leader, role, commit, applied, progress) | none | the postcondition `r == π(replay(log))`, π a small projection the reviewer reads |

**No direct access.** In safe Rust a field that is not `pub` cannot be read from another crate; what remains are the
public items. So: `RawNode::raft` and the `pub` fields of `Raft`, `RaftCore` and `RaftLog` become private or
`pub(crate)`, the contracts reading them through `open(crate)` spec accessors (this also undoes T9); `mut_store()`
and `store()` go, the reference host's storage writes go through wrappers that record them; `status()` returns
copies; the query functions of the table replace the fields hosts read. A lint over the crate's public surface fails
on a `pub` mutable field, a function returning a reference into the node, a `Deref` to an internal type, or a
closure parameter that receives one. What stays outside is a host that uses `unsafe` on the node (a trusted
assumption) and a host that runs past the API (TiKV's 290 sites; written as the host contract "through the API
only" until its glue is moved to the query functions). This changes the upstream API: the change is recorded in
the T ledger as a deliberate exception to the port rule (user's decision, 2026-11-28).

**The theorem.** Per node, the certificate plus the new records' IOMatch. For the system, one new statement about the
application rather than the specification: the sequences of entries any two nodes deliver to their applications are
prefixes of one another (State Machine Safety lifted through `delivered`). The crash run restates the restart through
`stored`.

**Steps.**

| Step | Content | Estimate |
|---|---|---|
| A26-1 | `delivered` + `Expose(Deliver)` + `Confirm(Applied)`; `read_states` folded in; the application-level theorem in `exec_bridge.rs` | 2–3 days |
| A26-2 | ban direct access: visibility, accessors, removal of `store`/`mut_store`, query functions with their projections; the harness, benchmarks and differential tests moved to the API (`scripts/bench/raftrs/*` read internals today); the public-surface lint in the gate | 2–3 days |
| A26-3 | `stored` + `Expose(Persist)` + `Confirm(Persisted)`; the certificates restated over the record; the storage contract over the record; `Confirm(Compacted)` (A23-3) | 3–5 days |
| A26-4 | `requested` for the application's requests | 1–2 days |
| A26-5 | the channel lint: every output position of the public API (return fields, `&mut` parameters, host-trait arguments) is covered by a record, a listed contract, or a reasoned exclusion | 1 day |
| A26-6 | the core: `Entry::Mark` split into `Expose` and `Confirm` across the library and every case, mechanical, when no other branch is open on the core | 1–2 days |

**Where to start: A26-1.** It closes the gap that matters most for what the theorem means: today State Machine
Safety is a statement about the specification's logs and does not reach the entries the application applies. It is
self-contained (no API change, no crash machinery), and the facts it needs exist: the view of the log equals the
replay (StateMatch) and the commit index bounds what is handed out. Then A26-2, because it makes "the application
channel is the public API" true, which A26-5's lint needs. A26-3 is the largest and touches the crash run (B45) and
A23; it comes third. A26-4 to A26-6 follow.

**Risks.**
- A snapshot handed to the application replaces entries by state; its data matching the prefix is the application's
  contract (the data is the sender's state machine), so `Deliver` of a snapshot binds the prefix, not the bytes.
- A26-2 breaks every consumer of the internals: the in-tree harness and benchmarks, and the TiKV fork. The fork is
  not rebuilt in this step.
- A26-3 restates the certificates the crash run is proved over; rlimit pressure in `certs.rs` and `crash_*.rs` is
  likely.
- Other sessions may hold raft-rs branches; A26-6 touches every case and waits for a quiet window.

**Other cases**, after raft-rs: the same table per case. delta-rs already has its storage as recorded I/O; TiKV hands
writes to a trusted engine model; OpenRaft's storage commands share the command queue with its messages; Qdrant's
storage actions and Kademlia's record store are to be checked.

**A26-1 as built (2026-11-28/29, branch `raftrs-io-channels`).** The application channel is recorded I/O.

- *Event.* `LMark::Deliver(to)` (`protocol/Raft/ghost_log.rs`), the `Expose(Deliver)` of the vocabulary: the
  application now holds the committed prefix up to `to`. Passive, pushed at a boundary by
  `Raft::ghost_mark_deliver` (`coupling.rs`), which requires `to` committed in the replay and keeps `inv`, the
  certificates and the replay. The certificate library ignores it (neither a `Ready` nor a `Persisted` mark).
- *Record.* `RawNode::delivered: IoRec<Delivery>`, `Delivery` being `Entries(Seq<Entry>)` or `Snapshot(Snapshot)`:
  what was really handed out. Extended only by `RawNode::deliver` (`scripts/io_boundary_lint.py`), called where
  raft-rs moves its delivery cursor `commit_since_index`: for the committed entries in `gen_light_ready`, for a
  pending snapshot in `ready`. Both calls sit inside branches raft-rs already has: no executable branch was added.
- *IOMatch* (`surface/bindings.rs`). `delivery_reads(u, d, s)`: every entry delivered is at a committed index of
  `s` and its view is `s`'s entry there; a snapshot's ghost prefix is `s`'s log up to its index, committed.
  `delivery_at`: a `Deliver` mark of the log, at a boundary, at which the delivery reads the replay.
  `delivered_ok` (in `RawNode::wf`, opaque, used through `outputs.rs`'s lemmas): the deliveries come one after
  another from `deliver_base` to the cursor and each is recorded. The step template states that the record only
  grows; `gen_light_ready` states what it gained.
- *The code's side.* `RaftLog::next_entries_since` now states its result: non-empty, contiguous, from the window on,
  with the log's term, type and data at each index (it had stated indices only). With StateMatch (the view of the
  log is the replay) that makes the entries handed out the replay's. For a snapshot the view below its index reads
  the pending snapshot's prefix.
- *Not "right after".* `delivery_follows` says a batch comes after the previous delivery, not immediately after: at a
  restart from a store compacted past the applied index raft-rs resumes from the store's first entry
  (`next_entries_since` takes the later of the two). Upstream's behaviour, recorded, not changed.
- *The theorem.* `theorem_committed_stable` (`refinement_proof/committed.rs`): in a behavior, an entry a server holds
  committed at one point is the entry any server holds committed at that index at any other point (from the
  history variable `commit_log`, which only grows; the invariant's `StateMachineSafety` compares two servers at one
  point). `app_bridge.rs`: a boundary of a node's log is the node's state at a step of the schedule
  (`lemma_boundary_state`), so entries committed at two boundaries of two logs agree
  (`theorem_committed_at_boundaries`), so two recorded deliveries agree at every index both cover
  (`theorem_deliveries_agree`). End to end, `theorem_exec_raftrs_app`: under `theorem_exec_raftrs`'s premises, for
  any two nodes and any two deliveries in their final records, `delivered_at` agrees at every common index.
  `theorem_exec_raftrs` now also ensures `certs_ok`.
- *What it does not say.* A snapshot's bytes against its prefix (the application's contract, as planned). That the
  application applies what it was handed (`Confirm(Applied)` is not recorded yet). Nothing about `read_states`
  changed: they keep their own binding and were not moved into `delivered`.
- *Proof notes.* `ready` and `advance_append` assumed `gen_light_ready` left the log alone; they now carry the
  delivery marks through (the read outputs' witnesses, the recorded components, the growth chain). The invariant
  had to be opaque: open, `ready` no longer fit its limit. `theorem_committed_at_boundaries` runs at rlimit 100 in
  its own solver (the composition's definitions in scope).
- *Negative controls* (`scripts/app_channel_negative_controls.sh`, 2026-11-29; each verifies the one function that
  must fail): all five rejected. A delivered entry need not be the replay's, need not be committed, a mark need not
  sit at a boundary, a snapshot need not be the replay's prefix: `theorem_deliveries_agree` fails each time.
  `next_entries_since` saying nothing of its contents: `gen_light_ready` fails.
- *Gate.* At `6faddad0` (2026-11-29, main `771d3177` merged in): format, test, lint, rolling, drift, mako pass;
  rolling 10,643 verified / 0 errors, no trigger note; the raft-rs audit index regenerated (bindings +7, views +1).
  Logs `~/gate-logs/raftrs-io-channels-6faddad0`. Branch pushed, not merged. Next: A26-2.

**A26-2 as built (2026-11-29, branch `raftrs-io-channels`).** A host outside the crate cannot reach into the node.

- *Not by making the fields private.* The plan was `pub(crate)` fields with `open(crate)` accessors. Tried on one
  field (`RawNode::raft`): Verus then treats `RawNode` as an opaque datatype, and no field expression is allowed in
  the contract of a public function or in a public open spec function. Every one of them reported (43 functions at
  the first field alone: the step template, `wf`, the run model's `rn_call`, the compaction and application
  theorems), and each contract would have to be rewritten through accessors. Not done.
- *By a wrapper.* `RawNode` stays as it is, and it and its module become `pub(crate)` (`mod.rs`; the prelude too):
  outside the crate the type cannot be named. A host holds `Node<T>` (`node.rs`): one private field, the wrapped
  node, and the node's functions forwarded one by one. `Node::view` (`self@`) is the wrapped node for specifications
  only. Each forwarding function carries `RawNode`'s contract restated over `self@` (the step template for the
  steps), so a `Node`'s calls are the wrapped node's calls and the run theorems read `node@`. The file is
  generated from `raw_node.rs` (`scripts/raftrs_node_gen.py`; `--check` in the gate's lint job): the contracts are
  copied by the script, not by hand. No proof of the port changed. Inside the crate (the in-tree harness mounts the
  port as its own modules, Qdrant's host) `RawNode` is still reachable: the barrier is the crate boundary, which is
  where an external host (the fork a TiKV build links) sits.
- *What a host can call.* 33 forwarded functions (the two gated constructors, `step`, `tick`, `propose`, `ready`,
  the `advance` family, ...), `store` / `mut_store`, and three queries whose results are projections of the
  replay: `term`, `commit`, `is_leader` (`r == π(replay(log))`, proved from StateMatch; the reviewer reads π).
  Not forwarded: `new` (ungated), `propose_conf_change` and `apply_conf_change` (outside the verified region in
  `RawNode`; `apply_conf_change_v2` is forwarded), `status` (it borrows the progress tracker),
  `with_default_logger` (a feature this crate lacks).
- *Different from the plan: the store stays reachable.* `store()` and `mut_store()` are kept. The store is the
  host's own component, and in the port the host has no other handle on it (raft-rs's `MemStorage` shared one
  through `Arc`, removed at T7); the in-tree harness writes through `mut_store` at 74 sites. What the host may write
  is the storage contract, which A26-3 restates over a record.
- *The check.* `scripts/raftrs_surface_lint.py` (lint job): `raw_node` crate-private and `RawNode` not re-exported
  `pub`; `Node`'s field private; no `Deref`-like impl; no public function of `Node` returning a reference besides
  the three listed (`store`, `mut_store`, `snap`), none taking a closure.
- *Left open.* More queries as hosts need them (leader id, applied index, progress: each with its projection; the
  leader id is not a field of the specification's state). `Raft` and the other re-exports of `mod.rs` are still
  public: a host can build a `Raft` of its own, which is not a node of the theorem. A host using `unsafe`. The
  TiKV fork is not rebuilt on `Node`: its roughly 290 direct accesses now fail to compile there until moved to the
  queries. The port ledger has the change as T10 (`port-audit.md`).
- *Gate.* At `aa8f5453` (2026-11-29): format, test, lint (with the two new checks), rolling, drift, mako pass;
  rolling 10,680 verified / 0 errors, no trigger note; audit indexes match. Logs
  `~/gate-logs/raftrs-io-channels-aa8f5453`. Branch pushed, not merged. Next: A26-3.

**A26-3a as built (2026-11-29, branch `raftrs-io-channels`).** What the host is told to persist is recorded I/O.

- *Event.* The existing `Ready` mark is the `Expose(Persist)`: `ready` pushes one, and so does `advance_append` for
  the `LightReady`. No new mark.
- *Record.* `RawNode::stored: IoRec<Persist>`, `Persist` holding what one `Ready` or `LightReady` hands out to
  persist: the entries (`Ready.entries`), the hard state if it changed (`Ready.hs`), a pending snapshot
  (`Ready.snapshot`), a `LightReady`'s commit index. Extended only by `RawNode::persist_out`
  (`scripts/io_boundary_lint.py`), called right after the mark in `ready` and in `advance_append`.
- *IOMatch* (`surface/bindings.rs`). `persist_reads(u, x, s)`: the entries are `s`'s log, one after another,
  through its end; the hard state is `s`'s term, vote and commit index (`hs_reads`, what the certificate already
  said of the mark's hard state); a snapshot's prefix is `s`'s committed prefix up to its index; a commit index is
  `s`'s. `persist_at`: a `Ready` mark with the element's number, at a boundary, at which it reads the replay.
  `stored_ok` (in `RawNode::wf`, opaque). The step template states the record only grows.
- *The code's side.* `lemma_ready_persist_reads`: the unstable window is the log's tail (the view reads it), the
  hard state is the state's, a pending snapshot is the prefix. `Ready::default` now states it carries no hard state
  (it stated its read states only), so the element's hard state is the one `ready` set or none.
- *What it does not say yet (A26-3b).* Nothing consumes the record: the storage contract (`persist_contract`, the
  restart's `restart_cert_ok`) is still stated on the store against the node's state, and the host's reports
  (`Persisted`) and compactions are not tied to it.
- *Negative controls* (`scripts/persist_channel_negative_controls.sh`): four, all rejected. `ready` handing out the
  previous hard state (`RawNode::ready` fails), `advance_append` the previous commit index
  (`RawNode::advance_append` fails), the unstable entries not consecutive, the hard state's commit read from the
  applied index (`lemma_ready_persist_reads` fails twice). The first run labelled the first control "accepted":
  the script matched "0 verified, 1 errors" and `ready`'s line is "1 verified, 1 errors"; the verdict now asks for
  a definite failure in the output.
- *Gate.* `d63e3714`, the six jobs green on a clean pushed tree: 10,687 verified, 0 errors, 0 trigger notes; logs in
  `~/gate-logs/raftrs-io-channels-d63e3714`. Branch pushed, not merged.

**A26-3b, first step, as built (2026-11-29, branch `raftrs-io-channels`).** The storage contract's window and
snapshot clauses, from the record.

- *What was wrong.* `persist_storage_ok`, a precondition of `advance`, asks the host that the store agrees with
  the node's unstable window (`persisted_window_matches`) and pending snapshot. Since A26-2 a host cannot see
  either: the contract was about state behind the interface.
- *The host's half* (`surface/bindings.rs`). `store_holds(store, x)`: every entry of the element `x` reads back
  from the store at its index (term, data, type), and a snapshot of `x` is the store's (position, term there). It
  names the store and what crossed, nothing of the node.
- *The node's half.* `RawNode::window_as_handed()`: the unstable entries are the last element's, a pending
  snapshot is its snapshot. Opaque. `ready` ensures it, and `handed_out(rd)`: the record's last element is what
  the `Ready` carries (number, entries, hard state, snapshot), so the host reads the element off the `Ready`.
- *The lemma.* `lemma_storage_of_record` (on `RawNode`, and on `Node` for a host): `wf`, `window_as_handed` and
  `store_holds(store, stored.last())` give `persisted_window_matches`, `persisted_snapshot_matches`, and, with
  the exec-checked `persist_records_ok` and `store_hs_core_ok`, `persist_storage_ok`.
- *What stays the host's premise.*
  - `window_as_handed` between `ready` and `advance`. A host that calls `advance` on the `Ready` it just took has
    it from `ready`. No function is proved to keep it: a host that steps the node in between (asynchronous
    persistence) still owes it, as it owed `persisted_window_matches` before. Proving it kept needs either a
    clause through every step ("no entry joined the window") or the history argument upstream relies on (the
    last entry's index and term, checked by `stable_entries`, identify the window).
  - `store_hs_core_ok`, the hard-state clause: it compares the stored commit with the node's window and commit
    index. Not restated.
  - `Node::mut_store` is outside the verified region: a verified host knows nothing of the node after it.
- *Not done.* The restart (`restart_cert_ok` from the record: the store is the fold of the confirmed elements,
  not the last one), the `Persisted` report tied to the record, `Confirm(Compacted)` (A23-3).
- *`ready`'s resource limit.* The first form (the two predicates over `self`, revealed in `ready`) put `ready`
  over its limit. They are now over plain arguments (`handed_window`, `handed_elem`), opaque, established by one
  lemma (`lemma_handed_push`).
- *Negative controls* (`scripts/persist_channel_negative_controls.sh`, 5 and 6): `store_holds` without the
  entries' terms, `handed_window` without the entries; `lemma_storage_of_record` must fail on both.
  Six of six rejected.
- *Gate.* `4656a7c8`, the six jobs green on a clean pushed tree: 10,690 verified, 0 errors, 0 trigger notes; logs in
  `~/gate-logs/raftrs-io-channels-4656a7c8`. Branch pushed, not merged.

**A26-3b, second step, as built (2026-11-29, branch `raftrs-io-channels`).** The restart's store clauses, from the
record. The asynchronous case of the first step stays the host's premise (user's decision, 2026-11-29).

- *What the restart asks.* `lemma_restart_cert_of_store` takes a certificate `k` and asks the host that the store
  holds `k`'s hard state (`store.spec_hard_state() == k.durable`) and `k`'s log (`store_log_agrees`): the store
  against the replay at a `Ready` mark, which a host cannot see.
- *The node's half.* `RawNode::cert_as_handed()` (opaque, `handed_cert`): the last certificate's state is the
  replay's, its hard state the node's, and a hard state on the record's last element is that one. `ready` ensures
  it beside `window_as_handed`.
- *The lemma.* `lemma_restart_of_record` (on `RawNode` and on `Node`): `wf`, the two facts from `ready`,
  `store_holds(store, stored.last())`, no snapshot on the element, and the store ending where the element's
  entries end, give `store_log_agrees(u, store, last_cert().view.log)`; and when the element carries a hard state
  and the store has it, `store.spec_hard_state() == last_cert().durable`. Below the element's entries the log is
  the store's already (the view reads the store there), which is why the last element alone is enough and no
  fold over the record is needed at this point of a run.
- *Scope.* The point right after `ready`, the host having persisted that Ready and called nothing else on the
  node: the same point as the first step. Left as the host's premise: an element with a snapshot; an element
  without a hard state (the store then keeps an earlier one, and nothing here says it is the certificate's);
  the configuration clauses of `lemma_restart_cert_of_store` (the stored `ConfState`, the apply order), which are
  about what the application applied; a crash later than this point (the durable certificate is then an earlier
  Ready's, and the store is that element's plus what came after).
- *Not done.* The `Persisted` report tied to the record (`on_persist_ready`, `advance`: the report names an
  element of `stored`), `Confirm(Compacted)` (A23-3).
- *Negative controls* (7 and 8): `handed_cert` without the state clause; `lemma_restart_of_record` without the
  premise on the store's last index. `lemma_restart_of_record` must fail on both.
  Eight of eight rejected.
- *Gate.* `b4271bc5`, the six jobs green on a clean pushed tree: 10,693 verified, 0 errors, 0 trigger notes; logs in
  `~/gate-logs/raftrs-io-channels-b4271bc5`. Branch pushed, not merged.

**A26-3b, third step, as built (2026-11-29, branch `raftrs-io-channels`).** The host's reports as recorded I/O.

- *Event.* The existing `Persisted(n)` mark is the `Confirm(Persisted(n))`: `on_persist_ready(number)` pushes one
  (`advance` and `advance_append` report through it). No new mark.
- *Record.* `RawNode::reported: IoRec<u64>`, the numbers the host reported. Extended only by `RawNode::report_in`
  (`scripts/io_boundary_lint.py`), called right after the mark.
- *IOMatch* (`surface/bindings.rs`). `reported_ok` (in `RawNode::wf`, opaque): every element of the record is a
  `Persisted` mark of the log with that number. `on_persist_ready` states that the record gained exactly its
  argument; the step template that the record only grows.
- *The converse is structural, not proved.* That the log holds no `Persisted` mark but at a report: the mark has
  one writer (`Raft::ghost_mark_persisted`), called at one place, followed by `report_in`
  (`scripts/raftrs_surface_lint.py` fails otherwise). A proof would put "no `Persisted` mark written" through
  every step, as `no_recvs` is for `Recv`. The restart's `Persisted(0)` is written by the constructor before the
  incarnation's first step and is no report.
- *What a report does not carry.* `on_persist_ready` asks nothing of the store: the report is the host's word
  that the Readies up to `n` are persisted, and the crash run takes the durable certificate from it. The store
  is tied to a certificate only at the restart (`restart_cert_ok`, and from the record at the point the second
  step covers).
- *Negative controls* (9 and 10): `report_in` without its premise on the mark (`report_in` must fail);
  `on_persist_ready` without the call (`on_persist_ready` must fail).
  Ten of ten rejected.
- *Gate.* `19cddc87`, the six jobs green on a clean pushed tree: 10,697 verified, 0 errors, 0 trigger notes; logs in
  `~/gate-logs/raftrs-io-channels-19cddc87`. Branch pushed, not merged.

**A26-3b, fourth step = A23-3, as built (2026-11-29, branch `raftrs-io-channels`).** Compaction in the run theorem.

- *No event.* The plan gave compaction an event, `Confirm(Compacted(i))`. A compaction is the host's write to its
  own store (`MemStorageCore::compact` through `mut_store`): no function of the node is called, so nothing writes
  the ghost log at that moment, and raft-rs has no call a mark could ride on. Adding one would add an entry point
  upstream does not have. The compaction is therefore a host step of the run, and its condition a premise of the
  run, not an event of the log.
- *The run* (`compact.rs`). `rn_host(a, b)`: the host left the node alone, or compacted its store within the
  bounds (`node_compacted` and `compact_host_ok`). `rn_call_h(a, b)`: a call that began from `a` or from `a`
  compacted. `rn_run_ok_h`: `rn_run_ok` with `rn_call_h` between consecutive boundary states.
- *The theorem.* `lemma_host_then_call`: a compaction before a call is absorbed by the call (same ghost log,
  records and constants, and the invariant, by `theorem_compact_keeps_wf`). `lemma_run_h`: a run with compactions
  is a run `theorem_exec_raftrs` covers. `theorem_exec_raftrs_compact`: `theorem_exec_raftrs` with `rn_run_ok_h`
  in the premise, the conclusion unchanged. `theorem_exec_raftrs` and the run model are untouched.
- *What it says and does not.* The host's bounds (`compact_host_ok`: the new first index is an applied position,
  at or below the persisted commit index) are now in the statement of a run theorem. The host's other store
  writes between calls (a Ready's entries, a snapshot, the hard state) are still not named by the run: their
  result is `advance`'s precondition, and from the record at the point the first and second steps cover. The
  crash run (`theorem_crash_run`) and the application theorem (`theorem_exec_raftrs_app`) are not restated with
  compactions; the same lemma (`lemma_run_h`) would carry the second.
- *Negative control* (`scripts/compact_negative_controls.sh`, 7): `rn_host` without `compact_host_ok`;
  `lemma_host_then_call` must fail.
  Seven of seven rejected.
- *Gate (A26-3 closed).* `1edaf6f1`, the six jobs green on a clean pushed tree: 10,701 verified, 0 errors, 0 trigger
  notes; logs in `~/gate-logs/raftrs-io-channels-1edaf6f1`. Branch pushed, not merged.

**A26-4 as built (2026-11-29, branch `raftrs-io-channels`).** The application's requests, by the structural route
(user's decision, 2026-11-29).

- *Why not the plan's statement.* The plan asked that every `ClientRequest`, `ProposeConfChange` or `ReadRequest`
  of the log read a request handed in. That is a statement about what the log does *not* hold, so every function
  of the core that may write the log would carry "the requests this call closes read this message", as the
  receive half does (`recvs_of`, 56 places in `raft.rs`); and a leader's entries have three sources (its own
  application, a follower's forwarded `MsgPropose`, the empty entry of an election or of the automatic leave), so
  the binding is not to this node's record alone. Estimated two to four days in the functions closest to their
  resource limits. Not done.
- *Record.* `RawNode::requested: IoRec<Request>`, `Request` a proposal's payload or a read's context. Extended
  only by `RawNode::request_in` (`scripts/io_boundary_lint.py`), called in `propose` right after the entry is
  built and in `read_index`. `read_index` states the record gained its context; `propose` that it gained one
  proposal (its payload is an `impl Into<Bytes>`, which a contract cannot name before the conversion; the element
  recorded is the built entry's payload). The step template states the record only grows.
- *What is proved.* `Raft::append_entry`, the one writer of a `ClientRequest` or a `ProposeConfChange`, ensures
  `prop_closed`: the log ends with the close of the action whose value (or change) is the handed entry's payload
  as the views read it (`prop_label`). So a leader cannot close a request with a value other than the entry's.
- *What is structural* (`scripts/raftrs_surface_lint.py`). The two labels are built at one place; `append_entry`
  is called at three, with these arguments: the automatic leave's empty configuration entry, a new leader's empty
  entry, the proposal message's entries; `propose` records the payload right after building the entry. From
  `propose` to `append_entry` the entry travels in the message `step` is handed, which no contract follows.
- *One upstream behaviour to know.* Before `append_entry`, `check_conf_change_proposals` replaces a configuration
  entry it refuses by an empty normal entry: the value the log gains is then the empty payload's, not what the
  application proposed. `append_entry`'s statement is about the entry it is handed, after that replacement.
- *Not covered.* `ReadRequest` against the record (the read path's binding stays what A13 proved of the outputs);
  `propose_conf_change` (outside the verified region in `RawNode`, not forwarded by `Node`); a follower's
  forwarded proposal as a recorded receive.
- *Negative controls* (`scripts/request_channel_negative_controls.sh`): `prop_label` reading the entry's context
  (`Raft::append_entry` must fail); `propose` without the record (`RawNode::propose` must fail); `read_index`
  recording an empty context (`RawNode::read_index` must fail).
  Three of three rejected.

**A26-5 as built (2026-11-29, branch `raftrs-io-channels`).** The channel table and its lint.

- *The table* (`scripts/raftrs_channel_lint.py`; `--table` prints it). Every position at which something crosses
  between the node and the outside, with one kind each: every parameter and the return value of every public
  function of `Node`; every public accessor of `Ready` and `LightReady`; every executable method of the `Storage`
  trait. Kinds: `record:<field>` (on an I/O record, bound to the log by that record's IOMatch), `contract` (bound
  by a pre- or postcondition), `query` (a projection of the replay), `config` (a constructor's argument, gated),
  `status` (an error code or flag), `ready` (the object whose fields are classified at their accessors), `proof`,
  and `open` (crosses, nothing binds it, the reason beside it).
- *The lint* (lint job of `scripts/ci_local.sh`, CI). Fails when a public function, an accessor or a trait method
  is not in the table, when one's positions differ from the table's, or when a `record:` names a field `RawNode`
  does not have. A change of the API reaches the table before the gate.
- *The count today.* 85 positions: record 21, contract 23, query 3, config 5, status 9, ready 4, proof 4, open 16.
- *The open ones.* The logger (two); `propose`'s context (carried in the entry, the views read the payload only);
  `transfer_leader`'s target (a host command, any target is the specification's); the progress hints
  (`report_unreachable`, `report_snapshot`: three); `on_entries_fetched`'s context (asynchronous fetching, not
  scheduled); the local knobs (`set_priority`, `skip_bcast_commit`, `set_batch_append`); `mut_store` (the host's
  store, outside the verified region); `apply_conf_change_v2`'s returned `ConfState` (its `Ok` is bound, its
  content is not); `snap` (the pending snapshot, no contract at this function); `Ready::ss` (the soft state: no
  contract binds leader id and role to the replay); `Ready::must_sync` (advisory).
- *What the table is and is not.* The lint checks that the table is complete against the code's signatures; it
  does not check that a kind is right. The kinds were assigned by reading each function's contract; three were
  wrong at first and corrected against the contracts (`apply_conf_change_v2`'s result, `snap`, `transfer_leader`'s
  target). A `contract` row says a clause exists, not how much it says: the `Storage` rows and `advance`'s `rd`
  are as strong as the contracts the earlier steps describe. Not in the table: `Status` (not forwarded by
  `Node`), anything a host does with `unsafe`.
- *Gate (A26-4 and A26-5).* `36c5d3f9`, the six jobs green on a clean pushed tree: 10,702 verified, 0 errors, 0
  trigger notes; logs in `~/gate-logs/raftrs-io-channels-36c5d3f9`.
- *Merge gate (A26-1 to A26-5).* `b92b0954`, the branch with `origin/main` (`1ebc8264`) merged in, no conflict:
  the six jobs green on a clean pushed tree, 10,709 verified, 0 errors, 0 trigger notes; logs in
  `~/gate-logs/raftrs-io-channels-b92b0954`. Merged into `main` on the user's request (2026-11-29). A26-6 follows on
  its own branch.

**A26-6 as built (2026-11-30, branch `mark-split`).** The core's mark, in two directions.

- *The core* (`ghost_log_core.rs`). `Entry::Mark(P::Mark)` is replaced by `Entry::Expose(P::Mark)` and
  `Entry::Confirm(P::Mark)`. Both are passive, as the mark was: no state, no action, seen through by
  `is_boundary`. `is_mark(e)` is "either"; `mark_of(e)` is what a mark of either kind records.
- *The direction is declared once per protocol.* `LogProtocol::mark_expose(m)` says which marks are exposures;
  `mark_entry(m)` builds the entry in that direction. The places that record a mark, and the lemmas about a
  pushed mark, keep taking the mark and go through `mark_entry`, so a mark's direction is read in one place, not
  at every push. Where a proof meets an arbitrary mark entry of a log, it takes the entry
  (`lemma_push_mark_entry_from`, Timely's `lemma_push_mark_entry`).
- *The directions.*

  | Case | `Expose` | `Confirm` |
  |---|---|---|
  | raft-rs | `Ready`, `Deliver` | `Persisted` |
  | OpenRaft | `Ready` (an io accepted, with what it persists) | `Persisted` (an io reported flushed) |
  | TiKV | `Replied` | `Evidence`, `SnapshotTaken`, `Applied` |
  | Timely | `Told` (the scope to its parent) | `RecvCap`, `Deliver` (the environment's events) |
  | the toy example | `Transmit` | the host's and the storage's events |
  | the others | the mark type is `()`: no mark is recorded | |

  TiKV's and Timely's rows were assigned from the mark types' comments, not from a contract: nothing proves a
  direction. A direction is a reading aid for the reviewer of the log, as the plan said of both events.
- *Nothing says a log is well-directed.* An `Expose` entry whose mark the protocol declares a `Confirm` is a
  well-formed log entry; only `mark_entry` avoids building one. No invariant rules it out, and no theorem reads
  the direction.
- *One proof restructured.* `lemma_first_segment` (`ghost_log_tickets_bridge.rs`) ran over its resource limit
  with six entry kinds, and did not finish at twice the limit. Its shape half is now a lemma of its own
  (`lemma_first_segment_shape`); the limit is unchanged.
- *First full verification of the split, before that fix*: 10,710 verified, 1 error (that lemma), 0 trigger notes.
- *Gate.* `f1b71940`, the six jobs green on a clean pushed tree: 10,712 verified, 0 errors, 0 trigger notes; logs
  in `~/gate-logs/mark-split-f1b71940`. Branch `mark-split` pushed, not merged. With this A26 is done.
- *Merge gate.* `bc81c3c4`, the branch with `origin/main` (`1507f14e`, OpenRaft's channels) merged in, no conflict
  and no use of the old `Mark` in what came in: the six jobs green on a clean pushed tree, 10,713 verified, 0
  errors, 0 trigger notes; logs in `~/gate-logs/mark-split-bc81c3c4`. Merged into `main` on the user's request
  (2026-11-30).

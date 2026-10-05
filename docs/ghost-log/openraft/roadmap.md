# The openraft line: claims, scope, schedule

> Started 2026-10-05 on branch `openraft` (worktree `.claude/worktrees/openraft`). This is the plan for proving
> that the protocol core of [databendlabs/openraft](https://github.com/databendlabs/openraft) refines our
> abstract Raft spec with the ghost-log method. Phases are the **O line** (O0–O8); boundary rows are **K1–Kn**;
> transformation categories new to this port are **TO1–TOn** (the shared categories T1–T9 of
> `../raftrs/port-audit.md` §2 apply unchanged). None of these clash with the raft-rs A line, B rows or the
> Timely D line and G rows (`../README.md` §6–§7). Nothing below has been ported, specified or proved; §1 is
> the only record of progress. The planning inputs (2026-10-05) were two measured studies, a port sizing and a
> spec gap analysis; their numbers are quoted here and the scripts and probes are not kept in the repo.

## 0. Claims and the structure of the artifacts

**What the case study is for.**
1. **The same spec, a second implementation by other authors.** raft-rs and openraft refine one abstract
   Raft spec. That is the paper's answer to "was the spec tailored to the code?". The spec changes it forces
   must be general widenings that raft-rs still satisfies, never openraft-shaped tightenings.
2. **A bug story in live code.** openraft received a run of safety fixes in 2026, mostly reported by outside
   users: #1802 (commit without a quorum, latent since 2023 in every release up to 0.9.24), #1808, #1795,
   `cecb5de8d`, #1892, #2118; #2116 is still open (`../case-studies/survey/round7/consensus.md`, openraft
   section). Its core changed by about half since July 2026.
3. **Production use.** Databend's meta service (openraft `=0.10.0-alpha.29`), RobustMQ (0.9.24), hiqlite and
   Rauthy (0.9.25), CnosDB (0.9.18, dormant). All of them run the **adv** leader-id mode.

**Target claim**, two parts, as for raft-rs:

```
③c:     [the port of openraft's Engine and its protocol modules] refines the abstract Raft spec (widened as
        in §2); N nodes under any causal schedule satisfy RaftSafetyInvariant      ← full-strength proof
bridge: port fidelity (diff-1 ledger + differential testing, including openraft's own engine tests)
```

**Shape.** openraft separates an `Engine` (synchronous, sans-IO, `step(event) → Vec<Command>`) from an async
`RaftCore` runtime that executes the commands. The Engine is the verified region; the runtime is the host, as
raft-rs's caller is. Two complications that raft-rs did not have:
- About 380 lines of protocol decisions sit in `core/raft_core.rs` (follower commit adoption at `:1689`,
  `handle_tick_election`, read admission, membership-change admission, `does_vote_match`, 13 direct writes to
  `engine.state`). They must be lifted into the verified region.
- AppendEntries contents are not built in the Engine. `Command::Replicate` carries only a `LogIdRange`; the
  async replication task (1,372 lines) reads the entries from the log store and sends them. E1 must therefore
  be stated at that task; for the first cut it is a host contract (K5, user's decision 2026-10-05).

**Sources, pinned.**

| Source | Version | Use |
|---|---|---|
| openraft | `main` at `49488dd5` (2026-10-04, `v0.10.0-alpha.36-6`), pinned exactly | the verification target (O1–O6) |
| quorum-set | 0.2.0 (2026-09-03; `Cargo.toml:40`; newest release) | holds `VecProgress` and the quorum sets since 2026-09; part of the verified region |
| openraft | 0.9.24 (and 0.9.25) | bug re-injection only (O7): 0.9.24 still has #1802 and #1808 |
| Our Raft spec and safety proof | `src/protocol/Raft/` | the spec to refine, widened in O0 |

Why `main` and not 0.9.25: it is what the largest user is closest to (Databend runs alpha.29, 54 core commits
behind), and it is where the 2026 bugs were fixed and where new code lands (Pre-Vote 2026-06, joint quorum as
`Vec<BTreeSet>` 2026-06, read queue 2026-08, single-step `append_membership` 2026-08, `quorum-set` 2026-09).
Core churn is falling (35 commits in July, 18 in August, 9 in September); the exact pin removes it from the
proof. 0.9.25 is the fallback if `main` becomes unstable.

**Size of the verified region** (non-blank, non-comment code lines; `*_test.rs`, `tests/`, `testing.rs` and
`#[cfg(test)]` items excluded):

| Part | Lines |
|---|---|
| Protocol modules: `engine` 3,123, `raft_state` 1,034, `vote` 744, `progress` 533, `membership` 485, `proposer` 308, `log_id` 300, `entry` 337, `utime` 134, `node` 83, `change_members` 81, `log_id_range` 43, `quorum` 3 | 7,208 |
| `quorum-set` 0.2.0, the part openraft uses (`progress/`, `quorum/`, lib) | 700 |
| `raft_core.rs` protocol slice (the decisions listed above) | 378 |
| Read queue (`core/linearizable_read`, `raft/linearizable_read`) | 457 |
| **Verified region** | **≈ 8.7K** (raft-rs: 7.3K) |
| Boundary types named by the core (`type_config`, messages, errors, config, storage traits, replication types), as shims | ≈ 1.5K of 2.7K |

Without a cut, the import closure of `engine/` is the whole crate (21.9K lines), because `raft_core` pulls in
the runtime, replication, storage, metrics and network.

## 1. Progress

| Phase | Content | Status |
|---|---|---|
| O0 | Spec widening and safety-proof update for the first cut (§2) | Not started |
| O1 | Port compiles in-crate, verbatim (A1 analogue) | Not started |
| O2 | Inside `verus!`, exec obligations discharged (A2 analogue) | Not started |
| O3 | Panic-freedom and the core's structural invariants (A5 analogue) | Not started |
| O4 | Instrumentation and coupling: the ghost log, views, E1; every action closes (A3 analogue) | Not started |
| O5 | Composition: N node certificates + a causal schedule ⇒ safety (A4 analogue) | Not started |
| O6 | Fidelity and cost: differential testing, benchmarks, a runtime running the verified Engine | Not started |
| O7 | Bug re-injection: the 2026 bugs put back, each flagged by a named obligation | Not started |
| O8 | Widening the gate: persistence in the spec, membership by log, leader restore, log reversion | Not started |

Planning done 2026-10-05 (this file).

## 2. The spec: what openraft needs

Our spec admits most of openraft through views, as raft-rs needed V1–V5. Mapping of Engine entry points to
`LNextAtomic` (27 branches):

| openraft | Spec action | Status |
|---|---|---|
| `do_elect` | `LTimeout` | adv: widen (a term jump, below) |
| `pre_elect`, pre-vote request/response | zero-component messages; a refusal carrying a higher vote reads as `LShareCommit` with commit 0/0, the receiver takes `LStepDown` | view (raft-rs A7's device; B26 does not arise, no commit is attached) |
| `handle_vote_req` | `LGrantVote` / `LRejectVote` | view: `voted_for` becomes a ghost "granted at this term" record, because openraft's `vote` field is also overwritten by AppendEntries and adopted responses. Lease refusals fit `LRejectVote`, which is unguarded (B1) |
| `handle_vote_resp` | `LReceiveVoteGranted` / `LStepDown` | view |
| `establish_leader` | `LBecomeLeader` + `LClientRequest` (the blank entry) | as is |
| `leader_append_entries` | k × `LClientRequest` | as is |
| `handle_append_entries` + follower commit adoption | `LFollowerAppendEntries` (BR1/BR2), `LRejectAppendEntries` | widen ×3 (below) |
| heartbeat (no entries, carries committed) | `LSendAppendEntries` / `LFollowerAppendEntries` with no entry | as is, apart from commit adoption |
| `update_matching`, `try_commit_quorum_accepted`, `update_conflicting` | `LHandleAppendResponse`, `LAdvanceCommitIndex`, `LHandleAppendReject` | as is; the leader counts its own match only up to flushed entries, which is stricter |
| `install_full_snapshot` | `LInstallSnapshot` | widen: the reply's match may be any value in [index, commit'] |
| purge, trigger snapshot | none (the ghost log view of raft-rs A10) | view |
| `change_membership`, `append_membership`, `add_learner` | `LProposeConfChange` | outside the first cut (O8); a learner-only entry reads as a no-change entry |
| `refresh_server_state` | `LStepAside` | as is |
| `transfer_leader` | zero-component message + `LTimeout` | view; `elect_by_leadership_transfer` skips the voter check (K10) |
| reads (`get_read_log_id`, `handle_get_linearizer`, read queue) | `LReadRequest`, `LReadRecvAck`, `LReadAnswer` | widen (below) |
| `initialize` | `LLoadConfig` | view: entry 0 (the initial membership at `(0, initializer)`) is dropped from the view; exactly one node initializes (K2) |
| `startup` | `LStepAside` with leader restore off | K7 |

**Leader identity.** In **std** mode a `LeaderId (T, N)` is compared by term, and two ids of the same term and
different nodes are incomparable; the committed leader id is the term. In **adv** mode (the default, and what
every user runs) `(T, N)` is ordered lexicographically, and the committed leader id is `(T, N)`. adv allows
several leaders per term (`(T,1)` then `(T,2)`), but at most one per `(T, N)`. With a static universe (the
analogue of B34), `enc(T, N) = T·|U| + rank(N)` is an order embedding: the vote order, the LogId order,
`candidate_log_ok` and the commit check all become plain integer terms. **adv is standard Raft over ballots**,
ElectionSafety per committed leader id is our ElectionSafety on `enc` terms, and nothing in the proof that ranks
by term breaks. This corrects `../case-studies/survey/openraft.md` §4, which said ElectionSafety does not
transfer to adv mode. The one gap: `elect` jumps from `enc(T, M)` to `enc(T+1, self)`, so `LTimeout` must
accept any higher term, not only `current_term + 1`. std mode is then a different view function on the same
spec.

**Spec changes, by cost** (weeks of proof on the ~17K-line safety proof):

| # | Change | Why openraft needs it | Raft-rs still refines it? | Proof touched | Cost | In |
|---|---|---|---|---|---|---|
| S1 | Views only: std ghost vote, adv `enc`, Pre-Vote, transfer, blank entry, purge, initialization entry | — | — | none | 0 | O4 |
| S2 | `LTimeout` to any higher term | adv's term jump | yes (special case) | 19 uses of `current_term + 1` in the term/vote induction and message invariants | 3–5 days | O0 |
| S3 | A rejection may truncate at ≥ commit and echo `read_ctx` | the follower truncates at `prev` on a conflict; a conflicting heartbeat still acks the read clock | yes | ResponsesAgree, LeaderSelfAgrees | ~1 week | O0 |
| S4 | `prev < commit` counts as matching, the reply carries the segment end | `has_log_id` treats a prev below committed as present | yes | the H4 argument, `truncate_ok` | ~1 week | O0 |
| S5 | Snapshot reply match in [index, commit'] | the reply is `{vote}`, the leader records match = snapshot index | yes | `SnapshotPrefixOk` arms | 2–3 days | O0 |
| S6 | A per-node `accepted` prefix: the part of the log acknowledged to the current-term leader, reset on a term change; invariant `log.take(accepted) == term_log[current_term].take(accepted)`; a follower may commit up to it | under pipelining or a heartbeat at an old match, the follower adopts a commit beyond what this request carried, which `LLearnCommit` cannot absorb | yes (raft-rs's accepted = its matched prefix) | AcceptedAgrees, feeding into SCP | 1.5–2 weeks | O0 |
| S7 | Reads: `LReadRequest` takes any index in [commit, len] whose entry has the current term; answers are local only; `read_ctx` becomes a sequence number with prefix acks | the read index is `max(blank entry, committed)` and can be uncommitted; no `committed_at_current_term` guard; no ReadIndexResp; one ack covers every read queued before it | yes | ReadsBlocked, ReadyReadsOk, `ack_ok` | 1.5–2 weeks | O0 |
| S8 | Persistence in the spec: a durable prefix, a restart that may drop non-durable entries, `replicator_set` counting the leader only up to its durable index | **the leader replicates unflushed entries by design**, which breaks B45's premise; raft-rs's A11 certificates would orphan sent messages | yes | `replicator_set`, `term_commit_quorum`, commit transfer / ARVote, SCP | 3–4 weeks | O8 |
| S9 | Membership as a function of the log: a node's quorum configuration is the fold of its log to the last or second-to-last configuration entry, with at most one uncommitted | openraft's configuration takes effect on append and reverts on truncation; it commits a leave-joint entry under the new quorum before applying it and elects under uncommitted configurations; no view bridges this to raft-rs's apply-time rule | yes (raft-rs is the "second-to-last" case) | A9's chain and both certificate maps, ConfCommitted, L1/L2, the three-case `lemma_commit_transfer`, the read-side `ack_ok`; plus a shared-constituent lemma for the single-step path | 5–8 weeks | O8 |

Every change is a widening that raft-rs still refines; after each one the raft-rs proof must re-verify with no
change to its coupling (the check that the spec was not bent towards openraft). Each change is recorded in
`../spec/raft-spec.md` like the earlier hardening rounds.

## 3. Scope of the first cut, and the boundary rows

**Gate for O1–O7** (configuration and API, not code edits, as raft-rs's gate):
- adv mode, one concrete type config (NodeId = Term = u64, Node = (), Batch = Vec, opaque payload);
- static voters from initialization; learner-only membership entries allowed; voter changes outside (S9);
- `enable_leader_restore = false`, `allow_log_reversion = false`, no `loosen-follower-log-revert`;
- LeaseRead outside (clock); ReadIndex-style linearizable reads inside;
- Pre-Vote, transfer leader, snapshots and purge inside.

**Boundary rows** (initial list; each becomes either a run-time check at the verified entry points or a stated
host contract, as raft-rs's B rows):

| Row | Content | Kind |
|---|---|---|
| K1 | Static universe: all node ids belong to the initial membership (rank space for `enc`) | caller contract (B34's analogue) |
| K2 | Exactly one node calls `initialize` | caller contract |
| K3 | Command executor: a completion is reported only after the IO is durable; commands run in order except for postponement on `when`; entries in (applied, upto] stay readable until applied (the open #2116 breaks this last clause) | host contract, until the executor is ported |
| K4 | `handle_local_io` receives a flush only after the storage callback | host contract |
| K5 | The replication task (`replication/stream_state.rs`, async) sends, for each request, the leader's vote, a `prev_log_id` immediately before the first entry, exactly the leader's log entries in (prev, last], and a `leader_commit` no larger than the leader's committed index; in pipeline mode it also picks the next range itself from the submitted log id | host contract for the whole first cut (user, 2026-10-05); #1795 lives here, so it stays outside the claim |
| K6 | The leader's clock is monotonic (read-queue clock progress) | host assumption |
| K7 | `enable_leader_restore = false`; restart reads as `LStepAside` | gate. Under restore (on by default) a restarted leader keeps the same committed leader id with a shorter log and could reissue log ids followers hold with different payloads: a **candidate finding**, to be settled in O8 |
| K8 | `allow_log_reversion = false` | gate |
| K9 | LeaseRead out of scope | permanent (as raft-rs's B33) |
| K10 | A transfer-induced election checks voter status | to decide in O4 |
| K11 | SaveVote finishes before the next command runs (`vote_handler/mod.rs:215-222` states this assumption but nothing enforces it) | host contract, a candidate for a run-time check |

## 4. Phases

The order is spec work in parallel with porting, then the "foundation" (exec obligations and panic-freedom),
then the ghost log and refinement, then composition, fidelity and the bug experiments.

```
O0 spec widening (S2–S7) ─────────────────────────────┐
O1 port compiles ─► O2 exec obligations ─► O3 panic-freedom ─► O4 log + coupling ─► O5 compose ─► O6 fidelity
                                                                                              └─► O7 re-injection
O8 gate widening (S8 persistence, S9 membership, K7, K8) after the first cut
```

### O0: spec widening (parallel with O1–O3; 5–7 weeks)
S2–S7 of §2, each a widening, each re-checked against raft-rs. Start with S2 (adv), since the port is
monomorphized to adv. Exit: the safety proof verifies with no `assume`, raft-rs's coupling verifies unchanged,
and `../spec/raft-spec.md` records each change with its reason.

### O1: the port compiles (≈ 1 week)
- Vendor the pinned sources into `src/ports/openraft/` with a fetch script and a lock file, as raft-rs and
  Timely (`third_party/openraft.lock`, `scripts/fetch_openraft.sh`).
- Cut at the boundary: the protocol modules verbatim; the 37 boundary files as shims (Timely-style); the
  ≈ 380 decision lines of `raft_core.rs` lifted into a port-owned file. The lift is a new transformation
  (**TO1**), because a verbatim `raft_core.rs` drags in the 22K-line closure; it must keep statement order and
  be diffed against the original line by line.
- Shims for about ten crates (`tracing`, `validit`, `display_more`, `derive_more`, `anyerror`, `thiserror`,
  `openraft_macros`, `maplit`, `rand`, `quorum-set` vendored as source). The 33 `#[tracing::instrument]` and
  63 `#[since]` proc-macro attributes cannot be shimmed by `macro_rules` and are deleted (**TO2**). Six
  let-chains are rewritten for edition 2021 (T3).
- Exit: the port builds in-crate; the diff-1 ledger starts.

### O2: exec obligations (1.5–2 weeks)
- Monomorphize to the one config (T4, forced: Verus rejects the GATs in `RaftTypeConfig`, `Batch<T>` and
  `Responder<T>`; about 313 signature lines, against raft-rs's 31).
- `C::now()` (12 sites) becomes an explicit input through an `external_body` clock; the one `rand` site is host.
- Spec impls for the 8 hand-written `PartialOrd`/`Ord` impls (vote and leader-id orders), as pure additions.
- 158 iterator chains and 64 closures: T3/T6 where Verus rejects them (`position`, `slice::swap`,
  `sort_by` in quorum-set); VecDeque, BTreeMap/BTreeSet lookups and `impl Iterator` arguments already verify.
- **Main risk:** handler structs holding `&'a mut` fields into the Engine (10 structs, 29 fields). The probe
  compiled the pattern with a by-value receiver; two `&mut self` idioms failed. If this does not yield, a
  registered transformation (**TO3**) rewrites the handler borrow, keeping the call graph.
- The `unsafe` repr cast in `log_id/std_log_id.rs:17` disappears with the adv monomorphization.
- Exit: every module of the verified region inside `verus!`, 0 errors on the pinned and rolling Verus.

### O3: panic-freedom and the structural invariants (2–3 weeks)
- 83 sites in the core (25 `unwrap`, 1 `expect`, 1 `panic!`, 7 `unreachable!`, 4 `assert!`, 45
  `debug_assert!`) plus about 10 in quorum-set become obligations; `abort` carries `requires false` (A5's
  rule; `debug_assert` counts as `assert`, since it is a stated invariant the code relies on).
- The invariants they need are the foundation the refinement proof reuses:
  - `VecProgress`'s descending order (the #1802 class: a broken order made the scan commit a value two of five
    voters held);
  - `IOProgress` monotonicity, accepted ≤ submitted ≤ flushed;
  - `membership_state`'s committed/effective relation, `leader_log_ids`, `RaftState::validate()` (the 16
    `validit::less_equal!` checks in 7 `Validate` impls become the type invariants);
  - the `Valid<T>` wrapper (about 47 writes through `DerefMut`) is reasoned about through its invariant.
- Rule kept from raft-rs: the verifier flags a site first, a witness on upstream comes after. Flagged sites go
  into a findings file with the raft-rs format.
- Exit: 0 trusted panic sites in the verified region, except those listed as host contracts.

### O4: the ghost log and the coupling (3–4 weeks)
- Ghost operations next to the Engine's statements (pure additions, diff-2, the raft-rs lint).
- Views: `enc` for leader ids; the ghost grant record for `voted_for`; V1/V2 (role-frozen votes, leader-frozen
  matches) carried over; the `accepted` prefix (S6); the read queue to `pending_reads` (S7).
- E1 at the output: messages in `Command::SendVote` / `SendPreVote` / `BroadcastTransferLeader` are covered
  directly. For `Replicate`, E1 is stated at the Engine's command (the range and the leader's vote) and K5 maps
  it to the wire message. Porting the payload construction is deferred (user, 2026-10-05): it is mechanism
  around the protocol, though not free of safety consequences (#1795), and it is async.
- Every Engine entry point closes its actions; the lifted `raft_core` decisions close theirs.
- Exit: `inv` holds at every entry point; every action of §2's table closes.

### O5: composition (≈ 1 week)
`theorem_compose` is reused; the bridge supplies node certificates over `enc` ranks. Exit:
`theorem_compose_safety` for the openraft port.

### O6: fidelity and cost (1–2 weeks)
- Differential testing at the Engine boundary: the same events into the port and the pinned original, compare
  the command streams and state field by field. openraft ships 5.5K lines of pure-state Engine tests
  (`engine/tests/`, `handler/*/…_test.rs`): run them against the port.
- A runtime host: openraft's own `RaftCore` driving the verified Engine through the cut, running openraft's
  integration tests and, if feasible, its turmoil simulation and Jepsen suite.
- Benchmarks of the Engine paths, port vs original.

### O7: bug re-injection (≈ 1 week)
Put each fixed bug's pre-fix code back into the port and record which obligation fails. 0.9.24 supplies #1802
and #1808.

| Bug | Expected to fail | Phase |
|---|---|---|
| #1802 (VecProgress skipped `move_up`) | quorum-set's order invariant; then `LAdvanceCommitIndex`'s quorum guard | O3 / O4 |
| #1808 (stale membership after snapshot) | the configuration coupling at install (needs S9's view, or the static gate makes it vacuous: say which) | O4 / O8 |
| `cecb5de8d` (stale pipelined acks advanced `matching`) | V2's match monotonicity; harmful only under log reversion | O4, with K8 relaxed |
| #1892 (higher-term snapshot at a lower index kept a conflicting tail) | no `LInstallSnapshot` outcome fits; the fixed code's asserts become panic obligations | O3 / O4 |
| #2120 (out-of-order acks regress matching; fixed on main) | V2's match monotonicity, and the debug assert at `progress/entry/update.rs:144` | O3 / O4 |
| #1795 (`prev_log_id = None` gap) | AppendEntries contiguity; in the replication task | outside the first cut (K5) |
| #2118 (unflushed IO marked flushed) | the flush certificate (K3/K4) | O8 (S8) |
| #2116 (open: `unwrap` on a purge/apply race) | K3's readability clause | host; in the proof only if the executor is ported |
| #2095, #2117 | client semantics, liveness | outside the method |

### O8: widening the gate (after the first cut; 8–12 weeks)
S8 (persistence) first, since it settles #2118's class and K3/K4; then S9 (membership by log), which lifts the
static-voter gate; then K7 (leader restore, with the candidate finding) and K8 (log reversion, which brings
`cecb5de8d` into scope).

**Total.** First cut (O0–O7): about 11–13 weeks, with O0 running alongside O1–O3. Full coverage (O8): another
8–12 weeks.

## 5. Risks and stop conditions

| Risk | Mitigation / stop condition |
|---|---|
| The `&mut` handler idiom does not verify | TO3, a registered borrow rewrite; if it changes the call graph, stop and re-plan the cut |
| The AppendEntries payload is built in async code | kept outside as K5 and stated in the claim; porting it is a later option |
| S9 (membership) proves more expensive than 8 weeks | the first cut stands on static voters; S9 is reported as future work, as raft-rs's A9 was scheduled late |
| A spec change that raft-rs no longer refines | the change is wrong: rework it; never fork the spec per implementation |
| Churn on `main` | exact pin; re-pinning is a separate, recorded step |
| Single maintainer, alpha API | the claim is about the pinned commit; Databend's alpha.29 is the deployment we name |
| Overlap: Specula ran TLC on openraft (0 violations); Antithesis reports unspecified bugs | our claim is an unbounded proof of the code; prior-work statements from the public record only |

## 6. Decisions taken and open

Taken 2026-10-05: pin `main` at `49488dd5`; adv mode; 0.9.24 for re-injection; spec work in parallel with
porting; the first-cut gate of §3.

Taken by the user, 2026-10-05: openraft replaces noraft in `../case-studies/selection.md` §0 (direction 2,
noraft the fallback); the replication task's payload construction stays outside for the first cut (K5).

Open, for the user:
- Whether to report the leader-restore candidate (K7) and the K11 assumption upstream once witnessed (so far no
  upstream reports, by decision).

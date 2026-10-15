# The Mako line: claims, artifacts, status

Opened 2026-10-05. Mako (OSDI'25) is a speculative distributed transaction
system with geo-replication; its replicas run Raft. This case study is Mako's
Raft core, verified **in place**: the crate here is the one Mako builds and
runs, not a port of it. The work was done in the Mako repository (branch
`verus-raft`; its plan, ledger and reports are in `docs/verus/` there) and is
copied here at commit `459c87c83`.

Documents: this roadmap; [findings.md](findings.md) (every bug found);
[host-contract.md](host-contract.md) (what the certificate assumes of Mako).

## 0. Claims

- **What is verified.** `raft-core`, Mako's Raft core: every Raft decision of
  the server (elections, voting, log matching, append and truncation, the
  commit rule, role changes), behind one entry point, `step(Event)`, that runs
  each call to completion. 10,487 lines: 3,681 lines of executable code, 4,580
  ghost lines (2,271 of them in the Verus-only coupling module), the rest
  comments and layout.
- **What is proved** (Verus 0.2026.08.02.b677dd5, `387 verified, 0 errors`;
  trusted: one function, `blocks_for`, a `u64::div_ceil`):
  1. every core call is free of panics and overflow under its precondition;
  2. the coupling invariant `ginv`: the core's ghost log is a certificate of
     its history under this repository's ghost-log method (`log_inv`, `wf`,
     `routed`), and replaying it gives the core's state as the spec sees it;
     `step` and `step_checked` keep it under each event's premise;
  3. the per-node certificate, `lemma_node_cert`;
  4. the cluster theorem, `theorem_mako_safety`: n such cores under any
     causal schedule satisfy `RaftSafetyInvariant` after every step (this
     repository's `theorem_compose_safety`, instantiated). Liveness is not
     proved.
- **Against which spec.** This repository's Raft spec at `d7e04ed7`
  (2026-09-27) plus two patches (§2).
- **The gate** (the verified configuration): snapshots off, failover on, a
  static membership containing the server. Mako fails closed outside it when
  `MAKO_RAFT_VERIFIED_GATES=1`.
- **Fidelity.** There is no port to compare: Mako links this crate (cargo
  erases the ghost code) and calls only `step`. Mako's own checks: a recorder
  at `step` and a replayer show that recorded runs (a full lab run and two
  benchmark runs, 31,792, 41,361 and 108,318 steps) replay byte for byte
  through the core, and its performance checkpoint against the
  pre-verification build passes on all seven points.
- **Findings.** The work found 19 defects in Mako's Raft, 7 of them in the
  protocol. The proof itself flagged two: a safety race (latent in
  production) and a liveness one ([findings.md](findings.md)).

## 1. The artifacts

| Path | What |
|---|---|
| `src/ports/mako/core/` | the crate, unchanged from Mako's `src/deptran/raft/core/`; a crate of its own, not a module of tla-rs |
| `src/ports/mako/core/src/coupling.rs` | the coupling: `state_view`, `ginv`, the segment lemmas, `lemma_node_cert`, `theorem_mako_safety` (compiled only by Verus) |
| `src/ports/mako/core/src/event.rs` | `Event`, `Reply`, `step`, `step_checked` (message admission) and their contracts |
| `src/ports/mako/core/tests/` | `step_checked.rs`; `b17_round_end.rs`, Finding 1's witness (ignored) |
| `src/ports/mako/spec/` | the spec manifest (`SPEC_VERSION.toml`: base commit, patches, file hashes, Verus version) and the two patches |
| `src/ports/mako/verify.sh`, `trusted.txt` | the check, and the trusted functions it allows |
| `docs/ghost-log/mako/` | this roadmap, the findings, the host contract |

To reproduce:

```bash
src/ports/mako/verify.sh --verus /path/to/verus   # 387 verified, 0 errors; trusted: blocks_for
cd src/ports/mako/core && cargo test              # ghost code erased; B17's witness is ignored
```

## 2. The spec

The spec is not duplicated in the tree. `verify.sh` rebuilds it from this
repository's history at `d7e04ed7`, applies the two patches, checks every
spec file's sha256 against the manifest, exports it once with Verus and
imports it into the core's proof (the core refers to it as `glr::...`).

- **S1** (`0001-...`): `LRejectAppendEntries` loses its guard. Any server
  may refuse any AppendEntries: its state is unchanged and it sends one
  `AppendResponse{term: own, success: false, match_index: 0, read_ctx: 0}`.
  Why it is still Raft: a refusal is observationally a lost message plus an
  unsuccessful reply, which the network can already produce, and a leader can
  do nothing with an unsuccessful reply but move `next_index`, which
  `LHandleAppendReject` treats as unconstrained bookkeeping. Mako needs it
  because its server refuses messages the spec's guard would accept (a
  stopped or fenced server, an unrecognised sender, an undecodable payload).
  Proof maintenance: one hint in `lemma_follower_commit_prefix_advanced_common`.
  The full crate with S1: 2129 verified, 0 errors, as before.
- **`pub mod protocol`** (`0002-...`): visibility only, so the core can import
  the spec.

## 3. How the core meets the spec

One entry point: the shell builds an `Event`, calls `step` (or `step_checked`
for a network message) under its lock, and carries out the actions the call
returns; the core takes no lock, does no I/O, reads no clock. Each call closes
these spec actions:

| Core call | Segments (spec actions) |
|---|---|
| `configure` | LoadConfig |
| `append_local` (Propose) | ClientRequest |
| `start_election` | Timeout (one broadcast RequestVote) |
| `raft_on_request_vote` | StepDown when the request's higher term is taken up, then GrantVote or RejectVote |
| `election_settle` | a higher reply term: StepDown; won: ReceiveVoteGranted per granted reply, BecomeLeader, and the rollback's StepAside; lost, timed out, stopped: StepAside |
| `raft_on_append_entries` | StepDown when the term is higher, then RejectAppendEntries (and a candidate's StepAside on a committed-conflict refusal), or one FollowerAppendEntries per entry of the batch |
| `heartbeat_tick` | AdvanceCommitIndex, then SendAppendEntries per entry of each follower's batch |
| `heartbeat_on_reply` | StepDown, or HandleAppendResponse when a success reports past the spec's match, or nothing |
| `heartbeat_round_end` | AdvanceCommitIndex (premise: the server leads; Finding 1) |
| `SetFollower`, `StepDown` events | StepAside from a leader or candidate |
| the rest (timers, round state, the read-index ledger, the applied mark) | nothing the spec sees |

The views the coupling needs: a heartbeat's commit is `min(commit, prev)`; a
leader's concrete match index never exceeds the spec's; `next_index` is a
shadow, and vote refusals at or below the campaign term are unmodelled
([host-contract.md](host-contract.md) §2).

## 4. Status and next steps

The proof is complete for the gate above. Possible next steps, none scheduled:

1. **Spec subsumption or retargeting.** The core is proved against the spec
   of `d7e04ed7` + S1. The Raft spec on `main` has since gained joint
   consensus, snapshots, crash and restart, and reads. Either prove that the
   current spec refines this one (as openraft's O9 does for its copy), or move
   the coupling to the current spec.
2. **S1.** Review whether S1 belongs in the shared spec.
3. **Finding 1's fix** (Mako's decision): one branch in the core; it turns the
   round end's premise into a check.
4. **B18.** Weaken the reply's and the round end's premises (ghost only).
5. **The gate.** Snapshots and membership changes stay outside it; Mako's
   snapshot paths would need the snapshot actions of the current spec.

## 5. Decisions

- Old spec copy: the core stays proved against `d7e04ed7` + S1, rebuilt from
  history rather than copied into the tree (user, 2026-10-05).
- A separate crate, verified with `verify.sh`, not a module of tla-rs (user,
  2026-10-05).
- The branch: `work/mako-raft-log-refinement` (user, 2026-10-05).

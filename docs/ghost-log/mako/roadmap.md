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
  each call to completion. 10,283 lines after the refactor of 2026-10-15 (§6):
  3,681 lines of executable code (unchanged by it), about 4,370 ghost lines
  (about 2,130 of them in the Verus-only coupling module), the rest comments
  and layout.
- **What is proved** (Verus 0.2026.10.12.4bfc2b4, `383 verified, 0 errors`;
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
  The ghost log is the core's only proof state (the method's H, as in
  raft-rs after H3): the spec fields the core keeps no copy of are read from
  its replay (§6).
- **Against which spec.** This repository's Raft spec at `2915cec7` (the
  manifest's base: `main` at `5f483897` plus the library's run theorem and
  Raft's instance of it, A18-3), plus two patches (§2). The Raft spec files
  are the same as at `1bb2f142` (2026-10-15 to 2026-10-30, §8) and at
  `6ae41008`; until 2026-10-15 it was the spec of `d7e04ed7` (2026-09-27);
  §6 records that move.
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
| `src/ports/mako/core/src/coupling.rs` | the coupling: `state_view` (with the three replay views), `ginv`, the segment lemmas over the library's group lemmas, `lemma_node_cert`, `theorem_mako_safety` (compiled only by Verus) |
| `src/ports/mako/core/src/event.rs` | `Event`, `Reply`, `step`, `step_checked` (message admission) and their contracts |
| `src/ports/mako/core/tests/` | `step_checked.rs`; `b17_round_end.rs`, Finding 1's witness (ignored) |
| `src/ports/mako/spec/` | the spec manifest (`SPEC_VERSION.toml`: base commit, patches, file hashes, Verus version) and the two patches |
| `src/ports/mako/verify.sh`, `trusted.txt` | the check, and the trusted functions it allows |
| `docs/ghost-log/mako/` | this roadmap, the findings, the host contract |

To reproduce:

```bash
src/ports/mako/verify.sh --verus /path/to/verus   # 383 verified, 0 errors; trusted: blocks_for
cd src/ports/mako/core && cargo test              # ghost code erased; B17's witness is ignored
```

## 2. The spec

The spec is not duplicated in the tree. `verify.sh` rebuilds it from this
repository's history at `2915cec7` (§8; `1bb2f142` before, §6), applies the two patches, checks every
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
  The full crate with S1 at `6ae41008` (plus the library's group lemmas,
  §6), on Verus 0.2026.10.12: 2761 verified, 1 error, the error a resource-limit flake in the raft-rs port's
  `lemma_comp_guards` (not a spec module, not imported by the core; it
  verifies alone with a higher limit, and raft-rs's A14 record already lists
  it as near the limit). Every module the manifest hashes verifies (§6).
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

The proof is complete for the gate above (its audit surface: §7). Possible next steps, none scheduled:

1. ~~**Spec subsumption or retargeting.**~~ Done 2026-10-15: the coupling
   is proved against the current spec (§6). What the gate leaves outside
   (snapshots, membership changes, restart, reads) is now a matter of the
   gate alone, item 5, not of the spec version.
2. **S1.** Review whether S1 belongs in the shared spec.
3. **Finding 1's fix** (Mako's decision): one branch in the core; it turns the
   round end's premise into a check.
4. **B18.** Weaken the reply's and the round end's premises (ghost only).
5. **The gate.** Snapshots and membership changes stay outside it; Mako's
   snapshot paths would need the snapshot actions of the current spec.

## 5. Decisions

- Old spec copy: the core stays proved against `d7e04ed7` + S1, rebuilt from
  history rather than copied into the tree (user, 2026-10-05). Superseded
  2026-10-15: the manifest now names `main` at `6ae41008`, still rebuilt from
  history (§6).
- A separate crate, verified with `verify.sh`, not a module of tla-rs (user,
  2026-10-05).
- The branch: `work/mako-raft-log-refinement` (user, 2026-10-05).

## 6. The spec moved to `main` (2026-10-15)

Done on a scratch branch (= `main` at `6ae41008` plus `work/mako-raft-log-refinement`,
fast-forwarded into `work/mako-raft-log-refinement` the same day and deleted;
merge `b371f4ae`); the branch now carries it.

**What moved.** The manifest `src/ports/mako/spec/SPEC_VERSION.toml` now
pins `1bb2f142` (`main` at `6ae41008` plus the library's group lemmas of
the refactor below): the Raft spec with joint consensus (A9-2),
snapshots, crash and restart, and reads, and the common ghost-log library
`src/protocol/ghost_log_{core,local,node,certs,wire,outputs}.rs`, which
`src/protocol/Raft/ghost_log.rs` (the module Mako imports) is now a thin
instance of. The two patches apply unchanged. Verus 0.2026.10.12.4bfc2b4 (the
gate's rolling release) replaces 0.2026.08.02.

**What the core needed: two edits, both in `core/src/coupling.rs`.**

1. `state_view` sets the spec's new `outgoing` field (the leaving half of a
   joint configuration) to the empty set: Mako's configuration is static
   under the gate.
2. `lemma_commit_quorum`: A9-2 made the spec's quorum test (`quorum_ok`) a
   majority of both halves of the configuration. Six asserts show that with
   `outgoing` empty the voters are the configuration and the old majority
   argument is the new one.

Nothing else changed: `387 verified, 0 errors`, trusted `blocks_for`, and
`cargo test` passes as before. Every other new spec action (snapshot,
restart, read, joint-configuration steps) is simply never closed by a Mako
segment, so the proof does not mention it.

**What the common library bought Mako.** Nothing yet in lines, by design:
Mako consumed `Raft::ghost_log`'s names before the move and the move kept
them as forwarders. A measurement of `coupling.rs` (2,271 ghost lines) by
what each line does:

| Part | Share | Lines |
|---|---|---|
| calls into the library (open/set/send/close wrappers, `log_inv`, `wf`, `routed`, the node certificate and composition) | 4% | 127 |
| views (`state_view`, message views) | 10% | ≈230 |
| segment shapes (which spec action each core call closes, and with what) | 11% | ≈250 |
| the action proofs (the per-call `ginv` preservation) | 64% | ≈1,450 |
| other | 8% | ≈190 |

So in a second implementation the templated part is 4% of the coupling and
the action proofs, which are Mako's and no one else's, are two thirds. This
is the "T5, second implementation" data point in
[../raftrs/roadmap.md](../raftrs/roadmap.md) A14: templates remove the
repeated statements, not the proofs.

**The refactor (the same day).** Two changes make Mako's proof an instance
of the library in the same sense raft-rs is, with no change to its
structure (one ghost assignment of the whole group per core call, one `ginv`
preservation lemma per shape):

1. *The ghost operations are the library's.* Mako's own `log_ok`,
   `seg_sends_to` and `lemma_g_open/set/send/close` (129 lines) were the
   library's segment lemmas re-bundled with `routed` and a single-destination
   routing ticket. They are now `group_ok`, `seg_sends_to` and
   `lemma_group_open/set/send/close` of `src/protocol/ghost_log_local.rs`,
   generic over the protocol (130 lines, proved once), with forwarders in
   the Raft instance; they are the proof-form twins of `ghost_log_node`'s
   exec operations, for a node whose log is written in ghost code. Mako
   calls them 59 times and defines nothing of its own on the log side.
2. *H1: the three ghost caches are gone.* `g_votes_`, `g_match_` and
   `g_next_` (12 ghost writes, about 80 reads, 99 contract lines) are
   replaced by `votes_view`, `match_view`, `next_view`: the replay's
   `votes_granted`, `match_index`, `next_index`. `g_log_` is the only ghost
   field. V2 and the candidate's own vote are now stated over the replay.

The proof did not resist: every lemma verified unchanged except for the
dropped hypotheses. `coupling.rs` 2,714 → 2,560 lines, the crate 10,495 →
10,283; `383 verified, 0 errors` (the four wrappers were the four items
lost); `cargo test` passes; the five negative controls (`negative.py`, now
with `NEGATIVE_JOBS` to cap its parallel Verus runs): all seven mutants rejected (B17, B5, B3, B16, B4 and the two relaxed variants, each failing on the named obligation; the baseline copy 383/0). The gate
on the branch (the library change goes to `main`): green (format, test, lint, rolling, drift; the rolling job 2,762 verified, 0 errors, the trigger-note table empty).

**The proof, by the raft-rs accounting** (`scripts/locality/mako_measure.py`:
`coupling.rs` by function role over VIR extents, the exec files by line, each
ghost line refinement-related or ordinary by the names it uses; the raft-rs
figures are those of 2026-10-14 in [../raftrs/roadmap.md](../raftrs/roadmap.md)).

| Part | Mako | raft-rs |
|---|---|---|
| ghost lines inside the exec files (contract 1,073, proof 761, recording 62, spec/proof items 603, fields 6) | 2,505, of which 409 refinement-related | 7,511, of which ≈2,170 |
| the implementation's own proof module (`coupling.rs`; 2,157 lines in items, 403 comments and headers) | 2,560 | 5,958 |
| the Raft protocol-side instance, shared by both | 2,537 | 2,537 |
| total, library excluded | 7,602 | ≈16,000 |

Refinement only, implementation side: 2,157 + 409 ≈ 2,570 lines (raft-rs ≈ 6,650).
`coupling.rs` by role: action lemmas 1,001 (46%), segment shapes 300 (the
statements of what each call records; raft-rs's recording call sites), batching
decomposition 279, views 184, view algebra 133, protocol reasoning 118, other
predicates 104, composition 37. The templated part is about 200 lines (62
recording lines, 113 frame clauses in the lemmas' hypotheses, 18 mechanical
asserts; no ghost operations and no bookkeeping lemmas of its own), 8% of the
refinement proof against raft-rs's 29%; the day's refactor removed 228 of it.
The representation layer (views and their algebra) is 317 lines (raft-rs ≈ 950:
Mako has a static configuration, no persistence, no compaction).

Covered code: 3,297 exec lines by the same counter (Mako's own count, which
includes attributes and closing lines, is 3,681); 283 exec functions, 279
verified bodies, one trusted (`blocks_for`, 2 lines). The ratios, on 3,297
(raft-rs on 7,200 in parentheses):

| Numerator | Lines | Ratio |
|---|---|---|
| implementation-side refinement proof | 2,570 | 0.8 : 1 (0.9) |
| + ordinary verification in the exec files (panic and overflow freedom, data-structure contracts) | 4,670 | 1.4 : 1 (1.7) |
| + the Raft protocol-side instance | 7,200 | 2.2 : 1 (2.0) |
| + the common library (3,253) | 10,450 | 3.2 : 1 (2.4) |
| + the atomic spec and its safety proof (18,500) | 28,950 | 8.8 : 1 (5) |

The implementation pays 1.4 lines per covered line, of which 0.8 is
refinement; the shared parts weigh more than for raft-rs only because Mako's
covered code is less than half of raft-rs's (a reduced core: no snapshots,
no membership change, no reads, no persistence, per-entry appends).

**The output coupling (the same day).** The sender's side of the message
views (`host-contract.md` §2) had been a reading of the shell's code: the
coupling recorded `Send`s, and the shell was assumed to send what they
describe. It is now a theorem about the core's return value, Mako's analogue
of raft-rs's `wire_ok`: `reply_send(pre, post, ev, r, d, m)` reads from a
reply the `(rank, message)` pairs the shell sends (a campaign's RequestVote,
a vote's answer, an append's answer, a tick's `AppendSend` components through
`send_msg`), and `step` and `step_checked` ensure `sends_recorded`: every such
pair is a `Send` the call appended. Five lemmas over the segment shapes
(`lemma_timeout_log_send`, `lemma_vote_group_send`, `lemma_ae_log_send`,
`lemma_send_segs_send`, `lemma_tick_sends_recorded`; 58 lines of definitions, 167 of proof) and one new
clause on `raft_on_append_entries` (an acceptance answers at the leader's
term with match `prev + count`) carry it; the four arms of `step` call them.
`392 verified, 0 errors`; the exec code is untouched. What is still assumed
of the shell is the wire column: it sends the reply's content, unchanged, to
the peer it names.

*Second pass (2026-10-16), after an outside check.* The tick's messages had
been rebuilt from the leader's log by the header's fields; a mutant that
cleared `cmds_`/`terms_` before the send still verified. Now `payload_ok`
states that an `AppendSend`'s payload (`cmds_`, `terms_`, `entry_term_`) is
the log from `prev + 1` through `sent_end_index_`, `heartbeat_select_payload`
proves it where the payload is built (loop invariants over the batch), and
`payload_msg` reads each component from the payload, with `lemma_payload_msg`
tying it to the segment's `send_msg`. One assumption had to be named:
`axiom_value_view_clone` (a command's value view survives the clone the tick
takes; `C: Clone` is the host's), the second entry of `trusted.txt`. `394
verified, 0 errors`; `negative.py` gained the mutant `OUT-payload`, rejected
at `payload_ok`.

Against the contract framework (`../theory/contract-framework.md` §8),
Mako's row now reads like raft-rs's: `Couple` is `ginv`'s
`replay == state_view` with the view read from the replay where the code
keeps no copy; `Segment`/`Close`/`LogInv` are the library's; `I(H)` is the
Raft instance's `wf` and `routed`; `Valid` is `RaftP::enabled ≡ true`; the outputs
are bound to the log by `sends_recorded`; the composition is Raft's. What differs from raft-rs is only *how the log is
written*: Mako assigns a whole group in ghost code and proves its shape
afterwards (the proof-form operations), raft-rs records as it executes
(the exec operations). Both are instances; the library now has both
surfaces.

## 7. The audit surface (A16 applied, 2026-10-17)

raft-rs's A16 (`../raftrs/roadmap.md` §3) applied to the core, the same day and in the same shape.

- **The index.** `scripts/locality/audit_surface.py funcs.json mako` writes [audit-surface.md](audit-surface.md):
  every definition the theorem's statement depends on (`theorem_mako_safety`, `ginv`, `step` and
  `step_checked`'s contracts, the core's `inv`), classified. `verify.sh` dumps the core's VIR after
  verifying (a second Verus run without verification, about 30 s) and fails if a category grew beyond the
  index (`AUDIT_SURFACE=0` skips it).
- **One directory.** `core/src/surface/{views,scope,couple,bindings}.rs` hold the spec functions of the
  surface, moved verbatim from `coupling.rs` (2,873 → 2,493 lines), which keeps the proofs and
  re-exports the names. Verification only, like `coupling.rs`.
- **The trusted manifest.** `trusted.txt` is in the shared format (`<file>:<name>  <kind>  <reason>`) and
  checked by `scripts/trusted_manifest_lint.py --port src/ports/mako/core/src --manifest
  src/ports/mako/trusted.txt` from `verify.sh`, recursively (the old grep missed `surface/`); three items:
  `blocks_for`, `value_view`, `axiom_value_view_clone`.
- **The gate as a table.** `surface/gate_schema.json` → `surface/scope_gen.rs` (`coupled`, `coupled_checked`)
  and [gate.md](gate.md): the premise of each event, 8 feature premises (the gate `gated_`, Finding 1's
  round-end premise) and 5 state premises (Setup's order, the role read under the lock), each with what it
  says and the row that explains it. `admits` stays beside the events.
- **The state view as a table.** `surface/view_schema.json` → `surface/views_gen.rs` (`state_view`) and
  [views.md](views.md): the 14 fields, each with its expression, core field and note. Mako's messages have
  no single view (each reply kind reads as the spec's message in `bindings.rs`), so there is no message
  table.

The core's own surface, by the index (`views + scope + coupling + bindings + trusted`): 333 lines before,
273 after (views 84, scope 43, coupling 24, bindings 115, trusted 7), plus the two tables (40 + 34 lines) and
the structural `inv` / `wf` (100). Against it: 2.5k lines of proof in `coupling.rs` and the lemmas in the
exec files, which nobody reads for correctness. The proof is unchanged: 394 verified, 0 errors.

*Revised 2026-10-18 (A17).* The index now roots `step` and `step_checked` (listed with the names of their
`requires`: `inv`, `admits`, and the host's premises) and the four method declarations of `InboundBatch`,
the trait the shell implements (`decode_terms`, `entry_at`, ...: their contracts are assumed of the shell),
unfolds the trusted contracts, and marks every row of the frozen spec export `glr@1bb2f142:` with a
provenance note, since those line numbers are the export's, not this checkout's. The own figure stays 273.

*A17b (2026-10-18).* The receiver's column of `host-contract.md` §2 is now a theorem for the four inbound
events: `step` ensures `recvs_from_input(pre, post, &ev)` (`core/src/surface/bindings.rs`), every `Recv` the
call appended is a reception the event stands for (`event_recv`: the vote request from its candidate, the
batch's components from its leader (`ae_comp`), the append reply from the slot's follower, a settled tally's
vote replies), and `step_checked` ensures it against the event as F9 reads it (`recvs_from_input_checked`: a
success past this leader's log is the unavailable reply). The proofs read the handlers' log shapes
(`vote_group`, `ae_log`, `reply_log_ok`, `settle_entries_ok`) through `recvs_only` / `ae_recvs_ok` and the
no-reception lemmas of the Set / Send / Close pushes (`coupling.rs`, "What a group receives"). Not yet
stated: that the other events append no `Recv` (true of their shapes, `timeout_log`, `tick_sends_log`,
`advance_log`, ...; not a theorem). The index also resolves the spec's trait declarations to `RaftP`'s
implementations (instance 267 → 515 lines). The own figure is 375 (bindings 115 → 136 plus the message
constructors `comp_msg` / `empty_msg` and `spec_follower` the column names); 411 verified, 0 errors.

## 8. The run theorem (A18-3, 2026-10-30)

`theorem_mako_safety` took a schedule of the cores' segments with `sched_ok` and `causal`, premises over
the whole schedule. The library's run theorem (`src/protocol/ghost_log_run.rs`,
`../raftrs/roadmap.md` §3 A18) builds that schedule from a run, and `theorem_mako_run_safety`
(`core/src/coupling.rs`) states Mako's cluster safety with per-packet contracts only:

```
every core keeps inv and ginv, at its rank in an n-member cluster
∧ run_ok(the cores' logs, stamp)
⇒ a schedule that runs every closed segment of every core once,
  with RaftSafetyInvariant after every step
```

`run_ok` asks, for a stamp per segment (the real time at which the call that opened it began), that each
core runs one call at a time (C1), and that every message a segment consumed was emitted to that core by a
segment that began earlier (C2). Mako meets C2 at every call boundary: the shell sends a reply's messages
after the call that recorded them has returned (host-contract.md §2, the sender's column), so their
segments are closed when the messages leave.

**The spec pin moved** from `1bb2f142` to `2915cec7`, the commit that adds Raft's instance of the run
theorem. Among the hashed files only `Raft/ghost_log_compose.rs` (the library instance of A14 T6 and the
run instance) and `ghost_log_local.rs` changed; the Raft spec files are byte for byte the same, and both
patches apply unchanged. The library's `ghost_log_compose.rs` and `ghost_log_run.rs` are hashed too now.
The manifest was moved by hand (its generator is not in this repository). `lemma_cluster_certs` factors
the certificate step out of `theorem_mako_safety`, which keeps its statement. Verus 0.2026.10.18: 413
verified, 0 errors (411 before, plus the two new items); the audit-surface index is regenerated for the
new export (the `glr@` rows now point into `2915cec7`).


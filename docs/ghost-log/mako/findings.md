# Findings in Mako's Raft from the verified core

Status as of 2026-10-05. Mako reference: branch `verus-raft`, commit `459c87c83`
(the core last changed at `3a90e56c8`); the core here, `src/ports/mako/core/`, is
that crate unchanged, so the `core/...` line numbers below hold in both
repositories. The numbers B1-B19 are Mako's bug log (`docs/verus/bugs-found.md` in
the Mako repository), which records every defect found during the work, whether
or not verification found it.

## How a finding is made here

The core is proved against the Raft spec through its coupling invariant: every
core call must close a sequence of spec actions, and replaying its ghost log must
give the core's state as the spec sees it ([host-contract.md](host-contract.md)
§0). When a call's obligation cannot be discharged because the code does
something the spec's action does not allow, the site is **flagged**. Whether the
flagged behaviour is reachable is a separate step, settled by a scenario and,
where possible, a test that drives the unmodified core into it.

Two findings came out of the proof: Finding 1 is a safety defect, Finding 2 a
liveness one. Neither is fixed in Mako yet (the Mako owner's decision,
2026-10-04); the certificate keeps each as a recorded premise instead of hiding
it. The remaining sections list a proof-coverage gap and the protocol-level
defects found by reading the code while preparing the proof.

## Finding 1 (Mako B17): the round end can commit after leadership is lost

**Where.** `core/src/heartbeat.rs`, `heartbeat_phase3_locked` (`:1663`):
`raft_commit_advance` (`:1689`) runs whether or not the server still leads;
`is_leader` reaches only the read-index settlement after it. Mako's shell checks
leadership on an unlocked mirror before taking the lock that runs the round end
(Mako `src/deptran/raft/src/server_cc.rs:310` against `:315`).

**How flagged.** Coupling the round end to `LAdvanceCommitIndex`, whose guard is
`role is Leader`: the obligation needs the server to lead, and nothing in the
core establishes it.

**Scenario.** Five servers A-E; entries 1-8 everywhere.
1. Term 2: A leads, appends 9 and 10 and replicates neither.
2. Term 4: D wins (B's and E's votes), appends its no-op at 9, reaches only E,
   and goes quiet.
3. Term 5: A wins (B's and C's votes), appends its no-op at 11, and replicates
   9-10 to B and C, so its match table holds B = C = 10. Entry 10 is of term 2, so A rightly commits
   nothing.
4. Term 7: D returns and wins (B, C and E vote: its last term, 4, beats their 2)
   and appends its no-op at 10.
5. A's heartbeat round passes its leadership check; before its round end takes
   the lock, A takes D's RequestVote (A steps down to term 7) and D's
   AppendEntries (A's 9-11 become D's 9, term 4, and 10, term 7).
6. A's round end runs anyway: the majority match is 10 (A, B, C, from term 5,
   acknowledging A's old entries), A's entry 10 is now of term 7, its current
   term, so A commits and applies index 10, which only A and D hold.

If D then fails before its entry 10 spreads, E can win term 8 (B and C vote for
it) and put its own no-op at 10, which the cluster commits.

**Consequence.** State Machine Safety (A applied a different entry at index 10
than every other server) and Leader Completeness (an entry A committed is absent
from leader E's log). A also refuses E's entry 10 forever, as a conflict at or
below its commit index. With a client command one index further, A executes a
transaction the cluster discards.

**Witness.** `core/tests/b17_round_end.rs` drives one core through A's inputs in
the scenario's order. It asserts the correct outcome and is ignored, so the suite
stays green; `cargo test --test b17_round_end -- --ignored` fails today (A's
commit index moves from 8 to 10).

**Reachability.** Not in Mako's production build (an inference from its
threading): every step that changes the role or replaces the log's tail runs on
the server's single transport poll thread; nothing between the check and the lock
suspends; and the lock is a blocking mutex, so while the round end waits for it
no handler can run. Mako's lab builds call the handlers directly from a test
thread (Mako `src/deptran/raft/src/lab.rs:520`, `:534`), which can open the
window. The defect is the core's: any change that moved a handler off the poll
thread, or added a suspension point between the check and the lock, would expose
it.

**Fix (proposed, not applied).** Advance only while leading: call
`raft_commit_advance` when `core.is_leader_` holds, else report no advance. One
branch; with it the round end's premise becomes a check.

## Finding 2 (Mako B16): an entry without a value is never replicated

**Where.** The leader's payload selection, `heartbeat_select_payload`
(`core/src/heartbeat.rs:570` single entries, `:676` batches), reads a slot whose
command has no value as a hole: it logs "Missing log entry" and skips every
follower whose next index reaches it, in every round. The follower's conflict
scan (`core/src/node.rs:2021`, `local_exists = entry.has_value()`) treats such a
slot as absent. Mako's `Start` appends whatever command it is given.

**How flagged.** Coupling the follower's append to `LFollowerAppendEntries`: the
spec keeps a same-term entry, and the code keeps it only when it has a value.

**Reachability.** None today: every caller proposes a non-empty command, and the
leader's no-op is non-empty. Nothing enforces it.

**Fate.** Recorded. The proof takes "a proposal has a value" as a premise
(`Propose` in [host-contract.md](host-contract.md) §3) and carries "every log
entry has a value" in its invariant.

## A proof-coverage gap (Mako B18)

Mako's shell passes `IsLeaderLocked()` as `is_leader`, which reads false once
shutdown has begun even while the core still leads. A leader's reply or round end
stepped in that window breaks its premise (`is_leader` is the core's role). The
core does nothing wrong then, but the step is outside the certificate
([host-contract.md](host-contract.md) §6).

## Found while preparing the proof (by reading, not by the verifier)

| Mako # | Defect | Severity | Fate |
|---|---|---|---|
| B1 | The candidate's "no" quorum is off by one: a lost election is never decided early | liveness | open |
| B3 | Vote replies counted by number, so a duplicated reply counts twice | robustness (safety under duplication) | fixed (F1: one vote per voter) |
| B4 | Incoming entry terms not validated (0, negative, above the leader's term) | robustness | fixed (F4, F9) |
| B5 | Leadership not re-checked where the AppendEntries is built | latent | fixed (F3) |
| B6 | Raft state is memory-only: a replica restarted in place can vote twice in a term | safety, assumed away | outside the gate (no in-place restart) |

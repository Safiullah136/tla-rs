# Bugs found in Mako's Raft during the verification work

Status as of 2026-10-06. Every defect found while verifying Mako's Raft core,
whichever way it was found: 19 in all, numbered B1-B19 as in Mako's bug log
(`docs/verus/bugs-found.md` in the Mako repository, branch `verus-raft`,
commit `d9c2cb245`; the core here is unchanged since `459c87c83`). Only two
were flagged by the proof itself (B16, B17, detailed first below); the rest
came from reading the code, from tools, or from reviews, and say so.

Paths: `core/...` is the verified crate, here `src/ports/mako/core/...`; its
line numbers are current in both repositories. Every other path is Mako's
shell, runtime or build, in the Mako repository (`src/deptran/raft/...` unless
it starts at the repository root); those are named by file and function,
since Mako's bug log gives their line numbers at the commits it names. F1-F9
are the numbered behaviour changes of Mako's verification plan; "the gate" is
the verified configuration (snapshots off, failover on, a static membership
containing the server).

Severity: **safety** (can break Raft's guarantees), **liveness** (delays or
stalls progress), **race** (undefined behaviour or a torn read, harmless in
practice so far), **robustness** (only malformed or non-genuine input
triggers it), **metric** (a wrong number in a measurement), **dead code**,
**proof coverage** (a run the certificate does not cover, no protocol
effect), **test infra**, **toolchain**. "Latent" means nothing in
production reaches it today.

## 1. All bugs at a glance

| # | Kind | Severity | Summary | How found | Fate |
|---|---|---|---|---|---|
| B17 | protocol | safety (latent race) | The round end commits without checking that the server still leads | the proof | not fixed (Mako's decision); a premise of the certificate |
| B16 | protocol | liveness (latent) | An entry without a value is never replicated | the proof | not fixed; a premise of the certificate |
| B1 | protocol | liveness | A lost election is never decided early (off by one) | reading | open |
| B3 | protocol | robustness | Vote replies counted by number: a duplicated reply counts twice | reading | fixed (F1) |
| B4 | protocol | robustness | Incoming entry terms not validated | reading | terms below 1: fixed (F4); terms above the leader's: still accepted |
| B5 | protocol | latent | Leadership not re-checked where the AppendEntries is built | reading | fixed (F3) |
| B6 | protocol | safety (assumed away) | Raft state is memory-only: an in-place restart is unsafe | reading | a trusted assumption |
| B2 | implementation | race | `CommitIndex()` read without the lock | reading | fixed (F8) |
| B7 | implementation | metric | `get_outstanding_logs` mixes two counters | reading | report only |
| B8 | implementation | dead code | A stale-term check in `setIsLeader` compares a value with itself | reading | report only |
| B11 | implementation | race (latent) | The leader-change callback slot written with no lock | reading | fixed (F6) |
| B12 | implementation | dead code | A declined heartbeat round still runs phases 1-3 | reading | gone with the cut heartbeat |
| B14 | implementation | race | The heartbeat interval written while the loops read it (lab only) | ThreadSanitizer | recorded only |
| B15 | implementation | race (latent) | The round state reset without the lock | restructuring for the proof | fixed |
| B18 | implementation | proof coverage | At shutdown the shell's `is_leader` differs from the core's role | reasoning about the proof's premises | recorded |
| B19 | implementation | race | Every thread holds its own `&mut RaftServerBase` | a review | recorded only |
| B9 | tooling | test infra | `ci.sh`'s cleanup kills other worktrees' test runs | test runs | worked around |
| B10 | tooling | toolchain | rusty-cpp's `BTreeMap` port cannot clone a map of vectors | a build | worked around |
| B13 | tooling | toolchain | A shadowing `let` becomes a C++ redefinition | a build | worked around; moot |

## 2. How a bug is "found by the proof"

The core is proved against the Raft spec through its coupling invariant: every
core call must close a sequence of spec actions, and replaying its ghost log
must give the core's state as the spec sees it ([host-contract.md](host-contract.md)
§0). When a call's obligation cannot be discharged because the code does
something the spec's action does not allow, the site is **flagged**. Whether
the flagged behaviour is reachable is a separate step, settled by a scenario
and, where possible, a test that drives the unmodified core into it. B16 and
B17 were found this way. Neither is fixed in Mako yet (the Mako owner's
decision, 2026-10-04): the certificate keeps each as a recorded premise
instead of hiding it.

## 3. Protocol bugs (7)

### B17: the round end can commit after leadership is lost (found by the proof)

**Where.** `core/src/heartbeat.rs`, `heartbeat_phase3_locked` (`:1663`):
`raft_commit_advance` (`:1689`) runs whether or not the server still leads;
`is_leader` reaches only the read-index settlement after it. Mako's shell
checks leadership on an unlocked mirror before taking the lock that runs the
round end (`src/server_cc.rs`, `heartbeat_round_end_body`).

**How flagged.** Coupling the round end to `LAdvanceCommitIndex`, whose guard is
`role is Leader`: the obligation needs the server to lead, and nothing in the
core establishes it.

**Scenario.** Five servers A-E; entries 1-8 everywhere.
1. Term 2: A leads, appends 9 and 10 and replicates neither.
2. Term 4: D wins (B's and E's votes), appends its no-op at 9, reaches only E,
   and goes quiet.
3. Term 5: A wins (B's and C's votes), appends its no-op at 11, and replicates
   9-10 to B and C, so its match table holds B = C = 10. Entry 10 is of term 2,
   so A rightly commits nothing.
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
than every other server) and Leader Completeness (an entry A committed is
absent from leader E's log). A also refuses E's entry 10 forever, as a conflict
at or below its commit index. With a client command one index further, A
executes a transaction the cluster discards.

**Witness.** `core/tests/b17_round_end.rs` drives one core through A's inputs
in the scenario's order. It asserts the correct outcome and is ignored, so the
suite stays green; `cargo test --test b17_round_end -- --ignored` fails today
(A's commit index moves from 8 to 10).

**Reachability.** Not in Mako's production build (an inference from its
threading): every step that changes the role or replaces the log's tail runs
on the server's single transport poll thread; nothing between the check and
the lock suspends; and the lock is a blocking mutex, so while the round end
waits for it no handler can run. Mako's lab builds call the handlers directly
from a test thread (`src/lab.rs`, `serve_vote` and `serve_append`), which can
open the window. The defect is the core's: any change that moved a handler off
the poll thread, or added a suspension point between the check and the lock,
would expose it.

**Fix (proposed, not applied).** Advance only while leading: call
`raft_commit_advance` when `core.is_leader_` holds, else report no advance. One
branch; with it the round end's premise becomes a check.

### B16: an entry without a value is never replicated (found by the proof)

**Where.** The leader's payload selection, `heartbeat_select_payload`
(`core/src/heartbeat.rs:570` single entries, `:676` batches), reads a slot
whose command has no value as a hole: it logs "Missing log entry" and skips
every follower whose next index reaches it, in every round. The follower's
conflict scan (`core/src/node.rs:2021`, `local_exists = entry.has_value()`)
treats such a slot as absent. Mako's `Start` appends whatever command it is
given.

**How flagged.** Coupling the follower's append to `LFollowerAppendEntries`:
the spec keeps a same-term entry, and the code keeps it only when it has a
value.

**Reachability.** None today: every caller proposes a non-empty command, and
the leader's no-op is non-empty. Nothing enforces it.

**Fate.** Recorded. The proof takes "a proposal has a value" as a premise
(`Propose` in [host-contract.md](host-contract.md) §3) and carries "every log
entry has a value" in its invariant.

### B1: a lost election is never decided early (off by one)

**Where.** The vote tally, `TallyState` in `rt/src/transport.rs`; its C++
original was the generic `QuorumEvent::no`, used for Raft as
`RaftVoteQuorumEvent(n, n / 2)`.

**What is wrong.** The tally counts the votes of the `n - 1` peers (the
candidate does not vote in it). "Yes" is `yes >= n/2` peer votes, which is
right: the candidate plus `n/2` peers is a majority. But "no" is
`no > n - n/2`, with the candidate counted in `n`. The candidate never votes
no, so the right bound for peers is `no > (n - 1) - n/2`: enough peers refused
that yes can no longer be reached.

| Cluster size n | peers | yes needs | no needs today | no should need |
|---|---|---|---|---|
| 3 | 2 | 1 | 3 (impossible) | 2 |
| 5 | 4 | 2 | 4 (every peer) | 3 |

**Effect.** Liveness only: a candidate that has already lost waits for its 1 s
deadline before it settles; if a refusal carried a higher term, it keeps
campaigning at the stale term for that second. The yes quorum is right, so
safety is unaffected.

**Fate.** Open. A raft-rt test pins this behaviour on purpose (parity with the
C++ lane); fixing it would be a new behaviour change and would move election
times.

### B3: vote replies counted by number

**Where.** The vote tally's `feed` and the RequestVote reply callback
(`rt/src/transport.rs`).

**What was wrong.** `feed` counted each reply without recording which peer sent
it, so one granted reply delivered twice would count as two votes; in a
5-node cluster that is a quorum. Each peer gets one RPC per campaign, and
whether srpc can ever fire a reply callback twice (around a reconnect, say) was
not settled.

**Fate.** Fixed by F1: the tally counts each voter once per campaign (the
callback carries its peer's id); since Phase 3 the core also recounts the
replies, one vote per voter.

### B4: incoming entry terms not validated

**Where.** The decoding of an AppendEntries payload in the shell
(`AeDecodePayload`, now `WireBatch::decode_terms` in `src/server_h.rs`).

**What was wrong.** A malformed append whose entry has term 0, a negative term,
or a term above the leader's own was accepted and stored. A genuine leader
never sends one, so only corrupt or non-genuine input triggers it, but a stored
term-0 entry breaks the "entry terms are positive" invariant that log-matching
proofs rely on.

**Fate.** Partly fixed. F4 refuses entry terms below 1 on both the batch and
the single-entry path. An entry term above the leader's own is still accepted:
neither the decoder nor F9's admission (`step_checked`, which checks the
sender, the message's term and the shape of `prev`) compares entry terms with
the leader's. The certificate does not depend on it, since its "genuine
packets" assumption excludes such a message ([host-contract.md](host-contract.md)
§1), but a corrupt or forged append of this kind could still make a follower's
log look more up to date than it is.

### B5: leadership not re-checked where the AppendEntries is built

**Where.** The heartbeat's phase 1 (then `src/server_cc.rs`): it checked
`IsLeader()`, released the lock, then built the message in a second locked
block with no role or term check and sent it with the round's term and phase
0's commit index. The Rust send kernel ignored its `is_leader` argument.

**What could go wrong.** A server that stepped down between the check and the
locked block would send an append stamped with the old term, carrying entries
from a log a newer leader may already have rewritten.

**Why it was not live.** Every step-down ran on the poll thread, and nothing
between the check and the send yielded the fiber.

**Fate.** Fixed by F3: the leadership and term check sits inside the locked
block that builds the message, and the message carries the commit index read
there. (Since the heartbeat was cut into core calls, the core's tick makes
both decisions in one call.)

### B6: Raft state is memory-only

**Where.** Mako's Raft storage on this path: term, vote and log are never
persisted.

**What is wrong.** A replica that restarts and rejoins under its old id comes
back at term 0 with no vote and an empty log: it can grant a second vote in a
term it already voted in, and if a majority restarts, committed entries are
lost.

**Fate.** Whether Mako ever restarts a replica in place was not established.
The certificate states "no in-place restart under the old id" as a trusted
assumption ([host-contract.md](host-contract.md) §1); a real fix needs
synchronous persistence.

## 4. Implementation bugs (not the protocol)

### B2: `CommitIndex()` read without the lock (race)

The poll thread wrote the commit index under the lock, while `CommitIndex()`
read it with no lock and no atomic: a data race, undefined behaviour in Rust's
memory model. Its only live caller was a benchmark metric, and on x86-64 an
aligned 64-bit load does not tear, so no wrong value was observed. **Fixed by
F8:** `CommitIndex()` reads an atomic mirror that every critical section
publishes before it releases the lock.

### B7: `get_outstanding_logs` mixes two counters (metric)

`src/deptran/raft_main_helper.cc` (repository root) returns `n_tot -
CommitIndex()`: `n_tot` counts the commands this worker had accepted, while the
commit index counts every committed slot, including each new leader's no-op and
entries submitted on other nodes. The value is biased low by one per leader
change, can go negative, and both are cast to `int`. Only a benchmark metric
reads it. **Report only.**

### B8: a stale-term check that compares a value with itself (dead code)

`setIsLeader` read `current_term_` into `publication_term` and on the next line
checked `current_term_ != publication_term`, under the lock with nothing in
between, so that half of its "suppressing stale leadership publication" guard
could never fire. No effect: the only promotion was already preceded by the
check the guard meant to make (the campaign's term against the current one).
**Report only.**

### B11: the leader-change callback slot written with no lock (latent race)

`RegisterLeaderChangeCallback` copied the callback into its slot with no lock,
while a role change tested and called the slot under the server's lock: a
registration overlapping a role change would race on a `std::function`. The one
caller registers during setup, before the loops run, so it never overlapped.
**Fixed with F6:** registration and every read of the slot take the notice
queue's lock, and the callback runs from a copy, after the server's lock is
released.

### B12: a declined heartbeat round still ran phases 1-3 (dead code)

When phase 0 declined the round (the server does not lead),
`heartbeat_phase0_body` returned `true` on every path, while the driver skipped
phases 1-3 only on `false`; the two comments contradicted each other. No
protocol effect: each later phase stopped at its own leadership check, at the
cost of a few extra lock acquisitions per round on every follower. **Gone**
since the heartbeat became core calls: the round ends at the tick when the
tick declines it.

### B14: the heartbeat interval written while the loops read it (race, lab only)

`heartbeat_interval_us_` is a plain field. Production sets it only before the
loops start, but the lab's case 67 calls `SetHeartbeatInterval` on running
servers while the heartbeat and election loops read the field: a data race.
Found by ThreadSanitizer on a lab build: three reports, all this field.
**Recorded only** (lab-only, outside the core); the fix would be a relaxed
atomic.

### B15: the round state reset without the lock (latent race)

After the heartbeat's round state moved into the core, the heartbeat driver
still reset it (`reset_round_state`) at the loop's start and before its
epilogue without the lock, taking `&mut` of the whole core while another
thread might hold it under the lock: aliasing undefined behaviour in Rust's
model, and a break of the proof's rule of one core call at a time, under the
lock. Only the heartbeat fiber touched those fields, so nothing was raced in
practice. Found while routing every core call through `step`. **Fixed:** both
resets are `step(ResetRoundState)` under the lock.

### B18: at shutdown the shell's `is_leader` differs from the core's role (proof coverage)

The shell passes `IsLeaderLocked()`, which is `looping_ && core.is_leader_`, as
`is_leader`; shutdown clears `looping_` (`PrepareForShutdown` under the lock,
`FailStop` without it). A leader's reply or round end stepped after that passes
`is_leader = false` while the core still leads, which breaks both events'
premise (`is_leader` is the core's role). Nothing goes wrong in the protocol:
the reply is ignored unless its higher term steps the core down, and the round
end commits as the leader the core still is and confirms no read authority.
But the step is outside the certificate. Found by checking the premises against
what the shell passes. **Recorded;** the fix would weaken the two premises
(ghost only).

### B19: every thread holds its own `&mut RaftServerBase` (race)

Mako's shell is reached through raw pointers, and every entry turns its pointer
into a `&mut RaftServerBase`: the C ABI exports (the apply thread holds one for
its whole life), `Start`, `IsLeader` and `GetLeaderHint` on Mako's threads, the
RPC service for each handler (`&mut` made from `&self`, with clippy's
`mut_from_ref` lint silenced), and the heartbeat and election fibers across
their waits. Two live `&mut` to one object are undefined behaviour in Rust's
model, whatever lock or atomic guards the fields; the lock, the atomics and
per-field mutexes serialize the accesses that matter (except B14's field), so
nothing observed goes wrong. B15 was the same defect for `&mut` of the core.
Raised by a review. **Recorded only;** the fix is entries that take
`&RaftServerBase`, with every changing field behind interior mutability.

## 5. Tooling and test infrastructure

### B9: `ci.sh`'s cleanup kills other worktrees' test runs (test infra)

Mako's `ci/ci.sh` (`cleanup_processes`, before every replication suite)
`kill -9`s every process of the user whose name is `dbtest`,
`simpleTransactionRep`, `simplePaxos`, `simpleTransaction` or `simpleRaft`,
and deletes `/tmp/${USER}_mako_rocksdb_shard*`, without regard to which
worktree they belong to. On a host with several worktrees, starting a suite in
one kills a suite running in another and deletes its data. **Worked around:**
the verification work's test script waits until no such process runs outside
its own worktree.

### B10: rusty-cpp's `BTreeMap` port cannot clone a map of vectors (toolchain)

The third-party rusty-cpp transpiler's `BTreeMap` port fails to compile
`clone()` of a `BTreeMap<u32, Vec<i32>>` (no matching `push` on the
internal-node clone path). It surfaced when a lab helper cloned its table and
the transpiled lane's build failed. **Worked around** by copying row by row.

### B13: a shadowing `let` becomes a C++ redefinition (toolchain)

The same transpiler writes a Rust `let` that shadows an earlier binding, or a
parameter, at the same block level as two C++ declarations in one scope, which
clang rejects; rustc and clippy accept the Rust. **Worked around** by
renaming, and moot since the transpiled lanes were removed from the verified
branch.

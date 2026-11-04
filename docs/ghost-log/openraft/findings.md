# Findings in openraft from the verified port

Status as of 2026-10-31 (F-O3 and F-O4 witnessed). Upstream reference: databendlabs/openraft `main` at `49488dd5` (2026-10-04,
`v0.10.0-alpha.36-6`), the port's pin (`roadmap.md` §1). The method and what "found by verification" means are as
for raft-rs (`../raftrs/findings.md`, first section): the verifier states what a step needs, and a place where the
code cannot supply it is flagged; a witness on unmodified upstream then shows whether the failing case is reachable.

F-O1 and F-O3 were reported upstream on 2026-10-31 (#2245, #2246); F-O2 and F-O4 were fixed upstream by others. Each
entry says how far it has got: **candidate** (the obligation is
identified and the failing case is described, no witness yet), **witnessed** (a test on upstream reaches it),
**not a defect** (the obligation failed because the spec or a contract was too strict).

## F-O1 (witnessed): a replication stream can pair an old term's entries with a newer term's commit

**Status:** witnessed on the pinned upstream (20/20 runs, 2026-10-29) with one pause in the window as the only
scaffolding; flagged first by the verifier (O4-8, 2026-10-08). **Re-checked on upstream `main` 1aa68b0
(2026-10-31): 20/20, control and fix as on the pin** (`scripts/bench/openraft/witness/upstream/run_upstream.sh
f_o1`, the test against main's reworked fixtures; the code of `next_request` is unchanged). **Reported upstream
as #2245** (2026-10-31; no earlier issue matched); the issue text is `reports/upstream-drafts/openraft/01-*.md`. **Fix verified** (branch `openraft-fix`, `fixes.md`): with the commit read before the check, finding row 3 is deleted and the verifier proves the commit obligation; with upstream's order it rejects it. First found while writing the coupling of the
leader's sends (O4-3, `coupling.md` §2.7), by reading the host; since O4-8 the stream's request builder is in the
verified region and its postcondition (the request's commit is one the leader of the stream's vote published) fails
at the commit read, which only gives that some vote's leader published it. The builder verifies under finding row 3,
which states the missing fact; the witness below is a run that violates it. [O10-14, 2026-10-28] The entries the
same request carries are proved recorded (IOMatch at the stream, `coupling.md` §2.12), so the stream's only
remaining gap is this one, the commit. Severity: a follower commits and applies an entry the cluster overwrote
(State Machine Safety). The window is two adjacent reads with no `.await` between them, so it opens only when the
stream's worker thread is descheduled there (a multi-threaded runtime) for as long as two elections take; the
witness forces that, and says nothing about how often it happens in production.

**Site.** `replication/stream_state.rs` `StreamState::next_request` (lines 85–98): the stream reads the accepted io
and checks that its leader is still current (`leader_changed`, line 86), then reads the commit it sends from the
shared watch channel `committed_rx` (line 98). Nothing synchronizes these two reads with the core.

**What the commit channel holds.** `committed_rx` subscribes to the core's `io_broadcast.committed`, one channel for
the node's lifetime, set by `ReplicateCommitted` with `send_if_greater` (`core/raft_core.rs:2667`). Its values are
the node's cluster-committed log ids from every term it led, so a later term's commit is a greater value.

**The run.** Node A leads at term `t`; its stream to follower F passes the check at line 86 and pauses before line
98. A steps down; B leads at term `t + 1` without F and overwrites A's uncommitted term-`t` suffix on a quorum; A is
elected again at term `t + 2` and commits an entry, publishing commit `c` (a term-`t + 2` log id). The stream
resumes and sends F a request with vote `t`, term-`t` entries, and `leader_commit = c`. Closing A's term-`t` streams
did not stop it: `close_replication` (`raft_core.rs:2327`) drops the senders and joins the task in a detached task,
so nothing bounds how long the stream runs after its leader stepped down.

**What F does.** F has not seen terms `t + 1` and `t + 2`, so it accepts the request (`raft_core.rs:1688` builds
the cluster commit `LogIOId(vote t, c)`). Its local commit is `min(accepted.last_log_id, c)` in log-id order
(`raft_state/io_state.rs`, `do_calculate_local_committed`, line 274), and the vote check above it passes (both are
vote `t`). The log-id order compares the leader first, so the term-`t` id is the smaller one: F commits up to its
accepted term-`t` entry, which the cluster overwrote, and may apply it.

**How the proof meets it.** The spec's send carries the leader's own commit, and the follower may commit at most
`min(leader_commit, accepted prefix)` of the message it received. The port records the leader's sends eagerly at
each step of its leadership (`coupling.md` §2.7), so no recorded term-`t` message carries a term-`t + 2` commit; the
follower's step (O4-4) will need the request it received to be one of them. Since O10-14 the stream's request
builder proves this for the entries (IOMatch at the stream); for the commit it relies on finding row 3, which does
not hold in this window. The row is recorded as a finding instead of being assumed away.

**A leader makes it worse** (from reading the code, not witnessed). The same request can reach a node that leads
at a term between `t + 1` and `t + 2` without having heard of `t + 2`. Its vote check refuses the request, but the
carrier still raises its cluster commit to `(t, c)` (`update_committed` runs after every request), and the
leader's local commit becomes `min(last, c)` in log-id order: `c`'s leader is newer than every entry the leader
holds, so the minimum is its own last log id, and the leader commits its whole log, entries no quorum holds
included. This needs no follower state at all, only the race at the sender.

**Where the proof stops on it (O4-4 (d)).** The carrier's commit step needs the request's commit to lie in one log
with the node's accepted log id (B row 39) and to be a commit the request's vote's leader shared (K5's second half).
F-O1's request breaks both.

**Not affected.** The heartbeat worker (`core/heartbeat/worker.rs`): the core builds each heartbeat event under a
session check, and the old workers' event channels close on step-down, so an old worker never sees a later term's
commit.

**The witness** (`scripts/bench/openraft/witness/t90_f_o1_stream_commit_from_later_term.rs`, run by
`run_f_o1.sh`). The only change to upstream is `f_o1_stream_pause.patch`: in `next_request`, right after the leader
check, a call that blocks the worker thread while a test has the pause armed (`openraft::f_o1_hook`). It blocks
rather than awaits on purpose: a descheduled thread is in the middle of one poll, so no cancellation can drop the
future there, and an `.await` would add a cancellation point the real code does not have. Five voters, node 0 (A)
the leader at term 1, entries up to 8 applied everywhere; node 4 (F) from then on receives only AppendEntries
carrying vote `(1, 0)` (an RPC pre-hook refuses everything else to F). B, C and D are cut off; A writes X, which
takes log id `T1-N0.9`; A's stream to F reads X, passes its leader check, and pauses. A is cut off; B wins term 2
with C and D and writes, so index 9 becomes `T2-N1.9` on a quorum. A rejoins, steps down, takes B's log, wins term
3 with B, C and D, and commits up to `T3-N0.13`. F has seen neither term and still holds vote `(1, 0)`, applied up
to 8. The stream resumes. F's trace:

```
input: AppendEntries: vote=<T1-N0:Q>, prev_log_id=T1-N0.8, leader_commit=T3-N0.13, entries=[T1-N0.9:normal:ClientRequest{client:x, serial:1, status:request-1}]
update_committed: leader_committed: by:<T1-N0:Q>, T3-N0.13, my_accepted: (by:<T1-N0:Q>, T1-N0.9), my_committed: T1-N0.8
calculate_local_committed, cluster_committed: by:<T1-N0:Q>, T3-N0.13, accepted: (by:<T1-N0:Q>, T1-N0.9), local_committed: T1-N0.9
```

F applies `T1-N0.9` (client `x`). A, the term-3 leader, holds `T2-N1.9` at index 9 and has applied through 13
without `x`. Two different entries are applied at index 9.

**Controls.** Without the pause (`f_o1_control_no_pause`) the stream sends X at term 1 with the term-1 commit: F
holds X and applies only up to 8. With the fix below applied on top of the pause (`F_O1_FIXED=1`), the paused
request carries the commit read before the check, `T1-N0.8`, and F again applies only up to 8.

**Reproduce.** `scripts/bench/openraft/witness/run_f_o1.sh [WORK_DIR] [N]` (copies `third_party/openraft`, applies
the pause, runs the witness N times (default 20), the control once, and the witness once more on the fixed stream).

**Fix** (`f_o1_fix.patch`, checked by the run above). Read the commit before the leader check. The core publishes a
new leader's accepted io (`io_broadcast.accepted`, on the vote and append commands) before any commit of that
leader (`ReplicateCommitted`), so a commit read before the check that a later leader published makes the check
fail, and the request is dropped. The other direction, dropping a commit whose leader is newer than the stream's
vote, also works but needs a comparison the stream does not make today. In the port, the fix should let finding row
3 go once the order of the two channels is stated as a host fact; not done.

## F-O2 (witnessed; reported and fixed upstream by others): a restored leader reuses the log id of an entry it lost in the crash; state machines diverge

**Upstream (checked 2026-10-31).** Reported independently by @nremond as databendlabs/openraft#2167 (2026-10-17,
found by deterministic simulation with crashes that discard unsynced log data: the same six-step run), fixed by
#2236 "fix: engine: re-elect former leaders during startup" (2026-10-30): a restored former leader must win a
higher-term election before accepting proposals; `enable_leader_restore` stays, with that meaning. #2235 adds a
turmoil regression that detects reused log ids. Our witness (2026-10-09) predates the report; it was not posted
(the user's rule: report when the line is done). Nothing to report now.

**Status:** witnessed on the pinned upstream (20/20 runs), flagged first by the verifier at the restart step (O4-6,
`coupling.md` §2.10). Default configuration (`enable_leader_restore` on). The only scaffolding is a log store that
reports a flush late and loses unflushed entries on a crash, which `RaftLogStorage` permits: an append is durable
only once its `IOFlushed` callback fires.

**Sites.** `engine/engine_impl.rs` `startup` (line 197): a node whose persisted vote is committed and names it
restores itself as leader of the same vote, with no check of what it sent before the crash.
`replication/stream_state.rs` `get_log_id_range` (line 136): a stream sends entries up to `io_submitted`, entries
handed to storage but not yet flushed. `proposer/leader.rs` `Leader::new` (line 125): when the restored log already
holds an entry of this leader, no blank entry is appended, and the next entry takes the next index under the same
leader id. `raft_state/mod.rs` `first_conflicting_index`: a follower that holds a log id skips the incoming entry
with that log id without comparing payloads, as Raft's log matching allows.

**The run** (`scripts/bench/openraft/witness/t90_f_o2_leader_restore_reuses_log_id.rs`). Three voters, node 0 the
leader of term 1, entries 0 to 6 committed everywhere. Node 2 is cut off; node 0's store holds its next flush;
node 0 writes X, which takes log id `((1, 0), 7)` and reaches node 1 before node 0 flushes it (X is not committed:
node 0 counts itself only up to its flush). Node 0 crashes and loses X, restarts with a log ending at 6 and its
persisted vote `(1, 0)` committed, and `startup` restores it as leader of `(1, 0)`. Node 2 is reconnected; node 0
writes Y, which takes log id `((1, 0), 7)` again. Node 2 appends Y; node 1 finds `((1, 0), 7)` present and keeps X;
both acknowledge index 7, node 0 commits it, and all three apply it. State machines: node 0 and node 2 applied Y,
node 1 applied X, at the same log id. This breaks State Machine Safety.

**Control.** The same run with `enable_leader_restore` off: node 0 restarts as a follower, node 1 (holding X) wins
term 2, and all three state machines agree (`f_o2_control_restore_disabled`).

**What did not diverge.** In a first attempt X was committed before the crash (nodes 1 and 2 both held it) and
node 0 had applied it: on restart `get_initial_state` found the applied id beyond the log and purged up to it
("clean the hole"), so the restored log ended at 7 and Y took index 8. The witnessed case is an entry that was sent
but not committed. Whether a committed entry the leader had not applied can be lost the same way is not settled.

**How the proof meets it.** The spec allows resuming as leader only if everything sent under the leader id is
durable (`LRestart`'s `sent_len <= durable_len`). `ghost_restart` verifies only with finding row 1
(`sent_len <= durable_len`) and finding row 2 (the rebuilt commit is the old one); removing either makes the
`LRestart` guard fail. Row 1 is the witnessed defect.

**Fixed in the port (branch `openraft-fix`, 2026-11-02).** Upstream's fix #2236 is ported: a former leader demotes
its vote in memory and campaigns in a higher term; no node resumes as leader, and finding rows 1 and 2 are gone
(`fixes.md`, F-O2).

**Reproduce.** `scripts/bench/openraft/witness/run.sh` (copies `third_party/openraft`, applies
`memstore_lossy.patch`, runs the witness and the control).

**Fix directions.** Restore as leader only when the persisted log holds every entry sent under the leader id (for
example, have the stream send only flushed entries while the leader id may be restored, or persist the highest
submitted log id before sending and refuse to restore below it); or make a restored leader take a fresh leader id.

## F-O3 (witnessed): a replication acknowledgement can be credited with a later request's sending time

**Status:** witnessed on the pinned upstream (20/20 runs, 2026-10-31; `scripts/bench/openraft/witness/run_f_o3.sh`,
test `t90_f_o3_ack_credited_with_later_sending_time.rs`). The run needs a pipelined replication stream, which the
test router does not have: `f_o3_pipelined_router.patch` gives it the gRPC example's shape (`stream_append` sends each
request as the stream yields it, answers in request order; test-side only, nothing in the library). Three voters, the
leader L writes `x` at t1 (R1 to F1 and F2); F1's answer is delayed 300 ms, F2's 1.2 s, and every entry-less answer is
held (the router's post-hooks). F1's answer commits `x`, and the commit sends F2 the entry-less R2 (prev = last = x)
at t2 ≈ t1 + 300 ms. A ReadIndex read (`LinearizerOption::new(Some(ZERO), false)`, 5 s wait) issued at tr ≈ t1 + 100 ms
needs a quorum acknowledgement of an RPC sent after tr. When F2's answer to R1 arrives, `drain_acked` pops R1 and R2
and credits F2 with t2 > tr: the read is answered at ≈ t1 + 1.2 s, while the only RPC sent to F2 after the read, R2,
is still unanswered (20/20). Control: with the first fix (e1e00652, below), the read waited out its 5 s and failed
with `QuorumNotEnough` (got: the leader alone), as it should while no RPC sent after it is acknowledged; the current
fix (per-response attribution) gives the same result on `main` 1aa68b0 (2026-10-31). **Re-checked on upstream `main` 1aa68b0
(2026-10-31): 20/20, fix as on the pin** (`scripts/bench/openraft/witness/upstream/run_upstream.sh f_o3`; the test
and the pipelined-router patch against main's reworked fixtures; `drain_acked` is unchanged on main). **Reported
upstream as #2246** (2026-10-31; no earlier issue matched; #2160 "order same-time acks by heartbeat round" is adjacent
but does not touch it); the issue text is `reports/upstream-drafts/openraft/02-*.md`. **Fix verified** (branch `openraft-fix`, `fixes.md`): the fixed crediting is in the verified region and proved to credit the answered request under the transport's in-order answers; upstream's crediting fails the same contract. The first fix (e1e00652: "do not let a covered request ending at the same log id replace the credited time") was wrong: it still dropped covered requests whose responses had not arrived, so a later response could be credited to a request sent after its own (review, 2026-10-31; `fixes.md` §2). It is replaced by per-response attribution: a response answers the oldest unanswered request, and only answered requests are dropped; proved across calls (`queue_ok`). What the witness shows is the read contract broken at the leader; the stale value it
admits needs, in addition, a leader change inside F2's answer delay, which the run does not stage.

Found while preparing the read path's coupling (O4-7, S7). A linearizable read waits until a quorum has
acknowledged RPCs sent after the read was queued; the leader's clock records, per follower, the sending time of
the acknowledged request. With a pipelined `stream_append` (the gRPC example's), `InflightAppendQueue::drain_acked`
(`replication/inflight_append_queue.rs`) pops every queued request whose last log id is at most the acknowledged one
and returns the sending time of the last popped. A later entry-less request whose range ends at the same log id is
popped by the earlier request's response, so the acknowledgement is credited with the later request's sending
time. If a read was queued between the two sends, the follower's acknowledgement predates the read, and the read
can be answered on a quorum that has not confirmed the leader since. The sequential adapter
(`stream_append_sequential`) does not pipeline and is not affected. To be decided with the read path's coupling,
whose acknowledgement step (`LReadRecvAck`) needs the acknowledged request to have been sent after the read.

Where it sits in the proof (O4-7 R3, 2026-10-08, `coupling.md` §2.11): the carrier's `HeartbeatProgress(target, T)`
is recorded as `LReadRecvAck` for the last read queued before `T`, on the follower's echo of that read's context.
That the target answered the RPC sent at `T` is K row 49, a host contract the verifier cannot look behind (the
attribution is the replication task's, K5). F-O3 is a violation of K row 49: the answer it credits belongs to an
earlier RPC, whose context is an earlier read's (or none). The coupling is proved under the row; the witness above
shows the row false for a pipelined stream.

## F-O4 (witnessed; fixed upstream before our witness): `change_membership` skips the own-term barrier, and from a joint parent its two children need not intersect

**Upstream (checked 2026-10-31).** Fixed on `main` by #2194 "fix: raft: require a committed blank log to change
membership" (2026-10-20, drmingdrmer; no issue filed): `change_membership`, `change_membership_if`,
`change_membership_with_payload` and `add_learner` now take the own-term barrier and return
`ChangeMembershipError::UncommittedLeaderLog` until the leader's blank log commits. The PR's rationale is this
scenario: from a committed joint `[{a,b,c}, {x,y,z}]` different leaders could each commit one of the uniform
children, whose quorums are disjoint. On `main` 1aa68b0 the doc comment of `ensure_leader_log_committed` reads
"`Raft::change_membership()` needs the barrier too ... from the committed joint `[c0, c1]`, one leader may propose
`[c0]` and a later leader `[c1]`". Our pin 49488dd5 (2026-10-04) predates the fix; our witness is against the
pre-fix code. Nothing to report now.

**Status.** Witnessed on the pinned upstream (20/20 runs, 2026-10-31; `scripts/bench/openraft/witness/run_f_o4.sh`,
test `t90_f_o4_two_children_of_a_joint_parent.rs`; no library scaffolding, the router's RPC hooks stage the
partitions). The run below, with one change from the version written on 2026-10-09: the term-3 leader is F, a
member of C2 that holds Y, not the cut-off A (a cut-off leader never campaigns: `handle_tick_election` skips a
leader, and a restart restores it as leader). Six nodes, C1 = {A, B, C} voters, C2 = {D, E, F} learners; P = [C1, C2]
appended by A and committed and applied on all six; Y = [C2] appended by A at index i, reaching F only (the two
appends through `append_membership`, standing for the two steps of one `change_membership`, so that P's commit
reaches D before Y is proposed); A cut off. D is elected at term 2 under P by B, C, E (1.5 s after the cut, the
leases expired) and keeps its lease by heartbeats; its blank entry at i reaches B and C only (D's entries to E and F
are dropped). With its blank uncommitted (`applied = (1, i-1)`), `D.change_membership({A, B, C}, retain)` returns
`Ok`: X = [C1] at i + 1, committed with the blank by B and C under [C1]. Then F is elected at term 3 under its
effective Y by E (F's requests to D are dropped) and commits Y and its blank at i + 1 with E under [C2]. Index i is
`T2-N3.11` on D (applied through 12, membership [C1]) and `T1-N0.11` on F (applied through 12, membership [C2]):
two entries committed at one index, two memberships in force (20/20). In debug builds two workers also hit
`debug_assert!(log_id <= committed)` in `LogStateReader::has_log_id` (`log_state_reader.rs:25`): F's stream reaches
B and C (kept as learners of [C2]) with a prev below their commit that is not their entry. Control: with
`f_o4_fix.patch` (`change_membership` takes `ensure_leader_log_committed`, as `append_membership` does) D's change
is refused: "the leader must first commit a new log of its current term, but its blank log T2-N3.11 is not
committed". Upstream's own comment at `raft_core.rs:570-573` gives the reason the barrier is skipped (the two
proposals "share an exact constituent voter set"); it holds for a uniform parent and fails for a joint one, since
`bridge_to` returns the goal alone whenever the parent's quorums intersect it, and a joint parent's quorums intersect
both of its halves.

Found by reading the code at `49488dd5` (a code audit of the membership paths, 2026-10-09). The key
steps were checked by hand. **Flagged by the verifier (2026-10-10, O8-3d part 3):** with membership changes inside
the verified region (S9's proposal guard coupled, `coupling.md` §2.13), `change_membership`'s path reaches
`write_entries` with S9's clause unproved (the new configuration refines the active one's quorums, or an entry of
the leader's own term is committed, `refines_or_barrier`) and carries it as finding row 4 (`core/protocol.rs`,
`change_membership`); `append_membership`'s path proves the clause from its barrier (`Engine::lemma_barrier`). Witnessed 2026-10-31
(above; O8-5, with the user's agreement). Before O8 it was outside the first cut's gate (K1, row 30), the
motivation of O8 (roadmap §4).

**Site.**
- `core/raft_core.rs:467-499`: `change_membership` checks leadership, the preconditions and the previous
  membership's commit (`next_membership` → `ensure_committed`). It does not call `ensure_leader_log_committed`,
  which `append_membership` (`:530`) does.
- The comment at `:570-573` (and `docs/data/extended-membership.md`, "The current-term guard") says why: "its two
  proposals share an exact constituent voter set, so every pair of quorums intersects".
- That holds when the parent is uniform. It fails when the committed parent is joint `[C1, C2]`:
  - `Membership::change` computes its target from the last set (`membership/membership.rs:431-433`);
  - `next_coherent` → `bridge_to` (quorum-set 0.2.0, `quorum_intersection_impl.rs:43-52`) returns the goal
    alone whenever the parent's quorums intersect it;
  - so a rollback `ReplaceAllVoters(C1)` yields `[C1]`, and any voter-neutral change (`add_learner`,
    `AddNodes`, `SetNodes`) yields `[C2]`.

  Two such children of one parent, appended by leaders of different terms, share no voter set.

**A run** (C1 = {a,b,c}, C2 = {d,e,f}; P = [C1, C2] committed and known committed by d):
1. Term 1, leader a appends Y = [C2] at (1, i) (step 2 of the original change). Only a holds it; a is partitioned.
2. Term 2, d is elected under P by b, c, d, e (none holds index i). d appends its no-op (2, i). Heartbeats keep
   its lease valid, but e and f have not stored the no-op.
3. An operator calls `change_membership(ReplaceAllVoters(C1))` on d. `ensure_committed` passes, and X = [C1]
   goes in at (2, i + 1). It takes effect at once, and b and c (a quorum of [C1]) commit the no-op and X. d is
   cut off from e and f.
4. Term 3: a may campaign (a voter of the committed P) under its effective Y = [C2]. e and f grant it, because
   (1, i) is ahead of their logs. a commits a no-op at (3, i + 1) on e and f, and with it Y at index i.

Index i is committed as Y on {a, e, f} and as d's no-op on {b, c, d}. The state machines diverge. The mirror run
(a term-1 rollback, then a term-2 `add_learner`, which finalizes to [C2]) works the same way. What matters is that
the later term's proposal skips the barrier while its leader's own entry is uncommitted.

**Severity.** Two quorums, lost committed entries. It needs two different membership changes across
a leader change, and the second must be proposed before the new leader's no-op commits.

**Fix** (`f_o4_fix.patch`, checked by the control run). Take `ensure_leader_log_committed` in `change_membership` whenever the effective membership
is joint, or always.

**Also found (debug builds only, low severity).**
- A removed leader that receives a membership change before it steps down hits the `debug_assert` in
  `replication_handler/mod.rs:98-105`.
- A snapshot-conflict truncation below a follower's inferred committed membership can trip the assertion in
  `membership_state/mod.rs:312-315`.

In release builds neither has a lasting effect.

## F-O5 (witnessed at the Engine level; found by the contract audit): a snapshot below a higher-term tail fails a debug assertion in `LogIdList::purge`

**Status:** witnessed on upstream `main` b49795b7 (2026-10-31) with an Engine unit test
(`scripts/bench/openraft/witness/upstream/run_n1.sh`, patch `n1_install_snapshot_test.patch`). The debug build
panics at `engine/log_id_list.rs:283:13`, `assertion failed: Some(upto) > self.last()`. The release build passes:
the snapshot replaces the whole log, as it should. The code is the same at the pin. Not reported; no upstream issue
or PR matches (checked 2026-10-31).

**How it was found.** The port routes this `debug_assert!` to a checked obligation. The verifier could not discharge
it from the Engine's own state, so O3 trusted it as boundary row 1, a protocol fact: "a purge past the log's end
lies above the last log id". The contract audit (`contract-audit.md` §6.1) asked whether the row is true and found
that it is not. Like TiKV T-2, this is a contract-exposed finding: the premise was found false by checking it
against the code, not by a failed proof.

**The defect.** `LogIdList::purge` handles a snapshot that reaches past the log's last index by clearing the log.
Before doing so, it asserts that the snapshot's log id is greater than the last log id. Log ids compare by leader
first, so a snapshot whose last included entry belongs to an older term, and which reaches past an uncommitted
entry of a newer term, is smaller. A run like Raft's Figure 8 reaches that state (five voters; this follower is
node 0):
1. Node 1 leads term 4. Entries through (4,1,9) commit; node 1 appends (4,1,10)..(4,1,2000) and replicates them to
   node 3 only.
2. Node 2 wins term 5 with the votes of 0, 2 and 4, appends (5,2,10), sends it to node 0 only, and is deposed.
   Node 0 is then cut off.
3. Node 3 wins term 6 with the votes of 1, 3 and 4 and commits term 4's entries with (6,3,2001).
4. Node 4 receives them in chunks carrying the commit (6,3,2001). It commits the smaller of that and its last
   entry, so it applies through (4,1,2000) and a snapshot is built there before it receives (6,3,2001).
5. Node 4 leads term 7 and purges through index 1000 (the snapshot less `max_in_snapshot_log_to_keep`).
6. Node 0 comes back, and node 4 sends it the snapshot, having no log to probe with.

`install_full_snapshot` admits the snapshot: it is above node 0's commit (4,1,9). There is no entry at index 2000
to conflict with, so nothing is truncated. The purge then asserts (4,1,2000) > (5,2,10).

The unit test builds node 0's state directly. The run that reaches it is argued, not run end to end. It needs the
older term's leader to have appended more than `max_in_snapshot_log_to_keep` entries past the stale index before
losing leadership, so that a later leader purges past that index while its snapshot still ends among them.

**Impact.** With debug assertions enabled, the follower's core panics. Without them we know of no effect: the purge
clears the log, as intended. The assertion checks log-id
order where the branch only needs index order (`upto_index >= self.last().next_index()` already holds). The fix made in
the port and proposed upstream removes the assertion (`fixes.md`; draft `reports/upstream-drafts/openraft/03-*.md`).

## Not defects

- **The commit a stream sends lags the leader's (benign).** At the start of a term `committed_rx` still holds the
  commit this node published in an earlier term, while its commit index may be higher (it learned commits as a
  follower). The spec copy requires an entry-carrying send to carry the leader's commit exactly, and a follower to
  commit at least `min(leader_commit, payload end)` (raft-rs's rule, used by the membership argument, A9). Committing
  less is safe; the RaftOR copy is to be widened for payloads without a configuration change at O4-4
  (`coupling.md` §2.7).
- **A conflicting initialization entry truncates the whole log (K2 is narrower than openraft's documentation).**
  `FollowingHandler::append_entries` compares a request's index-0 id like any other; if this node holds another one
  and has committed nothing, it truncates from index 0 and replaces the log with the request's entries. The view
  leaves index 0 out, so the proof needs, at that point, a conflict the spec can see above index 0. The proof
  excludes the case with K2 ("exactly one node calls `initialize`", `roadmap.md`), under which every index-0 id is
  the same. openraft documents that calling `initialize` on several nodes with the same configuration is acceptable
  (`raft/mod.rs`, `initialize`); with `leader_id_adv` those nodes' index-0 ids differ (`(0, node)`). Without K2:
  - when the request carries entries above index 0, they conflict with this node's at index 1 (log matching holds
    at index 0 as at any other index, since every prev check compares full log ids, so a node whose index-0 id
    differs from the leader's holds none of the leader's log ids), and the step refines, though the proof cannot see
    that locally;
  - when the request carries the index-0 entry alone (a batch of one, the leader's search ending at no prev), this
    node's entries above index 0 are dropped with nothing in the request that conflicts with them, and the step does
    not refine.

  Not a safety defect: by the same log-matching argument the dropped entries are in no log that shares the leader's
  index-0 id, so none of them is committed (a committed entry is in every later leader's log). No witness has been
  built. K2 stays the contract; lifting it needs the initialization entry in the view.
- **A new leader takes a commit from a refused older request (spec too strict; S10 added).** The carrier
  calls `update_committed(LogIOId(V, c))` after every AppendEntries request, also one the vote check refused
  (`core/raft_core.rs`, `handle_append_entries_request`). A leader at vote `W` that has not committed at `W` yet still
  holds the cluster commit it had as a follower; a request from an older leader `V` above that cluster commit's vote
  replaces it with `(V, c)`, and since the leader's accepted io's vote `W` is at least `V`, the local commit becomes
  `min(last, c)`. Example: a node follows `V1`, campaigns and wins at `W`; before its blank entry is committed, a
  heartbeat from `V2` (`V1 < V2 < W`, a leader the node never followed) arrives with `c = 9`, above the node's
  commit 8; the node commits 9. Not a defect: `c` is committed (a leader's published commit), so by leader
  completeness it is in `W`'s log at its index, and the node commits a committed prefix. The spec cannot follow:
  a leader's commit index moves only by `LAdvanceCommitIndex` (a quorum at its own term), and a follower's only on
  a message of its term. The fix is a spec action: a node may raise its commit index on an AppendEntries of a lower
  term, up to the smaller of the message's commit and its accepted prefix (safe by `LeaderCompletenessGhost` and
  `AcceptedAgrees`). Found while specifying the carrier's commit step (O4-4 (d), `coupling.md` §2.9). Resolved by
  S10 (`../spec/openraft-spec.md`): `LLearnCommit` admits a leader, for a position of an earlier term with no
  configuration entry; the commit step is recorded as that action.
- **A node restored before its first election leads the term-0 ballot (outside the gate; K row 42).**
  `initialize` commits the vote `(0, self)`. If the node crashes before its election timer fires, `startup` finds
  a committed vote naming itself and, with `enable_leader_restore`, makes it the leader of term 0. Without a
  crash it would have campaigned at term 1 instead. The spec has no leader at term 0, so the refinement cannot
  follow (`coupling.md` §7, O4-6 part 2). A user's `refresh_server_state` in the same window does the same (K row 45). Not a defect: only one node initializes (K2), so the term-0 ballot has one
  leader. The other nodes hold the default vote, which is below it, and they accept its entries as any leader's.
- **The candidate's own vote arrives as a vote response from itself** (`raft_core.rs` `run_save_vote`). K row 32 first
  said "from another node"; the contract was wrong, not the code (O4-Q, `coupling.md` §10).

## Open candidates from the plan

- **Leader restore at term 0, and the resume-as-leader guard** (`roadmap.md` §2.1, K7; `coupling.md` §7): decided at
  `startup` in O4-6.

# RaftOR: openraft's copy of the Raft spec, and every change made to it

> Started 2026-10-05 (branch `openraft`, `../openraft/roadmap.md` §2, phase O0). `src/protocol/RaftOR/`
> is a copy of `src/protocol/Raft/` (the spec, its safety proof and the method layer), taken at the state of
> the raft-rs line on 2026-10-05 and verified unchanged (441 items). The raft-rs spec is frozen; openraft's
> widenings are made here, one numbered change at a time, each recorded below with its reason, what it
> touched in the proof, and why it is a widening (so that O9, the theorem `raft-rs spec ⊑ RaftOR`, can be
> proved once at the end). The format follows `raft-spec.md` §3's hardening rounds.

## 0. Rules

- Every change is a **widening**: the set of behaviours grows. A change that would shrink it is an
  openraft-shaped tightening and is reworked (`../openraft/roadmap.md` §2, the rule for changes; O9 checks it).
- The spec stays model-checkable by inspection (`feedback`: abstract spec, judged by inspection). Where a
  change introduces an unbounded choice, the bound a model checker would use is stated.
- No `assume`. Every change re-verifies the whole `RaftOR` tree on the pinned Verus, with zero auto-chosen
  trigger notes.

## 1. Changes

### S2 — a timeout may jump to any higher term (2026-10-05)

**Change.** `LTimeout(s, s_, c, new_term, sent_packets)` takes the new term as a parameter, with the guard
`new_term > s.current_term`, in place of the fixed `s.current_term + 1`; the `RequestVote` it sends carries
`new_term`. `LNextAtomic`, the composite dispatcher and the distributed model's two action-dispatch sites
quantify over `new_term`; the proof's step kinds carry no parameters, so they pass `s_.current_term` as the
witness.

**Why openraft needs it.** In adv mode a node that was following `(T, M)` campaigns at `(T + 1, self)`.
Under the ballot encoding `enc(T, N) = T·|U| + rank(N)` (`../openraft/roadmap.md` §2), that is a jump
from `enc(T, M)` to `enc(T + 1, self)`, over the ballots of the other nodes of term `T`.

**Why it is a widening.** raft-rs's step is the special case `new_term = s.current_term + 1`.

**Proof impact.** 21 sites relied on `+ 1`; all of them only need "strictly above the old term":
`lemma_action_request_vote_implies_timeout` now ensures `term == s_.current_term > s.current_term`;
the Timeout clauses of the vote and term inductions (`log_induction_votes.rs`, `log_induction_terms.rs`)
and the RequestVote uniqueness and integrity arguments in `invariants.rs` use the inequality. One lemma,
`lemma_configs_in_universe_inductive` (`membership_induction.rs`), hit its `rlimit(30)` with the new
quantifier shape; per the project rule it was split, not raised: the stepping server's configuration case
analysis is now `lemma_stepping_server_config_in_universe`.

**Model checking.** `new_term` ranges over the bounded term set a checker uses for Raft (raft.tla's
`MaxTerm`), as the other term-valued parameters do.

### S3 — a refusal may drop the conflicting suffix, and may echo the read context (2026-10-05)

**Change.** `LRejectAppendEntries(s, s_, c, ae_term, ae_prev_index, ae_prev_term, ae_has_entry, ae_read_ctx,
reply_ctx, sent_packets)`: in place of `s_ == s`, the post-state is `s` with the log given by
`reject_truncates_ok`: unchanged, or, when the refusing node is a Follower, the request's term is its own
(`ae_term == s.current_term`), the request's `prev` is inside the log with another term there
(`s.log[prev - 1].term != ae_prev_term`) and that position is at or above the commit index, the log becomes
`s.log.take(prev - 1)`. The reply's `read_ctx` is `reply_ctx`, which is `0` or, when `ae_term ==
s.current_term`, the request's `ae_read_ctx`. The step kind and the ghost-log label carry the two new
parameters; `LNextAtomic` quantifies over them.

**Why openraft needs it.** `following_handler::append_entries` truncates the local log at `prev` when
`has_log_id(prev)` fails, before answering `ConflictingLogId` (`following_handler/mod.rs:129-137`); the
truncation and the refusal are one step of the code. And openraft's heartbeat worker acknowledges the read
clock on the vote match carried by any reply, so a refused heartbeat still advances the leader's clock.

**Why it is a widening.** raft-rs's refusal is the `s_.log == s.log`, `reply_ctx == 0` case.

**Why it is safe, and the proof impact.** The dropped suffix starts at an index where the leader of the
follower's own term disagrees, so it is the truncation half of the accept path (`truncate_ok`) without the
append: nothing committed is dropped, and every agreement claim about the old log either lives below the cut
or was already "conflicted" by that leader's term. Concretely: `log_change` (the per-step summary every
induction consumes) gains a fifth disjunct, with `lemma_log_change_reject` and the helper
`lemma_reject_truncation_facts`; `lemma_agree_after_reject` (the analogue of `lemma_agree_after_accept`)
carries `ResponsesAgree` and `LeaderSelfAgrees` across the cut; and the inductions that previously asserted
`s_.log == s.log` for a refusal gain an arm: the configuration-entry invariants (`membership_induction.rs`,
three sites), logs-from-leaders, term bounds and non-negativity (`log_induction_terms.rs`, three sites, via
`lemma_lfl_take`), and the commit prefix (`lemma_scp_other`). The echo needs `ae_term == s.current_term`
because `ReadAcksOk` ties an echo to a probe of the same term; `lemma_new_ack_shape` and
`lemma_read_acks_ok_inductive` gain the refusal arm (the probe is the refused packet). `VotesAgree` is stated
on the recorded vote logs and is untouched.

**Model checking.** No new unbounded choice: the truncation point is the request's `prev`, the echo is the
request's context or 0.


### S4 — a prev below the commit index counts as matching (2026-10-05)

**Change.** `LFollowerAppendEntries`'s guard `prev_log_ok(s, ae_prev_index, ae_prev_term)` becomes
`prev_log_ok(..) || ae_prev_index < s.commit_index`. The reply is unchanged (it already carries the segment's
end, `last_new_index`).

**Why openraft needs it.** `has_log_id` (`raft_state/log_state_reader.rs:24`) treats any log id below the
committed index as present without comparing terms, so an append whose `prev` lies in the committed prefix
is accepted on the index alone.

**Why it is a widening.** The old guard is one disjunct of the new one.

**Why it is safe, and the proof impact.** The new disjunct admits no new step: the follower's committed
prefix is the commit log's (`ServerCommitPrefix`), and the sender's term log, at the follower's term or
later, contains that prefix (`LeaderCompletenessGhost` through the term that committed it, or
`CommitLogOk` when that is the sender's own term), so the entry at `prev` matches and `prev_log_ok` holds
anyway. That is `lemma_prev_below_commit_ok`, called in `lemma_accept_any` before the agreement argument;
`CommitLogOk` and `LeaderCompletenessGhost` are threaded through `lemma_log_change` and
`lemma_log_change_accept` (they were already in `lemma_step_facts`'s requires). The enlarged guard pushed
`lemma_agree_after_install_setup` over its resource limit; its fact extraction was split out as
`lemma_install_step_facts`.

**Model checking.** No new choice.


### S5 — the install reply may claim the snapshot's position (2026-10-05)

**Change.** `LInstallSnapshot`'s reply is an `AppendResponse` whose `match_index` `m` is the commit index
after the step (as before) **or**, when the snapshot's position `index` lies within that commit index, `index`
itself; `success` is `m > 0`. No new parameter: `m` is read off the single sent packet.

**Why openraft needs it.** The install reply is `SnapshotResponse { vote }`, and the leader records the
snapshot's last log id as the follower's match (`replication_handler`), whatever the follower's commit index.
With the three outcomes of the action, the installed and matched cases already have `commit == index`; the
declined case (openraft declines only a snapshot at or below its commit index) is the one that needed the
claim at `index`.

**Why it is a widening.** The old reply is the `m == commit` case.

**Why it is safe, and the proof impact.** A claim below the commit index is a claim about the committed
prefix, which every term log contains: `lemma_responses_agree_new_success_install` is generalized from
`m == commit` to `m <= commit` (one `lemma_prefix_eq_shrink`), and `lemma_append_sends`'s install clause
states the reply field by field (the sequence literal is rebuilt by extensionality in its arm). Nothing else
inspects the reply.

**Model checking.** One binary choice per install.


### S6 — the accepted prefix bounds a follower's commit (2026-10-05)

**Change.** `LState` gains `accepted: int`, the length of the prefix the node has accepted from the leader
of its current term: 0 at a new term (`LTimeout`, `LStepDown`, `LStepAside`, a vote or append at a higher
term: `accepted_after_step_down`), the larger of itself and the payload's end on an accept
(`ae_accepted_after`), the larger of itself and the snapshot's position on a matched or installed snapshot
(`install_accepted_after`), the log's end on a leader (`LBecomeLeader`, `LClientRequest`,
`LProposeConfChange`), unchanged otherwise (a refusal keeps it). The follower's commit rule becomes a range,
`follower_commit_ok`: after `LFollowerAppendEntries` the commit index lies in
[`ae_commit_after(s, lc, last_new)`, `ae_commit_after(s, lc, accepted')`] (the old rule's value, and the
same with the accepted prefix in place of the payload's end); after `LFollowerHeartbeat` in
[`s.commit_index`, `ae_commit_after(s, lc, accepted')`]. The sender's heartbeat bound
(`heartbeat_commit_ok`, raft-rs's `min(matched, committed)`) is dropped from `LSendAppendEntries`: a
heartbeat carries any committed position.

**Why openraft needs it.** openraft's follower commits `min(leader_committed, accepted)`
(`raft_state/io_state.rs` `do_calculate_local_committed`, `raft_state/mod.rs` `update_committed`), where
`accepted` (`log_progress.accepted`, written by `accept_log_io`) is the last log id taken from the current
leader's vote: reset on a vote change (`vote_handler/mod.rs:145`), raised to the payload's end on an append
(`following_handler/mod.rs:89`), to the snapshot's last log id on an install (`:306`), to the leader's own
last log id on becoming leader (`vote_handler/mod.rs:219`) and on its appends (`leader_handler/mod.rs:113`).
Its heartbeat (`HeartbeatEvent`) carries the leader's committed index, not bounded by the follower's match.
Neither fits raft-rs's rule: the heartbeat value is not bounded at the sender, and an append may commit
beyond the payload's end (a re-sent entry 5 carrying commit 8 commits 8 on a follower that had accepted 10).

**Why it is a widening.** raft-rs's values are the ranges' lower ends: `min(lc, last_new)` on an append;
on a heartbeat `min(lc, log end)`, which under raft-rs's sender bound (`lc <= matched`, a position the
follower acknowledged at this term and so within its accepted prefix) lies below the upper end. Dropping the
sender bound only adds heartbeats. The new field is a history variable of raft-rs behaviours (the largest
position acknowledged at the current term, capped by the log; O9 states the mapping).

**Why it is safe, and the proof impact.** The accepted prefix agrees with the leader log of the node's
term: the new invariant `AcceptedAgrees` (`log_invariants.rs`), inductive by `log_induction_accepted.rs`.
An accept keeps or extends it (when the old prefix outreaches the payload, the payload sits inside it and
the log is unchanged); a refusal's cut (S3) and an installed snapshot's position lie beyond it, since the
leader of the node's term disagrees there and the prefix agrees; a leader's log is the prefix whole. With
that, a commit within `min(lc, accepted')` is a committed prefix: `lc` is a committed position the leader's
log agrees with the committed log on (`AppendEntriesFromTermLog`), and the accepted prefix agrees with that
log. `accept_post` states the accepted prefix and the commit range; the three follower commit-prefix lemmas
(the heartbeat half via `ResponsesAgree`, the append half, their dispatcher) become one,
`lemma_follower_commit_prefix_advanced`; the heartbeat-acknowledgement clause of `AppendEntriesFromTermLog`
and `lemma_heartbeat_ack_prefix` go. `CommitIndexBounded` is no longer provable per transition (one
transition cannot see that no accepted entry is truncated) and is derived from `ServerCommitPrefix` after
the log bundle. Three resource-limit cliffs were split, not raised: the install halves of
`lemma_responses_agree_new_success_install` and `lemma_agree_after_install_setup` got cores on explicit
facts; `lemma_request_vote_log_params_pair` lost the whole safety invariant from its context (it used one
clause).

**The composite layer.** raft-rs's handler model (`raft_composite.rs`) commits the old formula; its
refinement to the atomic spec (`raft_refinement.rs`) now assumes `heartbeat_in_domain` for a heartbeat (the
carried commit is committed here, or reaches no further than the accepted prefix), the receive-side
counterpart of `oracle_send_domain`, true of raft-rs executions by the sender bound. The composite layer is
raft-rs's; openraft couples to the atomic spec.

**Model checking.** One bounded choice per follower accept (a value in the range).

**Revised at O9 (2026-10-10): `LStepAside` keeps a follower's accepted prefix.** The subsumption proof found the
reset at `LStepAside` not to be a widening: raft-rs's `LStepAside` is admitted at a follower, where it only
clears the vote tally and the read queue; its leader may still carry a commit up to the position the follower
acknowledged, and RaftOR's follower, its `accepted` reset to 0, could then commit only up to its commit index,
so raft-rs's heartbeat step after it was not admitted. `accepted_after_step_aside` keeps a follower's prefix and
resets a leader's or candidate's (openraft: the vote changes to the leader's). The safety proof is untouched
(`AcceptedAgrees` holds as before: the kept prefix agrees with the leader log of the unchanged term); two
install lemmas at the resource limit's edge pass with the rule behind a named function.


### S7 — reads: an uncommitted current-term read index, prefix acknowledgements (2026-10-05)

**Change.** `LReadRequest(s, s_, c, ctx, read_index, has_origin, origin, sent_packets)` takes the read index
as a parameter, any position at or above the commit index whose entry has the leader's term
(`read_index_ok`), in place of the commit index under `committed_at_current_term`; a forwarded read
(`has_origin`) keeps `read_index == s.commit_index`, since its answer is adopted by the follower as a commit
position (`LLearnCommit` on a `ReadIndexResp`). `LReadRecvAck(s, s_, c, ack_term, ctx, voter, lo,
sent_packets)` counts the echo of `ctx` for every pending read at positions `lo..=pos(ctx)`, for any
`0 <= lo <= pos(ctx)` (`read_acked_range`), in place of the one read at `pos(ctx)`. The step kinds and the
ghost-log labels carry the two parameters; `LNextAtomic` and the distributed model quantify over them. Local
answers need no change: a read without an origin already sends nothing.

**Why openraft needs it.** The read index is `max(blank entry of this leader, committed)`
(`leader_handler/mod.rs` `get_read_log_id`): an entry of the leader's term, uncommitted until the blank
entry commits, and openraft takes reads before that; the client then waits until the state machine has
applied it (`Linearizer`). The leader's clock (`proposer/leader.rs` `clock_progress`) records, per
follower, the *sending time* of the last RPC it acknowledged (heartbeat replies only, `HeartbeatProgress`
in `core/protocol.rs`); a read queued at time `t0` is satisfied once a quorum has acknowledged RPCs sent
after `t0` (`process_pending_reads` → `drain_satisfied`, strict). One acknowledgement therefore counts for
every read queued before the acknowledged RPC was sent: the probe of the newest pending read, in the
spec's terms, acknowledges that read and all earlier ones. There are no forwarded reads (a follower answers
`ForwardToLeader`).

**Why it is a widening.** raft-rs's request is `read_index == s.commit_index` (and
`committed_at_current_term` is `read_index_ok` at that index); raft-rs's echo is `lo == pos(ctx)`.

**Why it is safe, and the proof impact.** The read-safety argument is unchanged: a read's blocker (a term
led when the read was queued, with the commit log already past the read index) is a *later* term, because
the entry at the read index has the leader's term and a term below it cannot have committed past it
(`lemma_blocker`, now stated for the read index rather than the commit index; `committed_at_current_term`
only served to make the commit index such an entry). An echo counted for an earlier read is the echo of a
later read's probe, sent after the earlier read was queued: `read_blocked` already quantifies over the
acknowledgements of this *and every later* pending read, so `lemma_blocked_read_recv_ack` reads the
in-flight clause at the probed position. What weakens is the theorem's second half: an answered read names
an entry of its term in that term's leader log (`ReadyReadsOk`), and a *committed* one only when forwarded
(`LReadyRead.forwarded`, from the read's `has_origin`; `pending_read_ok` keeps the commit bound for
forwarded reads, and `ReadRespsOk` records that every `ReadIndexResp` answers a forwarded read, which is what
`CommitInfoOk` needs). `ReadsLinearizable` (`snap <= index`) is as before: every answered read's index
covers everything committed anywhere when the read was requested; for openraft the client reads once the
entry is applied, so the state read is at least that.

**Outside the gate.** openraft's lease read (`ReadPolicy::LeaseRead`, a non-zero `max_quorum_ack_age`:
a read answered on a *recent* quorum acknowledgement without a new round) rests on clock bounds the spec
has no notion of; the coupling admits `ReadIndex` only (`max_quorum_ack_age == 0`, where the fast path
`now < last_quorum_acked_at` is unreachable). To be recorded as a gate row in O4.

**Model checking.** Two bounded choices: the read index in `[commit, len]`, `lo` in `[0, pos(ctx)]`.


### S8 — persistence, restart and leader restore

#### S8-1 — the durable and sent prefixes (2026-10-05)

**Change.** `LState` gains `durable_len`, the length of the durable prefix of the log, and `sent_len`, the
longest prefix the node has sent as the leader of its current term (a history variable). A non-leader's log
changes are durable with the step that makes them (`LFollowerAppendEntries`, the installed case of
`LInstallSnapshot`; a cut, S3, is durable too: `durable_after_cut`), a leader's own entries become durable by
the new action `LFlush(s, s_, c, new_len, sent_packets)`, which moves the durable prefix to any longer prefix
of the log. `sent_len` grows with `LSendAppendEntries` (to the payload's end) and `LSendSnapshot` (to the
snapshot's position) and is 0 at any other role or term. `LTimeout` requires `durable_len == log.len()`: a
candidate campaigns with a durable log. `replicator_set` counts the leader itself only up to `durable_len`.
The step kinds and the ghost-log labels gain `Flush`.

**Why openraft needs it.** The replication task sends entries that are submitted but not yet flushed
(`replication/stream_state.rs`, `io_submitted`); the leader's own vote in a commit quorum is its flushed
position (`leader_handler`, `update_local_progress` on a `LocalIO` notification); a follower answers an
append after the IO (`Command::Respond { when: IOFlushed }`), and a vote is saved before the next command
runs (K11). S8-2 (`LRestart`) reads these fields: a crash keeps the durable prefix, and a leader resumes only
if `sent_len <= durable_len`.

**Why it is a widening.** raft-rs's log is durable with every change: `durable_len == log.len()` always,
`LFlush` is never enabled, the self-count is unchanged, and `LTimeout`'s guard holds. `sent_len` is a history
variable of raft-rs's sends (O9 defines it).

**Proof impact (invariants for S8-2).** `DurableOk` (the durable prefix lies within the log; a candidate's
log is durable; the sent prefix is a leader's and lies within its log), `LeaderTailOwnTerm` (a term's leader
log beyond its election log holds that term's entries only) and `SentPrefixOk`: while a term's leader leads
it, every reference to its log by anyone else, the appends and snapshots of the term, the term's entries in
other servers' logs, in the vote records and in other terms' leader logs, lies within `sent_len`, and the
election log lies within `durable_len`. These are what makes a lossy resume safe: the entries beyond the sent
prefix are referred to by nobody. `durable_induction.rs` holds the three inductions. (S8-2 restated this as
the published prefix: `SentPrefixOk` became `PublishedBound` and `VouchedDurable` once the term log itself was
redefined as that prefix.) The `Flush` kind is a
no-op for every existing invariant (the frames gain an arm); the send frames carry `sent_len`. Two
resource-limit cliffs were split: the common commit-advanced lemma (now step facts + a core on them) and the
committed-log monotonicity theorem (its body runs with the invariant folded for the pre-state).

**Host contract.** K12: a truncate's IO completes before the node's next reply (the cut is durable with the
step; otherwise a crash could leave the durable log longer than the in-memory one, which `log.take(durable_len)`
cannot express). To be recorded as a boundary row in O4.

**Model checking.** One bounded choice per flush (the new length).

#### S8-2 — LRestart and leader restore (2026-10-05)

**Change.** The new action `LRestart(s, s_, c, resume, new_commit, sent_packets)`: a crash and a restart.
The node comes back with the durable prefix of its log (`log.take(durable_len)`), its vote (`current_term`,
`has_voted`, `voted_for`; durable by K11) and a saved committed index `new_commit` that is at most the one
it had (the save may lag) and lies within the durable prefix. As a follower (`resume == false`) it forgets
the rest — votes received, replication progress, the accepted prefix, the sent prefix, the read queue — and
recomputes its applied configuration from the saved committed prefix (`prefix_config`, `last_conf_index`:
the installed-snapshot rule). A leader resumes its term (`resume == true`, openraft's leader restore, K7)
only when nothing it relied on is lost: every entry it sent and its committed index lie within the durable
prefix (`sent_len <= durable_len`, `commit_index <= durable_len`) and the saved committed index is its own
(K13 below); it keeps its read queue, its applied configuration and its sent prefix, starts its replication
progress afresh, and accepts its whole durable log. The action is spontaneous (no message, no send); the
step kinds and the ghost-log labels gain `Restart { resume, new_commit }`.

Two replies learn S8-1's rule that a non-leader's reply position is durable when the reply is sent: the
stale-append answer (S4) and the install answer (S5) now move `durable_len` to `durable_covering(s, pos)`,
the larger of the durable prefix and the claimed position (openraft replies after the IO; raft-rs's log is
durable throughout, so the rule changes nothing there).

**Why openraft needs it.** A node restarts from storage (`get_initial_state`: the log, the vote, the saved
committed index if the storage keeps one, the last two membership entries of the log), and with
`enable_leader_restore` (default) a node whose vote names itself and is committed resumes as the leader
of its term (K7). Submitted-but-unflushed entries are lost at a crash (S8-1), which is what the durable
prefix models.

**Why it is a widening.** raft-rs has no restart in the model (its port runs under a host that never
crashes inside a behavior); the new disjunct of `LNextAtomic` is unused by the raft-rs coupling (O9).

**The committed log of the abstraction.** A server's commit index may fall at a restart (the saved
committed index lags), so the per-server monotonicity the raft-rs proof used is false here. The abstraction
(`GetCommittedLog`, `refinement.rs`) now reads the ghost committed log `commit_log` (what the cluster has
committed, grown only by a leader's commit) instead of the longest server commit prefix; every server's
committed prefix agrees with it (`ServerCommitPrefix`), it never shrinks (`commit_log_ext`), and the
former per-server lemmas of `committed.rs` are gone.

**Proof impact.** The ghost term log is redefined: `term_log[t]` is the *published* prefix of the leader's
log (what it has sent, `sent_len`; what it has committed; or its whole log the moment it leaves the term),
not the whole log. The entries beyond it are referred to by nobody, so a lossy resume may drop them. With
that redefinition: `LeadersOwnTermLogs` states that a leader's log extends its term log by entries of its
own term and that its commit lies within the published prefix; `ServerLogsFromLeaders` reads a leader's
*visible* log (its published prefix); `AcceptedAgrees` exempts leaders (their accepted prefix runs beyond
the published one); a new ghost record `term_vouched[t]` (the commit a leader counted itself in, 0 at
election; it only grows) bounds the leader's own agreement in `LeaderSelfAgrees`, `VotesAgree` and
`AllVotesAgree`, and `replicated` splits into the stable record form `replicated_rec` (a success response,
or the leader up to its vouch) and the leader's live durable count read by `AdvanceCommit`;
`PublishedBound` (while a term's leader leads it, its published prefix lies within its election log, its
sent prefix or its commit, and its election log within its durable prefix) and `VouchedDurable` replace
S8-1's `SentPrefixOk`; `term_log_extension.rs` carries the transfer bundle across a publication.
`ResponsesAgree` is measured on the follower's durable prefix (`durable_log`), which is exactly what a
restart keeps; its producers make the claimed position durable (above). The T1 tightening (no append or
snapshot to oneself, S8-1; the copy's one tightening, accepted by the user 2026-10-06: raft-rs never
addresses itself; O9 takes it as its one hypothesis on the raft-rs behavior, `clean_step`, §3) enters `AppendEntriesFromTermLog`, `SnapshotPrefixOk` (`dst != leader`) and
`ResponsesAgree` (`follower != leader`): a leader never handles an append of its own term, so an accept at
a leader is an accept of a later term, which publishes its log (`pre_published`). A forwarded read records
its committed index's position in the committed log (`pending_read_ok`), since the leader's own log may
lose it. The record step of a resume reads `PublishedBound` (the bundle `election_inv` carries it and
`DurableOk`).

**Host contract.** K13 (user decision 2026-10-06: kept as a boundary row, `LRestart` unchanged; the
alternative, a restart configuration read off the durable log's own membership entries, is left for O8): the
saved committed index a node restarts with covers every superseded
configuration entry of its durable log (`superseded_conf_committed`), and a resuming leader's saved
committed index is its current one. openraft takes the last two membership entries of its log as the
committed and the effective membership on startup, whichever its saved committed index says; the model
keeps one applied configuration, recomputed from the saved committed prefix, so it asks the saved index to
reach the earlier entry (which is committed: `ConfCommitted`). A host whose saved committed index lags
raises it to that entry before coming back. To be recorded as a boundary row in O4, with K12.

**Lead notes for O4/O8.** (1) A resumed leader keeps its pending reads, whose read index may now lie beyond
its (shortened) log; nothing after queueing relies on that entry (`pending_read_ok` no longer names it),
but the port must check how openraft's linearizer treats a `read_log_id` the restarted leader no longer
holds. (2) The candidate finding of K7 (a restarted leader reissuing log ids that followers hold with other
payloads) is excluded by the resume guard `sent_len <= durable_len`: a host that resumes without it has no
step here.

**Model checking.** One choice per restart (`resume`, `new_commit`); the K13 guard is a check over the
durable log.


### S6' — the commit-knowledge rule binds configuration entries only (2026-10-07, O4-3/O4-4)

**Change.** Two clauses that tie an entry to the leader's commit keep their force for a configuration entry
and are dropped for any other: `LSendAppendEntries` requires `leader_commit == s.commit_index` only when the
entry carries a configuration change (`has_entry && !(entry_change is NoChange)`); otherwise any committed
position `0 <= leader_commit <= s.commit_index` is allowed, as for a heartbeat. `LFollowerAppendEntries`'s
commit range keeps its upper end; its lower end is the payload's reach only for a configuration entry
(`commit_reach`), and the commit index's own value otherwise (the commit does not move back).

**Why openraft needs it.** An openraft replication stream reads the entries it sends and the commit it attaches
at different moments, from two watch channels (`replication/stream_state.rs` `next_request`): the commit is the
last one the core published, which at the start of a term is the one this node published in an earlier term and
may lag the commit it holds now. And the follower commits in a separate step after the append
(`core/raft_core.rs:1688`, `update_committed` after `handle_append_entries`), never in the append itself. Both
are raft-rs's rule broken in the safe direction: less is committed, or later.

**Why it is a widening.** Both clauses only lose instances: every raft-rs send and every raft-rs accept still
satisfies them (raft-rs's sends carry the commit itself, its accepts commit at least the payload's reach).

**Why it is safe, and the proof impact.** The rule is the knowledge step of membership safety (A9): whoever
holds a configuration entry knows the previous one is committed. The membership invariant that carries it
(`membership_invariants.rs`, the AppendEntries clause) already speaks only of configuration entries, and the
follower's lower end is used only where the carried entry is one (`membership_induction.rs`, the accept case
with `j2 == prev + 1`). The proof keeps both there: the lower-end fact moved into that branch, and the accept
summary (`log_induction.rs`, `lemma_accept_any_accepted`) states the range with `commit_reach`. The composite
layer (`raft_refinement.rs`) commits the old value, which lies in the narrower range.

**Model checking.** No new choice for the follower; the sender's committed position for a plain entry is a
bounded choice (at most the commit index), as for a heartbeat.

**Narrowed at O8-3 (S9 §4e).** Both clauses now bind the at-commit discipline only; an eager cluster reads the
committed parent off the records instead.

### S3' — a refusal at prev 0, with or without an entry (2026-10-07, O4-4)

**Change.** `LRejectAppendEntries`'s reasons gain `ae_prev_index == 0` (it had `ae_prev_index == 0 && !ae_has_entry`,
A7): any append at prev 0 may be refused.

**Why openraft needs it.** Index 0 is the initialization entry, outside the view. A node that does not hold it yet
(after `ghost_init`, before any append) answers an append whose prev is `(term 0, 0)` with a conflict: `has_log_id`
finds no log id at index 0 (`raft_state/log_state_reader.rs`, `ensure_log_consecutive`), and the leader backs off
to send from the beginning. The spec, which has no index 0, sees a refusal at a prev that matches.

**Why it is a widening, and safe.** A disjunct of the reasons is added; the refusal changes nothing (its S3 cut
needs `1 <= prev`) and answers with no match. No safety argument reads the reasons.

**Model checking.** None new.

### S10 — a leader learns an earlier term's commit position (2026-10-08, O4-4 (d))

**Change.** `LLearnCommit` loses its leader exclusion. A leader may take a shared commit position too, under two
conditions: the position's entry is of an earlier term (`commit_term < current_term`), and the learned range holds no
configuration entry. The proof's `leader_committed` (the step that writes the history records `term_commit`,
`term_vouched`, `commit_log`) now also requires the entry at the new commit index to be of the leader's term, so a
learned position leaves the records alone.

**Why openraft needs it.** The carrier calls `update_committed(LogIOId(V, c))` after every AppendEntries request, a
refused one included (`core/raft_core.rs`, `handle_append_entries_request`). A leader that has not committed at its
own term still holds the cluster commit it had as a follower; an older leader's request above that cluster commit's
vote replaces it, and the leader's local commit becomes `min(last, c)`: a position an earlier leader committed. The
spec moved a leader's commit index only by its own quorum count (`LAdvanceCommitIndex`).

**Why it is a widening, and safe.** The leader case is a new disjunct of the guard; non-leaders are unchanged. The
learned position is committed (`CommitInfoOk`: a shared position is a commit record's) and its entry is in the
learner's log at the advertised term; for a leader it lies within the published prefix, since the leader's own tail
is of its term (`LeadersOwnTermLogs`), so the server-commit-prefix argument goes through the visible log. The two
conditions keep the history records and the membership knowledge step (A9: a leader's commit of a configuration
entry is its own quorum count) as they were; both hold for every openraft step inside the static gate.

**Proof impact.** `lemma_scp_commit_by_vote` gains the leader case (the visible log); `lemma_leader_frame` gains the
learned commit as a leader's step that keeps the log and is not `leader_committed`; `lemma_new_cert_term_log_facts`
rules the learned commit out (no configuration entry); the frame and durable case lists gain `LearnCommit`;
`lemma_lotl_same_leader` is isolated with `spinoff_prover` (resource limit as the context grew; not raised).

**Model checking.** The leader's learn is one more choice per shared position, bounded as for a follower.

**Narrowed at O8-3 (S9 §4e).** The configuration-entry clause binds the at-commit discipline only.

### S11 — a stale snapshot is refused with the receiver's term (2026-10-08, O4-5)

**Change.** `LInstallSnapshot` gains a branch, `install_stale`: a snapshot of a term below the receiver's, at any
role, changes nothing and is answered by `AppendResponse { term: current_term, success: false, match_index: 0 }`,
the same reply as a stale append's refusal. The at-term install is the old body, now `install_at_term`.

**Why openraft needs it.** `handle_install_full_snapshot` checks the vote first (`accept_vote`); a lower vote is
answered with the receiver's vote, and the sender's snapshot task reports it as `HigherVote`, which the leader adopts
(O4-7 part 2, K row 44: the report stands for a refusal at the target's term). The spec dropped a stale snapshot
without a reply, so the leader's step down had no message to receive. The Raft paper's InstallSnapshot rule 1 is the
same reply ("reply immediately if term < currentTerm").

**Why it is a widening, and safe.** A new disjunct of the guard; the at-term install is unchanged. The stale branch
is a stutter of the receiver's state with one failure reply at its term, which every invariant already admits from
a stale append's refusal (`LRejectAppendEntries` at a lower term, at any role).

**Proof impact.** `stale_install` (opaque) names the branch at a step; the install lemmas take its negation, and the
dispatchers send the stale refusal to the cases of the steps that change nothing (`lemma_scp_other`,
`lemma_accepted_other`, `lemma_log_change_other`, the durable and frame case lists). `lemma_append_sends` states the
stale reply. `lemma_commit_log_ok_inductive` is isolated with `spinoff_prover` (resource limit), not raised.

**Model checking.** No new choice: the branch is fixed by the message's term.

### S9 — membership changes: eager configurations and the proposal guard (design, 2026-10-09, O8-0)

**Status.** O8-0 design (2026-10-09); O8-1, the spec, is in `src/protocol/RaftOR/` (2026-10-09); O8-2, the safety
proof, verifies (2026-10-09, §4b–4c: 674 items, pinned and rolling). The port is not yet coupled to it (O8-3).

**Revised at O8-2 (2026-10-09): one discipline per cluster, immediate activation.** The per-entry `eager` bit
and the delayed activation of eager entries (`LApplyConfChange` on an uncommitted entry) are gone. Mixing them is
unsafe. Take `A = {1,2,3}` committed and a child `B = {1,2,3,4}` that refines it. A node that holds `B` but has not
activated it still campaigns under `A`. A sibling `X = {2,3,4,5}` proposed later with the barrier meets `B`'s
quorums but not `A`'s, so `A`-elections and `X`-commits can split. The discipline is now a cluster constant,
`LConstants.conf_eager`:
- **at commit** (raft-rs, `false`): a configuration entry is activated by `LApplyConfChange` once committed, as
  before;
- **eager** (openraft, `true`): the entry is active from the step that writes it into the log (the leader's
  `LProposeConfChange`, the follower's accepting append), and a node's active configuration is always the last
  configuration entry of its log (`conf_index == last_conf_index(log)`), reverted by a cut and recomputed on a
  restart.

The proposal guard is as in part 1 (parent committed, `quorums_meet`, and in eager mode `quorum_refines` or the
own-term barrier). `restart_conf_index` picks the last configuration entry of the durable log (eager) or of the
saved committed prefix (at commit). The text "As built at O8-1" below describes the superseded first cut.

**As built at O8-1 (superseded, see above).** Two departures from the design text below, both smaller.
- The eagerness bit lives in the change, `SetConfig { incoming, outgoing, eager }`. `LLogEntry` and
  `AppendEntries` keep their shape: the change already travels with the entry, and raft-rs's delta changes are
  never eager.
- The activation action keeps its name `LApplyConfChange`. Its guard is widened from `i <= commit_index` to
  `i <= log.len() ∧ (i <= commit_index ∨ change_eager(log[i-1].change))`.

New helpers in `raft.rs`: `quorums_meet`, `quorum_refines`, `change_eager`, `last_active_conf_index`,
`conf_after_cut` and `ae_kept`. The cut rule is applied in three places:
- the follower's accept (the kept prefix `ae_kept`);
- S3's refusal cut;
- `LRestart` (a resuming leader cuts at `durable_len`; a follower takes the last active entry of the durable
  log).

`LInstallSnapshot` (iii) already refolds from the prefix. With the old proof run against the new spec, 520 items
verify and 11 fail, all where expected:
- the chain's step legality (`lemma_chain_step`'s `phase_step`, `lemma_conf_change_facts`,
  `lemma_stepping_server_config_in_universe`): A9 knows raft-rs's step kinds, and `SetConfig` steps need
  `quorums_meet`;
- the refusal frames (`lemma_leader_frame`, `lemma_accepted_reject`): a refusal's cut may now revert the
  configuration;
- `lemma_handle_append_entries_refines`: the accept's configuration is `conf_after_cut`, unchanged when the
  active entry is at or below the commit;
- four lemmas over the resource limit (`lemma_request_vote_sender_state_inductive`,
  `lemma_agree_after_install_setup_core`, `lemma_responses_agree_old_self_install`,
  `lemma_scp_commit_by_vote`), from the larger state updates.

No log or vote argument fails on its logic.

**Why the spec widens.** RaftOR inherits raft-rs's membership model (`raft-spec.md` §7–§8):
- a node's quorum configuration is its *applied* one (`config`, `outgoing`, `conf_index`);
- `LApplyConfChange` moves it to a configuration entry only after that entry is committed;
- elections and commits count the applied configuration.

openraft's configuration is *use-at-once*:
- a membership entry takes effect when it is appended, at the leader and at the followers;
- it reverts when the entry is truncated;
- candidates campaign under it before it is committed.

No view maps an openraft run onto applied-configuration steps. A follower that switched to an uncommitted
entry elects and votes under a configuration raft-rs would not yet use. So the configuration rule itself widens.

The widening keeps raft-rs's runs as a special case (the O9 obligation). It is stated in terms of quorums,
not of openraft's API, and it is chosen so that the one unsafe path the 2026-10-09 survey found (F-O4) violates a
guard instead of being absorbed.


#### S8-3 — the applied index at a restart (2026-11-09, raft-rs B45 M1)

**Change.** `LRestart` takes one more parameter, `new_applied`, with `0 <= new_applied <= new_commit`.
- A follower restarted under the at-commit discipline (`!conf_eager`, `!resume`) takes the last configuration
  entry at or below `new_applied`. Before, it took the one at or below `new_commit`.
- The committed configuration entries beyond the applied index are applied afterwards by `LApplyConfChange`,
  exactly as in a run without a crash. RaftOR's configuration already lags the commit index there.
- A resuming leader and an eager restart have `new_applied == new_commit`, so openraft's restart is unchanged; its
  port passes the commit index.

**Why.** raft-rs restarts from the ConfState stored at apply time and `Config::applied` (B47), which may lag the
stored committed index across a configuration entry. Lifting a raft-rs crash to RaftOR (`docs/ghost-log/raftrs/b45.md`)
needs RaftOR's restart to admit that configuration.

**Proof.** One lemma generalised (`lemma_conf_srv_restart` takes the applied index); every other restart proof was
unchanged. RaftOR and openraft's restart module re-verified: 866 verified, 0 errors with `--verify-module` over
the 48 RaftOR modules and `ports::openraft::coupling::restart`.

#### S8-4 — a restarted follower keeps its accepted prefix (2026-11-09, raft-rs B45 M1b)

**Change.** After a non-resuming restart, `accepted` is 0 as before, or, for a node that was a follower, any value
in `(0, min(accepted, durable_len)]` (`restart_accepted_ok`). A resuming leader still accepts its durable log.
openraft's port keeps passing 0.

**Why.** raft-rs's leader keeps the match it recorded for a follower across that follower's crash, and its
heartbeats carry commits up to that match. The raft-rs follower adopts them. RaftOR's follower commits at most up
to its accepted prefix (S6), so with `accepted = 0` after the restart the lift of that heartbeat fails. The
follower's acknowledged positions were durable when it acknowledged them (its replies wait for its fsync), and the
part of the accepted prefix within the durable log still agrees with its term's leader log, so keeping it is sound.

**Proof.** `AcceptedAgrees` at a restart: the kept prefix is a prefix of the old one, inside the cut log, and a
follower's step leaves the term logs (`lemma_accepted_restart`). The new condition is a named predicate, hidden in
`lemma_lotl_same_leader`, which does not read it and was at the edge of its limit. Re-verified: 871 verified,
0 errors (the 48 RaftOR modules, `ports::openraft::coupling::restart`, and `subsumption::plus`).

#### S8-5 — a restarted follower's replication progress is free (2026-11-09, raft-rs B45 M1c)

**Change.** A non-resuming `LRestart` leaves `match_index` and `next_index` free (a resuming leader still starts
them empty). openraft's port keeps passing empty maps.

**Why.** raft-rs's restart keeps the stale progress the node held (its restart segment is an `LStepAside`, which
leaves it), and the lift of a raft-rs crash (`LRestartRS`, `docs/ghost-log/raftrs/b45.md` §3b) must land on that
state. Only a leader reads its progress, becoming one resets it, and `MatchIndexFromResponses` speaks of leaders
only.

**Proof.** No proof changed. RaftOR, openraft's restart module, `Raft::crash` and the subsumption⁺ modules: 927
verified, 0 errors.

#### 1. What is safe, and what is not

Two configurations that can both decide (elect or commit) in overlapping terms need intersecting quorums. raft-rs
gets this for free: an uncommitted configuration entry is never applied anywhere. Two children of one committed
parent, proposed by leaders of different terms, therefore never both decide; at most one of them commits, by
log matching under the parent's quorum.

With eager activation both children can decide: each is active at its holders before it commits. Two
conditions restore safety, the second being Ongaro's 2015 fix for single-server changes.
1. **Quorum refinement.** Every quorum of the child is a quorum of the parent. Then the child's quorums meet
   every quorum of any configuration that meets the parent's, in particular every sibling.
   - It holds for entering joint consensus (`[C]` → `[C, D]`: a quorum holds a majority of `C`) and for a
     change that leaves the voter sets alone (learners only).
   - It holds for adding a voter to an odd-sized set (`|C| = 3` → 4: three of four hold two of three).
   - It fails for leaving joint consensus (`[C1, C2]` → `[C2]`), for a rollback (`[C1, C2]` → `[C1]`), for
     removing a voter, and for adding one to an even-sized set (Ongaro's counterexample: `{a,b,c,d}` with `u`
     added in one term and `v` in another).
2. **The own-term barrier.** The proposer has committed an entry of its own term. Any child proposed in an
   earlier term then has holders that cannot be elected again: the barrier entry sits on a quorum of the
   parent, which meets every quorum of that child, so those holders' logs are behind.
   - A child proposed in a *later* term is ordered after this one by the same argument, applied to its own
     barrier.
   - It is only safe if that later child takes the barrier too, or refines the parent's quorums. A later child
     that does neither is F-O4.

So the rule is: **an eager configuration entry may be proposed only if its parent is committed, and either it
refines the parent's quorums or its proposer has committed an entry of its own term.** A configuration that is
activated only once committed (raft-rs) needs neither.

#### 2. Types

| Item | Change |
|---|---|
| `LConfChange` | One new variant, `SetConfig { incoming: Set<int>, outgoing: Set<int> }`. It names the whole voter configuration, uniform when `outgoing` is empty, joint otherwise (`incoming` the new half, `outgoing` the old). openraft's entries carry the whole membership, not a delta. The delta variants (`AddVoter`, `RemoveVoter`, `EnterJoint`, `LeaveJoint`) stay for raft-rs; `config_after`/`outgoing_after` gain the obvious case |
| `LLogEntry` | New `eager: bool`: whether the entry may be activated before it is committed. A property of how the entry was proposed, carried with it (also in `AppendEntries` and in a snapshot's prefix) |
| `LState` | Unchanged fields: `config`/`outgoing`/`conf_index` now mean the **active** configuration and the position of the entry it came from. New invariant: they are the fold of the log up to `conf_index` (now part of the safety invariant, where raft-rs's model kept it implicit) |
| `LConstants` | `servers` stays the fixed universe (K1 relaxed: every node id ever named belongs to it; `init_config ⊆ servers` as now) |

Learners stay outside the model as in raft-rs's A9-2: a learner takes part in no quorum. A change that moves
only learners is a `SetConfig` with the same voter sets, which refines its parent trivially.

#### 3. Actions

| Action | Guard / effect |
|---|---|
| `LProposeConfChange(change, eager)` | As now (`change_legal` gains `SetConfig`: both halves non-empty when present, and `quorums_meet(new, active)`, i.e. every quorum of the new configuration meets every quorum of the active one; openraft's `bridge_to` builds exactly such children, raft-rs's legal steps are such children (`raft-spec.md` §8.3)), plus: when `eager`, `quorum_refines(change, parent) ∨ committed_at_current_term(s)`. `quorum_refines` means every `q` with `quorum_ok` for the new configuration has `quorum_ok` for the active one. The existing guard "the previous configuration entry is committed" is relaxed from *applied* to *committed* for eager entries (`conf_index` may now point at an uncommitted entry); non-eager entries keep `confs_applied`. The appended entry carries `eager` |
| `LApplyConfChange` → `LActivateConf(i)` | Renamed and widened. Any role may move `conf_index` to the next configuration entry `i` of its own log if `i <= commit_index` (raft-rs's rule, unchanged) **or** `log[i-1].eager`. The fold gives `config`/`outgoing`. `match_shrunk` as now |
| Truncation (`LReceiveAppendEntries` accept and refusal with S3's dropped suffix, `LInstallSnapshot` (iii), `LRestart`) | When `conf_index` falls beyond the new log, the active configuration reverts to the last configuration entry of the remaining log that is committed or eager, refolded. raft-rs never truncates below its commit index, so for it the rule never fires |
| `LTimeout` | `committed_confs_applied` stays: the node has activated every committed configuration entry, raft-rs's `hup` guard and L1's premise. Membership of the active configuration: kept as raft-rs's `promotable`, or widened to "a voter of the active or of the last committed configuration" (openraft's `is_voter_in_effective_or_committed`, the #2091 fix). O8-2 decides by whether the proof needs it, per the rule that a guard no theorem needs is widened |
| Elections, commits, reads | Unchanged in form: they count `quorum_ok(_, config, outgoing)` of the active configuration |
| `LRestart` | The active configuration is the last configuration entry of the durable log that is eager, or at or below the saved committed index; refolded. This replaces K13's `superseded_conf_committed` side condition for eager entries |
| `LInstallSnapshot` | As now: (iii) refolds from the prefix (every entry of a snapshot is committed, so eagerness does not matter there); (ii) keeps the log and the active configuration |

The branch count of `LNextAtomic` stays 26: `LActivateConf` replaces `LApplyConfChange`.

#### 4. The safety proof (plan for O8-2)

The A9 argument (`raft-spec.md` §7.3, §8.3) runs over the chain of *committed* configurations, with the two "at
most one step behind" facts L1/L2 and ConfCommitted, and splits commit transfer into three cases by the positions
of the committing and the electing configurations on the chain.

S9 adds one position class: an **eager child off the chain**, the active configuration of a node whose last
configuration entry is uncommitted, possibly never to be committed. Two facts carry it:
- **ConfCommitted is unchanged.** A log holding two configuration entries `j1 < j2` has its holder knowing `j1`
  committed. A node's active configuration is therefore the chain configuration at its committed position or one
  eager child of it, never further.
- **Sibling intersection (new).** For a committed parent `P` and two children `X`, `Y` of `P`, eager and proposed
  in terms `t_X < t_Y`, any electing or committing quorum of `X` meets any of `Y`, or `X` never decides after
  term `t_Y`.
  - If `Y` refines `P`'s quorums, the quorums meet (part 1, condition 1).
  - If `Y`'s proposer took the barrier, `X` cannot decide after `t_Y` (part 1, condition 2). The holders of
    `X` that would elect are behind a quorum of `P` holding the barrier entry, and `X`'s quorums meet `P`'s
    because every legal child meets its parent.

  New ghost: per committed configuration position, the record of its eager children and their proposal terms
  (`term_conf_children`), next to the A9 certificates.

Commit transfer gains a fourth case, "the electing configuration is an eager sibling of the committing one",
discharged by sibling intersection. The read side's `ack_ok` (A9's `read_blocked`) gains the same case. Election
safety stays a consequence of `LeadersOwnTermLogs`.

Files: `membership_invariants.rs`, `membership_induction.rs`, the configuration cases of `commit_transfer.rs`,
`read_induction.rs`'s certificate clause.

#### 4a. The proof, refined at the start of O8-2 (2026-10-09)

**Done first:** the chain's step legality. `phase_step` gains the `SetConfig` case `quorums_meet(new, parent)`,
which the fold checks (`config_after` applies a `SetConfig` only when it is legal against the configuration it
folds onto), and `lemma_adjacent_quorums_meet` takes it directly. `membership_invariants` verifies again
(23 items).

**Where the A9 proof assumes the chain.** Four records say "the configuration is a chain point" (`cfg ==
chain(ds, k)` with `k <= commit_log.len()`):
- the server state (`ConfIndexOk`);
- the election record (`term_config_rec`);
- the commit record (`term_commit_config_rec`);
- the certificates (`cert_ok`).

With eager activation each of them may instead hold an **eager point**: a configuration entry `k` of the
relevant log (a server's log, the election log `vote_log[(l, t)]`, or `term_log[t]`) such that:
- `change_eager(log[k-1].change)`;
- its parent, the previous configuration entry `p` of that log, is a chain point (`p <= commit_log.len()`,
  `prefix_eq(log, commit_log, p)`), and no configuration entry lies between `p` and `k`;
- the configuration is `config_after(chain(p), log[k-1].change)`. It is legal, so its quorums meet `chain(p)`'s.

ConfCommitted, unchanged, gives "at most one entry beyond the chain": a log holding `k` has committed `p`.

**The generalized records.** A *configuration point* is `(p, child)`: a chain point `p`, and optionally one eager
child entry, given by its index and its proposal term (the entry's term). Each of the four records stores a
point. `chain_adjacent` generalizes to points:
- two chain points as now;
- a child and its parent are adjacent (legality);
- two children of the same parent are **siblings**.

**The sibling lemma (new).** Let `X` and `Y` be eager children of the chain point `p`, proposed in terms
`tx < ty`. Then either their quorums meet, or no quorum of `X` elects or commits in a term `>= ty`.
- If `Y` refines `p`'s quorums, its quorums are `p`'s, which meet `X`'s by `X`'s legality.
- Otherwise `Y`'s proposer took the barrier: an entry `(b, ty)` committed under a quorum of `p`. A node of
  `X`'s quorum that also holds `(b, ty)` has a last term `>= ty`. A candidate whose log holds `X` (term `tx`)
  has a last term `< ty`:
  - logs' terms ascend;
  - a log of a leader of a term `> ty` holds `(b, ty)` (leader completeness) and therefore not `X`, by log
    matching at `b`, since the term-`ty` leader's log did not hold `X` when it proposed `Y`;
  - so such a candidate is refused. A commit under `X` in a term `>= ty` is refused by the same node, whose
    term is `>= ty`.

  The symmetric case (`X` newer, `X` not refining) is the same argument.

New ghost: `conf_child_terms`, which records, per chain point and per eager child entry, the proposal term and
whether it refined or took the barrier. It is written at `LProposeConfChange`.

**Commit transfer** (`lemma_commit_transfer`, by induction on the electing term `u`) gains the sibling case.
Take the committing point `B` of term `t` and the electing point `A` of term `u > t`:
- If they are siblings and their quorums do not meet, the sibling lemma orders them, and `B` older is the only
  possibility (`t` decided under `B`).
- Then `A`'s proposer, at a term `ta` with `t < ta <= u`, holds the committed prefix by the induction
  hypothesis at `ta`. It appended `A` after it, so the electing log, which holds `A` at the same position, holds
  the prefix by log matching.

The read side's `ack_ok` gains the same case. The parent and child case is the existing adjacent case.

**Order of work.**
1. The point type and the generalized `ConfIndexOk`, with the cut rule's reversion (a cut above the commit
   only removes an eager point, back to its chain parent).
2. The election and commit records and the certificates.
3. `conf_child_terms` and the sibling lemma.
4. Commit transfer and reads.
5. The resource-limit splits.

#### 4b. The eager proof, re-planned after the revision (2026-10-09)

The at-commit proof (A9) is kept as is: in that mode every record means what it meant for raft-rs. The eager mode
gets its own commit-transfer argument; the records become mode-conditional.

**Step 1, done (commit `1fd1e358`).** `ConfIndexOk` is per server, `conf_srv_ok(cfg0, eager, s)`: the active entry
is a configuration entry (or 0) of the log; eager ⇒ it is the log's last configuration entry; at commit ⇒ it is
at or below the commit index; the configuration is the fold of the log up to it; a leader has loaded one.
`ConfigsInUniverse` now follows from it.

**What eager mode gives.** With the active entry always the last one, ConfCommitted says every configuration entry
of a log but the last is committed. So a decision (an election, or a commit step) is made under the last
configuration entry `k` of the deciding log `L`, whose parent `conf_parent(L, k)` is committed. And the first
commit step that passes a configuration entry `j` in a term is made under `j` itself (any later configuration
entry in the leader's log would make `j` already committed). So an eager certificate of `j` has
`conf_index == j`, a quorum of `chain(j)`.

**New history.**
- `term_commit_log[t]`: the leader's log at its latest commit step (beside `term_commit_*`). The commit's
  configuration entry may lie beyond the commit index, and even beyond the published prefix. It may also be cut
  later by a resume. So the record keeps the log it was read from.
- `term_barrier[t]`, `term_barrier_log[t]`: the leader's first commit of an own-term entry (the barrier), written
  when `term_commit[t]` first becomes positive. Its quorum is a quorum of the election configuration
  `term_config[t]`: before the barrier every own configuration entry refines its parent (the guard's other
  disjunct is false), so the leader's configuration refines the one it was elected under.
- Entry legality (an invariant, not a variable): every own-term configuration entry `j` of a term log, or of the
  leader's log, refines its parent or comes after the term's barrier (`term_barrier[τ].commit < j`). A log that
  agrees with a term log up to `j` inherits it.

**A commit event** `(t, n, q, L)`: `L` agrees with `term_log[t]` up to `n`, whose last entry is of term `t`; `q` is
a quorum of `fold(L, last_conf_index(L))` that replicated `n`; every configuration entry of `L` but the last is
committed (recorded by a term at or below `t`, and `L` agrees with `commit_log` there); entries of `L` have
ascending terms. Three kinds are used: the latest commit record (`term_commit_log`), a barrier, and a certificate
(`L = term_log[ts].take(commit)`).

**Commit transfer (eager).** By induction on the electing term `u > t`. Let `A` be the last configuration entry
`kA` of the election log `E` of `u` (term `τA`), with parent `a` (committed, `E` agrees with `commit_log` up to
it, committed by a term below `u`).
1. `E` agrees with `term_log[t]` up to `n`: done.
2. `τA > t`: the induction at `τA < u` puts `term_log[t]`'s prefix into `term_log[τA]`, below `kA` (it ends with a
   term-`t` entry, `A` is a term-`τA` entry beyond `τA`'s election log). So `E` carries it: done.
3. `A` is in `L` (`E` agrees with `L` up to `kA`, `kA < n`): the commit's entry `B` is `A`, or a child of `A`
   (quorums meet: the voter argument), or lies past a committed configuration entry `C` that is a child of `A`.
   `C`'s certificate (term at or below `t`) is a quorum of `chain(C)`, which meets `A`'s, so `E` would hold `C`
   past its last configuration entry: impossible.
4. `A` is not in `L`, and `a` is not in `L`: `a` was committed by a term below `u`, so `term_log[t]` agrees with
   `commit_log` up to `min(n, a)` (the A9 overlap lemma). `n >= a` would put `a` into `L`, so `n < a` and `E`
   carries the prefix.
5. `A` is not in `L`, and `a` is: `B` is `a` (meet), or a child of `a`, or lies past a committed child `C` of `a`
   (certificate). The child in question (`B`, or `C`'s certificate) is a **sibling** `D` of `A`.

**Sibling lemma.** `A` (election of `u`) and `D` (a commit event of term `td < u`, entry term `τD`), distinct
children of the same committed `a`. Then `E` carries `term_log[td]`'s prefix up to the event's `n`, or there is a
contradiction:
- `τA == τD`: two children of one parent in one term log (term logs only grow, so the later one's parent is the
  earlier one), or `E` agrees with that term log past `n`.
- `τA < τD`: if `D` refines `a`, the quorums meet. Otherwise `τD`'s barrier comes before `D`. `a` is then `τD`'s
  election configuration (`a`'s entry is older than `A`), so the barrier's quorum is a quorum of `a` and meets
  `A`'s. By the voter argument `E` holds the barrier entry, and `A` below it (ascending terms). So `τD`'s log held
  `A` before `D`, and `D`'s parent is not `a`.
- `τD < τA`: if `td < τA`, the induction at `τA` and step 2's argument. If `A` refines `a`, the quorums meet.
  Otherwise `τA`'s barrier precedes `A`, with a quorum of `a`. If `td > τA`, the induction at `td` puts the
  barrier into `term_log[td]`, and `D` below it, into `τA`'s log before `A`: `A`'s parent is not `a`. If
  `td == τA`, `D` is in `τA`'s log before `A` directly.

Only the induction at terms below `u` is used, so the lemmas are one mutual recursion on `(u, rank)`.

**Order of work (replaces 4a's list from step 2 on).**
2. Records: the history variables above, the eager clauses of `term_config_rec`, `term_commit_config_rec`,
   `cert_ok`, entry legality, the barrier's quorum fact; their induction.
3. The eager transfer and the sibling lemma (`commit_transfer_eager.rs`); callers dispatch on the mode.
4. Reads (`ack_ok`'s certificate case), then the composition's history (`ghost_log_compose`).
5. Resource-limit splits; pinned and rolling.

#### 4c. As built at O8-2 (2026-10-09)

The plan of §4b held; what was added on the way:
- **Election safety.** A candidate at a recorded term, against the recorded election, is the same kind of argument
  between two elections (`election_eager.rs`): one entry in the other's log (the same configuration, a parent and
  a child, or a committed child between them that the older log would then hold), two siblings (the newer refines
  the parent, or its barrier, made under the parent, meets the older one's voters), or a committed sibling of one
  (the sibling lemma, over a candidate). The sibling lemmas therefore take an *election witness*: the recorded
  election or a candidate (whose voters may have voted after the term's election, so its voter argument needs the
  transfer at the term itself).
- **Reads.** A blocked read never collects a quorum (`read_eager.rs`). The blocker committed past its election log
  (`read_blocked` now records `0 < snap <= term_commit[b]`), so its configuration is a chain point within the
  snapshot. The leader's configuration is its log's last configuration entry. The cases are the transfer's; the
  quorums that `ack_ok` excludes gain, in eager mode, the barrier of every committed configuration entry within the
  snapshot that does not refine its parent, at a term above the leader's. A barrier is written once, and such an
  entry was proposed after its barrier and committed before the read was queued, so these quorums are fixed when
  the read is queued.
- **Certificates.** An eager certificate is made under the entry itself (the leader's commit index is below the
  entry, so any later configuration entry in its log would make it committed already), and names a term that has a
  barrier.
- **History.** `term_commit_log`, `term_barrier`, `term_barrier_log`. A barrier is written at the first own commit of
  a term that has none, so the records only grow (`records_grow`).
- **Spec adjustments.** `conf_after_cut` leaves the configuration alone when nothing is cut (a leader's refusal leaves
  its state alone). The composite follower append (`raft_composite.rs`) activates an eager entry like the atomic one.

Files: `commit_transfer_eager.rs` (the transfer and the sibling lemmas), `election_eager.rs`, `read_eager.rs`,
`eager_records.rs`, `eager_induction.rs` (the records' induction, `EagerOk`); the at-commit lemmas carry
`!conf_eager_of(ds)` and the callers dispatch on the discipline.

#### 4d. Revised at O8-3: a `SetConfig` entry applies unchecked (2026-10-09)

Until O8-3, `change_applies` included `change_legal`, so a `SetConfig` entry whose quorums did not meet its
parent's left the configuration alone wherever it was folded or activated. The port coupling cannot match that:
openraft's follower installs every membership entry it appends (`FollowingHandler::append_membership`), and a
single node cannot tell whether a received entry meets its parent. Legality is a property of how the entry was
proposed, not of the receiving node.

So the spec now separates the two:
- **`change_applies(SetConfig) = true`.** A whole configuration is installed as it is, at every fold, activation and
  cut. The other changes keep raft-rs's `Changer` checks.
- **Legality stays in the proposal guard** (`LProposeConfChange` still requires `change_legal`), and is carried by
  the logs as a new invariant, `LegalOk` (`membership_invariants.rs`, both disciplines):
  - every own configuration entry of a term log is legal against its parent (`entry_legal`: `change_legal` on
    the fold at `conf_parent`);
  - so is every own entry of a leader's log;
  - so is every configuration entry of `commit_log` (`CommitLogLegal`, also a conjunct of `transfer_inv`).

  The induction is `legal_induction.rs`. The proposal case uses `confs_applied`: the active entry is then the
  last configuration entry of the leader's log, hence the new entry's parent. The other cases copy the entry
  with its prefix, and legality reads only the first `j` entries.
- **The eager discipline's `entry_ok` gains `entry_legal`.** Every place that recorded or transported an
  `entry_ok` already agreed on the fold at the entry and at its parent, so the legality comes along unchanged.
- **The chain steps (`lemma_chain_step`, `lemma_parent_step`) take the legality as a precondition**:
  `CommitLogLegal` for the at-commit chain, and `entry_legal` from `entry_ok` for the eager parents.

No theorem's statement changed. The guard is not weakened: a step that was legal before is legal now, and an
illegal entry can no longer exist in any log, so nothing is ever folded through one. Cost: one new file, three
opaque predicates, and two splits for the resource limit (`lemma_legal_stepping_leader` into the proposal and
keep cases; `lemma_accepted_install_moved` into the kept and replaced cases), none raised.

#### 4e. Revised at O8-3: the knowledge rule binds the at-commit discipline only (2026-10-09)

S6' kept one clause of raft-rs's commit rule for configuration entries: an append carrying one carries the
leader's commit index itself, and the follower commits at least to the entry. K13 kept the same knowledge across a
restart. Both serve `ConfCommitted`: whoever holds two configuration entries has *locally* committed the earlier
one, which the at-commit discipline needs because it applies a configuration from the commit index.

openraft cannot meet either clause. A replication stream pairs entries with the commit it last saw on a separate
watch channel, which may lag; the follower commits in a separate step after the append; and a restart takes the
last two membership entries of the log whatever the saved commit is. So an openraft follower routinely holds a
membership entry whose parent it has not committed locally.

The eager discipline does not need the local fact: it never applies a configuration from the commit index. What
its proof reads is the cluster's fact, that the parent was committed by some term (`conf_committed_by`, from the
records). So:
- **`LSendAppendEntries`**, **`LFollowerAppendEntries`** (`commit_reach` takes the discipline) and **`LRestart`**
  (K13) keep the clause only when `!c.conf_eager`. This is a widening: every at-commit instance is unchanged, and
  an eager step loses a constraint.
- **`ConfCommitted`** and **`AppendConfCommitted`** hold at commit only. Their inductions return at once in the
  eager discipline; `ConfLag` is proved there directly (the active entry is the last one of the log).
- **`EagerCommitted`** (new, opaque, a conjunct of `EagerOk`) states the cluster's version: every configuration
  entry but the last of a term log, and of a leader's log, was committed by a term at or below that term. A
  proposal keeps it because the guard asks that the active entry be committed. A follower's log inherits it from
  the term logs (`lemma_lfl_conf_committed`, over `log_from_leaders`). The four places that read the local fact in
  eager mode now read this one: the election record, the candidate's and the leader's facts, and the certificate
  lemma.
- **S10's leader clause** (a leader learns no configuration entry, `LLearnCommit`) also binds the at-commit
  discipline only: a learned position is no commit step of the leader's (`leader_committed` excludes it), so no
  record or certificate is written, and an eager leader never applies a configuration from its commit index. The
  proof needed no change. openraft needs the widening: a new leader whose log holds an earlier term's membership
  entry above its commit learns the cluster commit past it.
- **The campaign guard** (`timeout_ok`: the node is a voter of its active configuration) also binds the at-commit
  discipline only. openraft lets a voter of its committed membership campaign too
  (`MembershipState::is_voter_in_effective_or_committed`, at `handle_tick_election`). The candidate still needs a
  quorum of its active configuration, so no theorem reads the guard; the proof needed two isolations.
- **Certificates.** A commit step certifies, in its term's record, only the configuration entries at or above its
  own active one (`add_term_conf_certs`). At commit this is every entry in range, since the active entry is
  committed. In the eager discipline it is the last one only. An earlier entry the step passes was already
  committed by an earlier term, which certified it (`lemma_eager_old_certified`).

#### 4f. Revised at O8-3d: the known-committed configuration entry (2026-10-10)

The proposal guard asked that the parent, the active configuration entry, be committed *locally*:
`conf_index <= commit_index`. openraft's `change_membership` checks something else (`MembershipState::ensure_committed`):
that the effective membership is the committed one, where "committed" is openraft's own membership state machine,
inferred by the leader discipline rather than read off the commit index. `MembershipState::append` marks the
previous membership entry committed when a later one arrives (a leader proposes a change only after the previous
one is committed); `MembershipState::commit` marks the effective one committed when the committed log id reaches
it; a truncation that cuts the effective entry makes the committed one effective again. So a follower that took
two membership entries in one batch with a lagging commit, was cut back at a conflict and then became leader can
propose a child whose parent lies above its local commit index. The parent is committed in the cluster (the leader
that appended its successor had committed it), so the proposal is safe, but the local guard is false in that run
and no boundary row could claim it (the user chose the spec state over a narrower port row, 2026-10-10).

`LState` gains **`conf_committed`**: the index of the configuration entry the node knows committed by the leader
discipline, 0 for the initialization entry. It mirrors openraft's committed membership and is set exactly where
openraft sets it:
- **`LProposeConfChange`** (eager): the guard becomes `conf_index <= commit_index || conf_committed == conf_index`;
  the step sets `conf_committed := conf_index` (the parent is known committed).
- **`LFollowerAppendEntries`**: a placed configuration entry makes the kept prefix's active entry the known-committed
  one (`ae_conf_committed_after`: `conf_after_cut(..).2`); otherwise the cut rule (`conf_committed_after_cut`:
  kept when the entry survives or nothing is cut, else 0). The commit index reaching the active entry may then make
  that one known committed (`conf_committed_step_ok`: `conf_committed == base`, or
  `commit_index >= conf_index && conf_committed == conf_index`). The same raise clause is in
  **`LFollowerHeartbeat`**, **`LLearnCommit`** and **`LAdvanceCommitIndex`** (openraft's `commit`, called whenever
  the local committed id moves).
- **`LRejectAppendEntries`**: the cut rule.
- **`LInstallSnapshot`**: (iii) the content's last configuration entry, both active and known committed; (ii) the
  known-committed entry stays or becomes the content's last configuration entry (openraft installs the snapshot's
  membership as the committed one when its log id is greater); (i) unchanged.
- **`LRestart`**: the second-to-last configuration entry of the durable log, at either role (openraft's
  `get_membership` rebuilds the membership from the last two membership entries).
- Every other action keeps it. In the at-commit discipline it stays 0 (every rule is guarded by `conf_eager`).

**The invariant.** `ConfCommittedOk` (a conjunct of `EagerOk`): for every server, `0 <= conf_committed <= conf_index`,
and a positive `conf_committed` is a configuration entry of its log that was committed by a term at or below the
server's (`committed_in`). The proof (`conf_committed_induction.rs`, 15 items, no limit raised): the one case split
over `kind_holds` is `lemma_cc_change_facts`; a kept entry carries by prefix (`lemma_cc_carry`); a raise reads the
commit index (`ServerCommitPrefix` after the step, `lemma_cc_raise`); a proposal reads the guard; a follower's placed
entry reads the leader's term log, which holds the kept prefix and the placed entry, so the previous active entry is
committed by `EagerCommitted` (`lemma_cc_placed`); a snapshot reads `SnapshotPrefixOk` and the new commit
(`lemma_cc_install`); a restart reads the log that held both entries (`lemma_cc_restart`). The proposal's
`EagerCommitted` case (`lemma_eager_committed_propose`) no longer goes through "the active entry is within the
commit index": it reads the guard's two disjuncts. `lemma_eager_ok_inductive` now takes `LogInvariants(ds)`,
`ServerCommitPrefix(ds_)` and `ConfIndexOk(ds_)`, all available at its call in the bundle.

The composite actions of `raft_composite.rs` keep the entry, except the append, which takes the follower's rule.

#### 5. The two implementations as instances

- **raft-rs (O9).** Every entry `eager = false`. `LActivateConf` is then exactly `LApplyConfChange`, the
  proposal guard is the current one, and truncation never reverts the configuration. The mapping is the
  identity on states plus `eager = false`.
- **openraft (O8-3).** Every membership entry `eager = true`. Its `SetConfig` is the view of
  `Membership.configs`: `[A]` ↦ `{A, ∅}` and `[old, new]` ↦ `{new, old}` (`bridge_to` returns `[last, goal]`).
  - `append_membership` takes the barrier (`ensure_leader_log_committed`), which is the guard's second
    disjunct.
  - `change_membership` from a uniform parent enters joint (or changes learners only), which is the first
    disjunct.
  - `change_membership` from a committed joint parent proposes `[C2]` or `[C1]` with neither: the guard fails,
    and the coupling records a finding row there. That is F-O4 (`../openraft/findings.md`), which this design
    is built to surface, not to absorb.

## 2. Verification status

| Date | Change | Items | Errors | Time |
|---|---|---|---|---|
| 2026-10-05 | copy, unchanged | 441 | 0 | 1 min 38 s |
| 2026-10-05 | S2 | 442 | 0 | 1 min 46 s |
| 2026-10-05 | S3 | 445 | 0 | 1 min 56 s |
| 2026-10-05 | S4 | 447 | 0 | 1 min 47 s |
| 2026-10-05 | S5 | 447 | 0 | 2 min 3 s |
| 2026-10-05 | S6 | 455 | 0 | 1 min 48 s (rolling 0.2026.09.27: 2 min 11 s) |
| 2026-10-05 | S7 | 456 | 0 | 1 min 55 s (rolling 0.2026.09.27: 1 min 52 s; one take-indexing fact split out of the install core for its limit) |
| 2026-10-05 | S8-1 | 475 | 0 | 1 min 43 s (rolling 0.2026.09.27: 1 min 47 s) |
| 2026-10-05 | S8-2, the published prefix (commit `7611fabd`) | 514 | 0 | pinned and rolling clean; the rolling release needed two splits (the response dispatcher, the candidate-votes stepping case) |
| 2026-10-05 | S8-2, `LRestart` | 530 | 0 | 1 min 52 s (rolling 0.2026.09.27: 1 min 57 s; the install and stale replies' durability, the stepping leader's term log and the stepping server's old responses each split into case lemmas for the rolling release's limit) |
| 2026-10-07 | S6' | 530 | 0 | pinned and rolling clean; two untouched lemmas crossed the resource limit as the step context grew (`lemma_install_log_prefix` on pinned, `lemma_term_commit_config_rec_new` on the rolling release) and are isolated with `spinoff_prover`, not raised |
| 2026-10-07 | S3' | 530 | 0 | pinned and rolling clean; `lemma_read_leader_ahead` (pinned) and `lemma_accept_any` (rolling) isolated with `spinoff_prover` at the resource limit's edge, not raised |
| 2026-10-08 | S10 | 530 | 0 | pinned and rolling clean; `lemma_lotl_same_leader` isolated with `spinoff_prover` (resource limit), not raised |
| 2026-10-08 | S11 | 530 | 0 | pinned and rolling clean; `lemma_commit_log_ok_inductive` isolated with `spinoff_prover` (resource limit), not raised |
| 2026-10-09 | S9 (O8-1, O8-2: one discipline per cluster, eager records, transfer, election safety, reads) | 674 | 0 | pinned and rolling 0.2026.10.04 clean (0.2026.10.08 fails earlier, on the raft-rs port's shims); no trigger notes; two install lemmas isolated with `spinoff_prover`, the rest split |
| 2026-10-09 | S9 §4d (O8-3a: `SetConfig` applies unchecked, legality as the invariant `LegalOk`) | 693 | 0 | pinned and rolling 0.2026.10.04 clean (whole crate 4204); no trigger notes; three lemmas split for the limit (`lemma_legal_stepping_leader`, `lemma_accepted_install_moved`, `lemma_vouched_kept_by_install`), none raised |
| 2026-10-09 | S9 §4e (O8-3a': the knowledge rule and K13 at commit only, `EagerCommitted`) | 705 | 0 | pinned and rolling 0.2026.10.04 clean (whole crate 4217); no trigger notes; `lemma_term_records_extend_same_leader` and `lemma_rv_last_log_term_bound_new_packet` isolated with `spinoff_prover`, `lemma_scp_commit_by_vote` split into a step-free core; the new eager lemmas split by case, none raised |
| 2026-10-09 | S9 §4e, S10's leader clause at commit only | 706 | 0 | pinned and rolling 0.2026.10.04 clean (whole crate 4218); no trigger notes; `lemma_install_log_prefix`'s outcome split out, `lemma_term_records_extend_become_leader` and `lemma_agree_after_install_setup_core` isolated, none raised |
| 2026-10-09 | S9 §4e, the campaign guard at commit only | 707 | 0 | pinned and rolling 0.2026.10.04 clean (whole crate 4238); no trigger notes; two lemmas isolated, `lemma_leader_quiet_sends` split out of `lemma_term_records_extend_same_leader`, none raised |
| 2026-10-10 | S9 §4f (O8-3d: the known-committed configuration entry `conf_committed`, `ConfCommittedOk` in `EagerOk`, the proposal guard reads it) | 723 | 0 | pinned clean (whole crate 4287; rolling run in the O8-3d gate); the new induction in its own file, split by kind (`lemma_cc_change_facts` the one case split over `kind_holds`), none raised; `lemma_eager_ok_inductive` takes `LogInvariants(ds)`, `ServerCommitPrefix(ds_)`, `ConfIndexOk(ds_)` |
| 2026-10-10 | O9, the subsumption proof (§3; S6 revised: `LStepAside` keeps a follower's accepted prefix) | 723 + 126 | 0 | pinned clean (whole crate 4,422), no trigger notes; the two install lemmas `lemma_responses_agree_old_self_install` and `lemma_responses_agree_new_success_install` crossed the limit with the `if` inline in `LStepAside` and pass with it behind `accepted_after_step_aside`; the node and step lemmas of the proof are split per action, per message kind and per invariant, with minimal contexts (`case_pre`, `step_pre`); on the rolling release two lemmas that never read the rule (`lemma_lotl_same_leader`, the port's `lemma_acc_mem_app`) crossed the limit once it was a function of the role and pass with it hidden (`hide(accepted_after_step_aside)`); none raised |

## 3. The subsumption theorem: `raft-rs spec ⊑ RaftOR` (O9, 2026-10-10)

`src/protocol/RaftOR/subsumption/` (ten modules, about 2,700 lines, 126 items). The theorem is
`behavior::theorem_subsumption`: for a valid behavior `b` of the raft-rs spec (`protocol::Raft`,
`IsValidRaftBehavior`) that is **clean** (below), every prefix `b[0..k]` lifts to a valid RaftOR behavior `B`
whose last state is in the relation `sim(b[k], B.last())`. `theorem_subsumption_safety` adds that RaftOR's
safety invariant holds at that state. So every change S2–S11 is a widening at once: the raft-rs spec's
behaviors are, under the map, RaftOR's.

**The state map** (`map.rs`). raft-rs's types are separate from RaftOR's, so the map lifts each (`lift_role`,
`lift_entry`, `lift_change`, `lift_msg`, `lift_pkt`, `lift_reads`). `lift_state(s, aux)` keeps every raft-rs
field and takes RaftOR's four history variables from `aux`: `accepted`, `durable_len`, `sent_len`,
`conf_committed`. The constants are the same with `conf_eager = false` (raft-rs's at-commit discipline, S9).
The network is lifted packet by packet; the ghost records of a RaftOR state are rebuilt at each step by
`hist_step` (`ghost_log_compose.rs`: RaftOR's `ghost_step` equations solved for the post-state), as the
composition does.

**The history variables, chosen along the way** (`actions.rs`, `follower.rs`, `reads.rs`, `members.rs`, one
`aux_*` per action). `accepted` follows S6's rules on the raft-rs step (0 on a new term, the payload's end on
an accept, the log's end at a leader, kept by a follower stepping aside). `durable_len` is raised to the whole
log by an `LFlush` step inserted before the two raft-rs steps RaftOR counts only a durable log for: a campaign
(`LTimeout`, whose election log is the durable prefix) and a commit the leader vouches for itself in
(`LAdvanceCommitIndex`); raft-rs's log is durable with every change, which the flush expresses after the fact.
`sent_len` follows S8's rule on a send. `conf_committed` stays 0: under the at-commit discipline RaftOR records
no committed-configuration knowledge, and the lift makes none.

**The relation** (`sim.rs`). `sim(ds, DS)`: the same cluster, every node lifted
(`lifted(S, s) := S == lift_state(s, aux_of(S))`) under `node_inv` (a non-negative commit index, the durable
prefix within the log, `conf_committed == 0`, a candidate has accepted nothing, a leader its whole log), the
same constants, the lifted network, and four bounds that carry raft-rs's dropped sender rule
(`heartbeat_commit_ok`, S6): every match a leader records (`match_inv`), every success reply in flight
(`ack_inv`) and every heartbeat's commit in flight (`hb_inv`) lies within its follower's **claim**
(`max(accepted, commit_index)`) while the follower stays at that term as a follower; a reply's term is at most
its sender's (`resp_term_inv`). These are what make RaftOR's follower commit rule (a range up to the accepted
prefix) admit raft-rs's value (`min(lc, log end)` with `lc` bounded at the sender).

**The step** (`node.rs`, `step.rs`). `lemma_lift_action`: one raft-rs step of a node is, after the optional
flush, one RaftOR action with the lifted messages, and `node_step_ok` records what the step did to the lift
(the term does not fall, a follower at the same term stays one with its claim not dropping, a leader's match
table is kept or set from a reply in the network, a reply's bounds, a heartbeat's commit within the leader's
recorded match). `lemma_lift_step`: one distributed step lifts to one or two RaftOR steps (`lifts_to`) that keep
`sim`, each of the four bounds by its own lemma (`lemma_match_step`, `lemma_ack_step`, `lemma_hb_step`,
`lemma_resp_term_step`) from `node_step_ok` and the bounds before the step. The dispatch is split per action
and per message kind, each case lemma with the minimal context `case_pre` (the lift, the node invariant, and
raft-rs's `CommitIndexBounded`, `ConfIndexOk` and `ReadsWellFormed` at the node), and the whole-invariant
contexts (`RaftSafetyInvariant`, `sim`) enter only the three dispatchers, which `hide` them where they are only
passed on; nothing was raised above the resource limit.

**The one hypothesis: T1** (`step.rs` `clean_step`, `behavior.rs` `clean_behavior`). No step of the raft-rs
behavior addresses a message to its own node (`RaftActionProducesT(.., target = Some(i))` at node `i` is
false). The raft-rs spec's `LSendAppendEntries` admits `follower == my_id` (its `LSendSnapshot` does not), and
RaftOR's packet invariants exclude the self-addressed append (S8-1's T1 tightening). From `clean_step`,
`clean` (no append, reply or snapshot in flight from a node to itself) follows at every state
(`lemma_clean_post`): a send goes to its target, a reply to the sender of an append or snapshot, which by
`clean` is another node. raft-rs's implementation never sends to itself (`bcast_append` skips `self.id`);
raft-rs's own composition theorem does not state it, so O9 states it as the hypothesis on the behavior.

**What O9 found.** One change was not a widening: `LStepAside` reset a follower's `accepted` (S6, revised
above). Everything else was admitted as recorded in §1's "raft-rs spec step still admitted" columns, with the
mappings S2 (`current_term + 1` is a higher term), S3/S3' (a refusal with no cut, no echo), S4 (the lower end
of the reply's range), S5 (the install reply at the commit index or the snapshot's position), S7 (raft-rs's
read index is the commit index, one acknowledgement at a time), S8 (durable = whole log after the flush; raft-rs
has no restart step), S9 (`conf_eager = false`; raft-rs's `LApplyConfChange` is RaftOR's), S10/S11 (the
same actions).

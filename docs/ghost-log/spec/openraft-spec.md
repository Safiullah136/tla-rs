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


### S7 — reads: an uncommitted current-term read index, local answers, prefix acks (planned)

### S8 — persistence, restart and leader restore (planned)

## 2. Verification status

| Date | Change | Items | Errors | Time |
|---|---|---|---|---|
| 2026-10-05 | copy, unchanged | 441 | 0 | 1 min 38 s |
| 2026-10-05 | S2 | 442 | 0 | 1 min 46 s |
| 2026-10-05 | S3 | 445 | 0 | 1 min 56 s |
| 2026-10-05 | S4 | 447 | 0 | 1 min 47 s |
| 2026-10-05 | S5 | 447 | 0 | 2 min 3 s |
| 2026-10-05 | S6 | 455 | 0 | 1 min 48 s (rolling 0.2026.09.27: 2 min 11 s) |

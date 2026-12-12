# The atomic Raft spec: comparison with raft.tla, hardening history, and safety-proof architecture

> Merged on 2026-09-22 from two files that have since been deleted (the comparison record and the
> round-3 hardening record; see git history). Subject: `src/protocol/Raft/raft.rs` (the refinement
> target: `LInit` + 17 atomic actions + helpers; the stage-1 composite layer lives in
> `raft_composite.rs`), `raft_refinement.rs::LNextAtomic` (17 branches at the merge; 24 since
> 2026-09-25, after A7–A9 and the four spec simplifications, see the end of §1), and the safety proof in
> `refinement_proof/`. Anchors: Ongaro's raft.tla (the `original.tla` pinned in the corpus) and §5 of
> the Raft paper. From round 2 of A0 onward, the anchor is what raft-rs actually does (the closure
> lens: "can raft-rs's log close, segment by segment, to the spec?"; the log absorbs differences in
> shape, not books that fail to balance).

## 1. Action-by-action comparison (as of 2026-09-08)

| raft.tla | Ours | Difference |
|---|---|---|
| Timeout | `LTimeout` | raft.tla casts the self-vote through a message; we put the node straight into `votes_granted` (as raft-rs does) |
| RequestVote / HandleRequestVoteRequest | sent by `LTimeout`; `LGrantVote` / `LRejectVote` | Granting matches. Our rejection has no guard (any request may be rejected; B1: raft-rs rejects when it already knows a leader for the current term, a reason raft.tla does not have; rejecting is always safe). The commit position that raft-rs attaches to vote requests / rejections is a separate message in the spec, `CommitInfo` (H3, `LShareCommit` / `LLearnCommit`) |
| HandleRequestVoteResponse | `LReceiveVoteGranted` | raft.tla also tracks `votesResponded`; we do not |
| BecomeLeader | `LBecomeLeader` | raft.tla initializes nextIndex = Len+1 and matchIndex = 0; we set empty maps (in A3, next_index is an unmarked shadow field) |
| ClientRequest | `LClientRequest` | Same; the empty entry raft-rs appends on election also closes here (value_view reads the empty payload) |
| AppendEntries (send) | `LSendAppendEntries` | raft.tla also sends at most one entry per message. For the commit upper bound, raft.tla uses min(commit, lastEntry); we use the leader's commit plus the acked bound on heartbeats (`heartbeat_commit_ok`), and the follower then caps it at the end of the payload, with the same effect. The message may also carry the context of one pending read (`read_ctx`, A8; raft.tla has no ReadIndex) |
| HandleAppendEntriesRequest | `LRejectAppendEntries` / `LFollowerAppendEntries` / `LFollowerHeartbeat` | On a conflict raft.tla truncates one entry per step; we truncate to prev and append in a single step (`ae_log_after`, as raft-rs does; truncation happens only above the commit: `truncate_ok`). In raft.tla a candidate that receives a same-term AE first reverts to follower in a separate step; we fold that into the action |
| HandleAppendEntriesResponse | `LHandleAppendResponse` / `LHandleAppendReject` | The success path matches (and counts only in the leader's current term, H8). On failure raft.tla uses max(next−1, 1), while we allow any target in [1, len+1] (raft-rs's hint), a superset |
| AdvanceCommitIndex | `LAdvanceCommitIndex` | Same, including the quorum-replication guard and committing only current-term entries |
| UpdateTerm | `LStepDown` | Same; each handler also folds in its own copy, `step_down_if_needed` |
| DropStaleResponse / DuplicateMessage / DropMessage | No corresponding action | The network is a grow-only set, so duplicate delivery and message loss are implicit in the model; the effect is equivalent |
| **Restart** | **`LStepAside`** (A11, 2026-09-28) | raft-rs's restart keeps the term, the vote, the log, the commit index and the applied configuration and forgets the role, the votes, the progress and the reads: the spec's guard-free step-aside. We keep the commit index where raft.tla resets it (stronger, and safe). The persistence boundary is not spec state: it lives in the port's certificates (`../raftrs/coupling.md` B45–B47, `../raftrs/composition.md` §6) |

Actions we have that raft.tla lacks (all of them raft-rs behavior, all covered by the safety proof):
`LShareCommit` / `LLearnCommit` (maybe_commit_by_vote; called `LCommitByVote` before 2026-09-24),
`LFollowerStaleAppend` (the `m.index < committed` shortcut), `LLoseElection` (stepping down within the
same term after a majority of rejections), and the hint-based backoff in `LHandleAppendReject`.

**How gated-out features relate to the spec** (the basis for A7–A10): the spec is an abstract state
machine (terms, roles, votes, logs, commit positions, match/next), not a catalog of mechanisms.
Refinement only requires that the abstract state change caused by each step of the code fall within
some allowed transition. Priority (it only adds rejections, whose guard is already true), group commit
(a more conservative commit position still satisfies the guard), proposal forwarding (on the leader
side it is just ClientRequest) and batching (k instances of the same action) all land in existing
transitions and need no new actions. check_quorum's same-term step-down, ReadIndex, membership change
and snapshots are the ones genuinely outside the spec, and they need new actions.

**Correction on pre-vote (A7, 2026-09-22)**: the pre-vote round changes no state itself, but it is
**not** a pure stutter, for two reasons, both of which come down to "the message must be visible to the
model": (1) a higher-term node's rejection of a PreVote carries that node's term, and the pre-candidate
really does step down on receiving it, while in the distributed model LStepDown is bound to a received
packet (`causal`), so without a packet there is no such step; (2) raft-rs's `maybe_commit_by_vote` also
consumes the commit position carried by PreVote / PreVoteResponse (the tikv extension from H3 applies
to pre-vote), and LCommitByVote needs the commit invariant on the packet. Encoding PreVote as a
RequestVote with term 0 or a negative term runs into RequestVote's packet invariants
(`RequestVoteSenderState` and others), so in the end we followed etcd's own TLA+ and added two message
types, `PreVote` / `PreVoteResponse` (one-to-one with raft-rs's MsgRequestPreVote / Resp), and three
actions that change no state: `LPreVote` (a Follower broadcasts `PreVote{term+1, …, commit}`),
`LGrantPreVote` (replies `{term: requested term, granted}`; it is never counted as a vote, since it is
not a VoteResponse) and `LRejectPreVote` (replies `{term: current term, rejected, commit or 0/0}`). In
the distributed model a PreVote packet can trigger StepDown (the model allows it; raft-rs does not do
it) / Grant / Reject / CommitByVote, and a PreVoteResponse packet can trigger StepDown / CommitByVote.
Safety proof: none of the three actions changes state, they only add one kind of packet, and
`VoteCommitInfoOk` covers the new packets. LNextAtomic 17 → 20 branches.

Hooking up the port side then forced one spec change and one deliberate non-change (A7-2, same day):
(a) `LRejectAppendEntries` gains a fourth guard, `prev == 0 ∧ !has_entry`. An empty AE with prev 0
changes nothing, so the follower may answer it with a rejection at 0. Under `pre_vote` /
`check_quorum`, raft-rs's response to a lower-term leader and its accepting reply to such an empty AE
have the same wire shape (not a rejection, index 0), and the view reads both uniformly as a rejection
at 0. (b) `vote_term <= current_term` in `LCommitByVote` is **kept**. raft-rs also does commit-by-vote
for a higher-term PreVote, but relaxing the guard would mean changing the commit witness in the safety
proof (the "committed by some term ≤ the current term" in `ServerCommitPrefix`), and that witness is
exactly the argument behind the H4 shortcut (prev < commit ⟹ reply match = commit): a commit inherited
across terms does not hold for the log of a leader from an intervening term. Per B26 this path is kept
outside the port boundary and recorded as a finding.

**Simplifying pre-vote (spec simplification item 1, 2026-09-24)**: the pre-vote-specific machinery
above is retired. The spec now has just one general mechanism, unrelated to pre-vote: the message
`CommitInfo { term, commit, commit_term }` (the sender's current term, a committed position it vouches
for, and the term of that log entry; 0/0 means "none"), the action `LShareCommit(commit, commit_term)`
(any node, at any time, no state change, one broadcast packet; the position must not exceed the
sender's own commit and the term must match) and the action `LLearnCommit(info_term, commit,
commit_term)` (a non-leader whose local entry has the matching term advances its commit to that
position; it replaces `LCommitByVote`, with the guard kept as is). The two messages `PreVote` /
`PreVoteResponse` and the three actions `LPreVote` / `LGrantPreVote` / `LRejectPreVote` are deleted, as
are the `commit` / `commit_term` fields of `RequestVote` / `VoteResponse` (back to raft.tla's shape).
On the port side: a pre-vote request ↦ `CommitInfo{term − 1, …}`, a pre-vote rejection ↦
`CommitInfo{term, …}`, a pre-vote grant ↦ not modeled (a zero-component message), and a vote request /
reply ↦ the original message plus one `CommitInfo` (one-to-many, the same device by which one batched
append message reads as several components). `ReadIndexResp` still triggers `LLearnCommit` directly (it
carries the leader's commit position itself; the leader sends several replies in a row within one
segment, so there is no room for a second component). Safety proof: `VoteCommitInfoOk` becomes
`CommitInfoOk` (every `CommitInfo` and every read reply in the network is true), and the pre-vote
branches of the proof are deleted. This time `info_term <= current_term` in `LLearnCommit` (B26) was
**not** removed. Removing it would require relaxing `ServerCommitPrefix` / `ResponsesAgree` /
`VotesAgree`, and a commit that a follower learns from a higher term would let the H4 shortcut send
false replication acknowledgments to a stale leader; ruling that out needs an induction along the order
of elections rather than the size of terms, and A9's `TermConfigOk` (the election point was committed
by an earlier term) would be affected as well. The ledger is in roadmap.md. Net change: 4 actions, 2
message types and 2 sets of fields deleted; 2 actions and 1 message type added. B26 narrows to "the
pre-vote request's term is at least 2 above this node's"; B24 stays, recast as the premise of a view
convention (the grant reply carries no commit position). LNextAtomic 28 → 26 branches. Ledger note:
A9-1's three membership-change actions (`LLoadConfig` / `LProposeConfChange` / `LApplyConfChange`,
2026-09-23) had taken the count from 25 to 28, and the branch counts written earlier had left them out;
the counts along this section were re-taken from git on 2026-09-27 (`|||` branches of `LNextAtomic` at
each commit): 18 at the 2026-09-08 split, 17 once `LSendAppendEntriesAdvance` was retired the same day,
20 after A7-2, 21 after A7-4, 25 after A8, 28 after A9-1, then 26 / 27 / 26 / 24 through the four
simplifications.

**A7-4 adds one more action, `LAbdicate`**: raft-rs's check_quorum makes a leader revert to follower
**within the same term** (when fewer than a majority of followers were active during one election
timeout). `LStepDown` requires a higher term and `LLoseElection` requires a Candidate, so neither fits,
and because this step changes modeled state (role, vote tally) it cannot be treated as a stutter.
`LAbdicate`: Leader ⟹ Follower, `votes_granted := ∅`, nothing else changes, no packet is sent (the same
shape as LLoseElection, differing only in the role it requires). Safety: the term's votes have already
been cast, so no second leader can be elected, and the invariants about leaders hold vacuously for a
node that has stepped down; the branch-by-branch argument for LNextAtomic in `invariants.rs` goes
through without changes. LNextAtomic 20 → 21 branches.

**Merge (spec simplification item 3, 2026-09-25)**: apart from the role they require (Candidate /
Leader), `LLoseElection` and `LAbdicate` have exactly the same shape, so they are combined into a
single guard-free `LStepAside`: any node may revert to Follower in its current term at any time,
clearing its vote tally and read queue while keeping the vote it has cast. When to step aside is
implementation policy, not safety content: the term's votes have already been cast, so stepping aside
cannot produce a second leader, and nothing committed is lost. On the proof side the arms for the two
kinds were already identical, so merging them went straight through. LNextAtomic 27 → 26 branches.

## 2. Deliberate modeling choices (controlled deviations from raft.tla)

| Choice | raft.tla | Ours | Rationale |
|---|---|---|---|
| AppendEntries payload | At most one entry (SubSeq up to min(Len, next)) | A single entry (has_entry: bool) | Same granularity as raft.tla; raft-rs's batching is brought in line by the configuration gate `max_size_per_msg = 0`, and A7 lifts that with BR1–BR3 |
| Log conflict handling | Truncate one entry per step | Truncate to prev and append in one step, only above commit_index (H2) | The granularity of raft-rs's `maybe_append`; once rebuilt on history variables, the safety proof no longer relies on append-only logs |
| Duplicate AE delivery | The "already done" branch | `ae_log_after` is idempotent (H1) | Equivalent |
| Follower commit update | `commitIndex' = m.mcommitIndex` (may decrease) | `ae_commit_after` / `heartbeat_commit_after`, never moves back | raft-rs's `commit_to` semantics; more conservative |
| Heartbeat | AppendEntries with empty entries | `LFollowerHeartbeat`: an empty AE with prev 0, whose commit is limited by the acked bound on the sending side | The view of raft-rs's MsgHeartbeat; the acked bound is needed for safety (otherwise a follower could commit an unverified tail) |
| match_index of a rejection | m_matchIndex = 0 | 0 | Same |
| Term update on rejection | A separate UpdateTerm action runs first | A separate `LStepDown` action + folded into the handlers | Both are valid atomic decompositions |
| Network model | Message bag (loss / duplication allowed) | The distributed model uses a grow-only set; the ghost-log layer counts sent_packets per segment | Equivalent; raft-rs's sends are coupled where messages are pushed onto msgs |
| Which layer holds the guards | — | Guards are attached to **the disjunct branches of LNextAtomic**, not placed inside the effect predicate bodies | The ensures clauses of the transpiler-generated code (`raft_gen.rs`) reference the effect predicates directly, and generated code must not be hand-edited; attaching the guards at the refinement-target layer leaves both the generated code and refinement_proof untouched |
| Membership change / snapshots / ReadIndex / Restart | Extended versions have the first three; the main spec has Restart | Not modeled (configuration gate; for Restart see §6) | Staged extensions (A8–A10); PreVote was modeled in A7-2 (§1) |

## 3. Hardening history (A0, three rounds, 2026-09-06 → 09-08)

Every round used the same criterion: on raft-rs paths inside the gate, every write to a marked field
and every push onto `msgs` must be attributed to an action, and anything unattributed is a hard blocker.
Over the three rounds we added 9 actions and changed 4 message types, and the last round rebuilt the
safety proof.

**Round 1 (filling holes against raft.tla)**: the up-to-date check for RequestVote
(`candidate_log_ok`), prev-log consistency for AppendEntries (`prev_log_ok` + `append_pos_ok`), and
AppendEntriesResponse with success=FALSE (new action `LRejectAppendEntries`; the impl used to drop it
silently). During hardening the verifier taught us a real lesson: a path that has already closed
StepDown cannot be rolled back (rolling back a segment that has already been closed out breaks the
coupling).

**Round 2 (adding actions for raft-rs closure)**: `LRejectVote` (sending a vote rejection),
`LLoseElection` (stepping down within the same term after a majority of rejections; has_voted/voted_for
are kept, since otherwise double voting would be allowed), and the configuration-gate clauses
(`max_size_per_msg = 0`, `pre_vote = false`, `check_quorum = false`, later moved into
`../raftrs/port-audit.md` §3.3). In the same round the safety proof was re-targeted from the composite
`LNext` to `LNextAtomic` (only 5 lemmas of the 10.6k-line invariant proof changed), which exposed two
holes in the atomic layer, both since fixed: `LReceiveVoteGranted` did not check
`vote_term == current_term` (a direct hit on ElectionSafety), and `LHandleAppendResponse` did not bind
its parameters to the response fields, so a leader could record an arbitrary match_index (a direct hit
on MatchIndexImpliesLogAgreement). Both holes had been masked by the direction of the oracle. Two
actions that had been added separately for raft-rs optimizations (`LSendAppendEntriesAdvance`,
`LHandleAppendRejectTo`) had no path closing to them under A3's next_index shadow view (V3), and were
retired.

**Round 3 (truncation, replicating old-term entries, message bijection)**: reconciling the follower
append path effect by effect turned up H1–H8, and the spec moved from "no truncation, tail-only
appends, leaders replicate only current-term entries" to raft.tla's real log model.

| # | raft-rs behavior | Fix |
|---|---|---|
| H1 | `maybe_append`: if the entry already exists with the same term, reply success without changing the log | `ae_log_after` is idempotent |
| H2 | `maybe_append`: prev matches but the terms conflict → truncate the uncommitted tail, then append (fatal if `conflict ≤ committed`) | Truncation enters the spec: `s_.log = log.take(prev).push(entry)`, guard `prev ≥ commit_index` (`truncate_ok`); the safety proof has to be rebuilt under truncation |
| H3 | `maybe_commit_by_vote`: on a vote rejection, if locally `term(m.commit) == m.commit_term`, advance commit to `m.commit` | New action `LCommitByVote`; RequestVote / VoteResponse gain `commit, commit_term`; message invariant "points into the committed prefix". Since 2026-09-24 this is a separate message `CommitInfo` with `LShareCommit` / `LLearnCommit` (end of §1) |
| H4 | `handle_append_entries` shortcut: if `m.index < committed`, reply success immediately with match = committed | New action `LFollowerStaleAppend` |
| H5 | RequestVoteResponse does not carry the voter's last_log | The two fields are removed from the spec message |
| H6 | Spontaneous actions happen inside a message group (`bcast_append` after receiving a response, appending the empty entry after election) | `label_compatible`: spontaneous actions are compatible with any trigger (they change only the log layer) |
| H7 | A new leader replicates **old-term** entries to lagging followers | AppendEntries gains `entry_term`; the send guard is relaxed to any `log[prev]` |
| H8 | `step` drops an AppendResponse with `m.term < self.term` | Branch-level guard `rt == s.current_term` (with truncation, an old-term match is unsafe) |

The same round exposed two unsafe spots in the old spec (previously masked by the composite layer's
control flow and skipped with assume in the safety proof). First, the heartbeat's leader_commit had no
upper bound, so a follower could commit a tail of its own that had never been checked (now
`heartbeat_commit_ok`: `commit ≤ match_index[follower]`, i.e. raft-rs's `min(matched, committed)`).
Second, an entry-less AppendEntries at prev > 0 committed up to `min(commit, len)` (now the
branch-level guard `!has_entry ⟹ prev == 0`). The message types were changed to correspond one-to-one
with raft-rs's MsgRequestVote / MsgRequestVoteResponse / MsgAppend / MsgAppendResponse:

```
RequestVote    { term, candidate, last_log_index, last_log_term, commit, commit_term }
VoteResponse   { term, granted, voter, commit, commit_term }
AppendEntries  { term, leader, prev_index, prev_term, entry_term, value, has_entry, leader_commit }
AppendResponse { term, success, match_index, follower }
```

(Since 2026-09-24, `RequestVote` / `VoteResponse` no longer carry `commit` / `commit_term`; those two
fields became the separate message `CommitInfo { term, commit, commit_term }`. See the simplification
record at the end of §1.)

The split and cleanup done the same day: `raft.rs` keeps only the refinement target, and the composite
layer moved to `raft_composite.rs` (concatenated in by the transpiler's `--extra-input`); `LNextAtomic`
was brought down to 18 branches (the strict branches removed, `LFollowerHeartbeat` made its own
branch; 17 later the same day, when `LSendAppendEntriesAdvance` was retired); the general actions lost
their `Any` / `To` suffixes; the oracle (`raft_refinement.rs`) now
proves strict step ⇒ general step, and `oracle_domain` gained two domain restrictions. With B1 (removing
the guard from `LRejectVote`), the safety proof passed without a single change.

**A8 adds four actions and three message types (ReadIndex, Safe mode, 2026-09-23).** raft-rs's
ReadIndex (etcd's approach) works like this. When the leader receives a read request, it records its
current commit position (the read index) and sends the request's context to the followers on a
heartbeat; each follower's heartbeat reply carries the context back unchanged, and only once it has
collected echoes from a quorum does the leader hand the read index to the host (a local read goes into
`read_states`; a forwarded read is answered with `MsgReadIndexResp`). The host then waits for applied to
catch up with the read index before performing the read. **The property to prove (the strong tier)**:
every read index the leader hands out is no less than the length committed anywhere in the cluster
when the request arrived, i.e. "a read sees every write committed anywhere before the read request"
(the core of linearizable reads; "read only once applied has caught up with commit" is the host's
obligation, and the spec does not model applied).

The state gains two fields (`LState.pending_reads: Seq<LReadReq>`, each entry
`{ctx, read_index, has_origin, origin, acks}`, in request order; `served_ctxs: Set<int>`, the contexts
already answered in this term) and three message types: `ReadProbe{term, ctx}` (the context on a
heartbeat; `msg_view_at` reads a heartbeat carrying a context as two components),
`ReadAck{term, ctx, voter}` (the second component of a heartbeat reply) and
`ReadIndexResp{term, ctx, index, origin}`. On 2026-09-25 the first two were merged back into the
heartbeat, becoming the `read_ctx` field on `AppendEntries` / `AppendResponse` (see "Read probes ride
on heartbeats" later in this section); the table below shows things after that merge. Of A8's four
actions, two keep rows of their own (`LReadRequest`, `LReadRecvAck`); the other two (`LSendReadProbe`,
`LReadAck`) were folded into existing actions that gained a `read_ctx` parameter (`LSendAppendEntries`,
`LFollowerHeartbeat`); and `LReadAnswer` was added on 2026-09-25. The read actions are refinement targets
only (not transpiled; they live in `read_index.rs` because the transpiler's parser does not accept
quantifier attributes):

| Action | raft-rs | Guard / effect |
|---|---|---|
| `LReadRequest(ctx, has_origin, origin)` | `MsgReadIndex` in `step_leader` (a local or forwarded request, a message the model does not see; Tick group) | Leader, `log[commit-1].term == term` (`commit_to_current_term`), ctx neither pending nor already answered; push `{ctx, commit_index, origin, acks: {me}}` (before 2026-09-25, a single-node cluster answered immediately in this step; now every answer goes through `LReadAnswer`) |
| `LSendAppendEntries(…, read_ctx)` (formerly `LSendReadProbe(follower, ctx)`) | `bcast_heartbeat(_with_ctx)`: the heartbeat carries the context | A nonzero `read_ctx` must be a pending context; send `AppendEntries{…, read_ctx}` |
| `LFollowerHeartbeat(…, read_ctx)` (formerly `LReadAck(term, ctx)`) | `handle_heartbeat`: the reply carries the context back unchanged | The reply `AppendResponse{…, read_ctx}` carries back the heartbeat's `read_ctx` |
| `LReadRecvAck(term, ctx, voter)` | `recv_ack` in `handle_heartbeat_response` | Triggered by an `AppendResponse` with nonzero `read_ctx`; Leader, same term, ctx pending; add voter to ctx (before 2026-09-25 this step also answered any read that had just reached a quorum) |
| `LReadAnswer(ctx)` (2026-09-25) | `advance` (one loop, reached from three places: echoes reach a quorum, a single node has just enqueued, re-evaluation after a configuration change) | Leader, ctx pending, `acks ∩ config` is a quorum of the **current** `config`; pop every read up to and including ctx, retire their contexts, and send one `ReadIndexResp` per read (only for forwarded reads) |

A follower that receives a `ReadIndexResp` goes through the existing `LLearnCommit(term, index, term)`
(called `LCommitByVote` before 2026-09-24; raft-rs's `maybe_commit(m.index, m.term)`), and
`CommitInfoOk` (formerly `VoteCommitInfoOk`) covers this kind of packet (the read index is an entry the
leader committed in its current term). LNextAtomic 21 → 25 branches.

**Taking a read answer (A13, 2026-09-30).** When the follower does not adopt the answer's position
(`maybe_commit` fails: it already has that commit, or its log disagrees), it still hands the answer to its host.
`LTakeReadAnswer` is that step: no state change, nothing sent, triggered by the `ReadIndexResp`
(`StepKind::TakeReadAnswer`). It is a widening that only adds a stutter, and every invariant of the
safety proof carries over unchanged (the new arms are empty). It exists so that the receipt stays in the ghost
log, where it witnesses the follower's `ReadState` (`outputs.rs`). It is one more branch of LNextAtomic.

**Simplifying reads (spec simplification item 2, 2026-09-25)**: enqueueing, counting and answering are
split into three actions, and answering has a single general rule: once the acks of some pending read
form a quorum of the leader's **current** configuration, that read is answered together with every read
queued ahead of it (`LReadAnswer`). raft-rs's three shortcuts (answer on enqueue in a single-node
cluster, answer as soon as the echoes reach a quorum, re-evaluate the latest read after a configuration
change) are each just this rule applied right after the corresponding step, and no longer appear as
branches inside actions; `LReadRequest` / `LReadRecvAck` are thus reduced to enqueueing / counting.
This brings inside the gate the case "the leader has pending reads at apply time" (one of the B35
items), which A9 had previously gated out. Three pieces of data remain: the queue, each read's ack set,
and the set of answered contexts. The queue supplies the order that "reads ahead of it" refers to, the
ack set is the node's local record of echoes, and the answered set turns raft-rs's caller contract that
"a context is used only once per term" (B31) into a guard; without it, echoes from an earlier round
would be counted toward a new one. Safety proof: `ReadsBlocked` and the other invariants are unchanged,
the induction is split by action (`settle_facts` gains an "answered or not" flag), and
`lemma_ready_fresh_covered` (single-node answer in the same step) is deleted. LNextAtomic 26 → 27
branches.

**Read probes ride on heartbeats (spec simplification item 4, 2026-09-25)**: the two message types
`ReadProbe` / `ReadAck` and the two actions `LSendReadProbe` / `LReadAck` are deleted, and
`AppendEntries` / `AppendResponse` each gain a `read_ctx` field, where 0 means no read is attached. When
sending an append, the leader may attach the context of one pending read (`LSendAppendEntries` takes
one more parameter, and its guard has a single clause: if nonzero, it must be a pending context); a
follower handling a heartbeat puts the context into its reply unchanged (`LFollowerHeartbeat`); and a
leader that receives a reply with nonzero `read_ctx` records a vote for that read (`LReadRecvAck`). This
is exactly what raft-rs already puts on the wire: the heartbeat's `context` field. The spec does not
say that only heartbeats may carry a context, and an append carrying an entry may carry one too; it is
just that a follower taking the `LFollowerAppendEntries` path does not echo it. The heartbeat path is
the only one that echoes, which is how raft-rs does it and has no bearing on safety. `LReadRequest`
gains one clause, `ctx != 0` (0 is already taken by "no read attached"; on the port side this comes
from the "context is non-empty" condition of B32). Safety proof: in `ReadProbesOk` / `ReadAcksOk` /
`ReadsBlocked`, probes and echoes are replaced by appends and replies with nonzero `read_ctx`, and the
argument is unchanged. One fact got weaker: an echo's term used to be exactly the follower's term at
that moment, but now a heartbeat can raise the follower's term along the way, so all we know is that
the echo's term is no lower than the follower's original term. Since `ack_ok` only becomes easier to
satisfy as the term rises, "a voter from a higher term cannot echo" still follows. LNextAtomic 26 → 24
branches, messages 8 types → 6 types.
`read_ctxs` is defined by recursion over insertion (vstd's `Set::new` now returns `Option`), and
`read_pos` uses `choose` (the context is unique under the guard).

One modeling choice needs to be spelled out: **a context can be used only once within a leader's term**
(the `served_ctxs` guard). raft-rs matches echoes by context, so if the same context is requested again
after it has been answered, stale echoes still in the network would be counted toward the new round,
and the read index could fall behind the committed length at the time of the request. This is not a
defect in raft-rs but a caller contract stated in its documentation (the comment on `ReadState`: "given
a unique id as request_ctx"). The spec writes it as a guard, and the port writes it as a caller
precondition (B31).

## 4. Safety-proof architecture (history variables + three backbone invariants)

The skeleton of the old proof (LogAppendOnly, a state-based EntryCommittedAt) does not hold under
truncation, and it carried 13 `assume`s (the term induction was never closed). Round 3 rebuilt it on
history variables, with no assumes. The distributed state gains ghost histories (defined
deterministically by the step relation, `ghost_step`):

| ghost | Meaning | Update |
|---|---|---|
| `term_log: Map<T, Seq>` | The log of the leader of term T | If `s_` is Leader after the step ⟹ `insert(T, s_.log)` |
| `term_leader: Map<T, id>` | The leader of term T | Same as above |
| `term_voters: Map<T, Set>` | votes_granted at election time | BecomeLeader |
| `term_commit: Map<T, int>` / `term_commit_quorum: Map<T, Set>` | The position the leader of T has committed up to **as leader**, and the quorum that replicated it | BecomeLeader sets (0, servers); AdvanceCommitIndex sets (N, replicators(s, N)) |
| `vote_log: Map<(v,T), Seq>` | Snapshot of the log at voting time (the **first** vote; BecomeLeader also records one for the leader itself) | Sending a granted VoteResponse / BecomeLeader |
| `pre_election_votes: Set<(v,T)>` | T had no leader yet at voting time | Same as above, when `T ∉ term_log` |
| `commit_log: Seq` | The global committed prefix | `:= s_.log.take(N)` when AdvanceCommitIndex reaches N > len |
| `read_snaps: Map<(l, ctx), int>` (A8) | The length of `commit_log` when the read was enqueued: what a linearizable read must see | `insert((l, ctx), commit_log.len())` when LReadRequest enqueues a read |
| `read_blocker: Map<(l, ctx), int>` (A8) | If `commit_log.len() > read_index` at enqueue time, the term that committed up to that length (`blocker_of`, which exists by CommitLogOk); otherwise -1 | Same as above |
| `ready_reads: Set<LReadyRead>` (A8) | Answered reads `{leader, term, ctx, index, snap}` | Each step unions in `ready_of`: one entry per context retired in that step |

Backbone invariants:

- **LFL (LogFromLeader)**: `i.log[k].term == T ⟹ T ∈ term_log ∧ i.log.take(k+1) == term_log[T].take(k+1)`;
  the same holds for `term_log[·]` itself, for the `vote_log` snapshots and for `commit_log`. ⟹ LogMatching is a corollary.
- **LCG (LeaderCompletenessGhost)**: if `T < U` are both in term_log ⟹ `term_log[U].take(term_commit[T]) == term_log[T].take(term_commit[T])`.
- **SCP (ServerCommitPrefix)**: `i.log.take(i.ci) == commit_log.take(i.ci)`, and `∃ T_i ≤ i.term: i.ci ≤ term_commit[T_i]`. ⟹ StateMachineSafety and the monotonicity of GetCommittedLog are corollaries.

The message invariants are restated in terms of `term_log` / `commit_log` (AE contents = a slice of
`term_log[T]`, with `lc` pointing into the committed prefix; the commit information in RequestVote /
VoteResponse points into the committed prefix; the leader's `match_index[f]` has a corresponding AR
packet).

**The temporal argument under truncation** is carried by two conditional invariants ("either still
consistent, or already truncated by the leader of some intermediate term"):

- **ARCurrent**: `AR{T, m, w} ∈ net ⟹ ∀ m' ≤ m: w.log.take(m') == term_log[T].take(m') ∨ ∃ T'' ∈ (T, w.term] ∈ term_log whose term conflicts with term_log[T] at some j < m'`;
- **ARVote**: the same, but for `vote_log[(w,U)]` (U > T, pre-election), with the conflicting term T'' ∈ (T, U) **strict**.

**The commit-transfer lemma** (`decreases U`): given `T < U` and a candidate position `N ≤ term_commit`
with `term_log[T][N-1].term == T`, the replicating quorum Q meets `term_voters[U]` at some w; ARVote's
conflicting term falls inside (T, U) and is ruled out by the induction hypothesis; so when w voted it
held `term_log[T].take(N)`; `candidate_log_ok` + LFL then give
`term_log[U].take(N) == term_log[T].take(N)` (it is exactly here that the guard `log[N-1].term == T`
guarantees that the last term of `L_U` is ≥ T; this is where the Figure 8 scenario is ruled out). Both
inductive cases of LCG (a new leader is elected, a leader advances its commit) call it.

Files: `state_machine.rs` (ghost fields and `ghost_step`, `RaftMessageAction`, `RaftActionProduces`),
`log_invariants.rs` (the §4 invariant definitions + induction lemmas), `commit_transfer.rs` (the
recursive lemma), `step_kinds.rs` (branch classification), `log_induction*.rs` (per-invariant
induction, split into files by topic; each lemma carries only the invariants it uses, to avoid rlimit
failures), `invariants.rs` (the leader-election part), `committed.rs` (prefix preservation now goes
through SCP).

**A8's read-safety theorem** (`read_invariants.rs` / `read_induction.rs`, 2026-09-23):
`ReadsLinearizable(ds)`: `∀ e ∈ ready_reads: e.snap <= e.index`, folded into `LogInvariants` (six
`ReadInvariants`: queue well-formedness, blocking, probes, echoes, answers, answered reads; since
2026-09-25 the probes and echoes are appends and replies with nonzero `read_ctx`). The argument is
raft-rs's own. Before a read is answered, the leader has collected a quorum of echoes in its current
term. If `commit_log` was already longer than the read index at request time, the excess was committed
by the leader of some **higher term** `b` (for `b == t`, `term_commit[t] <= commit_index`; for `b < t`,
LCG + the terms in `term_log[b]` being ≤ b < t contradict `log[commit-1].term == t`), and every node in
`b`'s election quorum `term_voters[b]` has term ≥ b > t (VoteLogsOk), so none of them can echo in term
t. Hence the echo quorum is disjoint from `term_voters[b]`, yet any two quorums must intersect
(`lemma_quorums_meet`), a contradiction. The invariant `ReadsBlocked` attaches to each pending read the
fact that "the voters of blocker b have not echoed this read or any later one (counting both the acks
in the queue and AppendResponses with nonzero `read_ctx` in the network)"; context uniqueness
guarantees that the network holds no echoes belonging to an earlier round. `ReadyReadsOk` also shows
that the read index is a current-term entry in `commit_log`, which is exactly the `commit_info_ok` that
`LLearnCommit` needs on the follower side. For this, the distributed model's routing rule is relaxed in
one place: the destination of a `ReadIndexResp` is determined by the `origin` it carries (`routed_msg` /
`pkt_dst` in the composition theorem), because the leader answers a third party's read while it is
processing someone else's echo.

**The real pain point with Verus / SMT is quorum counting, not arithmetic**: to get SMT to accept "the
cardinality of this set ≥ quorum", we built dedicated witness-based counting lemmas (the
`lemma_replicator_count` family); threshold counting in other protocols will run into the same problem.

### 4.1 The history variables hide no executions: the raw lift (2026-10-09)

A safety theorem about a model with ghost state only covers the real protocol if the ghost state merely
records the protocol's steps. If a step also *constrained* the protocol through ghost state, executions
of the protocol would be missing from the model and the theorem would say nothing about them. This is not
hypothetical: upstream tla-rs's Raft proof had its distributed step require every committed entry to
match a global commit certificate (introduced in 7b561ff4, 2026-08-03), so committed-history safety held
by construction and survived the removal of every `assume`. It was found on 2026-10-08, when a real spec
bug verified both before and after its fix, and removed in upstream 099f5dea (merge eccf7d84). Our fork
diverged on 2026-08-10 (merge base a3876929) and never had that clause: `ghost_step` defines every
history variable as a deterministic function of the step, `WellFormedRaftDistributed` constrains only
constants, and the actions read only the network.

`src/protocol/Raft/refinement_proof/lift.rs` turns that inspection into a theorem:

- `RaftRawState` is the protocol state alone: servers, constants, network, size. `RawInit`, `RawNext`
  and `IsValidRawBehavior` are the protocol on it. The action relation `RawActionProducesT` is a copy of
  `RaftActionProducesT` with the network as a parameter; `lemma_action_raw_equiv` proves the copy equal,
  so a change to one that is not mirrored in the other fails verification.
- `ghost_next` computes the next proof-model state: the raw successor plus the history variables exactly
  as `ghost_step` prescribes (`lemma_ghost_next_step`). `lemma_raw_step_lifts` shows one raw step lifts
  to one `RaftDistributedNext` step, and `lemma_lift_behavior` lifts every raw behavior to a valid proof-
  model behavior with the same protocol state at every point.
- The final theorems are stated over raw behaviors: `lemma_raw_behaviors_are_safe` (election safety, log
  matching, state machine safety, each restated on `RaftRawState`) and `lemma_raw_refinement_correct`
  (refinement of the abstract sequential log, with `RawGetCommittedLog`).

Not lifted: `ReadsLinearizable` is defined through the ghost read snapshots (`read_snaps`) and has no
statement over raw states yet.

**Negative control.** `scripts/raft_lift_negative.sh` injects into the step relation a clause of the
upstream kind (committed entries must equal the ghost commit log). The lift then fails with an assertion
failure at the `RaftServerStepWithNetwork` step of `lemma_raw_step_lifts`; the baseline verifies.

Verification: the `lift` module, 12 verified, 0 errors on the pinned Verus 0.2026.08.02 and on rolling
0.2026.10.04, with no automatically chosen triggers.

## 5. Verification status

| When | Whole crate | Notes |
|---|---|---|
| After round 1 | 1,256 items, 0 errors, 0 notes | The oracle passes with zero changes |
| After round 3 + the split (2026-09-08) | 1,743 items | transpiler integration tests (including raft regeneration consistency) pass |
| After A4 | 1,832 items | pinned and rolling agree |
| After A5 (2026-09-22) | 1,833 items | 0 auto-trigger notes; differential tests 32/32 |
| A8 spec side (2026-09-23) | See roadmap | LNextAtomic 25 branches; read-safety theorem `ReadsLinearizable`; the leader-election proof gains exclusion lemmas of the `lemma_produces_not_read` kind, and two induction lemmas get `rlimit(30)` (the kind analysis has four more kinds to handle) |
| After A8 (2026-09-23) | 1,970 items | pinned 0.2026.08.02 and rolling 0.2026.09.21 agree; 0 auto-trigger notes; differential tests 20/20 (cfg 0–4, 2 seeds × 2000 steps) |
| A7-2 spec side (2026-09-22) | See roadmap | LNextAtomic 20 branches; two rlimit fixes: `lemma_follower_commit_prefix_advanced_heartbeat` is split in two; once the message enum grew, Z3 no longer discharged the `new_match_index < MAX` obligation in the generated `CHandleAppendResponseMsg` automatically, so `raft_transpile.toml` gives `CHandleAppendResponse` a redundant `s.log@.len() < MAX`, which makes the transpiler inject `s_mid@.log == s@.log` at the call site (the transpiler also got a fix for an output bug with the empty field pattern `{ , .. }`) |
| After spec simplification item 4 (2026-09-25) | 2,129 items | pinned 0.2026.08.02 and rolling 0.2026.09.21 agree; 0 auto-trigger notes; differential tests 112/112; one rlimit issue on rolling: `lemma_ready_read_committed` is split out of `lemma_new_ready_read` and carries only the five invariants it uses |
| After A10-2, snapshots: the port (2026-09-28) | 2,184 items | pinned 0.2026.08.02 and rolling 0.2026.09.27 agree; 0 auto-trigger notes; two spec changes from the port (the follower may decline any snapshot; the install reply's `success` is `commit_index' > 0`), the A10-1 proof re-verified under them; `Snapshot` carries a ghost prefix, the storage a ghost entry history; differential tests 160/160 (cfg 9 added) |
| After A12, the two snapshot handlers' bodies (2026-09-28) | 2,238 items | rolling 0.2026.09.27; 0 auto-trigger notes; `handle_snapshot` and `handle_snapshot_status` verified (trusted since A2); no behaviour change; ledger in `../raftrs/port-audit.md` §6.19 |
| After A12, apply-unpersisted inside the gate (2026-09-28) | 2,236 items | rolling 0.2026.09.27 (the pinned run is no longer part of the gate); 0 auto-trigger notes; no spec change (`applied` is not spec state): B44 lifted, B48/B49 added, the two flagged sites witnessed upstream; differential tests 192/192 (configuration 11: the split API with lagging persistence, a leader applying up to 4 entries past its persisted position, restarts from the durable copy); ledger in `../raftrs/port-audit.md` §6.19 |
| After A11-2, the restart path's body (2026-09-28) | 2,236 items | pinned 0.2026.08.02 and rolling 0.2026.09.27 agree; 0 auto-trigger notes; `Raft::new` (trusted since A2) and `confchange::restore` (trusted since A9) verified, the Changer's arithmetic remains the trusted contract; differential tests 176/176; ledger in `../raftrs/port-audit.md` §6.18 |
| After A11, crash and restart (2026-09-28) | 2,203 items | pinned 0.2026.08.02 and rolling 0.2026.09.27 agree; 0 auto-trigger notes; no spec change (`LNextAtomic` stays at 26 branches: restart is `LStepAside`); the persistence chain is opaque (`certs.rs`) so only `handle_append_entries` needed a higher budget (`rlimit(200)` from 120); differential tests 176/176 (configuration 10: crash and restart at run time, the port through `new_from_store`); ledger in `../raftrs/port-audit.md` §6.17 |
| After A10-1, snapshots: spec and proof (2026-09-28) | 2,171 items | pinned 0.2026.08.02 and rolling 0.2026.09.27 agree; 0 auto-trigger notes; `LNextAtomic` 26 branches; the port's `handle_append_response` carries `rlimit(20)` (the message enum's new sequence payload put it on the rolling release's cliff in the full-crate run only); the transpiler's verified enum clone routes a sequence payload through `clone_vec_view` |
| After A9-2 port, second cut: learners (2026-09-28) | 2,157 items | pinned 0.2026.08.02 and rolling 0.2026.09.27 agree; 0 auto-trigger notes; differential tests 144/144 (configuration 8: learner changes); A9 complete; ledger in `../raftrs/port-audit.md` §6.15 |
| After A9-2 port, first cut (2026-09-27) | 2,156 items | pinned 0.2026.08.02 and rolling 0.2026.09.27 agree; 0 auto-trigger notes; differential tests 128/128 (configuration 7: joint changes); ledger in `../raftrs/port-audit.md` §6.14 |
| After A9-2 spec and proof (2026-09-27) | 2,135 items | pinned 0.2026.08.02 and rolling 0.2026.09.27 agree; 0 auto-trigger notes; differential tests 112/112 (the port still refuses joint changes at the gate, so the scenarios are those of A9-1). The transpiler learned two things on the way: an enum whose payload holds a `HashSet` (`CConfChange::EnterJoint`) is no longer `Copy`, so a derived `Clone` is opaque to Verus; `clone_strategy = "verified"` now covers enums too and the generated `Clone` ensures view equality (`CConfChange`, `CRaftMessage`, `CLogEntry`, `CRaftPacket`). And a pushed log entry that clones such a field is only view-equal to any reconstruction of it, so the push-commute lemma is now emitted at the push site on the element as it sits in the vector (`__log@.last()`) rather than in the final proof block |

Line counts (2026-09-09): the atomic spec is 1,692 lines (`raft.rs` 700 + `raft_refinement.rs` 515 +
`raft_composite.rs` 407 + `types.rs` 70); the method layer, reused across systems, is 2,579 lines
(`ghost_log.rs` 1,775 + `ghost_log_compose.rs` 804); the distributed safety proof is 9,867 lines
(`invariants.rs` alone is 2,607); the port coupling layer is 1,805 lines (`coupling.rs` +
`compose_bridge.rs`). Nearly all of those 9,867 lines serve a single purpose: Raft's consistency is a
global property that emerges from the separate local actions of many nodes, so proving it requires
constructing inductive invariants and carrying 8 ghost history variables.

The composite (transpiled) spec stays a "single-term fragment": `LHandleMessage` ignores `entry_term`,
and the oracle lemmas restrict AppendEntries to `entry_term == term` and AppendResponse to
`term == current_term`. Model-checking baseline: Raft's first blocker is now the expansion of the
message domain (the 8-field AppendEntries); `docs/dev/model_checker_status.md` and the fixtures are in
sync.

## 6. Remaining gaps

- **Restart (crash-restart)**: closed on 2026-09-28 (A11) without a new action: raft-rs's restart reads as
  `LStepAside` (§1), and the persistence boundary that makes it safe lives outside the spec, in the port's
  certificates (what a crash leaves is a certificate the host persisted, and the next incarnation continues
  it: `../raftrs/coupling.md` B45–B47, `../raftrs/composition.md` §6). The commit index is kept, not reset,
  so no proof about it changed.
- **Same-term step-down**: closed. check_quorum's step-down got `LAbdicate` in A7-4 (2026-09-22), and
  that action was merged into the guard-free `LStepAside` on 2026-09-25 (§1).
- **Type conventions**: ids / indices are `int` in the spec, while `match_index` / `next_index` are
  `Map<u64,u64>`; A3's α view has settled on rank indices, but the conventions have not been unified.

## 7. A9-1 design: single-node membership change (from 2026-09-23)

We start with direct single-node changes (raft-rs's `Changer::simple`: add or remove one voter at a
time, without going through joint), and joint consensus is scheduled for A9-2. There is only one design
goal: the spec abstracts raft-rs's semantics, not the paper's. Both key differences follow raft-rs:

- **A configuration takes effect when it is applied, not when it is appended.** raft-rs's
  `ProgressTracker` switches only when the host calls `apply_conf_change`; until then quorums are
  computed under the old configuration, including for the commit of the configuration entry itself. So
  in the spec the configuration is state (`config`), advanced by a spontaneous action
  `LApplyConfChange`, rather than a function of the log.
- **Elections and commits both use the applied configuration** (the paper uses the latest one in the
  log). raft-rs relies on three guards to keep this safe: a leader accepts a new change only after the
  previous configuration has been applied (`pending_conf_index <= applied`); on election it sets
  `pending_conf_index` to the last index, which amounts to requiring that the current term's empty
  entry commit first (Ongaro's 2015 fix for single-node changes); and a node does not start an election
  while it has a committed but unapplied configuration entry (`has_unapplied_conf_changes` in `hup`).
  All three go into spec guards.

### 7.1 Types

| Item | Change |
|---|---|
| `LConstants` | `servers` now means the **universe** `0..N` (the composition theorem's index space, static); new `init_config ⊆ servers` (the same on every node, non-empty); `quorum_size` removed (a quorum is now `majority(config) = |config|/2 + 1`) |
| `LState` | New `config: Set<int>` (the applied voter set) and `conf_index: int` (the index of the applied configuration entry; 0 = the initial configuration) |
| `LLogEntry` | New `change: LConfChange`, `enum LConfChange { NoChange, AddVoter{node}, RemoveVoter{node} }` |
| `AppendEntries` | New `entry_change` (the entry payload travels with the message) |

Learners are kept outside the gate for now: `AddLearnerNode` is not brought inside the gate (its B-row
is yet to be recorded).

### 7.2 Actions

| Action | Guard | Effect |
|---|---|---|
| `LProposeConfChange(change)` (new, spontaneous) | leader; `change != NoChange`; `committed_at_current_term` (the election's empty entry has committed); no configuration entry after `conf_index` (the previous one has been applied) | Append `{term, value: 0, change}` |
| `LApplyConfChange` (new, spontaneous, any role) | There is an `i` with `conf_index < i <= commit_index` such that `log[i-1]` is a configuration entry and there is no configuration entry within `(conf_index, i)` | `config := apply_change(config, log[i-1].change)`, `conf_index := i` |
| `LTimeout` | Adds `my_id ∈ config` (promotable) and no configuration entry within `(conf_index, commit_index]` (the hup guard) | Unchanged |
| `LBecomeLeader` / `LReceiveVoteAndBecomeLeader` | `votes_granted ∩ config` is a quorum of `config` (votes from non-voters are recorded but not counted) | Unchanged |
| `LAdvanceCommitIndex` | `replicator_count` counts only nodes in `config` (the leader itself is not counted when it is not in `config`) | Unchanged |
| `LReadAnswer` (before 2026-09-25, this lived in `LReadRequest` / `LReadRecvAck`) | `read_quorum_reached`: `acks ∩ config` is a quorum of `config` | Unchanged |
| `LClientRequest` | Unchanged | The entry has `change = NoChange` |
| Everything else | Unchanged: voting ignores membership (in raft-rs a removed node still votes); `match_index` may record any node in the universe | — |

A leader removing itself: raft-rs does not step down (`post_conf_change` simply returns,
`promotable = false`), and the next `on_persist_entries` then crashes at `get_mut(self_id).unwrap()`
(findings.md records this under `maybe_commit`, but the actual site is `on_persist_entries`). The spec
allows `RemoveVoter{my_id}`, so under the real semantics the verifier will flag this line in the port.
This is A9-1's first result; how to handle it (finding + gate) will be decided when we get there.

### 7.3 How the safety proof changes

Quorum intersection is no longer an argument over a constant configuration. The configurations form
a chain along `commit_log`: `chain(k) = fold(init_config, commit_log.take(k))` (only configuration
entries have any effect), and two adjacent configurations differ by one node, so **quorums of
adjacent configurations must intersect**; non-adjacent ones need not. The proof's core lemma
`lemma_commit_transfer(t, n, q, u)` (the first n entries of term t are replicated by quorum q ⟹ the
log of the leader of term u > t contains those first n entries) now splits into three cases, by q's
configuration position b (the configuration `chain(j_b)` the leader had applied at commit time) and
u's election configuration position a (the configuration `chain(j_a)` the candidate had applied when
it was elected):

- |a − b| ≤ 1: the quorums intersect directly, and the old argument is unchanged (the log snapshot of
  the intersection node w at voting time contains the first n entries).
- a ≥ b + 2: the candidate has applied `j_a`, so it has committed up to `j_a`. If n ≤ j_a, its
  committed prefix (SCP) already contains these n entries and no quorum is needed; if n > j_a, the log
  of the leader that committed n contains `j_{b+1}, j_{b+2}`, contradicting that leader's "at most one
  step behind" (L2 below).
- a ≤ b − 2: `j_{a+1}` was committed under `chain(j_a)` (L2), whose quorums intersect u's election
  quorum, so the candidate's log has `j_{a+1}`; `j_{a+2}` was committed under `chain(j_{a+1})`, which
  is adjacent to `chain(j_a)`, so the quorums intersect again and the candidate's log has `j_{a+2}`,
  contradicting the candidate's "at most one step behind" (L1).

The two "at most one step behind" facts come from three raft-rs guards plus one newly added spec
constraint:

- **ConfCommitted**: for any two configuration entries `j1 < j2` in any log, the log's holder has
  `commit_index ≥ j1`; the same goes for in-flight AppendEntries (if the entry it carries lies after
  `j2`, then `leader_commit ≥ j1`). Why it holds: `j2` is proposed only after `j1` has been applied
  (the `pending_conf_index` guard), applying `j1` means the proposer has committed it, and a raft-rs
  append always carries the sender's full commit (`m.commit = committed`). **The spec therefore
  tightens `leader_commit` in `LSendAppendEntries` from "any value ≤ commit_index" to "equal to
  commit_index when an entry is carried".** The old, looser version would let a node hold `j2` without
  knowing that `j1` had committed, and then campaign under a configuration two steps old; from there
  one can construct a run with two leaders.
- **L1 (candidate)**: at election, `committed_confs_applied` (the hup guard) plus ConfCommitted ⟹ the
  applied position ≥ the second-to-last configuration entry in the log; that is, at most one
  configuration entry in the log lies beyond the applied configuration.
- **L2 (leader)**: at election, the same as L1; afterwards the leader proposes a new configuration only
  once the previous one has been applied (`confs_applied`); so whenever it commits an index, the
  applied position ≥ the second-to-last configuration entry before that index.

The ghost histories change accordingly (finalized 2026-09-24, matching the code): `term_config[T]` /
`term_conf_index[T]` (the configuration and position at election); `term_commit_config[T]` /
`term_commit_conf_index[T]` (the configuration and position applied at the most recent commit step,
with `term_commit_quorum[T]` a quorum of that configuration); and **two sets of configuration
certificates**, both written at the leader's AdvanceCommit step, with the same contents (the term
writing the certificate, the configuration and position applied at that time, the quorum that
replicated that step's commit position, and that step's commit position):

- `term_conf_certs[(T, j)]`: the step at which **the term-T leader's own commit first passes**
  configuration entry j. The accompanying existence clause: if j is within T's commit record ⟹ some
  term ≤ T has left a certificate for j (the commit a leader inherits on election was made by an
  earlier term). The "election two steps behind" case of commit transfer and "no second election" both
  use it: it yields a **term ≤ t**, so the induction can decrease on u.
- `conf_certs[j]`: the step at which **the global `commit_log` first passes** j. ReadIndex uses it:
  when the read request is enqueued, j has already committed, and the members of the certificate's
  quorum had by then already reached the certificate-writing term, so they can no longer echo in the
  read request's term. Accordingly, `read_blocked`'s "not a voter of the blocker" generalizes to
  `ack_ok` (also not in the quorum of any certificate whose term is > t and whose entry is within the
  snapshot).

Why two sets: with only "the first committer" recorded per index, the transfer induction cannot obtain
"term ≤ t" (temporal order ≠ term order, since a stale leader can commit later); with records kept only
per term, read safety cannot obtain "the certificate already existed when the read was enqueued".

A lesson about proof structure (measured with `--profile`): `prefix_eq`, `log_from_leaders` and
`TermLogsWellFormed` trigger one another through log-index terms, so any lemma that piles several
quantified invariants into its requires exceeds rlimit, even when its body is trivial. The fix is to
fold the invariant bundles into the `#[verifier::opaque]` predicates `transfer_inv` / `election_inv` /
`read_inv` (`cert_ok` and `cert_before` are opaque as well), `reveal` them only in leaf lemmas, and
never unfold them in dispatch lemmas. Election safety (`ElectionSafety`) now follows directly from
`LeadersOwnTermLogs`, and the old argument in invariants.rs that counted votes over the universe
(`LeaderHasQuorum` and disjoint vote sets) is deleted; `TermVotersOk` no longer includes
`|voters| ≥ N/2+1`; and there are two additions: `AllVotesAgree` (for votes cast after the election, a
non-strict version in which the truncating term ≤ the voting term) and `last_term(log) < term` in
`CandidatesFrozen`.

### 7.4 The port

For what landed, see `../raftrs/port-audit.md` §6.7 (static configuration, first cut) and §6.8
(dynamic changes, second cut, 2026-09-24). The main points: `apply_conf_change` enters the verified
region and closes `LApplyConfChange` inside `Raft::apply_conf_change` (Tick group: `Set Config`,
`Set ConfIndex`, and `Set MatchIndex` as needed), after which raft-rs's `post_conf_change` (commit /
broadcast / per-node probing) goes through the verified `maybe_commit` / `bcast_append` /
`maybe_send_append`; the check that `step_leader` applies to configuration entries in MsgPropose
(`check_conf_change_proposals`) enters the verified region, and `append_entry` closes
`LProposeConfChange` for configuration entries; the `has_unapplied_conf_changes` scan in `hup`
supplies the "no committed configuration entry awaiting application" part of `timeout_ok`;
`Changer::simple` keeps a trusted contract (`simple_gated`), and the two joint branches are outside the
gate; differential-test cfg 5 (random single-node additions and removals). Views: `config` =
`idx_view(universe, prs.conf.voters.incoming)`; `conf_index` is the ghost shadow `conf_g` (raft-rs has
only `pending_conf_index`); the log view `log_view` gives configuration entries a rank over `universe`.

The spec changed in one place for the port (2026-09-24): `LApplyConfChange` no longer keeps
`match_index` as it is but applies `match_after_change`, under which a node removed from the
configuration, or a **newly** added one, is forgotten in the leader's replication table (raft-rs's
`apply_conf` deletes the removed node's Progress and creates a fresh Progress with matched = 0 for an
untracked new node, and the V2 view does not record 0); "adding" a node that is already in the
configuration leaves it unchanged. The table can only shrink, so the safety proof's
`MatchIndexFromResponses` induction gains one case (`log_induction_commit.rs`), and nothing else
changes.

## 8. A9-2 design: joint consensus (from 2026-09-27)

Status: the spec, the ghost log, the composition and the safety proof of §8.1–§8.3 are done and
verified (2026-09-27, `LNextAtomic` still 24 branches). The port's first cut of §8.4 (entering and
leaving joint, the automatic leave; ledger in `../raftrs/port-audit.md` §6.14) landed the same day,
the second (learners, §6.15) on 2026-09-28. A9 is complete.

raft-rs's joint consensus (`Changer::enter_joint` / `leave_joint`, ConfChangeV2 with several changes
or an explicit transition, `auto_leave`) is brought into the spec as a generalization of the
single-node design of §7: the configuration stays state that takes effect when applied, one change is
in flight at a time, and elections and commits use the applied configuration. What is new is that a
configuration may have an outgoing half, and a quorum must then hold a majority of both halves.

### 8.1 Types

| Item | Change |
|---|---|
| `LState` | New `outgoing: Set<int>`: the outgoing half of a joint configuration (raft-rs `conf.voters.outgoing`), empty in a stable one. `voters_of(s) = config ∪ outgoing` |
| `LConfChange` | Two new variants: `EnterJoint { adds, removes }` (the voters become `(config \ removes) ∪ adds`, the old voters stay on as the outgoing half; `adds` and `removes` are disjoint, a node's last change deciding) and `LeaveJoint` (the outgoing half is dropped) |
| Learners | Not modeled: a learner takes part in no quorum, so `AddLearnerNode` reads as a removal from the voters (a demotion; adding a fresh learner changes nothing), inside a joint change as a member of `removes`. The spec's `match_index` may hold a learner's entry like any server's |
| `auto_leave` | Not modeled: `LeaveJoint` may be proposed at any time in a joint configuration; raft-rs's leader proposes it as soon as it has applied the joint entry (`post_conf_change`), which is one such time |

### 8.2 Quorums and actions

`quorum_ok(q, config, outgoing)`: `q` holds a majority of `config` and, when `outgoing` is non-empty, a
majority of `outgoing` too (raft-rs `JointConfig::vote_result` / `committed_index`; the thesis's
C_old,new). Every quorum test goes through it: `election_quorum_ok` (votes), `commit_quorum_ok`
(`replicator_set`, the voters of both halves that hold the entry, the leader included while it is a
voter), and `read_quorum_reached` (acks). `timeout_ok` asks for a voter of either half (raft-rs
`promotable`).

| Action | Change |
|---|---|
| `LProposeConfChange(change)` | Two guards added: `change_in_universe` (the nodes named are servers) and `change_legal(config, outgoing, change)`, what raft-rs's `Changer` accepts against the applied configuration: a single voter change only in a stable configuration and never down to no voters; entering joint only from a non-empty stable configuration to a non-empty one; leaving only from a joint one. raft-rs turns a refused proposal into an empty normal entry, which is `LClientRequest` |
| `LApplyConfChange` | `config := config_after(...)`, `outgoing := outgoing_after(...)` (both total: a change that is not legal leaves the configuration as it is, so no invariant about the log is needed to apply); the replication table becomes any `match_shrunk` table: some of the old entries, unchanged, and nothing else. This widens §7.4's `match_after_change`, which spelled out raft-rs's table for single changes; raft-rs keeps an outgoing or demoted node's Progress, drops a removed node's, and creates a fresh one (matched 0, invisible to the V2 view) for a node it did not track, all of which shrink the view |
| Everything else | Unchanged; the branch count of `LNextAtomic` stays 24 |

### 8.3 The safety proof

The chain of §7.3 carries `(config, outgoing)` pairs (`chain` / `chain_out`, folded by `config_after` /
`outgoing_after`), and "quorums of adjacent configurations intersect" generalizes from "differ by one
node" to the three legal steps: a stable `C` to joint `(C', C)`, whose quorums hold a majority of the
outgoing half `C` and so meet every quorum of `C`; joint `(C', C)` to stable `C'`, whose quorums hold a
majority of `C'`; and a single-node step `C` to `C ± x` as before. Two quorums of the same
configuration meet on the incoming half. The certificates (`LConfCert`) and the election / commit
histories (`term_outgoing`, `term_commit_outgoing`) record the outgoing half next to the
configuration. The three-case commit-transfer argument and the "at most one step behind" facts are
unchanged in shape.

Compared with upstream tla-rs's joint-consensus spec (`protocol/Raft/membership.rs`, reviewed in
`../raftrs/roadmap.md`): there the configuration is a function of the committed log (ours is state,
raft-rs's `apply_conf_change`), elections use the latest configuration in the log (ours the applied
one, with the `hup` guard), there are no learners and no `auto_leave`, and legality is carried by a
phase-progression certificate (ours by the proposal guard and a total apply).

### 8.4 The port

First cut (2026-09-27, `../raftrs/port-audit.md` §6.14): `Changer::enter_joint` / `leave_joint` enter
the verified region through trusted contracts; the views gain `outgoing = idx_view(universe,
conf.voters.outgoing)`; the gate's progress table is the voters of both halves; `JointConfig::vote_result`
/ `committed_index` say "both halves"; the automatic leave in `commit_apply` closes
`LProposeConfChange(LeaveJoint)`; a change the changer refuses is read as the no-op apply that
`config_after`'s totality provides; differential-test configuration 7 drives joint changes. Second cut
(2026-09-28, §6.15): learners, with the progress table exactly the voters of both halves plus the
learners (raft-rs's `check_invariants` as the gate's `conf_shape_ok`), `AddLearnerNode` read as a
demotion, and the leader barred from applying its own; configuration 8 drives learner changes.

## 9. A10 design: snapshots and log compaction (from 2026-09-28)

Status: A10-1 (the spec, the ghost log, the composition and the safety proof of §9.1–§9.3) is done and
verified (2026-09-28; `LNextAtomic` 26 branches). A10-2, the port (§9.5 as built), is done (2026-09-28):
compaction and snapshots are inside the gate; `request_snapshot` and asynchronous log fetching stay outside.
Two spec changes came out of the port: the follower may decline any snapshot, and the reply's `success` is
`commit_index' > 0` (§9.2).

raft-rs's snapshot machinery (`prepare_send_snapshot`, `handle_snapshot` / `restore`, `request_snapshot`,
the storage's `compact` / `apply_snapshot`, the `Snapshot` progress state) is brought in with the smallest
spec change the roadmap settled on: the log in the spec stays one complete sequence, and a snapshot reads
as the committed prefix it stands for.

### 9.1 Types

| Item | Change |
|---|---|
| `LRaftMessage` | one new message, `Snapshot { term, index, snap_term, prefix: Seq<LLogEntry> }`: the sender's term, the snapshot's position and that entry's term, and `prefix`, the full content of the first `index` entries. A spec message is abstract and may carry a stretch of log; the wire message carries the state-machine image instead (§9.4) |
| `LState` | unchanged: no "snapshot + remainder" representation |

### 9.2 Actions

| Action | Definition |
|---|---|
| `LSendSnapshot(follower, snap_index)` | a leader, for a server other than itself and any committed position `0 < snap_index <= commit_index`, sends `Snapshot { term: current_term, index: snap_index, snap_term: log[snap_index - 1].term, prefix: log.take(snap_index) }`; no state change. raft-rs sends the storage's snapshot (an applied position, so committed) when the follower's next index has been compacted away or on request; the spec leaves the position free |
| `LInstallSnapshot(term, index, snap_term, prefix)` | at a follower in the sender's term (a higher term steps the node down first, a candidate at the same term steps aside first, a lower term is a dropped packet, as for appends), with `prefix.len() == index`, `index >= 1` and `prefix[index - 1].term == snap_term`. Three outcomes, as raft-rs's `restore`: (i) the follower declines it and nothing changes (raft-rs: a snapshot below its commit index, or one whose configuration does not contain it; the spec lets a follower decline any snapshot, a widening of the action decided at A10-2); (ii) `commit_index <= index`, the log matches (`index <= log.len()` and `log[index - 1].term == snap_term`): the commit index becomes `index`, the log stays; (iii) `commit_index <= index` and the log does not match: the log becomes `prefix`, the commit index `index`, and the configuration is recomputed from `prefix` (`config` / `outgoing` by folding `config_after` / `outgoing_after` over its configuration entries from `init_config`, `conf_index` the position of the last one, 0 if none). The reply is `AppendResponse { term, success: commit_index' > 0, match_index: commit_index', follower: my_id, read_ctx: 0 }` with `commit_index'` the commit index after the step (raft-rs replies with its commit index; the wire reads an index 0 as no match, hence the `success` rule, decided at A10-2). A matching snapshot never truncates: discarding entries the node has acknowledged would break the quorum-intersection argument (a delayed success response would still count them towards a commit the node no longer holds). raft-rs replaces even a matching log for a node that asked for the snapshot (`request_snapshot`); the request is made at the node's last index and appends are ignored while it is pending, so the replacement is the same log, but the node cannot know that from its own state (the prefix is a ghost argument): `request_snapshot` stays outside the gate |
| Everything else | unchanged. `LNextAtomic` goes from 24 to 26 branches |

Not modeled, absorbed by the port (§9.5): local compaction, snapshot requests, the leader's snapshot
progress state and its status reports, a snapshot that is temporarily unavailable.

### 9.3 The safety proof

One invariant on the network, `SnapshotPrefixOk`: every `Snapshot` packet's `prefix` is the committed log
up to its position (`prefix == commit_log.take(index)`, `snap_term` that entry's term), the sender's term
has a term log, and some term at or below the sender's committed `index` (`index <= term_commit[t]`). It
holds at the send by `ServerCommitPrefix` (a leader's log up to its commit index is the committed log) and
is kept by every other step, since the committed log and the commit records only grow. Outcome (iii) then
keeps `ServerCommitPrefix` directly (the installing node's whole log is a committed prefix), and the
conditional-agreement invariants (`ResponsesAgree`, `LeaderSelfAgrees`) by one argument
(`lemma_agree_after_install`): the new log lies in the committing term's log and, by leader completeness,
in every later term's; where the old log agreed with an older term's log beyond the snapshot, the mismatch
at the snapshot's position is a conflict between that term and the committing one. Outcome (ii) is the
argument of `LLearnCommit`. The configuration recomputed from the prefix is the chain of §7.3 / §8.3 at
the prefix's last configuration entry (`prefix_config` is the proof's fold, `lemma_prefix_config_is_fold`),
so `ConfIndexOk` and the certificates carry over. The commit-transfer and election arguments are untouched;
the local lemma "a step keeps the committed prefix" (`committed.rs`) gained the install as its one
non-local case, discharged from `ServerCommitPrefix` on both sides.

### 9.4 Composition: the prefix is a ghost argument of the receive

The roadmap's worry was that the receiver cannot compute `prefix` (the wire snapshot carries no log), and
proposed a global prophecy variable `cp` fixed at composition time. The design settled on 2026-09-28 is
simpler and changes nothing in the composition theorem: the receiver's `step` takes the prefix as a
**ghost argument** (`Ghost<Seq<LLogEntry>>`), constrained only by what the wire message says (`len ==
index`, last term `== snap_term`, its configuration fold `== conf_state`), and its ghost log records
`Recv(src, Snapshot { .., prefix })` with that value; from then on the node's log view is that prefix
followed by the entries it holds. The node's certificate holds for every such argument. At composition the
argument is the sender's `Send` payload, and the theorem's `causal` assumption already says exactly that a
received packet, with its full view, was sent by some node. Nothing physical needs to carry the prefix:
raft-rs never reads the content of entries below a snapshot (an append at a lower position is answered by
the stale-append shortcut, a term lookup there is "compacted"), so the executable behavior is the same for
every choice, and the choice that closes the composition is the sender's. This is the same shape as the
ghost preconditions the host already promises (`propose_in_universe`, `read_ctx_fresh`), not a new
mechanism.

### 9.5 The port (as built, 2026-09-28; details in `raftrs/port-audit.md` §6.16)

- The log view is total: the trusted storage keeps a ghost history of every entry (`spec_entry_*` read it,
  so a compacted position still has its entry), `compact` moves the window and keeps the history,
  `apply_snapshot` sets it to the snapshot's prefix; a pending snapshot's prefix answers for the positions it
  covers until the store has it. `uncompacted` left the gate; in its place `RaftLog` says which positions
  the code can look up (`term_known`: the window, and the dummy position `first_index − 1` when it is a
  snapshot's, which the gate keeps true when nothing above it is committed).
- The ghost prefix of §9.4 rides on the snapshot itself (`Snapshot.prefix`, a ghost field): the sender fills
  it in `RaftLog::snapshot` from its log, it travels with the message, the pending snapshot and the Ready to
  the storage's `apply_snapshot`. The receiver's `step` takes it from the message; its constraints are the
  boundary's (B40: the wire half is checked, the ghost half is the caller's, instantiated by the composition
  from the sender's payload).
- `restore` verified: the three outcomes as spec steps closed inside `restore` (the reply recorded there,
  the wire reply is its copy); outcome (iii) is `RaftLog::restore` plus `confchange::restore` (through a
  trusted contract, as the Changer's) and `post_conf_change`. A node the snapshot's configuration does not
  contain declines it (the spec's outcome (i), widened for it).
- The leader side: `prepare_send_snapshot` closes `LSendSnapshot` (the storage's `snapshot` contract: the
  snapshot at the persisted commit, that entry's term, the entries up to it as the ghost prefix; the
  persisted hard state is the host's, B42); the `Snapshot` progress state, `pending_snapshot`,
  `handle_snapshot_status` / `report_snapshot` and `SnapshotTemporarilyUnavailable` are progress-only or
  nothing (inside); `request_snapshot` stays outside.
- Asynchronous log fetching was left out (the storage contract makes it a local change; not scheduled).
- Differential-test configuration 9: hosts that compact up to their applied index; partitioned followers then
  receive snapshots.


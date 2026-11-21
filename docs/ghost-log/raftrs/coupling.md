# Coupling design for raft-rs (A3): views, the emission rule, sites and boundary conditions

> Written on 2026-09-08 as the working blueprint for A3; now that A3 is done, it serves as the design note
> for the coupling layer `src/ports/raftrs/coupling.rs`. Scope: the core paths of `src/ports/raftrs/`
> reachable under the configuration gate (`port-audit.md` §3.3). Target: the actions of
> `src/protocol/Raft/raft.rs` (17 when this was written; 24 since the 2026-09-25 simplifications, of which
> §4 sites the 21 reached by the core paths, A7 and A8, and `port-audit.md` §6.7–§6.8 site the three A9
> membership actions). The criterion is the closure lens: **every write to a marked field and every
> push onto `msgs` must be attributed to an action**. A write or send that no action owns is a hard blocker;
> a segment that writes only unmarked fields is a stutter (the opened group is rolled back). Each row of §3
> is the site of one `ghost_set` / `close_seg` in the code.

## 0. Conclusion

Every core path closes: every action has a site in raft-rs (17 actions on 2026-09-08; of the 24 current ones,
21 are sited in §4 and the three A9 membership actions in `port-audit.md` §6.7–§6.8), subject to the three view conventions of §1,
the emission rule E1 of §2, one spec relaxation in §5 (B1), and a set of network boundary conditions (B4–B30,
declared in `step_pre` and checked in `valid_incoming`; B27 is an API contract and B30 is a configuration gate).
The invariant is `inv = wf ∧ gate ∧ c_bound ∧ coupled ∧ role_inv ∧ wire_ok ∧ routed ∧ log_inv ∧ fully_closed ∧ log wf`;
`RawNode::wf` includes `raft.inv()`, and the log is fully closed at every exit of the host loop.

## 1. State field correspondence

> Since A16 (2026-10-17) this table and §2.1 are generated from `src/ports/raftrs/surface/view_schema.json` as
> `views.md`, the same source as `state_view` and `msg_view`; the tables below are the hand-written originals.

raft-rs fields ↦ spec `LState` fields. Marked fields are the ones the instrumentation must tag with a `Set`;
unmarked fields are private implementation state, and writes to them do not enter the ghost log.

| spec field | raft-rs site | view | notes |
|---|---|---|---|
| `current_term` | `RaftCore.term` | direct | written by `reset(term)` |
| `role` | `RaftCore.state` | Follower/Candidate/Leader direct; PreCandidate outside the gate | written by `become_*` |
| `has_voted` / `voted_for` | `RaftCore.vote` | `vote != INVALID_ID ⇔ has_voted`, `voted_for = vote` | cleared by `reset`, set to self by `become_candidate`, set to from on the voting path of `step` |
| `log` | `RaftLog` (unstable + store) | `RaftLog::log_view_over(base)` (A3 α; since A14 H3 the compacted positions are read from `base`, the replay's own log: `Raft::log_view()`) | written by `append` / `maybe_append`; `stable_entries` does not change the view |
| `commit_index` | `RaftLog.committed` | direct | written by `commit_to` / `maybe_commit` |
| `votes_granted` | `prs.votes: HashMap<u64,bool>` | **V1 role-frozen view** (§1.1) | written by `record_vote`, cleared by `reset_votes` |
| `match_index` | `prs.progress[id].matched` | **V2 leader-frozen view** (§1.1) | written by `maybe_update`, cleared by `reset` |
| `next_index` | `prs.progress[id].next_idx` | **V3 ghost shadow** (§1.1), not coupled | the shadow is written only when one of three actions closes |
| `config` | `prs.conf.voters.incoming` | **V5** (A9) `idx_view(universe, voters)`: the ranks of the voters in the static universe | written by `apply_conf_change` (`Set Config`); `LoadConfig` at construction |
| `conf_index` | none (raft-rs only has `pending_conf_index`) | **V5** ghost shadow `conf_g` | written by `apply_conf_change` (`Set ConfIndex`); gate: no configuration entry in `(conf_g, applied]` |

Unmarked (private to the implementation; writes to them are not recorded): `leader_id`, `election_elapsed`,
`heartbeat_elapsed`, `randomized_election_timeout`, `lead_transferee`, `pending_conf_index`, `read_only`,
`read_states`, `pending_request_snapshot`, `uncommitted_state`, `max_committed_size_per_ready`,
`RaftLog.applied` / `persisted` / the window structure of unstable, the `state` / `paused` /
`ins` / `recent_active` / `committed_index` / `pending_snapshot` / `commit_group_id` of `Progress`,
`prs.conf`, and the entries of `prs.votes` whose value is false (the rejection count).

### 1.1 Three view conventions

On a role change raft-rs calls `reset()`, which clears `prs.votes` and every `matched`, whereas the spec keeps
both fields across roles (`LBecomeLeader` keeps `votes_granted` and `LStepDown` keeps `match_index`, as in
raft.tla). Direct coupling does not close, so we use "role-frozen" views instead of changing the spec.
Since A14 H1 (2026-10-13) the five spec fields raft-rs does not keep (V1–V5) are not ghost fields: `votes_g()`,
`match_g()`, `next_g()`, `served_g()` and `conf_g()` are spec functions reading the replay of the log, so the
log is the node's only history (`roadmap.md` §3 A14). Each was a ghost field written beside its `Set` record,
which `coupled` made equal to the replay's field; the text below keeps the names.

- **V1 `votes_granted`**: a ghost set `votes_g`. While Candidate, `votes_g == {id | prs.votes[id] == true}`
  (an invariant: every `record_vote` is followed by a matching `Set(VotesGranted)`). The view freezes at
  `become_leader` (`reset_votes` clears the concrete values but the view stays put, which is exactly
  `votes_granted: s.votes_granted` in `LBecomeLeader`). While Follower, `votes_g == ∅`
  (`LStepDown`/`LStepAside` both set it to ∅, consistent with `reset_votes`).
- **V2 `match_index`**: a ghost map `match_g`. While Leader,
  `match_g == {id ↦ matched | id ≠ self ∧ matched > 0}` (every `maybe_update` is followed by a matching
  `Set(MatchIndex)`). The view freezes when the node leaves Leader (`LStepDown` keeps it); the `reset` in
  `become_leader` zeroes every matched, so the view is exactly ∅ (`match_index: ∅` in `LBecomeLeader`).
  Self is dropped: raft-rs's self.matched is `persisted`, and the spec's `replicator_count` counts self
  unconditionally, so neither side needs it.
- **V3 `next_index`**: no guard in the spec reads `next_index`; it is pure bookkeeping. We make it a pure ghost
  shadow `next_g`, not coupled to `Progress.next_idx`: `LBecomeLeader` sets it to ∅, `LHandleAppendResponse`
  writes `insert(f, m+1)`, and `LHandleAppendReject` writes `insert(f, clamp(next_idx, 1, len+1))`.
  Sends leave the shadow alone, so every send closes `LSendAppendEntries` rather than `…Advance` (§5 B5).

### 1.2 StateMatch in the one format (2026-11-21)

raft-rs is in the format of `theory/contract-framework.md` §8.4, after OpenRaft and smoltcp. StateMatch is `coupled`:
`replay(self.log@@) == self.state_view()` (`surface/couple.rs`). Each field of the view has one source, marked in
`view_schema.json` and written by the generator into `views_gen.rs` and `views.md`. `replay_fields_inv`
(`surface/couple.rs`) ties the fields read from the replay to the code, one `tie_<field>` each.

The table is generated: `python3 scripts/statematch_lint.py raft-rs --table`. The script checks the format too,
and that each replay accessor (`votes_g()`, ...) is the replay's field of that name (`ghost_fields_gen.rs`).

| `LState` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `current_term` | code | `self.r.term as int` | | |
| `role` | code | `role_view(self.r.state)` | | |
| `has_voted` | code | `self.r.vote != 0` | | |
| `voted_for` | code | `if self.r.vote == 0 { 0int } else { rank(self.universe(), self.r.vote) }` | | |
| `log` | mixed: code in the store and the unstable window; replay at the compacted positions; msg (a pending snapshot's ghost prefix) below the unstable offset | `self.log_view()` | `tie_log`: `self.r.raft_log.unstable.snapshot is Some ==> snapshot_ok(self.universe(), self.c@, self.r.raft_log.unstable.snapshot.unwrap())` | - the compacted positions (replay). when: -; relation: true. reason: the code holds no entry there (A23 proves that a compaction keeps the view, `compact.rs`; no clause compares the positions with the code). - a pending snapshot's ghost prefix (msg): `snapshot_ok`, the snapshot the boundary admitted (the prefix's length is the snapshot's index, its last term and configuration the metadata's). when: a snapshot is pending; relation: eq (length, last term, configuration). |
| `commit_index` | code | `self.r.raft_log.committed as int` | | |
| `votes_granted` | replay | `self.votes_g()` | `tie_votes_granted`: `&&& self.r.state == StateRole::Candidate ==> s.votes_granted == self.votes_view() &&& (self.r.state == StateRole::Follower || self.r.state == StateRole::PreCandidate) ==> s.votes_granted == Set::<int>::empty()` | - the tracker's votes (pre-audit V1). when: Candidate; relation: eq. - empty: outside a candidacy the tally is empty (the spec only fills it from Timeout; StepDown / LoseElection clear it), what lets a pre-candidate's unmarked tally leave no ghost trace (A7). when: Follower, PreCandidate; relation: eq. |
| `match_index` | replay | `self.match_g()` | `tie_match_index`: `self.r.state == StateRole::Leader ==> s.match_index == self.match_view()` | The tracker's match table (pre-audit V2). when: Leader; relation: eq. |
| `next_index` | replay | `self.next_g()` | `tie_next_index`: `true` | when: -; relation: true. reason: the spec writes `next_index` when one of three actions closes and reads it in no guard, while raft-rs moves `next_idx` at every send and probe: no clause connects them. |
| `config` | code | `self.config_view()` | | |
| `outgoing` | code | `self.outgoing_view()` | | |
| `conf_index` | replay | `self.conf_g()` | `tie_conf_index`: `&&& 0 <= s.conf_index <= self.r.raft_log.committed &&& log_conf_free(self.log_view(), s.conf_index, self.conf_applied_floor()) &&& (s.conf_index == 0 ==> self.voters() == self.universe() && self.prs.conf.voters.outgoing_view() == Set::<u64>::empty())` | - the applied configuration index is a committed position (A9). when: always; relation: bound. - every configuration entry up to the applied cursor, or up to the snapshot the log was last restored from, has been applied (A9, A10). when: always; relation: window. - until the first configuration entry is applied, the configuration is the initial one, and stable (A9-2). when: `conf_index == 0`; relation: eq. Named here, held elsewhere: the gate's `no-unapplied-conf-at-candidate` (`gate_role`), which holds between role changes only. |
| `pending_reads` | code | `self.reads_view()` | | |
| `served_ctxs` | replay | `self.served_g()` | `tie_served_ctxs`: `&&& self.r.state != StateRole::Leader ==> s.served_ctxs == Set::<int>::empty() &&& self.served_ids_in(s)` | - empty: reads are answered by a leader only, and every other transition resets the read bookkeeping (A8). when: not Leader; relation: eq. - `served_ids_in`: the answered contexts name ids the leader assigned (fix F9). when: always; relation: bound. |

**What moved.**
- From `role_inv`: the votes' and the match table's clauses, the two about the served contexts (`served_ids_ok` is
  now `served_ids_in` at the replay). `role_inv` is `replay_fields_inv(replay(log))` plus its one clause of the
  code alone (not Leader: `read_only` is empty), so its 41 uses did not change.
- From `gate_base` (`gate_schema.json`; `scope_gen.rs` and `gate.md` regenerated): the three invariant rows about
  `conf_index` (`conf-index-committed`, `confs-applied`, `initial-conf`) are `tie_conf_index`, and
  `pending-snapshot-admitted` is `tie_log`. They were marked "(invariant)", proved, not premises.

**Two places hold a tie outside `replay_fields_inv`** (rule 6 of §8.4: an invariant that holds at other points).
- *`replay_fields_core`*: `tie_log` and `tie_conf_index`, the ties that do not depend on the role. raft-rs's inner
  mutators (`reset`, `become_*`) keep `inv_core` while a role change is half done and the role's ties are broken.
  The two were in `inv_core` through `gate_base`; they are there by this name now. `replay_fields_inv` has all six.
- *`no-unapplied-conf-at-candidate`* stays a row of `gate_role` (a candidate found no committed configuration
  entry waiting): it holds between role changes only. `tie_conf_index` names it.

**Proof changes.** `lemma_confs_applied` takes `tie_conf_index` as a premise (it had the rows through `gate_base`).
`handle_append_entries` asserts the ties one by one where it restores the invariant; it stays inside its
`rlimit(500)`.

**Negative controls** (2026-11-21, at `41bfad88`; the whole crate verified for each mutant, so the modules that use
the mutated definition are among them; the unmutated tree has one error in these runs too, smoltcp's
`lemma_merge_2_3` at its rlimit, which passes alone and in the gate):

| Mutant | Result | Where it fails (raft-rs) |
|---|---|---|
| A `[code]` field of the view reads the wrong value: `commit_index: committed + 1` (`views_gen.rs`) | 19 errors | `raft.rs`, `coupling.rs`, `raw_node.rs` |
| A tie's inequality reversed: `tie_conf_index` with `conf_index >= committed` | 9 errors | `raft.rs`, `raw_node.rs` |
| A tie replaced by `true`: `tie_match_index` | 5 errors | `coupling.rs`, `raft.rs` |

**Could be stronger** (not done: this was a change of form).
- `next_index`: no clause; the spec reads it in no guard. It could leave the spec.
- The compacted positions of `log`: no clause compares them with the code (A23 proves a compaction keeps the view).
- `served_ctxs`: a bound by the id counter, not the set of answered ids.

## 2. Message views and the emission rule

### 2.1 Message field mapping

| raft-rs | spec | notes |
|---|---|---|
| `MsgRequestVote{term, from, index, log_term, commit, commit_term}` | two components: `RequestVote{term, candidate: from, last_log_index: index, last_log_term: log_term}` + `CommitInfo{term, commit, commit_term}` (`msg_view_at`, `ci_view`) | built by `campaign_kind`; component 1 is the broadcast packet of the `LShareCommit` in the same Tick group (since 2026-09-24; before that the commit fields were part of `RequestVote`) |
| `MsgRequestVoteResponse{term, from, reject, commit, commit_term}` | two components: `VoteResponse{term, granted: !reject, voter: from}` + `CommitInfo{term, commit, commit_term}` | on the grant path the commit fields are the default 0/0 (an empty share); component 1 is recorded as an `LShareCommit` segment before the wire message is sent |
| `MsgAppend{term, from, index, log_term, entries, commit}` | `AppendEntries{term, leader: from, prev_index: index, prev_term: log_term, entry_term: entries[0].term ∣ 0, value: value_view(entries[0].data) ∣ 0, has_entry: len == 1, leader_commit: commit}` | the configuration gate `max_size_per_msg = 0` makes `entries()` return at most one entry (`limit_size` always keeps the first) |
| `MsgHeartbeat{term, from, commit, context}` | `AppendEntries{term, leader: from, prev_index: 0, prev_term: 0, entry_term: 0, value: 0, has_entry: false, leader_commit: commit, read_ctx}`; **A8**: `read_ctx` is `ctx_view(context)` when `context` is non-empty and 0 otherwise (before 2026-09-25 a heartbeat carrying a context read as two components, component 1 being `ReadProbe`) | heartbeat view; `ctx_view` is an injective encoding of byte strings as integers, and every non-empty string maps to a value ≥ 1 (`coupling.rs`) |
| `MsgAppendResponse{term, from, index, reject, reject_hint, log_term, commit}` | `AppendResponse{term, success: !reject ∧ index > 0, match_index: if reject { 0 } else { index }, follower: from}` | on a reject, the view legitimately forgets `index` (= the requested prev), `reject_hint` and `log_term`; `commit` is legitimately forgotten in both cases. **A7-2**: a non-reject response with `index == 0` claims no match (raft-rs's reply to a lower-term leader and its accept reply to an empty AE with prev 0 both have this wire shape); it reads as `LRejectAppendEntries` refusing at 0 (the spec's fourth guard) |
| `MsgHeartbeatResponse{term, from, commit, context}` | `AppendResponse{term, success: true, match_index: 0, follower: from, read_ctx}`, with `read_ctx` as above (**A8**; before 2026-09-25 component 1 was `ReadAck`) | matches the response of `LFollowerHeartbeat`; when `read_ctx` is non-zero the leader opens a separate Recv group to close `LReadRecvAck` |
| `MsgReadIndexResp{term, from, to, index, entries}` (A8) | `ReadIndexResp{term, ctx: ctx_view(entries[0].data), index, origin: rank(to)}` | the answer to a forwarded read; on the follower side it goes through `LLearnCommit(term, index, term)` (the read answer carries the leader's commit position itself, so it is not split into components); the composition theorem routes it by `origin` (`pkt_dst`) |
| `MsgHup` / `MsgBeat` / `MsgPropose` (local) | open a group with a `Tick` trigger | not network messages; they do not enter the view |
| `MsgRequestPreVote{term, from, index, log_term, commit, commit_term}` (A7-2) | `CommitInfo{term: term − 1, commit, commit_term}` (one component: the pre-vote round itself changes no modeled state, and the model sees only the commit position it carries) | built by `campaign_kind(PreElection)`, with `term = self.term + 1`; on the spec side it is `LShareCommit` (since 2026-09-24; before that it was a `PreVote` message) |
| `MsgRequestPreVoteResponse{term, from, reject, commit, commit_term}` (A7-2) | reject: `CommitInfo{term, commit, commit_term}`; grant: not modeled (a zero-component message: `msg_view_count` is 0, and no Recv group is opened on receipt: `recv_modeled`) | on the grant path commit is 0/0 (B24; this is now the premise of the view convention that treats grant replies as zero-component messages) |
| `MsgSnapshot{term, from, snapshot}` (A10) | `Snapshot{term, index: snapshot.index, snap_term: snapshot.term, prefix: snapshot.prefix}` | `prefix` is the snapshot's ghost field (`Snapshot.prefix`, the spec's entries since A14 H3: the sender fills it from its view in `RaftLog::snapshot`, it travels with the message, the pending snapshot and the Ready, down to the receiver's `restore`, which installs it as its replay's log). The wire carries the data and the `ConfState`, which the view does not read: B40 ties the `ConfState` to the prefix's fold. A message without a snapshot reads as one at position 0, which the boundary refuses |
| `MsgSnapStatus`, `MsgUnreachable`, `MsgTransferLeader`, `MsgTimeoutNow`, `MsgReadIndex`, `MsgCheckQuorum` | none | unmodeled types: zero-semantics messages, outside the certificate (E1 as amended in A7-1); `MsgReadIndex` (a local or forwarded read request) opens a Tick group on the leader side that closes `LReadRequest` |

`send()` fills in `m.term = self.term` for every non-vote message, so the `term` of each AppendEntries or
response is the current term at send time, matching the `term` field of the spec message.

### 2.2 Emission rule E1 (broadcast N ↦ 1)

`campaign_kind` sends every voter an identical `MsgRequestVote`, while the spec's `LTimeout` sends a single
`RequestVote` (spec messages have no `to`; in the distributed model one semantic message can be delivered to
any dst). `bcast_heartbeat` / `bcast_append` send each follower a different message (commit and prev differ),
and each of these messages corresponds to one `LSendAppendEntries` segment. The uniform emission coupling:

> Every wire message of a **modeled type** pushed onto `msgs` within a segment has a view equal to some
> semantic `Send` of that segment; a semantic `Send` may have 0 to N wire copies (in a single-node cluster,
> `LTimeout` has 0).
> **A7-1 (2026-09-22)**: wire messages of unmodeled types (the two pre-vote types, forwarded MsgPropose,
> MsgTransferLeader, MsgTimeoutNow) carry no obligation at all. Each is a wire message standing for "zero
> semantic messages" (k = 0 in BR1) and lies outside the certificate; the receiver does not open a Recv group
> for it either (the `wire` flag in `step` is decided by whether the type is modeled, no longer by `term != 0`).
> Code: `wire_ok = ∀ m ∈ msgs. wire_msg_ok(m)`, `wire_msg_ok(m) =
> modeled(m) ⟹ from == id ∧ wire_recorded(m)`; new lemma `lemma_wire_ok_unmodeled`.
> **Since 2026-09-24** (spec simplification item 1, §2.1): a pre-vote request and a pre-vote rejection are
> modeled, each as one `CommitInfo` component; of the pre-vote types only a granting response is still
> unmodeled (a zero-component message), alongside forwarded MsgPropose, MsgTransferLeader and MsgTimeoutNow.

The network model of the safety proof only requires that the packets in the network come from `sent_packets`
(subset + routing), so having fewer copies is allowed. The composition theorem builds the network only from the
`Send`s in the log, and unmodeled messages never appear in the log, so relaxing the rule for them leaves the
theorem untouched.

> **A7-5 BR1 (2026-09-22): bundle view**. A `MsgAppend` carrying k ≥ 2 entries is k semantic messages
> `msg_view_at(m, i)` (the i-th has prev = index + i, prev_term = entries[i−1].term, payload entries[i], and
> the same term / leader / commit); `msg_view(m)` is the 0-th. E1 applies per component: `wire_recorded(m) =
> comps_recorded_in(log, m, msg_view_count(m))` (defined recursively, with no quantifiers, and carried across
> equal logs by congruence), so every component has its own `Send` in the log. On the leader side, `ghost_emit`
> records k (Tick, Send, Close) segments for each message (`emit_msg` / `lemma_emit_msg`), each closing
> `LSendAppendEntries` (`lemma_leader_send_action_at`); `append_send_ok` becomes "the entries are a contiguous
> run of the log starting at prev + 1", with no limit on their number.
>
> **A7-5 BR2: ghost decomposition**. The follower's `maybe_append` writes only twice (log and commit). When
> k ≥ 2, `ghost_accept_append` replaces the message's Recv group with k already-closed groups: group i is
> `(Recv_i, Set(RaftLog,
> state_i.log), Set(CommitIndex, state_i.commit), Send(resp_i), Close(FollowerAppendEntries_i))`,
> and group 0 reuses the Recv opened by `step`. The intermediate states `append_state(s0, m, i)` are pure ghost
> (iterated entry by entry through the spec's `ae_log_after` / `ae_commit_after`), and only at the exit are they
> required to equal the exec state. Soundness rests on two lemmas:
> `lemma_append_decomposition` shows that every component satisfies `prev_log_ok` / `truncate_ok` (components before
> the conflict match position by position, the conflicting component truncates above commit, and later
> components append at the end), and the log / commit after step k are exactly `maybe_append`'s
> `take(conflict−1) + entries[conflict..]` and `max(commit, min(lc, prev+k))`;
> `lemma_append_groups` shows that each of the k groups meets its close obligation (label fields = component fields,
> and the response goes back to src).
> The first k−1 responses have 0 wire copies; the response on the wire (index = prev + k) is resp_{k−1}, which
> is already in the log (`lemma_wire_ok_copy`). When prev does not match, only component 0 is received
> (`LRejectAppendEntries`) and the other components are not (the packet stays in the network, which is
> allowed); the `m.index < committed` shortcut likewise receives only component 0.
> An append with one entry or none takes the original path, unchanged (`lemma_follower_append_action`).
> **No swap**: there is no observable point in between, and every write is deferred to the exit and reconciled
> there (the criterion of roadmap §3).

## 3. Path-by-path inventory

Notation: `[X]` = a write to a marked field (`Set`), `(x)` = an unmarked write, `→ M` = a push onto the queue,
`⇒ A` = the segment closes action A. Each handler is one group, and a group may hold several segments; a group
with no `Set` and no `Send` is rolled back (stutter).

### 3.1 The `step` prelude (all network messages)

| Branch | Effect | Attribution |
|---|---|---|
| `m.term > self.term` | `become_follower(m.term, ·)`: `reset` → `[term := m.term] [vote := 0] (timers, leader_id, ...) [votes := ∅]` (V1: the Follower view is ∅) `(reset each progress)` (V2: frozen on leaving Leader; for a non-Leader the view does not change); `[state := Follower]` | ⇒ `LStepDown(new_term = m.term)` |
| `m.term < self.term`, all other types | no reply, returns immediately (group rolled back) | stutter (the spec allows the stale-term branches of `LRejectVote`/`LRejectAppendEntries`, but raft-rs chooses not to send) |
| `m.term > self.term`, a (Pre)Vote under `check_quorum` with an unexpired lease (A7-4) | ignored, term unchanged, `settle` rolls back the group | stutter |
| `m.term < self.term`, an Append / Heartbeat from a lower-term leader under `pre_vote` (A7-2) | `→ MsgAppendResponse{term: self.term}` (index 0, non-reject) | ⇒ `LRejectAppendEntries` (first guard `ae_term < current_term`; the view reads a non-reject response with index 0 as a 0-reject) |
| `m.term < self.term`, PreVote (A7-2) | `→ MsgRequestPreVoteResponse{term: self.term, reject}` (commit 0/0) | ⇒ `LShareCommit(0, 0)`: an empty share, state unchanged |
| `m.term > self.term`, PreVote or a granting PreVoteResponse (A7-2) | term unchanged (raft-rs comment: pre-vote does not change the term) | no prelude action; `term_prelude_msg` exempts these two message kinds from "after the prelude, `m.term == term`" |
| `m.term == self.term` | none | — |

### 3.2 Election

**`tick_election` (Tick)**: `(election_elapsed++)`; on expiry, if `promotable` → `(election_elapsed := 0)` → `hup` → `campaign_kind(Election)`:

| Step | Effect | Attribution |
|---|---|---|
| `become_candidate` | `reset(term+1)`: `[term += 1] [vote := 0]` (then) `[vote := self]` `[votes := ∅]` `(progress reset)`; `[state := Candidate]` | forms one segment with the next row |
| `poll(self, true)` | `[votes := {self}]` (V1) | ⇒ `LTimeout` (same segment as the previous row; for `sent` see the next row) |
| for each voter ≠ self | `→ MsgRequestVote{term, last_index, last_term, commit, commit_term}` | semantic `Send(RequestVote)` (the `LTimeout` segment) + `Send(CommitInfo)` (the `LShareCommit` segment right after it, in the same Tick group); N wire copies, each with two components (E1) |
| `poll` returns Won immediately (single node) | see `become_leader` in 3.2 | the same group goes on to close `LBecomeLeader` and `LClientRequest` |

In `hup`, `has_unapplied_conf_changes` is a pure read (always false inside the gate); a Leader that receives
MsgHup returns immediately (stutter).

**The `MsgRequestVote` branch of `step`** (after the prelude, `m.term == self.term`):

| Condition | Effect | Attribution |
|---|---|---|
| `can_vote ∧ up_to_date ∧ priority` (priority always passes inside the gate) | first records an `LShareCommit(0, 0)` segment (component 1 of the grant reply: an empty commit position), `→ VoteResponse{term: m.term, granted}`; `(election_elapsed := 0)`; `[vote := from]` | ⇒ `LGrantVote` (the guard `!has_voted ∨ voted_for == from` is implied by `can_vote`; `candidate_log_ok` = `is_up_to_date`) |
| otherwise | first records an `LShareCommit` segment (the node's own commit position, component 1 of the reject reply), `→ VoteResponse{term: self.term, reject, commit, commit_term}`; then `maybe_commit_by_vote` | ⇒ `LRejectVote`; see **B1** (a rejection because `leader_id != INVALID` has no spec reason) |
| `maybe_commit_by_vote` (tail of the reject path) | `m.commit > committed ∧ !Leader ∧ term(m.commit) == m.commit_term` → `[committed := m.commit]` | ⇒ `LLearnCommit(info_term = m.term)`: the vote message's group is already closed, so a fresh `Recv(CommitInfo)` group (component 1 of the message) is opened here and closed, or rolled back if nothing is adopted; `has_unapplied_conf_changes` is false inside the gate |

A Candidate/Leader that receives a RequestVote in its own term: `vote == self` → `can_vote` is false → reject,
and spec reason 2 (already voted for someone else) holds.
A PreCandidate can also grant a real vote in its own term (`vote == 0 ∧ leader_id == 0`): α maps PreCandidate
to Follower, so the Follower requirement of `LGrantVote` holds for the view (A7-2).

**The `MsgRequestPreVote` branch of `step`** (A7-2; the term bypasses the prelude, `m.term = candidate's term + 1`; view `CommitInfo{m.term − 1, commit, commit_term}`):

| Condition | Effect | Attribution |
|---|---|---|
| `can_vote` (under pre-vote, `m.term > self.term` suffices) `∧ up_to_date ∧ priority` | `→ MsgRequestPreVoteResponse{term: m.term, granted}` (records no vote, does not reset elapsed) | the reply is not modeled (a zero-component message); the request's group is rolled back by `settle` |
| otherwise | `→ MsgRequestPreVoteResponse{term: self.term, reject, commit, commit_term}`; then `maybe_commit_by_vote` | ⇒ `LShareCommit` (the reply is the node's own commit position); [fix F3] a node at term 0 sends nothing (the group is dropped by `settle`); before the fix, when `self.term == 0`, raft-rs sends term 0 (#511, **B25**) |
| `maybe_commit_by_vote` (tail of the reject path) | same as for RequestVote | ⇒ `LLearnCommit(info_term = m.term − 1)` (the term in the view is the candidate's own); when `m.term − 1 > self.term` the spec's `info_term <= current_term` does not hold, and **B26** excludes this path at the boundary (since 2026-09-24 the exclusion is one step narrower than before: `m.term == self.term + 1` is let through) |

**`campaign_kind(PreElection)`** (Tick group, A7-2): `become_pre_candidate` (coming from Candidate, it first
closes `LStepAside`, called `LLoseElection` before 2026-09-25; coming from Follower, there is no ghost write: the role view is unchanged and the
vote-count view stays ∅); `poll(self, true)` is unmarked (V1 is frozen at ∅ under PreCandidate);
`open_tick` → `Send(CommitInfo{term, commit, commit_term})` → close `LShareCommit` (the entire content of the
pre-vote request); N wire copies. A single node wins immediately: `settle` rolls back the empty group, and then
`campaign_kind(Election)` runs.

**`MsgRequestPreVoteResponse` in `step_candidate`** (PreCandidate, A7-2) → `poll(from, !reject)`:

| Result | Effect | Attribution |
|---|---|---|
| Pending / Lost | `(votes[from] := ·)`; on Lost, `become_follower(term, INVALID)` with no ghost write | stutter (the group is rolled back by `settle`) |
| Won | `settle` rolls back this message's empty group, then `campaign_kind(Election)`: the same Tick group as in the first table of 3.2 | ⇒ `LTimeout` (+ `LBecomeLeader`… for a single node) |
| then `maybe_commit_by_vote` | on a grant reply, whose commit is 0/0 (B24), it returns immediately; a reject reply cannot produce a win | first `settle` (empty groups rolled back, closed ones kept), then reopen a `Recv(CommitInfo)` group as in 3.2: the certificate does not depend on the vote-counting fact that "a rejection cannot win" |

**`MsgRequestVoteResponse` in `step_candidate`** → `poll(from, !reject)`:

| Result | Effect | Attribution |
|---|---|---|
| Pending, granted | `[votes += from]` (V1) | ⇒ `LReceiveVoteGranted` (`vote_term == current_term` is guaranteed by the prelude) |
| Pending, rejected | `(votes[from] := false)` | stutter (the rejection count is unmarked) |
| Won | `become_leader`: `reset(term)` (same term, so term/vote do not change; `reset_votes` clears the concrete values and V1 freezes; all progress is zeroed, so the V2 view is ∅); `(leader_id)`; `[state := Leader]`; `(uncommitted_state, self progress become_replicate, pending_conf_index)` | ⇒ `LBecomeLeader` (`votes_granted.len() >= quorum` follows from the majority in `tally_votes`; this needs `c_bound`: `c.servers` = voters) |
| Won (cont.) | `append_entry([Entry::default()])` → `[log.push({term, empty})]` | ⇒ `LClientRequest(value_view(empty))`, the second segment of the same group |
| Won (cont.) | `bcast_append` → one `MsgAppend` per follower | each ⇒ `LSendAppendEntries` (see 3.3) |
| Lost | `become_follower(term, INVALID)` (same term): `[votes := ∅]` `[state := Follower]` `(progress reset)` | ⇒ `LStepAside` (called `LLoseElection` before 2026-09-25) |
| then `maybe_commit_by_vote(&m)` | same as in 3.2 | ⇒ `LLearnCommit` (the group is `settle`d first, then a `Recv(CommitInfo)` group is reopened; a newly elected Leader returns immediately) |

**`MsgAppend` / `MsgHeartbeat` in `step_candidate` (same term)**: `become_follower(m.term, from)` in the same
term → `[votes := ∅] [state := Follower]` ⇒ `LStepAside` (called `LLoseElection` before 2026-09-25; the
return-to-follower branch of raft.tla); the message is then handled on the follower side as in 3.4.

### 3.3 Replication: leader side

**`bcast_append` / `send_append` / `send_append_aggressively` → `maybe_send_append`** (one segment per message):

| Case | Effect | Attribution |
|---|---|---|
| `pr.is_paused()` | none | stutter |
| `entries(next_idx)` yields 1 entry | `prepare_send_entries`: `→ MsgAppend{index: next-1, log_term: term(next-1), entries, commit: committed}`; `(pr.update_state)`: in Replicate `(next_idx := last+1, ins.add)`, in Probe `(pause)` | ⇒ `LSendAppendEntries(has_entry, entry_term = entry.term, lc = committed)`; `ae_payload_ok` comes from the functional ensures of `entries()`/`term()`; the V3 shadow is untouched |
| yields 0 entries and `allow_empty` (the follower has caught up, `next = last+1`) | `→ MsgAppend{index: last, log_term, [], commit}` | ⇒ `LSendAppendEntries(!has_entry, prev = last)`; with prev > 0 there is no heartbeat constraint; prev = 0 happens only when the leader's log is empty, in which case `committed = 0` and `heartbeat_commit_ok` is trivial |
| yields 0 entries and `!allow_empty` (end of the aggressive loop) | none | stutter |
| `entries()` fails | inside the gate, Storage neither compacts nor goes async, so this is unreachable | — |

**`bcast_heartbeat` → `send_heartbeat`** (one segment per follower): `→ MsgHeartbeat{commit: min(pr.matched, committed)}`
⇒ `LSendAppendEntries(!has_entry, prev 0, lc = min(matched, committed))`; `heartbeat_commit_ok`: when
`matched == 0`, `lc == 0`; otherwise the V2 view gives `match_index[f] == matched >= lc`. Trigger:
`tick_heartbeat` → `step(MsgBeat)` (Tick group).

**`MsgPropose` in `step_leader` (Tick group)**: `append_entry(entries)` → each `[log.push]` ⇒ one
`LClientRequest` segment; if `uncommitted_size` exceeds its limit → `ProposalDropped`, stutter; then `bcast_append`.

**`handle_append_response`** (group trigger `Recv(AppendResponse)`):

| Case | Effect | Attribution |
|---|---|---|
| `from` not in progress | none | stutter |
| shared prologue | `(recent_active, update_committed)` | unmarked |
| reject and `maybe_decr_to` is true | `(next_idx := …)`, `(become_probe)`; shadow `[next_g := insert(f, clamp(next_idx, 1, len+1))]` (V3) | ⇒ `LHandleAppendReject(new_next = clamp(...))` |
| reject and `maybe_decr_to` is false (stale) | none | stutter |
| reject (cont.) | `send_append(from)` | ⇒ `LSendAppendEntries` or stutter (first table of 3.3) |
| success and `maybe_update` is true | `[matched := m.index]` (V2); shadow `[next_g := insert(f, m.index+1)]`; `(state transition, ins.free_to)` | ⇒ `LHandleAppendResponse(new_match = m.index)`; for the guard `new_match <= log.len()` see **B4**; `term == current_term` is guaranteed by the prelude (H8) |
| success and `maybe_update` is false (stale) | `(next_idx may be raised)` | stutter |
| `maybe_commit()` | `mci = quorum index`; `raft_log.maybe_commit(mci, term)` → `[committed := mci]`; `(self progress update_committed)` | ⇒ `LAdvanceCommitIndex(nci = mci)`: `log[mci-1].term == term` is exactly the check in `maybe_commit`; `replicator_count >= quorum`: raft-rs's count includes self (`matched = persisted`) and the spec counts self unconditionally, so the spec's count ≥ raft-rs's count |
| then `bcast_append` / `send_append` / `send_append_aggressively` | 0..k `MsgAppend`s | each ⇒ `LSendAppendEntries` |
| `lead_transferee` | outside the gate | — |

**`handle_heartbeat_response`**: `(update_committed, recent_active, resume, ins)`; when `matched < last`,
`send_append` ⇒ `LSendAppendEntries`, otherwise stutter; the ReadIndex branch is outside the gate.

**`on_persist_entries` (host callback, Tick group)**: `(persisted := index)`; on a Leader, `(self.matched)`
(V2 drops self), `maybe_commit` ⇒ `LAdvanceCommitIndex`, and `bcast_append` ⇒ N `LSendAppendEntries` segments.
On a Follower there is no marked write: stutter.

### 3.4 Replication: follower side

**`MsgAppend` in `step_follower`** → `(election_elapsed, leader_id)` → `handle_append_entries`:

| Case | Effect | Attribution |
|---|---|---|
| `m.index < committed` | `→ MsgAppendResponse{index: committed, commit}` | ⇒ `LFollowerStaleAppend(prev = m.index)` |
| `maybe_append` returns `Some(_, last)` | `[log := per maybe_append's functional ensures]`: conflict = 0 → unchanged (H1, duplicate delivery); conflict = prev+1 → `take(prev).push(e)` (H2; `conflict > committed`, otherwise fatal); no entry → unchanged; `[committed := max(old, min(m.commit, last))]`; `→ MsgAppendResponse{index: last}` | ⇒ `LFollowerAppendEntries`: `ae_log_after` and `ae_commit_after` correspond clause by clause to the ensures; `prev_log_ok` = `match_term` holds; `truncate_ok` = the conflict check. **A7-2**: when `last == 0` (an empty AE with prev 0), the response with index 0 reads as a 0-reject and closes `LRejectAppendEntries` (fourth guard `prev == 0 ∧ !has_entry`, `s_ == s`: neither commit_to(min(commit, 0)) nor the empty append changes the state) |
| `maybe_append` returns `None` | `→ MsgAppendResponse{index: m.index, reject, reject_hint, log_term}` | ⇒ `LRejectAppendEntries`: `!prev_log_ok` = `match_term` fails (see **B10** for the `term(idx > last) == 0` corner case) |
| the fatal on `hint_term.is_none()` | abort | not a closure obligation (trusted abort); A3 may optionally prove it unreachable |

If the prelude has already closed `LStepDown`, this group has two segments.

**`MsgHeartbeat` in `step_follower`** → `handle_heartbeat`: `commit_to(m.commit)` →
`[committed := max(old, m.commit)]` (fatal when `m.commit > last`; the send-side constraint `heartbeat_commit_ok`
guarantees `m.commit <= matched <= last` on reachable paths, and the fatal path is a trusted abort);
`→ MsgHeartbeatResponse{commit}` ⇒ `LFollowerHeartbeat`: on the non-fatal path, `heartbeat_commit_after` equals
the result of `commit_to`.

### 3.5 Host loop and initialization

- `RawNode::ready` / `advance*`: `stable_entries` / `stable_snap` only move unstable entries into the store, so
  `log_view` is unchanged (already proved by the functional ensures of A3 α); `msgs` is taken out (the consumer
  end of the emission coupling); no marked writes.
- `commit_apply`: `(applied)`; `auto_leave` is outside the gate.
- `Raft::new` / `RawNode::new`: on an empty Storage, `term = 0, vote = 0, log = ∅, committed = 0`, with
  progress built by `confchange::restore` (`next = last+1`, unmarked) → `LInit`. A non-empty Storage
  (a restart) is not `LInit`: Restart is not modeled (roadmap §3), and the certificate covers only freshly
  started nodes.

## 4. Summary table: sites of the actions (22 of the current 25)

The three A9 membership actions (`LLoadConfig` / `LProposeConfChange` / `LApplyConfChange`) are sited in
`port-audit.md` §6.7–§6.8; `LInit` of §3.5 is the initial state, not an action.

| Action | raft-rs site | Trigger |
|---|---|---|
| `LTimeout` | `tick_election` → `hup` → `campaign_kind` | Tick |
| `LStepDown` | the `step` prelude `become_follower(m.term > term)` | Recv (any modeled message) |
| `LGrantVote` / `LRejectVote` | the RequestVote branch of `step` | Recv(RequestVote) |
| `LReceiveVoteGranted` / `LBecomeLeader` / `LStepAside` | the three outcomes of `poll` (Lost is `LStepAside`, called `LLoseElection` before 2026-09-25); when `step_candidate` receives a same-term Append/Heartbeat it also first closes `LStepAside`; so does `become_pre_candidate` when coming from Candidate | Recv(VoteResponse / AppendEntries) / Tick |
| `LStepAside` (the leader side, called `LAbdicate` before 2026-09-25) | `MsgCheckQuorum` in `step_leader`: `become_follower(term, INVALID)` when `check_quorum_active` is false | Tick (MsgCheckQuorum is a local message) |
| `LClientRequest` | `append_entry`: the empty entry of `become_leader`, and `MsgPropose` | inside a Recv(VoteResponse) group / Tick |
| `LSendAppendEntries` | `maybe_send_append`, `send_heartbeat` (**A8**: a heartbeat carrying a context closes this action with a non-zero `read_ctx`; before 2026-09-25 it closed `LSendReadProbe` in addition) | inside either a Tick or a Recv group (H6) |
| `LHandleAppendResponse` / `LHandleAppendReject` | `handle_append_response` | Recv(AppendResponse) |
| `LAdvanceCommitIndex` | `maybe_commit` (the response path, `on_persist_entries`) | Recv / Tick |
| `LFollowerAppendEntries` / `LFollowerStaleAppend` / `LRejectAppendEntries` | the three paths of `handle_append_entries` | Recv(AppendEntries) |
| `LFollowerHeartbeat` | `handle_heartbeat` (**A8**: the response carries back the heartbeat's `read_ctx`; before 2026-09-25 the echo was recorded as a separate segment closing `LReadAck`, with both segments before the wire push, `lemma_wire_ok_send2`) | Recv(heartbeat view of AppendEntries) |
| `LLearnCommit` (called `LCommitByVote` before 2026-09-24) | `maybe_commit_by_vote` (the reject-vote path and the vote-response path): reopens a Recv group to receive the message's `CommitInfo` component | Recv(CommitInfo) |
| `LShareCommit` (since 2026-09-24, replacing A7-2's `LPreVote` / `LGrantPreVote` / `LRejectPreVote`) | `campaign_kind` (the commit position of a vote / pre-vote request, `share_commit_seg`); component 1 of the reply in the vote branch of `step` (recorded before the wire message is sent); the PreVote reject branch of `step` (including the empty share of the `<` prelude) | inside either a Tick or a Recv group (spontaneous, broadcast) |
| `LReadRequest` (A8) | the `MsgReadIndex` arm of `step_leader`, split out as `step_leader_read_index` (`step_leader` itself has reached its rlimit): the `commit_to_current_term` guard → `add_request` enqueues (since 2026-09-25 a single node also enqueues first, `[port, T3]`); then a single node goes through `settle_reads` (its own ack is a quorum: `LReadAnswer`), while with multiple nodes the leader broadcasts heartbeats carrying the context | Tick (`MsgReadIndex` is a local / forwarded message) |
| `LReadRecvAck` (A8) | the read tail of `handle_heartbeat_response`, split out as `handle_read_ack` (also because of the rlimit): it closes as soon as `recv_ack` (`[pending_reads]`) runs; if the ctx is no longer pending, the group is rolled back | Recv(AppendResponse with non-zero `read_ctx`): the response itself is first rolled back once as a stutter, then the read tail opens a new Recv group (before 2026-09-25 it opened on the response's component 1, `ReadAck`) |
| `LReadAnswer` (since 2026-09-25, a general action split out of `LReadRequest` / `LReadRecvAck`) | `answer_reads` (the `advance` loop shared by three call sites, `[port, T3]`): once `has_quorum` is true, `advance` (`[pending_reads] [served_ctxs]`) → `→ MsgReadIndexResp` for each read. Call sites: `handle_read_ack` (the echoes reach a quorum), `settle_reads` (a read just enqueued on a single node; the re-check in `post_conf_change`: the leader acking itself again is a no-op, since `reads_ok` guarantees its own ack is already in, and `has_quorum` is then evaluated under the new configuration) | spontaneous; inside either a Tick or a Recv group (answers are routed by the origin in the message) |
| `LLearnCommit` (A8 source) / `LTakeReadAnswer` (A13) | `MsgReadIndexResp` in `step_follower`: `read_states.push` (the host output, coupled since A13: witnessed by this `Recv`, `outputs.rs`) + `maybe_commit(index, term)`; when the position is not adopted the group closes `LTakeReadAnswer` (no state change), so that the receipt stays in the log (before A13 the group was rolled back) | Recv(ReadIndexResp) |

## 5. Gate constraints (the B rows)

Every point where the code and the spec do not line up is a numbered row B1–B50 (B21 was never assigned). The
numbers are stable and are cited across the docs and the code. The rows are grouped by where the constraint comes
from; the "Type" column keeps each row's original kind (view, boundary condition, host contract, ...), which says
who enforces it. Within a group the rows are in number order. Grouped on 2026-09-29.

| Group | Rows | Effect on a deployment |
|---|---|---|
| §5.1 raft-rs's own requirements | B23, B27, B41, B42, B46, B47, B48 (B31 deleted by fix F9: `fixes.md`) | none beyond what raft-rs already asks |
| §5.2 Always true in a correct run: they only screen out malformed input | B4, B10, B12, B13, B16, B22, B24, B28, B29, B32, B37, B38, B40, B43, B50 | none: only malformed input is refused |
| §5.3 Introduced by the scope of the proof: raft-rs allows it, the certificate does not cover it | B14, B15, B20, B26, B30, B33, B34, B45 (B49 deleted by fix F1: `fixes.md`) | the real restrictions (plus three unnumbered ones) |
| §5.4 Where raft-rs itself aborts | none left: B25, B35, B36 and B39 were deleted by fixes F3, F5/F6, F7 and F8 (`fixes.md`) | refuses inputs raft-rs would crash on |
| §5.5 Not a constraint on the caller | B1, B2, B3, B5, B6, B7, B8, B9, B11, B17, B18, B19, B44 | none |

### 5.1 raft-rs's own requirements

What raft-rs itself asks of its caller, in its documentation or in what its code takes for granted. The port only writes them down as preconditions; a host that uses raft-rs correctly already meets them. (The ghost half of B40, that a delivered snapshot is the one its sender built, belongs here too; the row is in §5.2.)

| # | Type | Issue | Resolution |
|---|---|---|---|
| B23 | host contract (A5) | `become_leader` asserts `last_index == persisted` (upstream comment: vote messages are sent only after persisting, the log does not change while the node is a candidate, and a single node wins directly) | `step_pre`: a Candidate receiving a VoteResponse ⟹ `persisted == last`; a single voter receiving MsgHup/MsgTimeoutNow ⟹ the same (`singleton_persisted`); likewise for `RawNode::tick`/`campaign`; checked by `valid_incoming` |
| B27 | API contract (A7-3) | `assign_commit_groups` asserts `group > 0` for every pair `(peer, group)` (upstream docs: "`group_id` should be larger than 0") | requires: `forall i. ids[i].1 > 0`; the host calls it as documented. `commit_group_id` appears in no view, and the assignment preserves `inv` (`lemma_inv_after_group_change`) |
| B31 | caller precondition (A8) | **Deleted 2026-11-01 by fix F9 (`fixes.md`): the leader queues a read under an id it assigns, so a repeated context is harmless; what is left is that a leader names fewer than 2^64 reads in a term (`step_pre`, checked by `valid_incoming`; `RawNode::read_index` requires it). The text below is the row as it stood.** reusing a context within one leader term: raft-rs matches echoes by context, so requesting the same context again after it has been answered counts leftover old echoes toward the new round (the read index may then lag behind the commit length at request time); the upstream docs make context uniqueness the caller's obligation; **2026-10-04: witnessed as Finding 9** (stale read at a deposed leader; the same mechanism is etcd-io/raft#392, fixed upstream there by #397) | spec guard `!pending ∧ !served`; in the port it is the ghost line `read_ctx_fresh` of `step_pre`, which `valid_incoming` cannot check, so it is handed to the caller as a `requires` of `step_checked` / `RawNode::read_index`; the non-defect table in `findings.md` |
| B41 | host contract (A10) | the sender side of B40: the storage's `snapshot()` is built from the host's persisted hard state and `ConfState` (`MemStorage`: the snapshot at `hard_state.commit`, "we assume all entries up to the commit have been applied", the raft-rs TODO for async apply); its configuration is the prefix's fold only if the host stored the configuration at that commit, which a host that applies committed entries before it takes the next Ready does | not decided by the port: the trusted `Storage::snapshot` contract gives the position, the term and the store's `ConfState` (the ghost prefix is the sender's own view up to the commit, A14 H3); that the `ConfState` is the prefix's configuration is the host's (7.4 item 9) |
| B42 | host contract (A10) | the hard state the host persisted is one this node handed out, persisted in Ready order: its commit is at most the node's commit index, at most the store's last entry, below the unstable window (the entries up to it were persisted first), and at or above the store's snapshot and the window's start (the host compacts only up to what it applied, which it applied after persisting). (A13) Also: the commit's entry is still stored, or the commit is the store's snapshot position, so that `snapshot` can read its term (the storage conformance test found that raft-rs's `MemStorage::snapshot` panics on a store compacted past its commit; a host that compacts only up to the applied index, which is at most the persisted commit, satisfies it) | `RaftCore::store_hs_core_ok`, a clause of `gate_base` re-established from the trusted `persist_storage_ok` at every `advance` (`RaftLog::snapshot` reads the store's snapshot under it: a real committed position of the leader's log) |
| B46 | caller contract, half decided in exec (A11) | a restart resumes from a store the node persisted. Decided in exec (`restart_store_ok`, refused with `StoreInvalid`): the hard state's term fits, a persisted commit index lies inside the stored log at or after the window's start, a never-persisted hard state comes with a fresh store, the configured applied index is at most the commit index and is given when the store was compacted. The ghost half (`restart_cert_ok`): the ghost argument `prev` is the certificate of the last Ready the host persisted (a `pending` one at the time, or `durable`) of the previous incarnation, for the same universe, and its replayed state is what the store holds: the hard state (term, vote, commit), the entries (the log view), the configuration. The composition instantiates it (`composition.md` §6) | `RawNode::new_from_store`; `config_in_gate_restart` (the gate but for `applied`) |
| B47 | host contract (A11) | the configuration and the applied index a restart reads back agree with each other and with the persisted certificate: the stored `ConfState` is the configuration at the certificate's applied configuration index (`conf_index`), whose entries lie at or below the configured `applied`; a host that stores the `ConfState` it applied together with its applied index, before it reports the next Ready persisted, satisfies it | `restart_cert_ok` (ghost) |
| B48 | host contract (A12) | `set_max_apply_unpersisted_log_limit` is called at a leader with no snapshot pending: raft-rs's scope for the feature (its `become_follower` zeroes the limit, with the comment that applying unpersisted entries at a follower is not supported), and a leader has no pending snapshot (B23's consequence: its log is persisted when it wins). The setter itself has no role check; set at a follower with a pending snapshot, the next `ready()` past the snapshot aborts (upstream witness `limit_at_a_follower_with_a_pending_snapshot_aborts_ready`, `findings.md`) | `set_max_apply_unpersisted_log_limit`'s requires; `gate_base`: a non-zero limit ⟹ leader with no pending snapshot |

### 5.2 Always true in a correct run: they only screen out malformed input

raft-rs trusts its peers and does not check what it receives. These conditions hold for every message a correct node sends, so checking them at the boundary (`valid_incoming`) or requiring them changes nothing for a correct deployment.

| # | Type | Issue | Resolution |
|---|---|---|---|
| **B4** | boundary condition | `LHandleAppendResponse` requires `new_match <= log.len()`, which raft-rs does not check (a bad value later causes a fatal in `commit_to`) | Added to `step_pre(m)`: `MsgAppendResponse ∧ !reject ⟹ m.index <= raft_log.last_index()`; the host drops violating messages at the network boundary (the same kind of condition as the existing `m.index < u64::MAX`) |
| B10 | corner case | raft-rs has `term(idx > last) == Ok(0)`: when `prev > last ∧ log_term == 0`, `match_term` is true and the subsequent `truncate_and_append` hits an out-of-bounds fatal. The spec's `prev_log_ok` requires `prev <= len`. Inside the gate the leader's `log_term = term(prev)`, and for `prev > 0` entry terms are ≥ 1, so it never sends 0 | `step_pre`: `MsgAppend ∧ m.index > 0 ⟹ m.log_term > 0`; plus the port invariant "log entry terms are ≥ 1" |
| B12 | boundary condition (found while building A3) | raft-rs treats `term == 0` as a local message and skips the term check; the spec sends a term-0 AppendEntries down the stale/reject path | `step_pre`: the six modeled types ⟹ `m.term > 0`; conversely, MsgHup / MsgBeat / MsgUnreachable / MsgPropose ⟹ `m.term == 0` (raft-rs's own convention: `send` does not attach a term to Propose) |
| B13 | boundary condition | messages a node sends to itself: a candidate that receives a RequestVote with `from == id` would grant it because `vote == from`, while the spec's grant requires Follower; `from == 0` would make `vote = 0` conflict with `has_voted = true` | `step_pre`: modeled type ⟹ `m.from != id ∧ m.from != 0` |
| B16 | corner case | raft-rs's `find_conflict` treats an entry "past the end, with term 0" as already present (it matches `term(idx > last) == 0`), whereas the spec would append it | `append_msg_wf`: every entry has `term > 0` (a leader's entries always have term ≥ 1); dual to B10: `index == 0 ⟹ log_term == 0` |
| B22 | boundary condition (A5) | a heartbeat with `commit > last_index` makes `commit_to` abort; a correct leader sends `min(matched, committed)`, so only a malformed message triggers it | `step_pre`: `MsgHeartbeat ⟹ m.commit <= last`; `valid_incoming` updated to match |
| B24 | boundary condition (A7-2) | when raft-rs grants a pre-vote it replies with a default message whose commit fields are 0/0. Since 2026-09-24 the grant reply is not modeled (a zero-component message), and this condition guarantees that it really carries no commit position that could be adopted. A PreCandidate that wins on this reply immediately starts a real election (which needs headroom; a single voter needs B23's persistence) | `step_pre`: `MsgRequestPreVoteResponse ∧ !reject ⟹ commit == 0 ∧ commit_term == 0`; `PreCandidate receives PreVoteResponse ⟹ headroom ∧ singleton_persisted`; checked by `valid_incoming` |
| B28 | boundary condition (A7-4) | `MsgTimeoutNow` / `MsgTransferLeader` carry a term but are not modeled; when that term is higher than the node's, the prelude calls `become_follower`, whereas the model binds LStepDown to receiving a modeled packet | `step_pre`: both types ⟹ `m.term <= term` (a leader's TimeoutNow reaches a follower that already matches its log, and a forwarded TransferLeader reaches the leader it names: always true in correct runs); checked and dropped by `valid_incoming` |
| B29 | boundary condition (A7-4, **flagged by the verifier**) | when a follower forwards `MsgTransferLeader`, `send` attaches a term to it; if the message then reaches another follower that knows the leader, it is forwarded again and `send`'s "term should not be set" assertion fires | `step_pre`: `MsgTransferLeader ∧ term ≠ 0 ∧ term == current term ∧ Follower ⟹ leader_id == INVALID` (such a message reaches only the leader it names, or nodes whose term has already moved past it); checked and dropped by `valid_incoming`; the non-defect table in `findings.md` |
| B32 | boundary condition (A8) | read requests with an empty context: raft-rs never answers them (heartbeats treat an empty context as "none", and `handle_heartbeat_response` returns immediately on an empty context), and the view uses a non-empty context to tell whether a read is attached (an empty context has `read_ctx` 0, i.e. "none attached") | `step_pre`: `MsgReadIndex ⟹ entries[0].data non-empty ∧ term == 0 ∧ (from == INVALID ∨ from is a tracked node)` (A9-2: a learner forwards reads too; the spec asks only that the origin be a server); checked and dropped by `valid_incoming` |
| B37 | caller precondition (A9-2) | the automatic leave: a leader that applies a joint entry proposed with `auto_leave` (the Auto or Implicit transition) appends the leave itself inside `commit_apply`, i.e. during `advance` / `advance_apply*`, and an append needs index headroom (the log's last index plus two fits in a u64; raft-rs would wrap) | `auto_leave ∧ Leader ⟹ index_headroom()`, a requires of `advance` / `advance_checked` / `advance_apply` / `advance_apply_to` (trivially true in any real run) |
| B38 | boundary condition (A10) | the reject scan: on a prev that does not match, raft-rs's `handle_append_entries` walks down from prev while the terms exceed the message's `log_term` (`find_conflict_by_term`) and aborts if it walks into a position whose term the store no longer has (a store keeps the term of its snapshot's position only; after a compaction past it, `first_index − 1` has none). A correct leader's prev at or beyond the follower's commit index carries a term at least the committed entry's (leader completeness), so the scan stops at the commit index at the latest | `step_pre`: `MsgAppend ∧ prev ≥ committed ∧ committed ≥ first_index ⟹ term(committed) ≤ log_term`; `valid_incoming` decides it (`term(committed)` is always answered) |
| B50 | boundary condition (fix F1, 2026-11-02) | an append overwrites nothing at or below the follower's applied index. Before fix F1 this followed from `applied <= committed` and the stale-append shortcut (an append whose prev is below the commit index is answered without touching the log). A node restarted with `Config::applied` above its stored commit index has applied entries above the commit index, which the shortcut does not cover; they are committed (the node applied them), so a correct leader holds them and never sends a conflicting entry there | `step_pre`: `MsgAppend ∧ prev ≥ committed ⟹` every entry at or below `applied` is inside the log with the log's term; `valid_incoming` decides it (`append_keeps_applied`); `handle_append_entries` requires it, and the truncation proof uses it where it used `applied <= committed` |
| B40 | boundary condition + caller contract (A10) | a `MsgSnapshot` is one the boundary admits: at a real position (`index ≥ 1`, room for `+ 1`) with a real term (a leader's entries have terms from 1; a term 0 would make a matching test at 0 abort `commit_to`) and a configuration (the wire half, `snapshot_ok_wire`); its ghost prefix describes it (`prefix_ok`: one entry per position, the last with the snapshot's term) and its `ConfState` is the prefix's configuration (`prefix_config`) in a shape raft-rs's `Changer` restores (`cs_shape_ok`) (the ghost half, `snapshot_ok_ghost`) | `step_pre`: `MsgSnapshot ⟹ snapshot is Some ∧ snapshot_ok`; `valid_incoming` decides the wire half and takes the ghost half as its requires (`step_checked` likewise): the composition instantiates it from the sender's `LSendSnapshot` payload, whose port side is B41. A node that the snapshot's configuration does not contain declines it (raft-rs ignores it; the spec lets a follower decline any snapshot) |
| B43 | caller contract, decided in exec (A10) | the snapshot records not yet reported persisted name positions at or below the commit index and below the unstable window: what `on_persist_snap` (raft-rs's two aborts) needs of each record `on_persist_ready` pops; true in every run (a record is made from a pending snapshot at or below commit, and the window never drops to or below the commit index), but the port carries no invariant across `step` for it | `snap_records_ok()`, a requires of `advance` / `advance_append` / `on_persist_ready`; `advance_checked` decides it (`snap_records_check`) |

### 5.3 Introduced by the scope of the proof: raft-rs allows it, the certificate does not cover it

The restrictions a real deployment can run into. Each is a use raft-rs supports that the spec or the certificate cannot yet describe; lifting one is proof work, not a change to raft-rs.

| # | Type | Issue | Resolution |
|---|---|---|---|
| B14 | boundary condition | `MsgAppendResponse.request_snapshot != 0` would push the progress into the snapshot-request state (outside the gate) | `step_pre`: `MsgAppendResponse ⟹ request_snapshot == INVALID_INDEX`; `gate` invariant: every progress has no snapshot request (A10: the `Snapshot` progress state and `pending_snapshot` are inside the gate; a pending snapshot position is at most the log's end) |
| B15 | boundary condition | the spec's LClientRequest appends one entry at a time; `RawNode::propose` builds a single EntryNormal | `step_pre`: `MsgPropose ⟹ entries.len() == 1 ∧ EntryNormal ∧ term == 0` |
| B20 | boundary condition (A4) | the composition theorem indexes network packets by the sender's rank, and a non-voter `from` has no rank | `step_pre`: the six modeled types ⟹ `progress ∋ m.from` (previously required only for the three response types); `valid_incoming` updated to match |
| B26 | boundary condition (A7-2, **flagged by the verifier**, spec level) | **2026-11-02: Finding 4 is judged not a defect (`findings.md`), so this row is the spec's scope, not a masked bug.** raft-rs also runs `maybe_commit_by_vote` on the path that rejects a PreVote, and PreVote does not change the term, so a node can commit up to the commit position of a higher-term candidate. The spec's `LLearnCommit` (formerly `LCommitByVote`) has `info_term <= current_term`, and the safety proof's commit witness `ServerCommitPrefix` depends on it: a commit inherited from a higher term need not be in the log of a leader of an intermediate term, and H4's stale-append shortcut (prev < commit ⟹ reply match = commit) would then claim a match that the leader's log does not satisfy, breaking `ResponsesAgree` | Do not relax the spec (the proof work for removing the guard is tracked separately in roadmap.md); `step_pre`: `MsgRequestPreVote ∧ m.term > term + 1 ⟹ !would_commit_by_vote(m)` (the term of the request's view is `m.term − 1`, so since 2026-09-24 only requests "2 or more above" are blocked, and only when they carry a commit position that would be adopted); checked and dropped by `valid_incoming`; `findings.md` Finding 4 |
| B30 | configuration gate (A7-5) | `try_batching` in `batch_append` can merge new entries into an empty append already in the queue, producing a MsgAppend whose `entries` start below `index + 1` (upstream witness `batch_append_merges_into_empty_append_at_a_different_prev`); this is harmless upstream, but the spec has no packet of this shape | `batch_append = false`, leaving batching outside the gate (`!batch_append` in `gate_base`, `send_pre`); bringing it in needs a view rule "an append whose payload does not go past prev reads as an empty append" plus an equivalence proof on the follower side; see `port-audit.md` §6.5 |
| B33 | configuration gate (A8, pre-existing) | `ReadOnlyOption::LeaseBased` relies on the clock and is permanently out of bounds | `read_only_option == Safe` in `config_in_gate_spec` (also carried in `reads_ok`; the LeaseBased branch of `step_leader` is proved unreachable) |
| B34 | caller contract (A9) | the nodes named by a configuration proposal belong to the initial configuration (universe): the rank space is the static universe, and ids outside the universe have no rank | `Raft::propose_in_universe(m)`, a requires of `step` / `step_checked`; the shape is checked by `valid_incoming`: one AddNode / RemoveNode of a non-zero node, or (A9-2) a joint entry of such voter changes (an explicit or implicit transition, or several changes), or a leave (the Auto transition with no changes). A transition with no changes at all is refused: raft-rs admits it as a leave while joint and then fails to apply it. Learner changes (`AddLearnerNode`: a fresh learner, or a voter demoted) are inside since the second cut of A9-2; the spec reads a demotion as a removal from the voters |
| B45′ | host contract (A11; B45 lifted 2026-11-10, `b45.md`) | a Ready's persisted messages (`persisted_messages`) and a LightReady's messages are sent after their certificate is persisted (the LightReady's commit stored first); a leader's early messages (`Ready.messages`, `is_persisted_msg == false`) may leave as soon as `ready()` returns them. A crash's cut is the last Ready whose early messages left, or the persisted certificate; the restart resumes from the persisted certificate (B46, B47). Before the lift (B45) every message waited for its Ready's persistence | `RawNode::ready`'s ensures (the messages recorded in the Ready's certificate; early messages only from a leader with every Ready from the durable one on at the Ready's term and vote: fix F10); `crash_fold::lemma_inc_ok`; `crash_induct::theorem_crash_run` |
| B49 | caller contract, decided in exec (A12; the `applied` half of B46 made explicit) | **Deleted 2026-11-02 by fix F1: `applied_to` treats the applied index as a no-op and `restore` declines a snapshot below it (`fixes.md`); the restart now needs only that the store holds the applied entries (unnumbered, below), and appends are bounded by B50. The text below is the row as it stood.** a restart is certified only from a store whose commit index is at or past the configured `applied` (`restart_store_ok`, `StoreInvalid` otherwise). Apply-unpersisted opens the other case (a leader applied committed entries it had not persisted, then crashed); so does a plain host that applied a Ready's committed entries and crashed before the `HardState` of a later Ready was synced (Finding 1's route). Neither is inside: the plain `advance` loop aborts there (Finding 1, reached end to end through the feature by the upstream witness `restart_after_applying_unpersisted_entries_aborts_first_advance`), and the certificate cannot describe the state, because the configuration the host applied and stored may then sit past the persisted commit index, a state the spec does not have (`conf_index <= commit_index`) and `LStepAside` cannot enter. A host wanting that restart catches the commit index up first (tikv's loop advances the apply cursor itself) | `restart_store_ok` (`c.applied <= start_commit`) |

Three restrictions of the same kind have no row number; they are enforced by the constructors and the storage
contract rather than at the message boundary:

- **A store that never defers a read** (`Storage::synchronous`). raft-rs lets a store answer a leader's entry read
  for an append with `LogTemporarilyUnavailable` and resume through `on_entries_fetched` (asynchronous log fetching,
  which TiKV uses); inside the gate every read returns at once, and `on_entries_fetched` is `outside_gate`. The
  branch in `send_append` that defers is verified; it is unreachable under this assumption.
- **A fresh node starts from an empty store with `applied == 0`, and its initial configuration is voters only and
  contains itself** (`new_gated`, `config_in_gate_spec`). raft-rs also lets a node start from a preset non-empty
  state (TiKV's bootstrap and split, at index 5) or with an empty configuration, waiting for the leader's snapshot
  (TiKV's new peers). With B34 and B20 this keeps a node that was never in the initial configuration from joining.
  A restart from the node's own persisted state is inside (`new_from_store`, B46).
- **A restart's store holds the applied entries** (`restart_store_ok`: `Config::applied` is at most the store's last
  index; fix F1, 2026-11-02, in place of B49). A node restarted with its applied index above the stored commit index
  is inside since fix F1. Outside is a store that lost entries the application applied: a leader that applied
  entries it had not persisted (`max_apply_unpersisted_log_limit`) and crashed. raft-rs with fix F1 does not abort
  there (the regression tests of `fixes.md` §3 run it), but the certificate cannot describe an application ahead of
  the log it restarts from.

### 5.4 Where raft-rs itself aborts

Defects of raft-rs that the verifier flagged and witnesses confirmed on upstream (`findings.md`). The port refuses the input at the boundary, or states the host's way around it as a precondition.

| # | Type | Issue | Resolution |
|---|---|---|---|
| B25 | host contract (A7-2, **flagged by the verifier**) | **Deleted 2026-11-02 by fix F3: a term-0 node does not send its refusal of a pre-vote (`fixes.md`); the text below is the row as it stood.** raft-rs #511: when a term-0 node rejects a pre-vote (the requester's log is not up to date, or equally long but with lower priority), its reply carries term 0 and the "term should be set" assertion in `send()` fires. Once `abort` carries `requires false`, this becomes an obligation at the entry of `step` | `step_pre`: `MsgRequestPreVote ∧ term == 0 ⟹ !prevote_refused_at_term0(m)` (the rejection condition, transcribed verbatim from `is_up_to_date` and `get_priority` as a spec function); checked and dropped by `valid_incoming`; `findings.md` Finding 3 |
| B35 | host contract (A9) | **Deleted 2026-11-01 by fix F5, F6: a removed or demoted leader steps down in `post_conf_change` (`fixes.md`); the text below is the row as it stood.** a **leader** does not apply its own removal (`gate_role`: a leader is promotable, i.e. a voter of its configuration): raft-rs keeps such a leader in office with no progress of its own and aborts on the next persist or commit (findings.md 5 and 6). TiKV applies the change and steps the leader down in the same handler, before any persist or commit (findings.md, second pass against TiKV, 2026-10-07); an "apply, then step down" entry point would admit that. A demotion does not reach those aborts (raft-rs keeps a learner's progress); it is outside only because the spec's leader is a voter. Removing the last voter (raft-rs refuses). Until 2026-09-27 the gate asked this of every node (`gate_base` required `voters ∋ id`); a follower's own removal is inside the gate since (`promotable` becomes false, `wf` no longer ties it to the role). ~~the leader has unanswered reads at apply time~~; brought inside the gate on 2026-09-25: `LReadAnswer` checks the quorum against the current configuration, and the re-check in `post_conf_change` is exactly that action (`settle_reads` is verified) | `Raft::apply_pre(cc)`: a requires of `RawNode::apply_conf_change_v2`. A9-2: likewise a leader does not apply a leave of a joint configuration whose incoming half it is not in, nor its own demotion to learner (the same abort: raft-rs's `post_conf_change` keeps a "removed or demoted" leader in office); entering joint keeps it a voter of the outgoing half. "Removing the last voter" is no longer a host promise: a change the changer refuses (that one, a simple change while joint, a leave while stable) is raft-rs's error, read as the spec's no-op apply (`Ok ⟺ change_applies`) |
| B36 | boundary condition (A9, 2026-09-27) | **Deleted 2026-11-01 by fix F7: `hup` checks `promotable` (`fixes.md`); the text below is the row as it stood.** `MsgHup` at a node that is not promotable (it applied its own removal): upstream `hup` does not check `promotable` (etcd's does), so `campaign()` on a removed node runs an election it can win and then aborts in `become_leader` (findings.md 7); the spec's `LTimeout` requires a voter (`timeout_ok`) | `step_pre`: `MsgHup ⟹ promotable`; `valid_incoming` decides and refuses it (`tick_election` never campaigns at a non-promotable node, as upstream) |
| B39 | boundary condition (A10) | **Deleted 2026-11-01 by fix F8: `hup` scans from `max(applied + 1, first_index)` (`fixes.md`); the text below is the row as it stood.** a campaign after a persisted, unapplied snapshot: `hup` scans for unapplied configuration entries from `applied + 1` (or from a pending snapshot's end), and a snapshot that the host persisted (`stable_snap`) but has not applied yet has compacted that away; the scan aborts (Finding 8) | `step_pre`: `MsgHup` / `MsgTimeoutNow` (at a promotable node) `⟹ snapshot_applied()` (a snapshot is pending, or `applied + 1 ≥ first_index`); a requires of `tick` / `campaign` (`RawNode` too); `valid_incoming` decides it |

### 5.5 Not a constraint on the caller

How the proof reads the code (views, composition points, spec relaxations), and rows that are retired, revoked or lifted. None of them asks anything of the host.

| # | Type | Issue | Resolution |
|---|---|---|---|
| **B1** | spec relaxation | raft-rs's `can_vote` has one extra condition: when `vote == INVALID` it also requires `leader_id == INVALID` (a node that already knows a leader in this term refuses to vote; etcd's anti-disruption rule). Scenario: F first receives leader Y's `MsgAppend(T)` (`vote` cleared, `leader_id = Y`), then candidate X's `RequestVote(T)`, and X's log is up to date → raft-rs rejects, yet none of the three reasons of `LRejectVote` (stale term / already voted for someone else / log not up to date) holds, and the step cannot close `LGrantVote` either | Relax the guard of `LRejectVote` to `true`: rejecting a vote is always safe (it only reduces the votes granted, its effect changes no state, and nobody counts the response it sends), and the safety proof does not depend on why a vote was rejected. The three reasons from raft.tla are demoted to comments. **Requires a spec change + re-verification** |
| B2 | view | `LBecomeLeader` keeps `votes_granted`; raft-rs's `reset` clears it | V1 role-frozen view, no spec change |
| B3 | view | `LStepDown` keeps `match_index`; raft-rs's `reset` zeroes it | V2 leader-frozen view, no spec change |
| B5 | retired | under V3 no segment closes `LSendAppendEntriesAdvance`, and the specimen does not use it either | deleted the same day (18 → 17 branches) |
| ~~B6~~ | retired (A7-5) | the spec carries a single-entry payload, while one raft-rs `MsgAppend` carries several entries | BR1 bundle view + BR2 ghost decomposition (§2.2): `step_pre` keeps only `append_msg_wf` (contiguous, inside the index space, term > 0), with no limit on the number of entries |
| B7 | trusted abort (**revoked in A5**) | three fatals: `commit_to(m.commit > last)` in `handle_heartbeat`, `hint_term.is_none()` in `handle_append_entries`, and `conflict <= committed` in `maybe_append` | not closure obligations; A3 closes only the non-fatal paths. After `abort` was changed to `requires false`, the three became B22, proved unreachable, and proved unreachable, respectively (ledger in `port-audit.md` §6) |
| B8 | invariant | `LHandleAppendReject` needs `new_next ∈ [1, len+1]` | the V3 shadow takes `clamp(next_idx, 1, len+1)`, so no port invariant `matched <= last` is needed |
| **B9** | boundary condition | the other side of B6: `ae_prev_index >= 0` and similar conditions of `LFollowerAppendEntries` hold automatically because the fields are u64; `append_msg_wf` is already in `step_pre` | already in place |
| B11 | composition point | `step(MsgHup)` in `tick_election`, `step(MsgBeat)` in `tick_heartbeat`, `become_leader` + `bcast_append` in `poll`, `send_append*` in `handle_append_response`: several segments per group, nested calls | follow the "expected consecutive segments" discipline: the group opens at the entry of `step` / `tick` / `propose` / `on_persist_entries` / `advance` and is `fully_closed` at the exit; internal calls only close segments and never open groups |
| B17 | view | the `index` of a reject response is the rejected prev position (a backoff hint), while the spec's reject response has `match_index = 0` | `msg_view`: `reject ⟹ match_index = 0` (a choice of view, no spec change) |
| B18 | label relaxation | a single-node cluster wins the election directly within its Tick group (`campaign` → `poll` → Won), whereas `BecomeLeader` was originally bound only to a VoteResponse trigger | `label_compatible`: `BecomeLeader` / `LoseElection` hold for any trigger (actions without parameters; the relaxation only weakens wf and leaves the refinement untouched) |
| B19 | composition point | a candidate receives a leader's Append/Heartbeat in its own term: raft-rs's `become_follower` clears the vote count, while the spec's follower accept keeps `votes_granted` | first close `LStepAside` (called `LLoseElection` before 2026-09-25; same term, clears the votes, no guard), then close accept as a Follower; both segments share the same Recv trigger |
| B44 | configuration gate (A10), **lifted in A12** | `max_apply_unpersisted_log_limit` stayed at raft-rs's default 0 inside the gate through A11: only persisted entries were handed out for application, which kept every entry a Ready hands out below a pending snapshot's end (raft-rs's `ready` asserts "has snapshot but also has committed entries"). Since A12 the limit is free; what the assertion rests on is B48 | (was `config_in_gate`) |

## 5b. The port as an instance of the contract framework (A15, 2026-10-14)

`../theory/contract-framework.md` names the method's obligations; the port meets them under the names
below. The library side is `src/protocol/ghost_log_core.rs`, with Raft as its instance (`RaftP`).

| Framework | In the port |
|---|---|
| `H`, `Close` records, `boundaries(H)` | `Raft::log`, `Entry::Close(label)`, `boundaries`/`last_boundary` (marks are transparent) |
| `Replay`, `MatchesSpec(H, s)` | `replay`, `coupled`: `replay(log) == state_view()` |
| `Couple(c, H)` | the implementation part of `inv_mid`: `wf`, `gate`, `c_bound`, `coupled`, `role_inv`, `wire_ok`, `promotable_ok` |
| `Valid(s0, H)` from `enabled` | `RaftP::enabled` is `true`: Raft's local conditions are about the log's shape, not the replayed state, and live in `I(H)` |
| `I(H)` | `log_wf` (a Close's label fits its group's trigger), `routed`, `certs_ok_of`, `read_outs_ok_of` |
| `Segment<L>`: `L::pre`, `L::prove`, `Act(a)` | one label type per action: `ActionLabel`; `close_seg`'s requires is `pre`, `action_holds` with `lemma_action_refines_atomic` is `prove` |
| `Close` (one segment, empty plan) | `close_seg`, `lemma_log_inv_push_close` |
| `LogInv(H)` | `log_inv`: the framework's form with one action per closed interval |
| `Tau` segments | marks (`Ready`, `Persisted`): passive records that belong to no segment |
| `Exchange`, `Reorder` | the core's swap module; no proof of the port uses it |
| the composition theorem of §5.2 | `theorem_log_refines`, generic through `init_ok`, `next` and the two obligations |
| the boundary contracts of §5.3, several nodes | `ghost_log_compose`, `compose_bridge`, the host contracts (B45 and the like) |

What the framework leaves open and the port has: the host-boundary marks and the certificates they define,
and the composition of node logs over a causal schedule.

## 6. As built (A3 complete, 2026-09-08)

- The port's own file `coupling.rs`: the ghost fields `log / c` of `Raft` (erased at compile time; the shadows
  `votes_g / match_g / next_g` were ghost fields until A14 H1 and are accessors on the replay since; the
  persistence certificates `durable / pending` of A11 were ghost fields until A14 H2 and are the `Ready` and
  `Persisted` marks of the log since, `certs.rs`); the views `msg_view` (§2.1), `state_view` (the α of §1, `has_voted = vote != 0`),
  `votes_view` (V1) / `match_view` (V2); `coupled() = replay(log) == state_view`; the ghost operations `open_recv / open_tick /
  ghost_set / ghost_send / close_seg`, which only append and never modify. `gate` is the configuration gate
  expressed as state (no snapshot requests, no transfer, the configuration's shape as raft-rs's
  `check_invariants` states it (`conf_shape_ok`: a progress exactly for the voters of both halves and the
  learners, learners no voters, staged learners in the outgoing half; joint configurations and learners are
  inside since A9-2), `votes.dom() ⊆ universe`, and, added in A5, `store.synchronous()`). Since A10 compaction and
  snapshots are inside: the log view is total (since A14 H3 the replay answers for compacted positions, a pending
  snapshot's ghost prefix for the positions it covers; the store models only what it holds), the gate keeps the dummy position `first_index − 1` known
  when nothing above it is committed (`RaftLog::wf`), and carries the host's hard-state contract (B42) and the
  pending snapshot's admissibility (B40).
- Segment discipline: `step` opens a Recv group for wire messages (`open_recv_if`) and none for local messages
  (term 0); a message with a higher term first closes LStepDown; each handler closes its own action under the same Recv
  trigger; for a group that did nothing, `settle` rolls back the entry that opened it. Spontaneous actions
  (LTimeout, LClientRequest, LAdvanceCommitIndex, LSendAppendEntries) each open their own Tick group.
- Sending: the send functions of `RaftCore` provide functional ensures (`append_send_ok / heartbeat_send_ok`),
  and the `Raft`-level wrappers call `ghost_emit` after each call to record every newly queued message as a
  segment; this is how E1 is implemented. A RequestVote broadcast is N−1 copies of the same semantic Send.
- `poll` takes a ghost parameter `campaign`: the self-vote segment closes LTimeout, and a peer's granted vote
  closes LReceiveVoteGranted; Won goes through `become_leader` (closing LBecomeLeader, then LClientRequest via
  `append_entry`) and then `bcast_append`; Lost closes LLoseElection. For the quorum guard of
  LAdvanceCommitIndex, the ensures of `committed_index` supply a witness set `w` (the permutation witness of
  the sorting shim + a duplicate-free enumeration), and `lemma_replicator_count` maps it to the spec's
  `replicator_count`.
- `step` carries `#[verifier::rlimit(120)]` (the dispatcher holds every branch in a single function body; the
  proofs of the vote branches are factored out into `lemma_grant_vote / lemma_reject_vote`). The three APIs
  outside the gate (`report_snapshot / transfer_leader / read_index`) are marked `requires outside_gate()` (= false).
- On top of this, A4 switched the index space to ranks, made Entry carry routing, and added `routed` to
  `inv_core`; see `composition.md`.

## 7. Usage conventions: for whom the proof holds (rewritten 2026-09-24)

This section is for anyone who wants to use or review the port (the copy of raft-rs that we ported and
verified). It answers one question: **which conditions must a caller meet for the guarantees below to hold?**
The conditions fall into four groups: how to call the code, how to configure it, what the caller must ensure
itself, and what the proof does not cover. The section closes with the parts that are not verified and have to
be trusted.

The code is the authority: message conditions live in `step_pre` in `raft.rs` (with the runtime check in
`valid_incoming`), configuration conditions in `config_in_gate_spec` in `raw_node.rs`, state conditions in
`gate_base` / `gate_role` in `coupling.rs`, and caller contracts are the `requires` clauses of the entry
points. The reason for each restriction is given in the B-numbered table of §5.

### 7.1 What is guaranteed

When every node meets the four groups of conditions below:

- every step a node actually takes corresponds to a step allowed by the spec (`src/protocol/Raft/`)
  (refinement, machine-checked);
- taken together, the nodes satisfy Raft's safety properties: at most one leader per term, log matching,
  committed entries are never lost or altered, and reads are linearizable (the composition theorem,
  `composition.md`);
- (A13) every `ReadState` a `Ready` hands out is a read the spec completed: a local read answered by the
  node itself, with the read index that read was queued with, or the answer a follower received from its
  leader (`read_outs_ok_of`, `outputs.rs`, witnessed in the Ready's certificate log). Composed
  (`theorem_read_output`, `compose_bridge.rs`), it is a ready read of the cluster, linearizable: nothing
  beyond its index was committed anywhere when it was requested;
- every `panic!` / `assert!` / `unwrap()` / `fatal!` in the verified code is proved unreachable.

Liveness is not guaranteed: the proof says only "nothing wrong happens", not "what should happen eventually
happens" (for example, that a leader will be elected).

### 7.2 How to call it: use the entry points with runtime checks

| Use this | Not this | What it checks for you; what happens otherwise |
|---|---|---|
| `RawNode::new_gated` | `RawNode::new` | the configuration is within the range of 7.3 and the storage is empty; otherwise it returns `ConfigOutsideGate` / `StoreNotEmpty` |
| `RawNode::new_from_store` (A11) | `RawNode::new` | a restart from the store the host persisted: the configuration is within the range of 7.3 but for `applied`, and the store is one the node can have persisted (`restart_store_ok`); otherwise it returns `ConfigOutsideGate` / `StoreInvalid`. The certificate it resumes from is the caller's (7.4 item 11). `RawNode::new` itself is verified since A13 but promises only the node's shape, not the certificate |
| `RawNode::step_checked` | `RawNode::step` | the message satisfies `step_pre`: malformed messages (a snapshot message without a snapshot, or one at position 0), and messages that would crash raft-rs or leave the scope of the proof (B4, B10, B12, B13, B20, B22, B25, B26, B28, B29, B32, B36, B38, B39, B40, etc.) are all refused, and it returns `StepOutsideGate` / `StepInvalid`. In the spec, a refused message is the same as a packet the network dropped |
| `RawNode::advance_checked` | `RawNode::advance` | the Ready handed back is the last one taken, and the end of the log in storage agrees with what the Ready recorded; otherwise it returns `PersistContractViolated` |
| `RawNode::apply_conf_change_v2` | `RawNode::apply_conf_change` | no checks; it is simply the verified version; see 7.4 for its conditions |

The other entry points (`tick`, `campaign`, `propose`, `read_index`, `ready`, `advance_apply(_to)`,
`transfer_leader`, `report_unreachable`, `set_priority`, `ping`, `skip_bcast_commit`, and the flow-control
interface `adjust_max_inflight_msgs` / `maybe_free_inflight_buffers` on `Raft`) are verified; just use them as
7.4 describes; so are `report_snapshot` and the snapshot path (A10), and (A12)
`set_max_apply_unpersisted_log_limit` at a leader with no snapshot pending (B48). The entry points marked
`outside_gate` (`on_entries_fetched`, `request_snapshot`, `set_batch_append`) are outside the scope of the proof;
do not call them.

Several entry points have preconditions such as `headroom`: the term and the log indices still have room below
2^64. These always hold in practice, and the caller need not worry about them.

### 7.3 How to configure it

`new_gated` checks the following and refuses to construct the node if any of them fails:

| Setting | Requirement | Reason |
|---|---|---|
| `id` | non-zero | raft-rs uses 0 to mean "no node" |
| `read_only_option` | `Safe` | `LeaseBased` depends on the clock and is permanently out of scope (B33) |
| `batch_append` | `false` | the spec has no message of the merged shape (B30) |
| `applied` | 0 | only starting from empty storage is supported |
| `max_inflight_msgs` | ≤ `usize::MAX / 2` | so that index arithmetic does not overflow |

Initial membership: voters only, no learners, not in a joint state, no `auto_leave`; it contains this node and
does not contain node 0. The initial member set also serves as the "universe": later membership changes can
only add or remove nodes within this set (B34).

The remaining settings (`pre_vote`, `check_quorum`, `priority`, `max_size_per_msg`,
`disable_proposal_forwarding`, `skip_bcast_commit`, group commit, etc.) are within scope whatever their values;
so is `max_inflight_msgs`, subject only to the overflow bound in the table above (flow control changes no
protocol state; `port-audit.md` §3.3, §6.9).

### 7.4 What the caller must ensure

The port cannot check the following, so only the caller can ensure them. Most are raft-rs's own usage
requirements, written down as preconditions. Some come from the scope of the proof instead (the rows of §5.3):
raft-rs allows the usage, and the certificate does not cover it. Examples are the initial node set (items 4 and
5) and sending only after persisting (item 11).

1. **The order of Ready handling (B23).** After getting a Ready, first write the hard state and the new log
   entries to storage, then send the messages, then call `advance`. When a leader is elected, raft-rs asserts
   that its log is already persisted, and that assertion relies on this order.
2. **Storage must be reliable.** Log entries read back exactly as written (`persist_storage_ok`), and reads
   of an existing range return synchronously, never reporting "temporarily unavailable" (`synchronous`). This
   is a trusted part; see 7.6.
3. **Apply configuration changes in order (A9).** When the committed log contains a configuration entry, apply
   it by calling `apply_conf_change_v2` before `advance`, in log order (`apply_ok`). (2026-10-07: TiKV
   skips a conf entry its apply worker rejects, without calling `apply_conf_change`; raft-rs is fine
   with that, but the spec has no "refused by the host" apply yet. See findings.md, second pass.)
4. **Configuration changes that can be applied (A9, B35).** One change at a time in a stable configuration
   (a voter added or removed, a learner added, a voter demoted, a learner promoted), or a joint entry (several
   changes, or an explicit / implicit transition) followed by a leave; the nodes must belong to the initial
   set. Since fix F5/F6 (2026-11-01) a leader may apply its own removal or demotion, or a leave of a joint
   configuration whose incoming half it is not in: it steps down in `post_conf_change` (before the fix raft-rs
   crashed at the next persist or commit, Findings 5 and 6 in findings.md). A change the changer refuses (the
   last voter removed, a simple change while joint, a leave while stable) comes back as raft-rs's error and
   counts as applied; the configuration is untouched. A node that has applied its own removal may keep
   running as a follower; since fix F7 its `campaign()` is a no-op (B36 deleted).
5. **Configuration change proposals (B34).** The nodes that `propose_conf_change` names must belong to the
   initial set; the shape (a voter change, a joint entry of voter changes, a leave) is checked at the boundary.
6. **The context of read requests (B32; B31 deleted by fix F9).** It must be non-empty. Since fix F9 it may repeat;
   before, it had to be unique within one leader term (raft-rs's own documented requirement).
7. **The range of `advance_apply_to(idx)`.** `applied ≤ idx ≤` the last committed entry already handed to you.
8. **The group ids passed to `assign_commit_groups` are greater than 0 (B27)**, as the upstream docs require.
9. **Compaction and snapshots (A10).** Compact the storage only up to the applied index (raft-rs's `compact`
   contract; the port's `compact` asks for at most the last index) and only through the storage's own `compact`;
   the compacted entries are the replay's (A14 H3: the store models only what it holds). As a formula (A23,
   `compact_host_ok`): the stored window's new start is at or below the applied index and at or below the commit
   index of the persisted hard state; under it a compaction keeps the invariant and the view
   (`theorem_compact_keeps_wf`), and no later call rewrites a compacted position
   (`theorem_step_keeps_compacted`). Apply a Ready's snapshot
   to the storage (`apply_snapshot`) before its entries and hard state (raft-rs's order), passing the snapshot the
   Ready handed you (the storage contract records its position and term). Since fix F8 a `tick` or `campaign` may
   come before a persisted snapshot is applied (B39 deleted; raft-rs's `hup` aborted there, Finding 8). The hard
   state you persist is the one the Ready gave you, persisted after
   the entries it covers (B42), and the storage's `ConfState` is the configuration at the persisted commit
   index (B41: what a snapshot you send carries; a host that applies committed entries before taking the next
   Ready satisfies it). Every Ready that carried a snapshot reaches `advance` / `on_persist_ready` (B43;
   `advance_checked` decides it). Do not modify internal state directly through `mut_store` / `mut_prs`
   beyond these storage calls.
10. **Snapshots you deliver (B40).** A `MsgSnapshot` handed to `step_checked` carries the snapshot its sender
   built: the boundary checks the position, the term and the presence of a configuration; the ghost prefix
   and the configuration's shape are the sender's (B41).
11. **Crash and restart (A11).** Send a Ready's messages only after it is persisted (`advance`, or
   `advance_append` / `on_persist_ready`): item 1's order is what makes every message you ever sent part of a
   certificate that survives a crash (B45). To restart, build the node with `new_from_store` from the store
   as you persisted it, with `applied` set to your state machine's applied index and the `ConfState` you
   stored when you applied the last configuration entry (B46, B47); the constructor refuses a store the node
   cannot have persisted (`StoreInvalid`). (A13) The certificate is a ghost argument; how a host discharges it
   is `RawNode::lemma_restart_cert_of_store`: a certificate the node handed out, plus the store holding its
   hard state and log, the stored `ConfState` being its applied configuration, and an applied index not past
   a configuration entry it has not applied, give `restart_cert_ok`. Those hypotheses are the whole of the
   host's part. The node comes back as a follower with the persisted term, vote,
   commit index and configuration, which the spec reads as one `LStepAside`. raft-rs's leader-side early
   send (`Ready.messages` before persisting) is outside the gate. (A13) The same holds for the
   `LightReady` that `advance` / `advance_append` returns: store its commit index (if any) before sending
   its messages. raft-rs itself does not ask for this (its `LightReady` says the commit index need not be
   stored); it is this proof's contract, because the LightReady has a certificate of its own
   (`light_certified`: its messages are recorded in it, and its hard state carries that commit index), so a
   crash after the store resumes from it.
12. **Serve a read only once it is applied (A13).** A `ReadState { index, request_ctx }` from a Ready means
   the read with that context may be served at `index`: answer it from the state machine only after the
   host has applied at least up to `index` (raft-rs's documented usage). The proof guarantees the index (7.1);
   the wait is the host's.

### 7.5 What the proof does not cover

| Out of scope | Reason | Plan |
|---|---|---|
| `request_snapshot` (a follower asking for a snapshot) | its progress state is not modeled, and the snapshot it asks for replaces a matching log, which the spec does not allow (`spec/raft-spec.md` §9.2) | not scheduled |
| restarting from a store that lost entries the application applied (a leader that applied unpersisted entries, then crashed) | the certificate cannot describe an application ahead of the log it restarts from. Since fix F1 (2026-11-02) a restart with the applied index above the stored commit index is inside when the store holds the applied entries, and raft-rs no longer aborts in either case | not scheduled |
| a leader applying its own removal or demotion | raft-rs crashes (Findings 5 and 6) | needs a change to raft-rs, so set aside under the "do not modify raft-rs" principle; a follower's own removal or demotion is covered since 2026-09-27 (a change the changer refuses, such as removing the last voter, is inside: raft-rs's error, read as a no-op apply) |
| pre-votes whose term is 2 or more above this node's and whose commit position could advance this node | the spec is stricter than it needs to be; dropped at the entry point (B26, narrowed by one step on 2026-09-24) | the proof work for removing the term guard of `LLearnCommit` is tracked separately (roadmap.md) |
| clock-based reads, `batch_append`, asynchronous log reads | not modeled | LeaseBased never; asynchronous log reads were left out of A10 (the storage contract now makes them a local change: `Storage::entries` may defer and `on_entries_fetched` resumes) but are not scheduled; `batch_append` not scheduled |
| liveness | the method itself proves only safety | not planned |

### 7.6 Trusted parts (not verified)

- **The storage implementation** (in TiKV, `PeerStorage` on top of RocksDB): used only through the contract
  of the `Storage` trait.
- **Encoding and decoding of configuration changes**: a fixed-length format written by the port itself;
  `parse_conf_change_v1/v2` is used through its contract.
- ~~**The change computation in `Changer::simple` / `enter_joint` / `leave_joint`**: trusted contracts~~
  Verified since 2026-10-01 (`port-audit.md` §6.20, the Changer fold): the fold over the singles, its three
  entry points and the invariant check are verified, and the gated wrappers are plain calls. The 2026-09-30
  audit had found `enter_joint_gated`'s `Add` clause wrong for an entry that removes and re-adds an old
  learner; the clause was corrected, tested against the real Changer (`scripts/bench/raftrs/conformance/`),
  and is now proved. (`confchange::restore` is verified since A11-2.)
- ~~**The storage's `compact`, `apply_snapshot` and `snapshot`** (A10, `MemStorage`): trusted bodies with
  contracts~~ Verified since 2026-10-17 (A16): the three bodies are checked against their contracts (what the
  store holds afterwards: the window, the snapshot's position and term, the configuration; since A14 H3 nothing
  about a history, and the snapshot's ghost prefix is the sender's view, not the store's). What stays trusted is
  the host's part (B41, B42, and item 9 of 7.4: when and how far it compacts). Since A23 a compaction within
  those bounds is proved to keep the node's invariant and its view (`theorem_compact_keeps_wf`, `compact.rs`).
- ~~**Construction in `Raft::new`**: a trusted contract~~ Verified since A11-2 (2026-09-28): the constructor's
  body (the literal, the configuration restored through `restore_gated`, the hard state loaded, the applied index
  set, the closing reset) is verified, so no abort between a store and a running node is trusted; what stays
  trusted on that path is the Changer's arithmetic (above). `RawNode::new`, the ungated constructor the
  harness uses, is verified since A13 and promises only the node's shape (`Raft::wf`), not `wf()`; the
  certificate's entry points are `new_gated` and `new_from_store`.
- **Low-level wrappers such as protobuf accessors and hash-map keys** (the `external_body` functions in
  `eraftpb.rs` and `shims.rs`, and `MajorityConfig::extend_from`): each performs a single field read/write or
  container operation.
- **Two capacity `debug_assert`s** (`inflights.rs`), active only in debug builds.
- **Thin trusted wrappers**: `Config::validate` (its checks stated as the postcondition), `campaign` (the
  byte-string tag mapped to `CampaignType`; `campaign_kind` is verified), `tracker::clear`, `util::iter`,
  `inflight_buffers_size`, and `with_default_logger` (no postcondition).
  (`handle_snapshot` and `handle_snapshot_status` are verified since A12.)

All remaining code is checked by Verus. The other functions marked `external_body` all belong to the areas that
7.5 puts out of scope, and they come in two kinds. Functions of the first kind have the precondition
`requires false` or `outside_gate`, so verified code cannot call them at all (the wrap-up of read requests after a
membership change, and the RawNode entry points listed above under "do not call"; the two joint paths of the
changer carry trusted contracts since A9-2, like the simple one).
Functions of the second kind have a contract that guarantees only `wf`, not the invariants the proof needs
(`request_snapshot`, asynchronous log fetching, and `mut_prs` / `mut_store`, which modify internal state
directly beyond the storage calls of 7.4 item 9); once verified code calls one of them, the invariants can no longer be re-established, so the
verifier forces us to prove that these call sites are unreachable within scope. A caller that invokes them
directly leaves the scope of the proof.

*History: on 2026-09-08 we decided to "move everything that can be moved into the verified region", which
produced the three checked entry points `step_checked` / `new_gated` / `advance_checked` (A3); A5 turned every
abort into a proof obligation; A8 and A9 each added caller contracts (items 3–6 of 7.4).*

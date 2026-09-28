# Findings in tikv/raft-rs from the verified port

Status as of 2026-09-24. Upstream reference: tikv/raft-rs `0.7.0`, commit `ad13f3d9` (2026-05-13).
Ledger with the verification details: `port-audit.md` §5–§6. Witness tests:
`scripts/bench/raftrs/origbench/tests/witness_0b1.rs` (run against the upstream checkout with
`cargo test --release --test witness_0b1`).

## How a finding is made, and what "found by verification" means here

The port of raft-rs is verified in Verus with a ghost-log refinement proof against a TLA+-derived
Raft spec. Since 2026-09-22 every `fatal!` / `panic!` / `assert!` in the verified region is a proof
obligation (`shims::abort` carries `requires false`). For each abort the verifier either proves it
unreachable from the surrounding logic, or forces us to write down the precondition that makes it
unreachable. When that precondition cannot be discharged from the code and lands on a public entry
point, the site is **flagged**: the verifier has produced a statement of the form "this call aborts
unless X" that the code itself does not guarantee.

Whether ¬X is actually reachable is a separate step. A model checker bundles both into one
counterexample; a deductive verifier does not. So each flagged site is followed by a **witness**: a
test on unmodified upstream raft-rs that drives the public API into ¬X and observes the abort. The
verifier does the discovery; the witness is a reporting artifact that confirms reachability.

Two things this does not claim: the port's own gate (single static voter set, no snapshot, no
read index; pre-vote and priority are inside the gate since 2026-09-22) bounds what has been
examined, and none of the findings is a violation of Raft's safety invariants. Every safety
obligation inside the gate is proven.

Findings 1 and 2 are aborts the verifier flagged and witnesses confirmed. Findings 3 and 4 came
out of widening the gate to pre-vote: 3 is an abort the verifier flagged whose reachability is
already established by an upstream issue, 4 is a spec-level obligation (a proof invariant, not a
panic) that raft-rs's behaviour cannot satisfy; both are excluded from the certificate by a
recorded boundary assumption rather than hidden.

## Finding 1: first `advance()` aborts when the applied index is ahead of the stored commit index

**Status:** verifier-flagged, witnessed on upstream. Not yet reported upstream.

**Site.** `RawNode::advance` → `advance_apply_to(commit_since_index)` → `Raft::commit_apply` →
`RaftLog::applied_to` (upstream `raft_log.rs:322-336`), which aborts with
`applied({}) is out of range [prev_applied({}), committed({})]` when `idx > committed`.

**Trigger.** Construct a `RawNode` with `Config::applied` greater than the `commit` field of the
storage's `HardState`, call `ready()` once, then `advance()`.

**Why the library allows the state and then rejects it.** `Raft::new` (`raft.rs:384-388`) says so
in its own comment and deliberately skips the range check:

```rust
if c.applied > 0 {
    // at initialize, it is possible that applied_index > committed_index,
    // so we should skip the check at `commit_apply`.
    r.commit_apply_internal(c.applied, true);
}
```

`RawNode::new` then sets `commit_since_index = config.applied` (`raw_node.rs:317`). The first
`advance()` passes that value to `advance_apply_to`, which goes through the checked path and
aborts. Nothing between the constructor and the first `advance()` can raise `committed`
unless a leader's message arrives first.

**How the verifier found it.** `applied_to`'s abort became the obligation `idx <= committed`, which
propagated to `RawNode::commit_apply` as `commit_since_index <= committed` and from there into
`RawNode`'s well-formedness invariant. With the gate's `config.applied == 0` clause relaxed and
`Raft::new`'s contract refined to what its body does (`c.applied > 0 ⟹ applied == c.applied`),
verifying `raw_node` yields exactly one error: the constructor cannot establish
`commit_since_index <= committed`. The other half of the invariant, `applied <= commit_since_index`,
verifies.

**Witness.** Storage with three entries at term 1, `HardState { term: 1, commit: 2 }`,
`Config { applied: 3 }`. `Config::validate` accepts it, `RawNode::new` succeeds, `ready()` succeeds,
`advance()` panics with `applied(3) is out of range [prev_applied(3), committed(2)]`.

**Impact.** This is the documented way to reach the state. `LightReady::commit_index` is documented
as "not required to save it to stable storage" (`raw_node.rs:255-257`), while the committed
entries in the same `LightReady` are handed to the application to apply. An application that
applies them, persists its apply index, and crashes before the next synced `HardState` restarts
with an apply index ahead of the persisted commit index. Following `Config::applied`'s
documentation ("the last applied index... should only be set when restarting"), it passes that
apply index in, and the node aborts on its first `advance()`. The node cannot be restarted with
that configuration; the operator's only ways out are to lie about `applied` (re-applying entries,
which the `applied` documentation warns against) or to edit the stored hard state.

The abort is deterministic and repeats on every restart with the same inputs, so it is a
crash-loop on restart, not a transient failure. Availability, not safety: no state is corrupted.

**Who is exposed.** Users of `RawNode::advance` / `advance_apply`. TiKV uses
`advance_append_async` plus its own `advance_apply_to` with an index it computes itself, so it
is not known to hit this path; the exposure is to other raft-rs users following the documented
`ready` / `advance` loop.

**Update (A12, 2026-09-28): reached end to end through `max_apply_unpersisted_log_limit`.** The
feature's purpose is a leader applying committed entries before persisting them itself, so a leader
crash leaves exactly this state without any host mistake: the upstream witness
`restart_after_applying_unpersisted_entries_aborts_first_advance` (`origbench/tests/witness_a12.rs`)
elects a leader of three, sets the limit, has the two followers persist and acknowledge one proposal,
lets the leader apply the two committed entries with nothing of its own persisted, restarts it from its
(empty) store with `Config::applied = 2` as documented, and gets `applied(2) is out of range
[prev_applied(2), committed(0)]` on the first `advance()`. raft-rs's own comment in `RaftLog` says the
invariant `applied <= committed` "can be broken after restart if max_apply_unpersisted_log_limit > 0";
the `advance` loop does not tolerate it. The certificate refuses such a store (B49) rather than
modeling the state: with the applied configuration possibly past the persisted commit index, the spec
has no state to read it as.

**Suggested fix.** Either make `Config::validate`-time or `RawNode::new`-time policy explicit
(reject `applied > hard_state.commit`, contradicting the comment in `Raft::new`), or make
`applied_to` tolerate an initial `applied` beyond `committed` by clamping `commit_since_index`
to `committed` in `RawNode::new`. The second matches the comment's intent.

## Finding 2: a `MsgReadIndex` without entries aborts the leader

**Status:** verifier-flagged (at A2, record R2c), witnessed on upstream. Robustness-class; a
report should present it as an unvalidated-input crash, not a protocol bug.

**Site.** `Raft::step_leader`, `MsgReadIndex` arm: `m.entries[0]` (`raft.rs:2170`) and
`take_entries()[0]` in `handle_ready_read_index` (`raft.rs:2905`); the follower side indexes
`entries[0]` of a `MsgReadIndexResp` the same way (`raft.rs:2443`).

**Trigger.** Deliver a `MsgReadIndex` with an empty `entries` list to a leader that has committed
an entry in its current term. `RawNode::step` and `Raft::step` are public and validate nothing
about the message beyond its type and term.

**How the verifier found it.** The index expression produced the obligation `entries.len() > 0`.
Nothing in `step` establishes it, so it became a precondition of the verified `step` (and a check
in the port's own network-boundary validator `valid_incoming`, which upstream does not have).

**Witness.** Single-node cluster, `campaign()`, drive `ready`/`advance` until the leader's empty
entry is committed, then `step(MsgReadIndex)` with no entries: panic
`index out of bounds: the len is 0 but the index is 0` at `raft.rs:2905`.

**Impact.** The message is a network message: the code's own comment says "MsgReadIndex is also
forwarded to leader" (`raft.rs:661`), and followers forward it verbatim. A truncated or malformed
message from a peer, or a bug in a peer's or the application's encoding, crashes the leader. The
proper entry point `RawNode::read_index` always attaches one entry, so an application that only
uses it is not exposed; anything that constructs or forwards `MsgReadIndex` itself is.

Severity is low under a non-Byzantine model, where peers are trusted to send well-formed
messages. It is still a public API that panics on a well-typed input.

**Suggested fix.** Reject (drop, or return an error for) a `MsgReadIndex` / `MsgReadIndexResp`
with no entries at the top of `step`, as is already done for other malformed cases.

## Finding 3: a term-0 node that refuses a pre-vote sends a message with term 0 and aborts

**Status:** verifier-flagged 2026-09-22 (when pre-vote and priority entered the gate). Reachability
is established by upstream issue tikv/raft-rs#511 (reported by the Specula authors); no new witness
test was written. Recorded in the port as boundary assumption B25.

**The obligation.** `send()` asserts that a non-vote message carries a term ("term should be set");
with `abort` as `requires false`, the verifier asked for `self.term != 0` at the refusal branch of
`step`'s `MsgRequestPreVote` arm, where raft-rs builds the answer with `to_send.term = self.term`.
A node that has not yet seen any term is at term 0, and it refuses a pre-vote when the candidate's
log is not up to date or, at an equal last index, when the candidate's priority is lower than its
own. Grants carry the candidate's asked term and are unaffected.

**Impact.** A fresh cluster with priorities set (or with a peer whose log is behind) can panic a
node on its first incoming pre-vote. The condition is decided entirely by the receiver's own state
and the message, so it is not a safety issue; it is a crash on a reachable path.

**In the port.** `valid_incoming` refuses, at the boundary, a pre-vote a term-0 node would not
grant (the refusal condition transcribed as a spec, `prevote_refused_at_term0`); the verified region
never reaches the abort. The certificate therefore covers term-0 nodes only for pre-votes they
grant.

**Suggested fix.** Answer a refused pre-vote with `max(self.term, 1)`, or skip the term assertion
for pre-vote responses, as etcd does (etcd sends `m.Term = r.Term` and its `send` does not assert
on term 0 for `MsgPreVoteResp`).

## Finding 4: commit-by-vote from a higher-term pre-vote undermines the stale-append shortcut

**Status:** verifier-flagged at the spec level 2026-09-22; not a panic, no witness test. Analysed
by hand as not a safety violation; excluded from the certificate as boundary assumption B26.
2026-09-24: the spec's pre-vote machinery was replaced by a general `CommitInfo` message
(`LShareCommit` / `LLearnCommit`); the guard now reads `info_term <= current_term` on
`LLearnCommit`, where a pre-vote request's `info_term` is the asker's own term (`m.term - 1`), so
B26 narrowed to pre-votes asked from more than one term above the receiver. Dropping the guard is
a separate proof project (roadmap.md: the false acknowledgement breaks the term-ordered
commit-transfer induction and `VotesAgree`, and A9's `TermConfigOk`).

**The obligation.** raft-rs runs `maybe_commit_by_vote` on the refusal branch for both
`MsgRequestVote` and `MsgRequestPreVote`, and a pre-vote never moves the receiver's term. So a
follower at term `t` that refuses a pre-vote from a candidate at term `T > t` adopts the candidate's
commit position `c` whenever its own entry at `c` has the carried term. The spec action that models
this (`LCommitByVote`) carries the guard `vote_term <= current_term`, and the safety proof's commit
invariant (`ServerCommitPrefix`: a node's committed prefix was committed by some term at most its
own) needs that guard. The verifier refused the port's call with `m.term > self.term`.

**Why the guard matters.** `handle_append_entries` answers an append whose `index` is below the
follower's commit index with a success at `index = committed`, without looking at the log (the
"stale append" shortcut). That answer is justified only if every leader at a term at or above the
follower's has the follower's committed prefix in its log. A commit inherited from a candidate at
term `T` may have been committed at a term `u` with `t < u`; a leader at a term in `[t, u)` need not
have those entries. Such a leader would then record a match it does not have. Trying to drop the
guard in the spec confirmed this: the proof of `ResponsesAgree` (success responses agree with the
answered leader's log up to the reported match) breaks at exactly that branch.

**Impact.** We believe safety is preserved: a leader at a term between `t` and `u` cannot assemble a
commit quorum that includes the follower's spurious acknowledgement, because the quorum that
elected the term-`u` leader intersects it in a genuine acknowledger whose log would then have to
be at least as new as the leader's. This argument is not mechanised. The observable effect is a
replication stall: the leader believes the follower matches up to `c`, every probe above `c` is
refused and every probe below `c` is answered with `c` again, until the leader learns of the
higher term and steps down.

**In the port.** `valid_incoming` drops a pre-vote from a higher term whose commit position the
node would adopt (`would_commit_by_vote`); pre-votes that would not move the commit index pass.
The spec keeps its guard.

**Suggested fix.** Restrict `maybe_commit_by_vote` to messages whose term is at most the receiver's
(real votes and vote responses after the term prelude), or answer the below-commit append with
the log check instead of the shortcut when the commit index was advanced by a vote.

## Finding 5: a leader that applies its own removal aborts on the next persisted entry

**Status:** witnessed on upstream by the differential harness (2026-09-24); the port reproduces
it byte for byte. Verifier-flagged 2026-09-27: once `apply_pre` admitted a node's own removal, the
`unwrap()` below failed its precondition, and the precondition that discharges it lands on
`RawNode::apply_conf_change_v2` (a leader does not apply its own removal: gate row B35, narrowed
that day from "no node" to "no leader"). Not yet reported upstream.

**Site.** `Raft::on_persist_entries` (upstream `raft.rs:1077`): `self.mut_prs().get_mut(self_id).unwrap()`.
After `apply_conf_change` applied a `RemoveNode(self)` at the leader, `post_conf_change` returns
early ("This node is leader and was removed or demoted ... TODO(tbg): step down") and the node
stays leader with no `Progress` of its own. The next entry it appends and persists (any proposal
it still accepts, or the heartbeat-driven bookkeeping) reaches `on_persist_entries`, whose
`unwrap()` on the missing progress aborts the process.

**Witness.** `scripts/bench/raftrs/diff.sh`'s cfg 5 with the guard lifted:
`DIFF_ALLOW_SELF_REMOVAL=1 DIFF_N=3 DIFF_CFG=5 DIFF_SEED=1 origbench` panics with
`called Option::unwrap() on a None value` at `raft.rs:1077:54` (seeds 1–3 of n=3, seeds 1–3 of
n=5); the port's binary panics at the same call. The harness therefore never proposes the
current leader's removal (the guard), and the port's `apply_pre` keeps it outside the gate.

**Suggested fix.** Either step down when the applied configuration no longer contains the leader
(the `TODO(tbg)` upstream already names it), or make `on_persist_entries` tolerate a missing own
progress (`if let Some(pr) = ...`), which is what `maybe_commit_by_vote`'s neighbours do.

**Which abort comes first.** The candidate entry from 2026-09-22 named `maybe_commit` as the
aborting site; in the harness's runs `on_persist_entries` is reached first (a new entry is
persisted before any response arrives). Both are reachable: when an entry appended before the
removal was applied is still uncommitted, the next response reaches `maybe_commit` first
(Finding 6).

## Finding 6: a leader that applies its own removal aborts on the next commit

**Status:** verifier-flagged 2026-09-27 (the same admission as Finding 5; the site is the
`unwrap()` the candidate list had named since 2026-09-22), witnessed on upstream. Not yet
reported upstream.

**Site.** `Raft::maybe_commit` (upstream `raft.rs:945`): `self.mut_prs().get_mut(self_id).unwrap()`
after the commit index advanced. The leader applied `RemoveNode(self)` and kept its office with no
`Progress` of its own (as in Finding 5); an entry it appended before the removal was applied is
still in flight; when the responses for it complete a quorum of the new configuration,
`maybe_commit` advances the commit index and aborts on the missing progress.

**Witness.** `scripts/bench/raftrs/origbench/tests/witness_a9.rs`,
`removed_leader_aborts_in_maybe_commit_on_next_quorum`: three voters; the leader commits its
term's entry, proposes its own removal (index 2) and then a command (index 3); node 2's answer
commits the removal, the application applies it (the node stays leader, `promotable()` is false);
the answers of nodes 2 and 3 for index 3 then abort with `called Option::unwrap() on a None value`
at `raft.rs:945:18`.

**Suggested fix.** The same as Finding 5: step down when the applied configuration no longer
contains the leader, or tolerate a missing own progress here as `maybe_commit_by_vote`'s
neighbours do.

## Finding 7: a removed node asked to campaign aborts on winning

**Status:** verifier-flagged at A2 (`hup` carries a port-added `requires promotable`, recorded as
a candidate "non-voter receiving MsgHup" since 2026-09-22 with no end-to-end path); reachable
since 2026-09-27, when a follower's own removal came inside the gate; witnessed on upstream. The
port refuses `MsgHup` at a non-promotable node in `valid_incoming` (gate row B36). Not yet
reported upstream.

**Site.** `Raft::become_leader` (upstream `raft.rs:1256`): `self.mut_prs().get_mut(id).unwrap()`.
Upstream `hup` does not check `promotable` (etcd's does: "is unpromotable and can not campaign";
raft-rs checks it only in `tick_election` and for `MsgTimeoutNow`), so `RawNode::campaign()` on a
node that applied its own removal starts an election. The remaining voters may grant it (the tally
counts their votes; the candidate's own vote is not needed), and `become_leader` unwraps the
winner's own progress, which the removal deleted.

**Witness.** `witness_a9.rs`, `removed_follower_campaign_aborts_on_winning`: the leader proposes
and commits its own removal, steps down on a higher-term heartbeat before applying it (the host
contract's way), applies it, is asked to `campaign()`, becomes a candidate, and aborts with
`called Option::unwrap() on a None value` at `raft.rs:1256:36` when the second vote arrives.

**Suggested fix.** Check `promotable` in `hup`, as etcd does.

## Finding 8: a campaign after a persisted, unapplied snapshot aborts

**Status:** verifier-flagged at A10-2 (the port's `has_unapplied_conf_changes` needs its scan to start
inside the store's window: gate row B39); witnessed on upstream 2026-09-28. The port refuses `MsgHup` and
`MsgTimeoutNow` at such a node in `valid_incoming` and asks `tick` / `campaign` for the applied snapshot
(`snapshot_applied`). Not reported upstream (by decision).

**Site.** `Raft::hup` (upstream `raft.rs`): `has_unapplied_conf_changes(low, high, ..)` scans the
committed, unapplied entries for a configuration entry, from `applied + 1` when no snapshot is pending
(the pending case starts at the snapshot's end, "snapshot updates configuration already"). A follower
that received a snapshot, handed it out in a Ready, had it persisted (`advance_append`, or
`advance_append_async` followed by `on_persist_ready`: `stable_snap` clears the pending snapshot) but not
yet applied (`advance_apply` still to come) has `applied` below the snapshot's index and a store that
starts right after it. The scan's `slice(applied + 1, ..)` starts below the store's first index,
`Storage::entries` answers `Compacted`, and `RaftLog::scan` treats that as fatal ("error scanning
unapplied entries"). With the combined `advance` the window does not exist; with the split-apply API
raft-rs documents (`advance_append` then `advance_apply`), an election timeout in between aborts the
node.

**Witness.** `witness_a10.rs`, `campaign_after_persisted_unapplied_snapshot_aborts`: a two-node
configuration; node 1 receives a snapshot at index 5 from node 2, persists the Ready with
`advance_append`, and is asked to `campaign()` before `advance_apply`; it aborts with
`error scanning unapplied entries [1, 6): Store(Compacted)`.

**Suggested fix.** Start the scan at `max(applied + 1, first_index)` (a snapshot's configuration is
applied when the snapshot is restored, as the pending case already assumes), or decline the campaign in
`hup` while `applied + 1 < first_index`.

## Sites the verifier flagged that are not defects

These are conditions the verifier required and that turned out to be documented host contracts or
test-only interfaces. Listed so the count is honest: seven sites were flagged in A5, two are
Findings 1 and 2; A7-2 flagged three more, two are Findings 3 and 4 and the third is a spec
coverage gap below; A7-4 flagged one more (the re-forwarding row), an input-validation item;
A7-5's reading of `try_batching` found the merge shape below, harmless upstream; A8 flagged two
input-contract items (context uniqueness, empty context), both documented upstream behaviour; A9
flagged two aborts of a leader that applied its own removal (Findings 5 and 6, one host contract,
B35) and made the `MsgHup` candidate reachable (Finding 7, refused at the boundary, B36).

| Site | Required condition | Why it is not a defect |
|---|---|---|
| `ready()`: `assert!(!has_next_entries_since(snapshot.index), "has snapshot but also has committed entries")` with a non-zero `max_apply_unpersisted_log_limit` (A12) | the limit is set at a leader with no snapshot pending (B48) | `set_max_apply_unpersisted_log_limit` has no role check; set at a follower with a pending snapshot, the next append past the snapshot makes `ready()` hand out entries above a snapshot that is not persisted and abort (upstream witness `limit_at_a_follower_with_a_pending_snapshot_aborts_ready`). raft-rs scopes the feature to a leader: `become_follower` zeroes the limit with the comment that applying unpersisted entries at a follower is not supported. Worth an API-doc note on the setter, not a bug |
| `become_leader`: `assert_eq!(last_index, persisted)` | the log is persisted when the winning vote arrives | raft-rs's own comment: vote messages are sent only after persisting the Ready that carried them (`is_persisted_msg`); violating that ordering is host misuse |
| `ready()` on becoming leader: `assert_eq!(record.last_entry, None)` | no entries-record pending when the election completes | same contract; a host using `advance_append_async` must call `on_persist_ready` before letting a vote response in. Worth an API-doc note, not a bug |
| `handle_heartbeat`: `commit_to(m.commit > last_index)` | heartbeat `commit <= last_index` | a correct leader sends `min(matched, committed)`; only a malformed message triggers it. Same class as Finding 2; could be reported together as "unvalidated network input" |
| `advance_apply_to(idx)` out of range | `applied <= idx <= commit_since_index` | documented usage contract |
| `set_randomized_election_timeout` | `min <= t < max` | `#[doc(hidden)]` test interface |
| `try_batching` with `batch_append` (A7-5) | the merged `MsgAppend` must carry entries contiguous from `index + 1` (the spec's packet shape) | the continuity check is vacuous for a queued entry-less append, so a rejection that moves `next_idx` below that message's prev yields entries starting below `index + 1` (witness `batch_append_merges_into_empty_append_at_a_different_prev`). Harmless upstream: the follower checks every entry by its own index (a matching follower already holds them, a lagging one rejects at prev), and the leader's log ends at prev at merge time so the commit cannot run past it. `batch_append` stays outside the gate (B30) because no spec packet has that shape |
| `step_follower`: re-forwarding a forwarded `MsgTransferLeader` (A7-4) | the message's term must be unset when a follower forwards it (`send` aborts otherwise) | a forwarded transfer request carries the forwarder's term and is addressed to its leader; only that leader (which handles it) or a node past that term (which ignores it) can receive it, so a follower with a known leader never sees one in a correct run. Recorded as boundary assumption B29 and refused at the boundary; same "unvalidated network input" class as the heartbeat commit bound |
| `read_only.rs`: a read context reused within one leader term (A8) | a context names one read per leader term (the spec's `served_ctxs` guard; port row B31) | raft-rs matches echoes to requests by context; a stale echo of an earlier round with the same context would be counted for the new round, so the read index could fall short of what was committed when the read was requested. Upstream documents context uniqueness as the caller's duty (`ReadState`'s doc comment: "given a unique id as request_ctx"); the certificate covers exactly that contract, stated as a `requires` of `step_checked` / `RawNode::read_index` |
| `step_leader`: a read request with an empty context (A8) | the context is non-empty (port row B32) | raft-rs never answers it: heartbeats treat an empty context as "none" and `handle_heartbeat_response` returns before counting an empty echo. Liveness only; the validator drops it |
| `step`: answer to a lower-term leader under `pre_vote` / `check_quorum` (A7-2) | the `MsgAppendResponse` it sends (not rejected, index 0, at the node's own term) needs a spec action | a spec coverage gap, not a defect: the answer claims no match; the spec's refusal action was widened so that an entry-less append at prev 0 may be answered with a refusal at 0, and the view reads a non-rejected index-0 answer as that refusal |

## Candidates not yet flagged by the verifier

Not counted as findings. They come from reading the code during the port and are recorded so
that they are examined when the corresponding feature enters the verified gate.

- **Leader removed from the voter set (chains with Specula's finding #3) -- now Findings 5 and 6.**
  Specula reproduced that a leader that removes itself from the configuration does not step down and
  reported it as a liveness issue. `maybe_commit` does `get_mut(self_id).unwrap()` on the progress map,
  which no longer contains the leader after the removal is applied; the next `MsgAppendResponse`
  then aborts rather than merely stalls. The port proved this site unreachable under the gate
  invariant "every node is a voter" until 2026-09-27, when that invariant was dropped and the
  verifier flagged the site; the invariant that remains is "a leader is a voter" (B35).
- **Non-voter receiving `MsgHup` -- now Finding 7.** `hup()` does not check `promotable` (the
  port's `requires promotable` is port-added). The end-to-end path is a follower that applied its
  own removal and is asked to campaign.

## Reporting notes

- Findings are on upstream commit `ad13f3d9`; re-check against HEAD before filing.
- Each report should carry the witness test verbatim, the panic text, and the fix suggestion.
- The story to tell is "the verifier flagged N sites and witnesses confirmed M of them reachable",
  never "we found bugs by testing".

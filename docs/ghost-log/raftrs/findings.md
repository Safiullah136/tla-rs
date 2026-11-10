# Findings in tikv/raft-rs from the verified port

Status as of 2026-10-07. Upstream reference: tikv/raft-rs `0.7.0`, commit `ad13f3d9` (2026-05-13).
Ledger with the verification details: `port-audit.md` §5–§6. Witness tests:
`scripts/bench/raftrs/origbench/tests/witness_*.rs` (run against the upstream checkout with
`cargo test --release --test witness_0b1`, and likewise for `witness_a9`, `witness_a10`, `witness_a12`,
`witness_readindex_ctx`). Finding 9 also has a witness inside TiKV's own integration tests,
`scripts/bench/raftrs/tikv_witness/` (`run.sh` clones TiKV, builds and runs it).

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
examined, and none of Findings 1–8 is a violation of Raft's safety invariants; Finding 9 is one (a
non-linearizable read), reachable only when the caller reuses a read context, which the proof forbids
as a caller contract (B31). Every safety obligation inside the gate is proven.

Findings 1 and 2 are aborts the verifier flagged and witnesses confirmed. Findings 3 and 4 came
out of widening the gate to pre-vote: 3 is an abort the verifier flagged whose reachability is
already established by an upstream issue, 4 is a spec-level obligation (a proof invariant, not a
panic) that raft-rs's behaviour cannot satisfy; both are excluded from the certificate by a
recorded boundary assumption rather than hidden.

## Finding 1: first `advance()` aborts when the applied index is ahead of the stored commit index

**Status:** verifier-flagged, witnessed on upstream. Not yet reported upstream. **Fixed and verified
2026-11-02 (fix F1, `fixes.md`)**, together with a second abort the fix work found in the same state
(below, "Second abort").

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

**Second abort (found 2026-11-02, while proving fix F1).** In the same state, a snapshot whose index
lies between the commit index and the applied index is restored (`restore` refuses only snapshots below
the commit index), and the next `ready()` aborts on `assert!(self.commit_since_index <=
rd.snapshot.get_metadata().index)` (`raw_node.rs:528`): the apply cursor starts at the applied index. It
needs a store that lacks the entry at the snapshot's position (otherwise `restore` only fast-forwards the
commit index), which is what a leader that applied unpersisted entries leaves. Witness on upstream
`ad13f3d`: `scripts/bench/raftrs/upstream_issue/restart_snapshot_below_applied.rs` (entries 1 and 2
stored, commit 2, applied 5, a snapshot at 4 from the new leader). The verifier found it as the
`RawNode` invariant "the apply cursor is at most a pending snapshot's index", once the restart allowed the
applied index above the commit index.

**Suggested fix.** Make an apply to the current applied index a no-op (`applied_to` returning before
its range check when `idx == applied`, or `advance` skipping `advance_apply_to` when nothing was handed
out): `next_entries_since` hands out nothing until `committed` catches up, so the node waits, as the
comment in `Raft::new` intends. Not tested. *Correction (2026-11-01):* this entry earlier suggested
clamping `commit_since_index` to `committed` in `RawNode::new`; that does not work, since `applied_to`
then rejects the index as below `prev_applied`. Rejecting `applied > hard_state.commit` at construction
would contradict the comment and the apply-unpersisted feature.

## Finding 2: a `MsgReadIndex` without entries aborts the leader

**Status:** verifier-flagged (at A2, record R2c), witnessed on upstream. **Fixed and verified
2026-11-02 (fix F2, `fixes.md`; the same change as PR #596).** Robustness-class; a
report should present it as an unvalidated-input crash, not a protocol bug. Reported independently
upstream as tikv/raft-rs#595 (2026-09-28, not by us), with fix PR #596 (open); our witness is from
2026-09-22 but was not published.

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

**Status:** **Fixed and verified 2026-11-02 (fix F3, `fixes.md`)**; the regression test
`fixed/f3_term0_prevote_refusal.rs` is also the first witness on upstream (it panics on `ad13f3d`).
Verifier-flagged 2026-09-22 (when pre-vote and priority entered the gate). Reachability
is established by upstream issue tikv/raft-rs#511 (reported by GuyLewin in 2023, still open; Specula
lists it as previously known); no new witness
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

**Suggested fix.** *Corrected 2026-11-02:* this entry earlier claimed that etcd's `send` does not
assert on term 0 for `MsgPreVoteResp`. It does (`raft.go`, "term should be set when sending"), and etcd
also refuses with `Term: r.Term`; etcd is not exposed because bootstrapping puts every node at term 1
(`bootstrap.go`: `becomeFollower(1, None)`). The fix made (F3): a node at term 0 does not send the
refusal, which the pre-candidate treats as a lost reply. Answering with `max(self.term, 1)` would hand
the pre-candidate a term it never reached, and a refused pre-vote at a higher term makes it step down to
that term. Upstream's #513 instead rejects term 0 at construction once the configuration is non-empty.

## Finding 4: commit-by-vote from a higher-term pre-vote undermines the stale-append shortcut

**Status:** verifier-flagged at the spec level 2026-09-22; not a panic, no witness test. Analysed
by hand as not a safety violation; excluded from the certificate as boundary assumption B26.
**Decided 2026-11-02 (the author): not a defect.** The spec is stricter than raft-rs needs, so B26 is
the spec's scope (category 3a), not a gate on a known bug; lifting it is the proof project below.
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

**Status:** fixed and verified on branch `raftrs-reports` (2026-11-01, fix F5/F6, `fixes.md`; the gate row it needed is deleted). Before that: witnessed on upstream by the differential harness (2026-09-24); the port reproduces
it byte for byte. Verifier-flagged 2026-09-27: once `apply_pre` admitted a node's own removal, the
`unwrap()` below failed its precondition, and the precondition that discharges it lands on
`RawNode::apply_conf_change_v2` (a leader does not apply its own removal: gate row B35, narrowed
that day from "no node" to "no leader"). Not yet reported upstream. Specula's PR tikv/raft-rs#584
(open) reports the same situation as a stall (the removed leader keeps suppressing elections); this
finding and Finding 6 show it aborts.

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

**Status:** fixed and verified on branch `raftrs-reports` (2026-11-01, fix F5/F6, `fixes.md`; the gate row it needed is deleted). Before that: verifier-flagged 2026-09-27 (the same admission as Finding 5; the site is the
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

**Status:** fixed and verified on branch `raftrs-reports` (2026-11-01, fix F7, `fixes.md`; the gate row it needed is deleted). Before that: verifier-flagged at A2 (`hup` carries a port-added `requires promotable`, recorded as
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

**Status:** fixed and verified on branch `raftrs-reports` (2026-11-01, fix F8, `fixes.md`; the gate row it needed is deleted). Before that: verifier-flagged at A10-2 (the port's `has_unapplied_conf_changes` needs its scan to start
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

## Finding 9: a reused read context lets a stale echo answer a read at a deposed leader

**Status:** fixed and verified on branch `raftrs-reports` (2026-11-01, fix F9, `fixes.md`: a read is queued under an id the leader assigns; gate row B31 deleted; the spec's read gained the requester's tag). Before that: verifier-flagged at A8 (2026-09-23) as the spec guard `!pending ∧ !served` on `LReadRequest`,
carried by the port as the caller precondition `read_ctx_fresh` of `RawNode::read_index` and
`step_checked` (row B31) and listed below as "not a defect" because upstream documents context
uniqueness as the caller's duty. Re-examined 2026-10-04 after finding that the sibling implementation
etcd/raft had reported the same mechanism as a bug (etcd-io/raft#392, 2026-02-28: "With
retries/duplicates, read-only index can be stale (non-linearizable)", a contributor to the Antithesis
stale-read report etcd-io/etcd#20418) and fixed it in the library (etcd-io/raft#397, merged 2026-03-09:
heartbeat contexts become unique per-leader indices, so a late echo can only validate reads that were
pending when it was sent) besides documenting the restriction (etcd-io/raft#398). raft-rs's
`read_only.rs` is the unmodified port of the old design, so the bug is present at `ad13f3d9`.
Witnessed on upstream 2026-10-04, and inside TiKV on 2026-10-07 ("Exposure in TiKV" below). Not reported
upstream (by decision). **Finding 9 is the first finding
that is a safety violation of the spec** (`ReadsLinearizable`), not an abort: a read is answered with an
index below the commit index the cluster had when the read was requested.

**Site.** `ReadOnly::add_request` inserts a request under its context unless that context is pending;
`recv_ack(id, ctx)` credits an echo to whichever request currently carries `ctx`; `advance(ctx)` pops
every request queued *up to and including* `ctx` once that one has a quorum. Echoes are matched to
requests by context alone, with no round or term distinction. A heartbeat echo of an earlier round for
context `X`, delayed in the network, therefore validates a *later* request that reused `X`, and with it
every request queued before it.

**Why that breaks linearizability.** The requests ahead of the reused `X` may have been queued at a
leader that has since been deposed. Such requests must never be answered: the heartbeat round that would
confirm the leadership cannot reach a quorum. The late echo for `X` short-circuits that check, and the
deposed leader hands out `ReadState`s at its own, stale commit index.

**Witness.** `witness_readindex_ctx.rs`, `reused_read_context_answers_a_read_at_a_deposed_leader_with_a_stale_index`.
Three nodes; node 1 leads at term 1 with commit index 1. It serves a read `X`: node 2's echo is
delivered, node 3's is held in flight. Node 1 is then partitioned; nodes 2 and 3 elect node 2 at term 2
and commit a new entry (cluster commit index 3). A read `Y` reaches the deposed node 1 (queued at index
1; its heartbeats reach nobody), and the client retries `X` with the same context. Node 3's held echo
for `X` now arrives: node 1 emits `ReadState { Y, index: 1 }` and `ReadState { X, index: 1 }` although
the cluster had committed index 3 before `Y` was requested. The control test
`fresh_read_context_leaves_the_deposed_leader_silent` repeats the run with a fresh context `Z` for the
retry: the late echo matches nothing and node 1 answers no read.

**Exposure.** The trigger needs a context reused at the same leader across rounds. raft-rs's API doc
asks for a unique context; TiKV's `Peer::retry_pending_reads` re-issues a forwarded read index with the
*same* `Uuid` after a retry interval (`components/raftstore/src/store/peer.rs`), which is the retry
pattern etcd/raft#392 describes. The TiKV analysis follows.

**Exposure in TiKV (analysis of 2026-10-06; witnessed 2026-10-07).** Read at TiKV master `c61d92c2`
(2026-10-02, the commit of `roadmap.md` §4.1); paths are relative to the TiKV tree. Verdict: every
ingredient the scenario needs is present in TiKV, and TiKV makes the consequence worse than in bare
raft-rs (item 5 below). The stale read is witnessed inside TiKV's integration framework with scripted
message faults, including the lease amplification (*Witness on TiKV* below). Whether a production
deployment meets the faults is a separate question: the trigger needs an ordering of messages that
TiKV's normal timing works against, so it requires multi-second message delays of the kind fault
injection produces.

*What TiKV supplies.* Defaults are from `components/raftstore/src/store/config.rs`: a 1 s tick, an
election timeout of 10 ticks (followers randomize in [10, 20)), a 2-tick heartbeat, a 9 s
`raft_store_max_leader_lease`, a 4-tick `raft_read_index_retry_interval_ticks`, and `check_quorum` on
unless `unsafe_disable_check_quorum` is set.

1. *Context reuse, on the follower-read path only.* A follower forwards a read index with a fresh
   `Uuid` (`propose_read_index`, `store/peer.rs:542`). While the read is unresolved,
   `retry_pending_reads` (`store/peer.rs:4292`, called from `fsm/peer.rs:2538`) re-sends it every 4
   ticks with the *same* `read.id` and the same `addition_request`. raftstore v2 does the same
   (`components/raftstore-v2/src/operation/query/replica.rs:29`). A leader's own reads always get a
   fresh `Uuid`, so the reused context is always one forwarded by a follower.
2. *The leader-side rewrite keeps the bytes equal.* On the leader, `ReplicaReadLockChecker::on_step`
   (`src/server/raftkv/mod.rs:875`) parses the forwarded context, drops `request`, and re-encodes it as
   the `Uuid` plus either `locked` or `read_index_safe_ts = start_ts`. Two rounds of the same read
   therefore produce identical context bytes whenever the lock check gives the same result both times,
   and raft-rs's `ReadOnly` (keyed by those bytes) sees a reused context.
3. *The first round must go through raft-rs's queue, which needs an idle region.* An active leader
   renews its lease ahead of expiry with a read index of its own every `check_leader_lease_interval`
   (default lease / 4; `try_renew_leader_lease`, `fsm/peer.rs:2804`, from `on_check_leader_lease_tick`,
   `fsm/peer.rs:6589`). While the lease is `Valid`, `Peer::step` answers a forwarded `MsgReadIndex`
   directly (item 4), so no heartbeat carries the follower's context and no stale echo of it can exist.
   The renewal tick returns while the region is hibernated (`GroupState::Idle`; `hibernate_regions` is
   on by default), so the lease of an idle region's leader lapses, and the first follower read after
   the region went idle takes the raft-rs path. The witness had to let the region go idle for this
   reason; with hibernation off, the leader's renewal kept the lease valid and U never reached raft-rs.
4. *A deposed leader reads through raft-rs's queue.* `Peer::step` (`store/peer.rs:2057`) answers a
   forwarded `MsgReadIndex` directly, without a heartbeat round, only while the lease is `Valid`. The
   lease (9 s) is shorter than the election timeout (10 s), so by the time a new leader exists the old
   one's lease has lapsed and every read, forwarded or local, goes into raft-rs's `ReadOnly`.
   `check_quorum` bounds how long the old leader keeps its role but does not close the window. A
   `MsgReadIndex` does not mark its sender active; a heartbeat echo does (raft-rs
   `handle_heartbeat_response`), so the stale echo itself also passes the next quorum check.
5. *Amplification through the lease.* After a ready read, `apply_reads` (`store/peer.rs:3786`) renews
   the leader lease from the last ready read's `propose_time` (`store/peer.rs:3815`, `:3835`). A local
   read wrongly confirmed at a deposed leader was proposed after the new leader existed, so the deposed
   leader gets a fresh 9 s lease from that time. During that lease, local lease reads and forwarded
   read indexes (the `Valid` shortcut of item 4) are also answered from its stale state.

*Who the victim is.* `ReadOnly::advance(ctx)` pops every request queued up to and including `ctx`. The
reused request U itself is answered linearizably: its client invoked it while the old leader still led,
and the index it receives is at least the commit index at that time. The stale answer goes to a
*different* read Y that the deposed leader queued *before* the reused U.

*A step-by-step example.* Three voters: L (leader at term 2, commit index `c`), F and B. Region idle,
so L's lease has lapsed. Times are in seconds with the defaults above. Each message is delayed or dropped
independently (the asynchronous network of the spec and of the raft-rs witness); the next paragraph
discusses what TiKV's transport adds.

| t | Event | Effect |
|---|---|---|
| 0 | A client sends a follower read to F; F forwards `MsgReadIndex` with context U to L | L's lease is not `Valid` (items 3, 4), so the request enters raft-rs: `add_request(U)`, acks {L}; heartbeats with context U go to F and B |
| 0.01 | F's echo arrives | acks {L, F}, a quorum of 3: U is answered, `MsgReadIndexResp(U, c)` goes to F |
| 0.01 | B sends its echo h = `MsgHeartbeatResponse(term 2, ctx U)` | h is **held** in the network |
| 0.01 | `MsgReadIndexResp(U, c)` to F | **dropped** (or delayed past F's retry), so F's read stays unresolved |
| 0.5 | L's outgoing links fail | F and B stop hearing L |
| 4 | F's retry r = `MsgReadIndex(U)` (item 1) | r is **held** in the network. F retries again at 8, still to L (held behind r on the same link); once U is re-queued at L, a further copy is ignored while U is pending. F stops sending to L when it joins term 3 |
| 8 | L's quorum check | passes: F echoed during the last interval |
| ≈11 | B and F time out (> 10 ticks without L); B wins term 3 with F's vote, commits its no-op and a client write W (`k := v2`), and the client is acknowledged at ≈12 | B's vote request to L, if it arrives, is ignored: L is a leader within `election_elapsed < election_timeout` (raft-rs's `in_lease` rule) |
| ≈13 | A client whose region cache still names L sends `Get(k)` to L | lease lapsed, so `read_index` with a fresh `Uuid` Y: raft-rs queues Y with read index `c`, which lacks W; its heartbeats reach no one |
| ≈14 | r arrives at L | lease still lapsed; the rewrite gives the same bytes (no locks); `add_request(U)` succeeds because raft-rs does not remember that U was answered at t = 0.01; U is queued **after** Y with acks {L} |
| ≈14.1 | h arrives at L (term 2 = L's term) | `recv_ack(B, U)`: acks {L, B} is a quorum; `advance(U)` pops Y and U. Y becomes `ReadState(Y, c)`, U a response to F |
| ≈14.1 | TiKV `apply_reads` | `Get(k)` is served at index `c` and returns the old value, although W was acknowledged at ≈12, before the `Get` was sent at ≈13: **a stale read**. Then the lease is renewed from Y's propose time (item 5): L serves lease reads from its stale state until ≈22 |
| 18 | L's next quorum check | passes, because h marked B active (item 4); L keeps its role until a term-3 message reaches it |

*Why TiKV might hit it, and why it is unlikely.* The example needs four faults at once: (a)
`MsgReadIndexResp` to the follower lost; (b) the follower's retry r delayed by about 10 s; (c) a
first-round echo h delayed even longer; (d) a client that still routes to the old leader in the window
of at most about two election timeouts before `check_quorum` or a term-3 message removes it. TiKV's
timing works against (b): the follower retries 4 s after the answer was lost, while a new leader needs
at least 10 s of silence. Without an extra delay, the reused U therefore enters the queue before any
read Y that could observe the new leader's writes, and only U, which is safe, is answered. TiKV sends
raft messages over one gRPC/TCP stream per store pair, so a held message also holds everything sent
after it on the same link. In the 3-voter example this is consistent for r (F sends L only copies of
r, then nothing once it follows B), but h shares B→L with B's later term-3 messages. Those come right after h when the stall
ends, and if L processes them in the same batch as h, before the Ready, the outcome depends on how
`apply_reads` treats a leader read after a role change; that path is not analysed here. With 5 voters
the FIFO constraint can be met cleanly: the new leader is a node whose link to L is down (its messages
dropped, not held), and the held echoes come from followers that send L nothing after them. We have not
checked whether TiKV's gRPC keepalive tears down a stalled connection, which would drop the held
messages instead of delivering them late. The pattern is the one Antithesis found in etcd: partial
partitions, a stalled connection that later delivers its backlog, or a paused process.

*Witness on TiKV (2026-10-07).* `scripts/bench/raftrs/tikv_witness/test_read_index_ctx_reuse.rs` is a
module of TiKV's integration tests (`tests/integrations/raftstore/`, `test_raftstore::new_node_cluster`,
raftstore v1); `run.sh` clones `c61d92c2`, registers the module and runs it. TiKV's code is unchanged.
Configuration: three stores, 50 ms ticks, a 40-tick (2 s) election timeout, lease 1.95 s
(`configure_for_lease_read`), hibernation and `check_quorum` on (the defaults). The script follows the
table above, with the times compressed:

1. Write `k1 = v1` with store 1 (L) leading, then wait 12 s so that the region hibernates and L's lease
   lapses (item 3).
2. A follower read at store 2 (F) is forwarded as U and enters raft-rs at L. A receive filter at L lets
   F's first `MsgReadIndex` for each context through and holds later ones (r); it holds store 3's (B)
   heartbeat echoes that carry a context (h). A filter at F drops `MsgReadIndexResp` (fault a). L
   answers U after F's echo, and F retries U with the same context; the test waits for a held r and a
   held h carrying U.
3. L is cut off: its outgoing messages are dropped, and its receive filter drops everything except
   messages the test releases. A `MsgTimeoutNow` is delivered to B in L's name. It stands in for the
   election a partition would cause and makes it fast, so that the new leader is elected well inside
   L's check-quorum window. L never sent it, so L's lease is not marked suspect, as after a real
   partition. B wins term t + 1 with F's vote and the test writes `k1 = v2` at B, which is acknowledged.
4. Y, a read-index `Get(k1)` at L (which still reports itself leader), is sent after W's
   acknowledgement and stays pending. Then r is released (U is re-queued after Y), then h.

Results, 12 runs of the witness: Y returns `v1` every time, from L at term t, about 150 ms after B at
term t + 1 acknowledged `v2`; a lease read at L right after also returns `v1` (item 5's amplification:
L renewed its lease from Y's propose time). Control (`test_without_stale_echo_deposed_leader_answers_no_read`,
the same run without releasing h), 6 runs: Y stays unanswered, so the stale echo is what confirms it.
A first attempt with a 1 s election timeout got `stale command` for Y instead: L's check-quorum
stepped it down before the release, which is the window (d) of the previous paragraph.

What the witness does not show: that production meets the faults. The message holds, the lost response
and the fast election are scripted; the analysis above of how TiKV's timing and transport work against
them stands.

**In the port.** `read_ctx_fresh` is a `requires` of `RawNode::read_index` and of `step_checked` for a
forwarded `MsgReadIndex`; `valid_incoming` cannot check it, so the caller carries it. The spec's
`served_ctxs` records every context answered in the current leader term; a reused context fails
`LReadRequest`'s guard, and the proof's `ReadsLinearizable` theorem holds only under it.

**Suggested fix.** etcd-io/raft#397's design: give each read request a per-leader sequence number, carry
that number as the heartbeat context, record per follower the highest number echoed, and confirm a
request when a quorum has echoed a number at least as large. Then a late echo cannot validate a request
queued after it was sent, and duplicate client contexts are harmless.

**How the verifier found it (the refinement route, step by step).** All three steps happened in the A8
commit `a20b2657` (2026-09-23).

1. *The safety proof demanded the guard.* `ReadsLinearizable` says a read is answered with an index no
   smaller than the commit index at the moment it was requested. Its inductive invariant is that the
   echoes credited to a request were all sent after the request was queued. The spec's echo action,
   `LReadRecvAck`, can attribute an echo only by context, so the invariant holds only if a context names
   one request per leader term. Hence `LState` gained `served_ctxs`, the contexts answered in the current
   term, and `LReadRequest` gained the guard `!pending ∧ !served`. The guard was written for the proof,
   not copied from the code.
2. *The coupling found nothing in the code to map it to.* `pending_reads` maps to
   `read_only.pending_read_index`; `served_ctxs` maps to nothing, because raft-rs does not record which
   contexts it has answered (`port-audit.md` §6, A8: "raft-rs does not record which contexts it has
   already answered"). The port shadows it with the ghost variable `served_g`.
3. *Closing the segment failed on the served half.* The read-request path must close an `LReadRequest`
   segment, which needs the guard. The `!pending` half follows from `add_request`'s `contains_key`
   check; the `!served` half follows from nothing, since no code path checks it. The verifier reported the
   unprovable precondition. That is the finding: raft-rs lacks the state and the check without which
   its reads are not linearizable.

What followed was triage, not verification: the precondition was moved to the public entry points as a
`requires` (`read_ctx_fresh`), and the `ReadState` doc comment ("e.g. given a unique id as request_ctx")
was taken as upstream's statement that uniqueness is the caller's duty. The row's own text already named
the consequence ("the read index may then lag behind the commit length at request time"), i.e. a stale
read, but no witness was written. Finding 4 has the same shape (a spec guard the safety proof needs,
unprovable from the code); there the hand analysis was recorded, here the doc comment was trusted.

**The etcd/raft correspondence.** raft-rs's `read_only.rs` is a line-for-line port of etcd/raft's
`read_only.go`, including the doc comment. On etcd's side:

| Date | Item |
|---|---|
| 2025-07-29 | etcd-io/etcd#20418 "Stale reads caused by process pausing": an Antithesis run observes a member serving reads and writes while its revision has not progressed. |
| 2026-02-28 | etcd-io/raft#392 "With retries/duplicates, read-only index can be stale (non-linearizable)": the `readOnly` queue `[bad; good-duplicate]` is validated as a whole when the duplicate's late echo arrives; a test reproduces it; named as a contributor to #20418. |
| 2026-03-09 | etcd-io/raft#397 merged: heartbeat contexts become unique per-leader indices; each follower's highest echoed index is tracked; a request is confirmed when a quorum echoed an index at least as large. Backwards compatible, since only the leader's behaviour changes. |
| 2026-03-10 | etcd-io/raft#398 merged: documents that `ReadIndex` must not be retried with the same `rctx` (and the author notes duplicated `MsgReadIndex` over UDP would also be a bug). |
| 2026-09-23 | Our A8: the verifier flags the same mechanism as the unprovable `!served` guard; triaged as caller contract B31. |
| 2026-10-04 | Reading etcd/raft's tracker for sibling bugs surfaces #392; B31 reclassified as Finding 9; witness written and run on upstream raft-rs; TiKV's `retry_pending_reads` found to reuse the `Uuid`. |
| 2026-10-06 | TiKV exposure analysed from the code at `c61d92c2` (above, "Exposure in TiKV"): all ingredients present, the lease renewal amplifies the stale read; the trigger needs multi-second message delays. |
| 2026-10-07 | Witnessed inside TiKV's integration tests (`scripts/bench/raftrs/tikv_witness/`): 12/12 stale reads at the deposed leader, the lease amplification confirmed, control 6/6; found on the way that an active leader's lease renewal keeps the first round off raft-rs's queue, so the exposure needs a hibernated region. |

Two points of comparison. etcd's maintainers did not treat the doc comment as a defence: they fixed the
library first and documented the restriction second. And our discovery was independent of theirs, seven
months later and without knowing of it, by a proof rather than by a fuzzer; the proof also says exactly
which state is missing (`served_ctxs`) and therefore what a fix must track.

**Triage rule from this finding** (applies to the whole B-table). A verifier flag whose consequence is a
violation of a spec safety property, rather than an abort, is a finding regardless of what upstream
documentation says; the caller contract may remain as a `requires`, but it is an annotation on the
finding, not a reason to close it. A flag closed as a caller or host contract must be checked against
(a) the main user's code (TiKV: does it satisfy the contract?) and (b) the sibling implementation's
tracker (etcd/raft: has the same mechanism been reported?). The caller-contract rows B23, B34, B37, B41,
B42, B45, B46, B47 and B49 are to be re-examined under this rule.

## Finding 10: a single-voter leader's early send outlives a crash that loses its new term

**Status (2026-11-09):** found while designing the proof that lifts B45 (leader early send) into the gate;
witnessed on upstream; fixed and checked on upstream (patch f10). Not flagged by the verifier yet: the proof
that would flag it is not built. Not reported upstream. A Raft safety violation (state machine safety at a
learner), the second after Finding 9.

**What happens.** raft-rs lets a leader send its Ready's `messages()` before persisting the Ready
(`raw_node.rs`, `rd.is_persisted_msg = raft.state != StateRole::Leader`). This follows the Raft thesis
§10.2.1: the leader writes its log in parallel with replication, and counts itself in a commit quorum only
after its own write. The crate's docs list `messages()` as step 1 of handling a Ready, before persisting. Their
asynchronous-write rules require only that `persisted_messages()` wait for the writes.

A single voter wins its election inside `campaign()`, so the Ready that carries its first appends also carries
the new term's hard state (term, vote), not yet persisted. The scenario:
1. The leader sends those appends to a learner, and the learner keeps the entries under the new term.
2. The node crashes before its fsync and restarts at the old term.
3. It campaigns into the same term again and appends different entries at the same indices.
4. The learner's log-matching check sees equal (index, term) pairs and keeps the first incarnation's entries.
5. Both nodes commit and apply different entries at one index.

In a cluster with more than one voter, this cannot happen. A candidate's vote requests are persisted messages,
so its term is durable before it can win.

**Witness** (`scripts/bench/raftrs/upstream_issue/leader_early_send_single_voter.rs`, run by `run.sh`).
- Setup: voter 1, learner 2, MemStorage.
- Host: raft-rs's documented asynchronous-write loop:
  1. send `messages()` at once;
  2. write the Ready into the storage's cache;
  3. call `advance_append_async`;
  4. keep stepping messages.
- Trace:
  1. Campaign, propose X. The probe append (the no-op) leaves early.
  2. The learner acknowledges; the append of X leaves early.
  3. The node crashes before the first fsync and restarts from the durable state, which holds nothing of term 1.
  4. It campaigns into term 1 again and proposes Y.
- Result on `ad13f3d9`: the leader applies Y at (2, 1), the learner applies X at (2, 1)
  (`evidence/finding10-witness-ad13f3d9.txt`).

**Fix f10** (`scripts/bench/raftrs/upstream_issue/patches/f10-leader-messages-wait-for-a-new-term.patch`).
A Ready that changes the term or the vote hands out its messages as persisted messages, even on a leader. It
reuses the condition that already sets `must_sync`.
- Leader early send stays for every other Ready.
- This is the rule etcd's documentation states for hosts: no message before the latest HardState is persisted;
  entries of the same batch may still be in flight.
- Check (`run_fix.sh`): raft-rs's suite passes (271 passed, 0 failed), and two regression tests pass
  (`upstream_issue/fixed/leader_early_send_single_voter.rs`): the new-term Ready sends nothing before its fsync,
  and a crash after the term is durable lets the restarted node start a new term that overwrites the lost entry
  (`evidence/finding10-fix-f10.txt`).

**For the B45 proof.** It fixes the contract the lifted proof can state (B45′): a leader's messages may leave
before their Ready is persisted, unless that Ready changes the term or the vote. Equivalently, the restart cut
always has the leader's current term. The open question is whether TiKV's asynchronous io sends a single-voter
leader's first messages before the hard state's fsync. That matters for regions with one voter and TiFlash
learners; it is not checked.

## Re-audit of the caller- and host-contract rows (2026-10-04)

Done under the triage rule above, for the nine rows the port closes as a contract rather than deciding in
`valid_incoming`. For each: what breaks if the contract is violated (an abort, or a spec safety property),
whether TiKV's raftstore satisfies it (read at `tikv/tikv` master, `components/raftstore/src/store/`), and
whether etcd/raft's tracker has the same mechanism. No new finding; one correction of our own wording (B45).

| Row | Contract | If violated | TiKV | etcd/raft tracker | Verdict |
|---|---|---|---|---|---|
| B23 | A candidate's log is persisted when the winning vote arrives (`become_leader` asserts `last_index == persisted`) | abort (raft-rs #489's report) | Satisfied: vote responses are `persisted_messages`, attached to the write task and sent after it completes (`peer.rs`, `handle_raft_ready_append`) | nothing | stays (abort class); 2026-10-28: in TiKV's asynchronous-write mode it holds by timing only, see "Candidates not yet flagged by the verifier" |
| B34 | Configuration changes name nodes of the static universe | nothing in the code; a modelling assumption of the composition's rank space | TiKV creates fresh peer ids constantly; satisfied by reading the universe as the finite set of all ids a run ever uses | — | stays; reword as a modelling assumption, not a caller duty |
| B37 | `auto_leave` at a leader needs index headroom (`last + 2` fits in `u64`) | abort by wraparound | trivially true | — | stays |
| B41 | The storage's snapshot carries the configuration at its position | **spec safety** (the receiver's membership is wrong) | Satisfied by construction: the apply worker builds the snapshot at the applied index with the region's peer list at that index (`peer_storage.rs` `snapshot`, `validate_snap`); the risk is only in `MemStorage`, which snapshots at the persisted commit with the stored `ConfState` and assumes the host applied up to it | #370 (bootstrap snapshot with only a `ConfState`): not a bug | stays host contract; satisfied by the main user |
| B42 | The persisted hard state is one this node handed out, in Ready order; `commit ≤ last stored entry`; compaction only up to the applied index; the commit's entry is stored | abort (`MemStorage::snapshot`, found by the storage conformance test) and certificate soundness | Satisfied: `entry_storage.rs` `validate_states` rejects `commit > last_index` at restart; log compaction is an admin command at the applied index | #197 (follower panics after disk loss): the lost-state case, manual recovery per maintainers | stays |
| B45 | Messages go out after the Ready that carried them is persisted; the LightReady's commit is stored before its messages are sent | certificate soundness (a crash could leave a sent message no certificate holds) | **Not satisfied for the leader's `Ready.messages`**: TiKV sends them before the write (`handle_raft_ready_append`, `assert!(self.is_leader())`), which raft-rs's `is_persisted_msg` design sanctions. The commit half is satisfied: the LightReady commit goes into the store before its messages are sent, and the apply state records `commit_index`, which `validate_states` restores at restart | PR #300 (2025-05, ahrtr): `MustSync` must be true when `HardState.Commit` changes, else `applied > commit` after a restart; pav-kv: or set `Commit = max(Commit, Applied)` on restart; resolved in the etcd server (etcd-io/etcd#20055) | **split**: the commit half is a host duty etcd's maintainers also hold, and our earlier wording "stricter than raft-rs" (f64fac95) should read "stricter than raft-rs's documentation, as etcd's maintainers require"; the leader-early-send half is our proof's limitation, to be lifted (roadmap candidate), not a bug. **Lifted 2026-11-10** (`b45.md`): leader early sends are inside the gate as B45′, with fix F10 (Finding 10) |
| B46 | A restart resumes from a store this node persisted (term, commit inside the log, applied given when compacted) | undefined behaviour / abort | Satisfied: raft state in the raft engine, apply state and region in the kv engine, written by the apply worker; `validate_states` errors on inconsistency ("may lose data") | #197 | stays, half decided in exec |
| B47 | The stored `ConfState` and applied index agree with the certificate's `conf_index` | **spec safety** (membership) | Satisfied: region (peer list) and apply state are written together per applied batch | nothing | stays host contract; satisfied by the main user |
| B49 | At restart `applied ≤ commit` | abort at the first `advance` (Finding 1) | Satisfied in the normal case: the apply state records the commit index seen when applying, and `validate_states` raises the hard state's commit to it; a remaining `applied > commit` is only logged | PR #300 and etcd-io/etcd#20055 are the same hazard; raft-rs #320, #392 (host side) | stays; the hazard is known to both lineages, raft-rs's `MemStorage`-based hosts hit Finding 1 |

Reading. The nine rows survive the re-audit: none hides a spec-safety violation that the main user
triggers, which is the pattern Finding 9 had. Two are not caller duties at all (B34, B37). B45 is the one
whose text needed correcting, and its leader-early-send half is the only contract TiKV does not meet,
so the proof's guarantee currently applies to a TiKV-like host only after that half is lifted. (The
second pass below finds more rows TiKV does not meet, and corrects the B49 entry.)

## Second pass against TiKV: the remaining gate rows (2026-10-07)

The first pass covered the nine rows that the port closes as caller or host contracts. It left out the
rows decided in `valid_incoming` (`coupling.md` §5.2 and §5.4), on the argument that a correct raft-rs
peer never sends a violating message. Finding 9 shows why that argument is not enough: the sender that
matters is the host, which retries, rewrites and builds messages of its own. This pass checks every
remaining row, and the `coupling.md` §7.4 duties the first pass did not cover, against TiKV master
`c61d92c2`. That commit pins raft-rs at `ad13f3d9`, our upstream reference. For each row: can TiKV
violate it, and if it does, what does raft-rs do? Paths are relative to the TiKV tree, in raftstore v1
(`components/raftstore/src/store/`) unless marked v2 (`components/raftstore-v2/`).

**Result.** Apart from B31 (Finding 9), TiKV violates no row in a way that makes raft-rs abort or break
a safety property. Finding 9 remains the only finding the main user triggers. TiKV does violate other
rows; they fall into the groups below.

*Violated, a real defect, already known.* Both defects are in TiKV's own code, not in raft-rs.

| Duty | What TiKV does | Consequence | Known as |
|---|---|---|---|
| A granted vote is durable (the premise of B23 and B46) | `peer_storage.rs:1044-1048` skips `set_hard_state` while `last_index == 0`. A peer created by a vote request grants the vote without persisting it, and the response goes out at once (no I/O task). The vote is lost on restart, and also without one when a split replaces the uninitialized peer (`fsm/peer.rs:4876-4892`; the split peer starts at term 5 with no vote) | Two leaders in one term, if a second candidate of that term reaches the peer after the loss. Needs the uninitialized peer to be a voter; PD normally adds a learner first. v2 persists the hard state of a never-persisted peer (`raftstore-v2/src/operation/ready/mod.rs:1325-1333`) | tikv/tikv#3572 and #9579, open since 2018; `roadmap.md` §4.1 |
| §7.4 item 12: serve a read only once it is applied up to its index | The leader serves ready reads when `ready_to_handle_read()` holds (`peer.rs:2665`): `applied_term == term`, no split, no merge. It never compares the applied index with `ReadState.index` (`apply_reads`, `post_apply`). A follower read does wait for `applied_index ≥ read_index` (`peer.rs:2682`) | A read at a follower that has applied a write W, followed by a read at a leader that has not, returns the older value: a read-read linearizability violation | TiKV's own comment at `peer.rs:2683-2686`. TiKV's follower-read blog argues that transaction-layer locks mask it; raw KV has no such protection |

*Violated, harmless to raft-rs, outside the proof.* raft-rs handles each case correctly. The gate or the
spec is narrower than TiKV's use, so the proof does not yet cover a TiKV-like host at these points.

- **B13 and B20.** While its lease is valid, a leader answers a forwarded `MsgReadIndex` itself: it
  builds a `MsgReadIndexResp` and pushes it into `raft.msgs` (`peer.rs:2075-2084`). That bypasses
  `send`, so `from` is 0. The answer rests on the clock-based lease, for which the spec has no action
  (B33). The gate would refuse it at the follower, whose read would then wait for
  `retry_pending_reads`. Separately, every message to an uninitialized peer comes from a node without
  progress (B20), because such a peer starts with an empty `ConfState` (`peer_storage.rs:366-377`). So
  do many messages to a follower that has not yet applied a conf change. Refusing them would keep a new
  peer from ever initializing. Both agree with the existing note that a TiKV experiment must use the
  ungated constructors.
- **B35.** `check_conf_change` (`util.rs:1003-1124`) refuses to propose the leader's removal or its
  simple demotion. A leader can still apply its own removal in two ways:
  - an old leader proposes the removal of B, and B wins an election before it learns the entry is
    committed (its `hup` scans only committed entries), then commits and applies the entry itself;
  - unsafe recovery proposes the change with `ignore_safety`.

  TiKV then applies the change and steps down in the same handler (`fsm/peer.rs:4560` and
  `4671-4699`; the comment there cites raft-rs's self-progress `unwrap`s). Nothing in between touches
  the leader's own progress. So TiKV does not step the leader down *instead of* applying, as
  `coupling.md` said; it steps down *right after* applying, which avoids Findings 5 and 6. The gate could
  admit this through an "apply, then step down" entry point. The row is also too broad on demotion:
  raft-rs keeps the progress of a node that becomes a learner (`make_learner`,
  `confchange/changer.rs:211`; only `remove` deletes it), so a demoted leader never reaches the
  `unwrap`s of Findings 5 and 6. Demotion is outside the gate only because the spec's leader is a voter.
- **§7.4 item 3 (`apply_ok`).** When the apply worker rejects a conf change, it reports an empty
  `ChangePeer` (`fsm/apply.rs:1435-1437`), and `on_ready_change_peer` returns without calling
  `apply_conf_change` (`fsm/peer.rs:4552-4555`; v2 likewise). `advance_apply_to` then moves past the
  entry. raft-rs is fine: its configuration is unchanged, and every replica rejects the same way because
  the decision comes from replicated region state. The spec, however, expects every committed conf
  entry to be applied. A change the changer refuses counts as a no-op apply; a change the host refuses
  does not. The order half holds: `apply_conf_change` runs before `advance_apply_to`
  (`fsm/peer.rs:2708` and `2730`). TiKV never calls the combined `advance`, so "before `advance`" is
  only the proof's encoding. raft-rs needs only that the entry is applied before the applied cursor
  passes it.
- **B49, correcting the first pass.** TiKV's default `max_apply_unpersisted_log_limit` is 1024
  (`config.rs:553`). A leader that applied unpersisted entries and then crashed restarts with
  `applied > commit`, even `applied > last` (TiKV's comment at `fsm/peer.rs:1914-1919`), and
  `validate_states` only logs the first (`entry_storage.rs:636`). At the default configuration this
  state comes from an ordinary crash, not from an unusual setup. raft-rs survives it under TiKV's loop:
  construction skips the check, `hup`'s scan returns at once when `applied >= committed`, and TiKV
  calls `advance_apply_to` only after the commit index has passed the applied one. Finding 1's abort
  needs the combined `advance()`, which TiKV does not call.
- **Entry points outside the gate.** TiKV calls `on_entries_fetched` (asynchronous log fetching,
  `fsm/peer.rs:2274`) and `request_snapshot` (only when a witness turns back into a full replica,
  `fsm/peer.rs:6548`). It never calls `set_batch_append`.

*Violated only by unsafe recovery.* Three tools break B4, B22, B38 and B36, and possibly B39:
- the forced commit (`maybe_force_forward_commit_index`, `peer.rs:2378-2411`);
- the forced compaction (`UnsafeForceCompact`, `fsm/peer.rs:5839-5881`), which writes `committed`,
  `persisted` and the unstable offset directly;
- the force-leader campaign (`fsm/peer.rs:1971`), which checks neither promotability nor a pending
  snapshot, so a learner may campaign.

These are explicitly unsafe tools, so they are listed here but not pursued.

*Satisfied.*
- **B4, B10, B16, B22, B38.** TiKV never builds a `MsgAppend`, `MsgAppendResponse` or `MsgHeartbeat`
  itself. Logs start at index 5, term 5, so prev 0 never occurs and every term behind a non-zero prev
  is at least 5. Follower messages go out only after a synced write.
- **B12, B24.** Every message TiKV builds carries a non-zero term, and nothing rewrites the commit
  fields.
- **B25.** The only term-0 nodes are uninitialized peers, whose logs are empty, so they always grant a
  pre-vote.
- **B28, B29.** TiKV handles every network `MsgTransferLeader` itself and never steps it into raft-rs.
- **B32, B40.** Read contexts are never empty. Snapshots are at index 5 or more, with a configuration
  taken from the region.
- **B27.** Group ids are `label_ids.len() + 1`.
- **B36**, outside unsafe recovery.
- **B37.** TiKV never sets `auto_leave`; joint configurations use the Explicit transition.
- **B43.**
- **B48.** The limit is set only under `is_leader()` (`fsm/peer.rs:2738-2745`).
- **§7.4 items 7 and 9.** The arguments of `advance_apply_to` stay in range. Compaction goes through a
  replicated `CompactLog` below an applied entry and is clamped to `persisted` (`fsm/peer.rs:6456`).
- **Read contexts.** A fresh `Uuid` is used everywhere except Finding 9's retry.

**B39, a near miss.** v1 has the window Finding 8 needs. `on_persist_ready` clears raft-rs's pending
snapshot (`peer.rs:3520`), but raft-rs's applied index moves only when the region worker finishes, in
`check_snap_status` (`peer.rs:2797-2802`). Ticks are suppressed during the window
(`fsm/peer.rs:2527-2535`). The comment there names the hazard but expects the campaign to fail the
pending-conf-change check, whereas `hup` aborts. `MsgTimeoutNow` is not filtered, but no way to produce
one in the window was found:
- the transferee refuses to acknowledge a transfer while it is handling a snapshot (`peer.rs:4888`);
- the leader refuses a transfer while any progress is in the Snapshot state (`peer.rs:4196-4198`);
- the follower holds its snapshot reply until the apply finishes, so no leader sees it caught up.

v2 has no window: `on_persisted` advances the applied index in the same call
(`raftstore-v2/src/operation/ready/mod.rs:913-925`).

**Findings 1–8 and TiKV.** TiKV triggers none of them:
- Finding 1: it does not call the combined `advance()`.
- Finding 2: its read requests always carry an entry.
- Finding 3: its term-0 nodes always grant a pre-vote.
- Findings 5 and 6: it steps a removed leader down right after the apply.
- Finding 7: it never campaigns at a removed node.
- Finding 8: it suppresses ticks in the window.

Finding 4 is not a defect. The other seven are defects of the library, reachable through raft-rs's
public API with inputs it accepts, by hosts that use raft-rs differently from TiKV.

*Method.* Three read-only audits of TiKV's code were cross-checked: the message rows; elections and
conf changes; and the Ready loop, storage and reads. The B49 restart path, the leader's read check, the
lease-built `MsgReadIndexResp` and raft-rs's `make_learner` were re-read by hand.

## Comparison with Specula's raft-rs results (2026-10-07)

Specula (arXiv 2607.25333) lists tikv/raft-rs with 3 new bugs, 1 of them confirmed, and 4 in total.
The details are in its case-study repository, `specula-org/specula-case-studies`: `systems/tikv/overview.md`
and `systems/tikv/modules/core/runs/case-studies-tikv/spec/confirmed-bugs.md`. Model checking covered
more than 500 million states in 5 configurations and found no safety violation; all four bugs are
liveness or panic issues. "Confirmed" in that report means reproduced by their own test.

| Specula's bug | Class | Upstream | Ours |
|---|---|---|---|
| A term-0 node that refuses a lower-priority pre-vote panics | panic, previously known | issue #511 (2023, by GuyLewin; open) | Finding 3 |
| A leader removed from the voter set stays leader, and its heartbeats suppress elections (marked "approved") | liveness | PR #584 (2026-03-25, by Specula's first author; open). Its change (one commit, 186842e4) steps the removed leader down unconditionally. A maintainer suggested porting etcd-io/raft#79 instead; the author replied that the PR now made it opt-in through a config option, but no such commit was pushed (checked 2026-11-01 against the PR's diff; this row earlier repeated the reply). No review since | Findings 5 and 6 go further: the leader aborts on its next persisted entry or commit |
| A transfer to a lower-priority node fails: transfer votes bypass the lease check but not the priority check, so the term is left without a leader | liveness | PR #597 (2026-10-01, by sukanya1426, who says they used Specula; open, no maintainer response) | outside our method, which proves safety only |
| Only the leader proposes the automatic leave of a joint configuration; if it crashes, the cluster can stay joint | liveness | none found | outside our method |

Two of the four overlap with ours: their first bug is our Finding 3 (#511), and their second is the
start of our Findings 5 and 6, where we show a crash rather than a stall. Findings 1, 2, 4, 7, 8 and 9
are ours only. Finding 9 matters most: Specula modelled the ReadIndex path and reports no safety
violation, while Finding 9 is a stale read reproduced inside TiKV. A likely reason is that their model
never lets a caller reuse a read context, but that is a guess until their spec is read.

None of Specula's raft-rs bugs was reported to TiKV. None appears to be triggered by TiKV either:
- its term-0 nodes always grant a pre-vote;
- it steps a removed leader down after the apply;
- every priority is 0, except −1 for a witness;
- it never sets `auto_leave`.

Whether TiKV ever transfers leadership to a witness was not checked.

*Correction.* Earlier text here and in `port-audit.md` said that #511 was reported by the Specula
authors. GuyLewin reported it in 2023, and Specula lists it as a previously known bug.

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
| `read_only.rs`: a read context reused within one leader term (A8) | a context names one read per leader term (the spec's `served_ctxs` guard; port row B31) | **Reclassified 2026-10-04 as Finding 9** once etcd/raft#392 showed the same mechanism causes stale reads in the sibling implementation and the witness reproduced it on upstream raft-rs; the contract stays a `requires` in the port |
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
- **B23 under TiKV's asynchronous writes: the persistence notice can trail the winning vote
  (2026-10-28, unconfirmed: inferred from code order, not reproduced).** `become_leader` asserts
  `last_index == raft_log.persisted`. The core learns that a Ready is durable only when the host calls
  `advance` / `advance_append` / `on_persist_ready`; B23's boundary check therefore asks that the
  *core* has been told before a winning `MsgRequestVoteResponse` is stepped. Single-threaded hosts
  satisfy this by construction: raft-rs's examples and TiKV's synchronous mode (`store-io-pool-size
  = 0`; `fsm/store.rs` `end()`: `write_to_db(false)` persists and sends, then
  `post_raft_ready_append` calls `advance_append` in the same poll round) notify the core before the
  next message is stepped. TiKV's asynchronous mode does not: the write worker persists, sends the
  Ready's `persisted_messages` (the candidate's `MsgRequestVote`; a non-leader's messages are all
  persisted messages, `raw_node.rs` `is_persisted_msg`), and only then puts `PeerMsg::Persisted`
  into the peer's mailbox (`async_io/write.rs` `write_to_db`, the send loop then
  `notifier.notify`); the peer calls `raft_group.on_persist_ready` when it processes that message.
  The vote responses arrive in the same FIFO mailbox. raftstore-v2 has the same order
  (`operation/ready/mod.rs` `on_persisted`). So the assertion holds in async mode by timing only.
  To trip it: (1) a follower still holds unpersisted entries when it times out and campaigns, so
  the campaign's Ready persists entries the core does not yet count; (2) the write worker is
  descheduled between its send loop and `notifier.notify` for longer than one round trip plus the
  voters' own persistence of their votes; (3) a quorum of grants reaches the mailbox before
  `PeerMsg::Persisted`. Consequence: the node panics (availability), no unsafe state. Not in TiKV's
  or raft-rs's issue trackers (searched 2026-10-28); #489's thread (below, `historical-bugs.md`)
  did not consider asynchronous persistence. **To confirm:** a TiKV witness in the style of Finding
  9 -- a pause failpoint between the write worker's send loop and `notifier.notify` (none exists
  there today; `raft_before_follower_send` is before the sends), a slowed raft-db write so the
  follower campaigns with unpersisted entries, and a three-node cluster with an election forced on
  that follower. Sources checked: TiKV `c61d92c` (`~/tikv-witness/tikv`), raft-rs `ad13f3d9`.

## Reporting notes

- Findings are on upstream commit `ad13f3d9`; re-check against HEAD before filing.
- Each report should carry the witness test verbatim, the panic text, and the fix suggestion.
- The story to tell is "the verifier flagged N sites and witnesses confirmed M of them reachable",
  never "we found bugs by testing".

### Upstream status and what is worth reporting (2026-10-07)

Nothing has been reported so far; that was the decision, and changing it is the user's call. The
upstream status of each finding, checked on 2026-10-07:

| Finding | Upstream | Worth an issue? |
|---|---|---|
| 1 | nothing (raft-rs #392 is a different host mistake) | Optional. The argument: raft-rs's own apply-unpersisted feature reaches this state after a plain crash, with no host mistake, and we have a witness. Maintainers may still call it the host's duty, as etcd did for the analogous hazard (etcd-io/etcd#20055) |
| 2 | Reported independently as tikv/raft-rs#595 (2026-09-28, by N0zoM1z0), with fix PR #596 (2026-09-29, open). Our witness dates from 2026-09-22 but was never published, so we can claim only independent discovery | No; at most a note under #595 |
| 3 | issue #511 (2023, open) | No |
| 4 | — | No: not a defect, the spec is stricter than needed |
| 5, 6 | Specula's PR #584 reports the stall only | No new issue. Comment under #584 with the witnesses: the leader aborts on its next persisted entry or commit |
| 7 | nothing | Yes. A one-line fix: check `promotable` in `hup`, as etcd does |
| 8 | nothing. etcd fixed the pending-snapshot half (etcd-io/etcd#12163); the persisted-but-unapplied half remains in raft-rs | Yes. TiKV avoids it with a tick guard whose comment misreads the consequence; other hosts that apply snapshots asynchronously would hit it |
| 9 | nothing | **Yes, first.** One issue in tikv/raft-rs: port etcd-io/raft#397, citing etcd-io/raft#392 and the TiKV witness. One in tikv/tikv: `retry_pending_reads` reuses the `Uuid`, and a fresh `Uuid` per retry avoids the bug on the host side. Say plainly that the trigger needs scripted message delays |
| 10 | nothing found (issues searched 2026-11-09; PR #433 introduced the leader-message split without the term case) | Likely yes, with the f10 patch; the author decides. etcd's host contract avoids it; raft-rs's docs do not |

Filing early also matters for priority: Finding 2 is already public under someone else's name, while
Findings 7, 8 and 9 still have no public record.

*Drafts (2026-11-01).* Upstream re-checked: raft-rs master is still `ad13f3d`, and Findings 1, 7, 8 and 9
are still unreported; TiKV master `2ee9caf3` has the same read path as `c61d92c2`. Issue drafts for
Findings 9 (raft-rs and TiKV), 7 and 8, the comment for #584 (Findings 5 and 6) and an optional one for
Finding 1 are in `reports/upstream-drafts/raftrs/`, with their tests in `scripts/bench/raftrs/upstream_issue/`.
Finding 7's test there replaces the witness above with three real nodes: the witness injected vote grants
from a node whose real log would have refused. All 9 tests reproduce on upstream `ad13f3d` (`run.sh`,
2026-11-01, rustc 1.98.1), the new ones included. Revised after a review the same day: Finding 1's two tests
now follow the documented loop (the node is restarted as a voter of three, keeps the term and vote it had
reported persisted, and handles the first Ready its election timer produces) and still panic. The TiKV draft
calls its run a controlled scenario: the election is forced, and natural timing is analysed, not reproduced.
The #584 comment describes the PR's actual change. Not posted.

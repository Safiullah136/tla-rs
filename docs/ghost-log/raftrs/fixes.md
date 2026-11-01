# raft-rs: the fixes, verified (branch `raftrs-reports`)

> Started 2026-11-01 at the user's request, after the upstream issue drafts (`reports/upstream-drafts/raftrs/`):
> the drafts had no fixes, unlike the smoltcp and openraft reports. The branch starts from `main` at `f2515c33`. On
> this branch the port is no longer upstream's code at the fixed sites: each fix changes the code on purpose, and
> the same change is the patch the issue proposes.

## 0. Status

| Finding | What was assumed before | Now |
|---|---|---|
| 7 (a removed node asked to campaign aborts on winning) | gate row B36: `MsgHup` only at a promotable node (`step_pre`, `valid_incoming`, `RawNode::campaign`, `hup`'s `requires`) | **proved without it**: B36 deleted (7a547448) |
| 8 (a campaign after a persisted, unapplied snapshot aborts) | gate row B39: `MsgHup`, `MsgTimeoutNow`, `tick` and `campaign` only once the last snapshot is applied (`snapshot_applied`) | **proved without it**: B39 deleted, `snapshot_applied` removed (14cf3932) |
| 5, 6 (a leader that applied its own removal aborts on the next persist or commit) | gate row B35: a leader does not apply its own removal or demotion, nor a leave it is not a voter after (`apply_pre`; `gate_role`'s `leader-is-voter` was a feature clause) | **proved without it**: the leader steps down (LStepAside); `apply_pre` lost both clauses, `leader-is-voter` is now an invariant the code keeps |
| 9 (a reused read context lets a late echo answer a read at a deposed leader) | gate row B31: a read context is never reused within a leader term (`read_ctx_fresh`, a `requires` of `RawNode::read_index` and `step_checked`) | **proved without it**: B31 deleted; the spec's read carries the requester's tag (below) |

Finding 1 (B49) is not planned: the spec has no state for
an applied configuration past the commit index (`conf_index <= commit_index`), so its fix would be tested only. The
TiKV side of Finding 9 is outside the verified code.

## 1. What a fix is here

As on the openraft and libp2p-kad fix branches (`../openraft/fixes.md` §1):
1. **The code.** The smallest change that makes the code do what the spec says, in upstream's style. Changed port
   lines carry `[fix F<n>]`.
2. **The proof.** The gate row the finding needed is deleted, and the modules verify without it (Verus 0.2026.10.18,
   default rlimit). Any new trusted fact is stated as a row and named here.
3. **The spec.** Unchanged unless the record says otherwise.
4. **The checks.** On upstream `ad13f3d` with the patch (`scripts/bench/raftrs/upstream_issue/run_fix.sh`):
   raft-rs's own `cargo test --all` passes, and the issue test no longer shows the faulty behaviour.
5. **The record.** §2.

## 2. Record

### Finding 7: `hup` checks `promotable`

**Code** (`src/ports/raftrs/raft.rs`, `hup`; upstream patch
`scripts/bench/raftrs/upstream_issue/patches/f7-hup-checks-promotable.patch`). After the leader check, a node that is
not promotable logs and returns, as etcd/raft's `hup` does. raft-rs checked `promotable` only in `tick_election` and
for `MsgTimeoutNow`.

**Proof.** B36 is deleted: `MsgHup` no longer requires `promotable` in `step_pre` or `valid_incoming`, and neither
`RawNode::campaign` nor `hup` requires it; the campaign path gets it from the check.

### Finding 8: the scan for unapplied configuration entries starts inside the log

**Code** (`src/ports/raftrs/raft.rs`, `hup`; upstream patch
`scripts/bench/raftrs/upstream_issue/patches/f8-hup-scan-from-first-index.patch`). Without a pending snapshot, the scan
starts at `max(applied + 1, first_index)` instead of `applied + 1`. The entries below the first index belong to a
snapshot that is persisted, possibly not yet applied, and whose configuration is already in effect, which is what the
existing comment relies on for a pending snapshot.

**Proof.** B39 is deleted: `snapshot_applied` is gone from `step_pre` (`MsgHup`, `MsgTimeoutNow`), `valid_incoming`,
`Raft::tick`, `tick_election`, `campaign`, `hup` and `RawNode::{tick, campaign}`. The scan's precondition
(`lo >= first_index`) now follows from the code, and the election guard from the existing floor
`conf_applied_floor = max(applied, first_index - 1)`, which the scan's start now equals. `ports::raftrs::{raft,
raw_node, coupling}`: 343 verified, 0 errors.

### Findings 5 and 6: a removed or demoted leader steps down

**Code** (`src/ports/raftrs/raft.rs`, `post_conf_change`; upstream patch
`scripts/bench/raftrs/upstream_issue/patches/f5-f6-removed-leader-steps-down.patch`, the same source change as
tikv/raft-rs#584 at 186842e4). When the applied configuration no longer counts the leader as a voter (in either
half), it calls `become_follower(self.term, INVALID_ID)` and returns, instead of staying leader without a progress of
its own.

**Proof.** B35 is deleted: `apply_pre` no longer forbids a leader its own removal or demotion, or a leave it is not a
voter after, and `post_conf_change` requires a seat only of a (pre-)candidate. The step-down is the spec's
LStepAside at the leader's own term, in a Tick group of its own after the ApplyConfChange group (`open_tick_core`, a
variant of `open_tick` that needs only `inv_core`: until it steps down, the leader is no longer promotable, so
`gate_role` does not hold). The spec allows a leader to apply its own removal (`LApplyConfChange` has no guard on it),
so the spec does not change. `gate_role`'s `leader-is-voter` clause is unchanged as an expression but is now an
invariant the code keeps (`gate_schema.json`, regenerated `scope_gen.rs` and `gate.md`). `ports::raftrs::{raft,
raw_node, coupling}`: 344 verified, 0 errors. With F7 and F8 in, every `ports::raftrs` module plus
`ports::raftrs_compose_bridge` and `protocol::Raft::ghost_log_compose`: 878 verified, 0 errors, no auto-chosen
trigger notes.

### Finding 9: a read is queued under an id the leader assigns

**Code** (`src/ports/raftrs/read_only.rs`, `ReadOnly::add_request`; `src/ports/raftrs/raft.rs`, the leader's
`MsgReadIndex` arm; upstream patch `scripts/bench/raftrs/upstream_issue/patches/f9-read-requests-queued-under-own-id.patch`).
`ReadOnly` keeps a counter, `next_id` (per `ReadOnly`, so per leader term). `add_request` queues a request under the
counter's eight little-endian bytes and returns them, and the heartbeats carry that id instead of the requester's
context. A request whose context is already pending is merged into that request, as before, and its id is returned:
an index of the pending contexts (`pending_ids`, context to id; `advance` removes the entries it pops) keeps that a
hash lookup. A first version (c523680b) found the pending context by scanning the queue, O(pending) per request;
the index replaced it after review (2026-11-01).
An echo still confirms the request it names and every one queued before it. A late echo of an earlier round names an
id that is no longer pending and confirms nothing, even when the requester reuses its context. This is a smaller
change than etcd-io/raft#397 (per-follower acknowledged indices, confirmed by quorum index), which fixed the same
bug in etcd/raft.

**Spec.** The spec's read named one value for two jobs: the key acknowledgements are matched by, and the tag the
answer returns to the requester. raft-rs used the requester's context for both, so the fixed code, which answers
with the requester's context but matches by id, did not refine the spec. `LReadReq` gains a `tag` (the requester's
context, opaque, free to repeat); `LReadRequest` takes it, and the answers (`read_responses`) and the answered-read
record (`LReadyRead`, `ReadRespsOk`) carry it. The read's `ctx` and the guard that makes it fresh are unchanged; the
code now meets that guard by construction. The same change is made to RaftOR's reads (the subsumption lifts raft-rs's
reads into RaftOR's), where openraft's port sets `tag = ctx` (its reads are local and have no other context). The
read output witness (`read_witness`, `theorem_read_output`) matches a `ReadState` by the tag. `types_gen.rs` is
regenerated (`CReadReq.tag`).

**Proof.** B31 is deleted: `read_ctx_fresh` is gone from `step_pre`, `valid_incoming`, `step_checked` and
`RawNode::{read_index, step_checked}`. In its place, a leader names fewer than 2^64 reads in a term
(`read_only.next_id < u64::MAX`: `step_pre`, checked by `valid_incoming`, a `requires` of `RawNode::read_index`).
`ReadOnly::wf` states that every pending request is filed under `id_bytes(n)` for some `n < next_id`, and that
`pending_ids` maps exactly the pending payloads to their ids (`ids_ok`, opaque, kept by `lemma_ids_ok_push`,
`lemma_ids_ok_frame` and, for each of `advance`'s pops, `lemma_ids_ok_pop`); `role_inv`
(`served_ids_ok`) that every answered context is `ctx_view(id_bytes(n))` for some `n < next_id`; `id_bytes` is
injective (`lemma_id_bytes_injective`, by bit-vector reasoning), so the id `add_request` assigns is neither pending
nor answered. The trusted base gains one line, `u64_le_bytes` (`n.to_le_bytes().to_vec()`, no vstd spec).

The type change moved four unrelated proofs past the default rlimit (an encoding change only: none touches reads, and
all pass at `f2515c33`). Two were put in a solver instance of their own (`#[verifier::spinoff_prover]`:
RaftOR's `lemma_read_y_apart`, raft-rs's `lemma_comp_guards`); two openraft lemmas that already were
(`lemma_conflict_post`, `lemma_acc_mono_order` in `coupling/follow.rs`) got `#[verifier::rlimit(20)]`, as 25
openraft functions have.

Verified (Verus 0.2026.10.18, default rlimit): every module of `protocol::Raft`, `protocol::RaftOR`, `ports::raftrs`,
`ports::openraft`, `generated::Raft` and `implementation::Raft`, and both compose bridges: 3382 verified, 0 errors, no
auto-chosen trigger notes. Mako (`src/ports/mako/verify.sh`, which imports the Raft spec): 413 verified, 0 errors.
With the index (only `ReadOnly` changes; no other case uses it): every `ports::raftrs` module plus
`ports::raftrs_compose_bridge` and `protocol::Raft::ghost_log_compose`, 886 verified, 0 errors, no auto-chosen
trigger notes. The index's clauses are stated through `indexed(i)` (the i-th payload is in the index), so that the
quantifier over the queue has a trigger outside its nested `exists`.

Upstream (`run_fix.sh` on `ad13f3d`): raft-rs's `cargo test --all` passes with the patch (271 tests; the patch updates
`test_raft_frees_read_only_mem`, which read the request context off the heartbeat). The issue test's reused-context run
answers no read at the deposed leader (`read states after the late echo: []`); without the patch it answers Y at
index 1. The issue test no longer asserts which context the held echo carries (the setup assertion the fix changes).

## 3. Upstream checks

On `ad13f3d` with each patch (`run_fix.sh`, 2026-11-01, after review): raft-rs's `cargo test --all` passes (271
tests) and the regression tests of `scripts/bench/raftrs/upstream_issue/fixed/` pass, which assert the fixed
behaviour (the script fails when either does):
- F7 (1 test): a removed node asked to campaign stays a follower, starts no election, and the leader is undisturbed.
- F8 (2): the election timer and `campaign()` after a persisted, unapplied snapshot both start a campaign, no panic.
- F5/F6 (2, PR #584's source change): the removed leader steps down, and the two paths that panicked (the next
  commit's acknowledgements, persisting an entry accepted before the removal) run through on the follower.
- F9 (4, with the index): a late echo answers no read at a deposed leader, with the context reused and with a fresh
  one; at a live leader a reused context is answered again, and a context pending twice is answered once.
On unpatched `ad13f3d` the seven tests of the faulty behaviour fail; F9's control and its two tests of preserved
behaviour pass there too, as they should.

## 4. Gate

At `672dd94b` (the fixes, plus the audit-surface index regenerated and `[fix F<n>]` registered in the diff-2 lint):
lint and rolling pass (rolling: 7,211 verified, 0 errors, no trigger notes; the audit surfaces of raft-rs, kad and
timely match their indexes). Format, test, mako (413/0) and drift passed at `578aba07`; the only code change since is
a comment. Logs: `~/gate-logs/raftrs-reports-578aba07/`, `~/gate-logs/raftrs-reports-672dd94b/`.

At `6012769a` (F9's index, the regression tests): format, test, lint (0 unregistered changes), rolling (7,215
verified, 0 errors, no trigger notes; the audit surfaces of raft-rs, kad and timely match their indexes), mako
(413/0) and drift pass. Logs: `~/gate-logs/raftrs-reports-6012769a/`.

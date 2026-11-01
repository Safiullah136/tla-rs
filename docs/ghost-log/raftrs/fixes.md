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

Planned next: 9 (B31). Finding 1 (B49) is not planned: the spec has no state for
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

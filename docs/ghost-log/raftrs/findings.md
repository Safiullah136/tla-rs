# Findings in tikv/raft-rs from the verified port

Status as of 2026-09-22. Upstream reference: tikv/raft-rs `0.7.0`, commit `ad13f3d9` (2026-05-13).
Ledger with the verification details: `port-audit.md` §5–§6 (Chinese). Witness tests:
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
pre-vote, no read index) bounds what has been examined, and none of the findings is a violation of
Raft's safety invariants. Every safety obligation inside the gate is proven.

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

## Sites the verifier flagged that are not defects

These are conditions the verifier required and that turned out to be documented host contracts or
test-only interfaces. Listed so the count is honest: seven sites were flagged, two are the
findings above.

| Site | Required condition | Why it is not a defect |
|---|---|---|
| `become_leader`: `assert_eq!(last_index, persisted)` | the log is persisted when the winning vote arrives | raft-rs's own comment: vote messages are sent only after persisting the Ready that carried them (`is_persisted_msg`); violating that ordering is host misuse |
| `ready()` on becoming leader: `assert_eq!(record.last_entry, None)` | no entries-record pending when the election completes | same contract; a host using `advance_append_async` must call `on_persist_ready` before letting a vote response in. Worth an API-doc note, not a bug |
| `handle_heartbeat`: `commit_to(m.commit > last_index)` | heartbeat `commit <= last_index` | a correct leader sends `min(matched, committed)`; only a malformed message triggers it. Same class as Finding 2; could be reported together as "unvalidated network input" |
| `advance_apply_to(idx)` out of range | `applied <= idx <= commit_since_index` | documented usage contract |
| `set_randomized_election_timeout` | `min <= t < max` | `#[doc(hidden)]` test interface |

## Candidates not yet flagged by the verifier

Not counted as findings. They come from reading the code during the port and are recorded so
that they are examined when the corresponding feature enters the verified gate.

- **Leader removed from the voter set (chains with Specula's finding #3).** Specula reproduced
  that a leader that removes itself from the configuration does not step down and reported it as
  a liveness issue. `maybe_commit` does `get_mut(self_id).unwrap()` on the progress map, which no
  longer contains the leader after the removal is applied; the next `MsgAppendResponse` would
  then abort rather than merely stall. The port proves this site unreachable only under the gate
  invariant "the leader is a voter"; the verifier will flag it when membership change enters the
  gate (roadmap A9). We chose not to relax that invariant artificially to force the flag, because
  reachability still depends on membership-change semantics that are outside the gate today.
- **Pre-vote at term 0 with a lower-priority candidate (Specula's #511).** Predicted path: a term-0
  node rejects a lower-priority `MsgRequestPreVote`, the response carries term 0, and `send()`'s
  "term should be set" assertion fires. `send()`'s term rules are already obligations in the port;
  the verifier will flag the path when pre-vote and priority enter the gate (roadmap A7 item 2).
- **Non-voter receiving `MsgHup`.** `hup()` does not check `promotable` (the port's `requires
  promotable` is port-added). No end-to-end path has been found; undecided.

## Reporting notes

- Findings are on upstream commit `ad13f3d9`; re-check against HEAD before filing.
- Each report should carry the witness test verbatim, the panic text, and the fix suggestion.
- The story to tell is "the verifier flagged N sites and witnesses confirmed M of them reachable",
  never "we found bugs by testing".

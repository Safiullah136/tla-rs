# openraft: the fixes, verified (branch `openraft-fix`)

> Started 2026-10-31 at the user's request, after the upstream check of the four findings (`findings.md`): F-O2 was
> reported by others (#2167) and fixed (#2236), F-O4 was fixed (#2194); F-O1 and F-O3 are unreported and still on
> upstream `main` 1aa68b0. The branch starts from `openraft` at 1d07b738. On this branch the port is no longer
> upstream's code at the two fixed sites: each fix changes the code on purpose, and the same change is the patch the
> issue proposes.

## 0. Status (2026-10-31)

Both unreported findings are fixed in the port, and the verifier proves the property the finding broke:

| Finding | What was assumed or flagged before | Now |
|---|---|---|
| F-O1 (the stream's commit from a later term) | finding row 3: the commit a request carries is one the leader of the request's vote shares; false in F-O1's run | **proved**: finding row 3 deleted; `next_request` ensures `stream_commit_ok` from the reads in the fixed order (K row 60, a host fact about the order the core publishes in) |
| F-O3 (an acknowledgement credited with a later request's sending time) | K row 49 (the credited time is that of the RPC the follower answered), false for a pipelined stream | **proved for the crediting**: `drain_acked_queue` is in the verified region with a functional contract, and `lemma_credits_answered` proves that under the transport's in-order answers the credited time is the answered request's; K row 49 keeps only what the replication task and the transport do |

Negative controls: with upstream's code at the same site and the same contract, the verifier rejects both (§3).
Upstream checks on `main` 1aa68b0 with both patches: §4.

## 1. What a fix is here

As on the libp2p-kad fix branch (`../libp2p/fixes.md` §1):
1. **The code.** The smallest change that makes the code do what the spec says, in upstream's style. Changed port
   lines carry `[fix, F-Ox]`.
2. **The proof.** The finding row or the part of the K row the finding broke is deleted, and the modules verify
   without it. Any new trusted fact is stated as a row and named here.
3. **The spec.** RaftOR does not change.
4. **The checks.** The negative control (upstream's code fails the same contract); on upstream `main` with the
   patch: the witness no longer shows the bad outcome, upstream's own `make verify` passes.
5. **The record.** §2.

## 2. Record

### F-O1: read the commit before the leader check

**Code** (`replication/stream_protocol.rs`, the lifted `StreamState::next_request`; upstream patch
`scripts/bench/openraft/witness/f_o1_fix.patch`). The commit is read from `committed_rx` before the accepted io is read
from `io_accepted_rx` and checked (`leader_changed`), instead of after the check, into the request. The two reads are
one glue function, `verus_glue::read_commit_then_accepted` (T3: a watch receiver's guard type is not specifiable),
which performs them in that order.

**Proof delta.**
- Deleted: finding row 3 (`finding_row(3, stream_commit_ok(..))` in `next_request`). The obligation `stream_commit_ok`
  (the request's commit is one the leader of the stream's vote shares) is now an `assert` the verifier proves.
- New contracts (no code change): `ReplicationContext::leader_changed` ensures that when it returns `false` the accepted
  io's leader is the stream's; `IOId::leader_id` and `LogIOId::leader_id` ensure the value they return.
- New host row, **K row 60** (on `read_commit_then_accepted`): (a) the core publishes a leader's accepted io before any
  commit of that leader (`io_broadcast.accepted` on the leader's vote and append commands, `ReplicateCommitted` only
  after `try_commit_quorum_accepted`), and a watch channel's value only grows; so a commit read *before* the accepted
  io was published by the leader of that io or by an earlier leadership of this node; (b) a commit an earlier
  leadership published lies within the commit this node leads with now (the local commit only grows), and the
  leader's eager record carries a share of every commit index up to its commit (`sends_ok`, `coupling/sends.rs`).
  Hence the commit is one the leader of the accepted io shares (`published`). K row 52 (a read gives `published(v, c)`
  for *some* `v`) is no longer used by the builder.
- `published`'s doc is widened to what the obligation needs and what (b) gives: the leader of `v` shares `c` (a
  recorded share at `v`). The old reading, "the core sent `c` while leading at `v`", made finding row 3 false even
  without the race (a new leader whose first commit is still pending sends the previous leadership's commit, in
  upstream's order as in the fixed one); the eager record covers that case, which is what (b) states.

**Why the row is true in the fixed order and false in the old one.** F-O1's run: the stream passes the check at
vote 1, the node leads again at vote 3 and publishes commit `T3-N0.13`, the stream then reads that commit. In the
fixed order the commit read precedes the check; if it is `T3-N0.13`, vote 3's accepted io was published before it, so
the check sees vote 3 and drops the request.

### F-O3: credit the answered request

**Code** (new port files `replication/inflight_append.rs`, `replication/inflight_append_queue.rs`; upstream patch
`scripts/bench/openraft/witness/f_o3_fix.patch`). In `InflightAppendQueue::drain_acked`, a covered request whose
`last_log_id` equals the previous covered request's does not replace the credited sending time: two added lines and
one variable (`last_end`). Every request the answer covers is still removed. The answer to a request ending at
`x`, with an entry-less request ending at `x` queued behind it (the request a commit advance sends), credits the
first request's time, not the entry-less one's.

The ported queue: the struct (`Arc<Mutex<VecDeque<..>>>`) is host state (`external_body`); `drain_acked` takes the
lock and calls `drain_acked_queue`, whose body is the fixed body of `drain_acked` (the `while let` written as a
`loop` with a `match`, T3) and which is verified; `push` and `drain_conflicted` are upstream's, outside the region.

**Proof.**
- `drain_acked_queue` ensures the queue after the call is the input without its covered run (`acked_prefix`), and the
  result is `credited(q, matching)`: the partially covered next request's time if the answer reaches into it, else
  the time of the earliest covered request ending at the run's last log id (`earliest_end`), else none.
- `lemma_credits_answered`: for a stream's queue (`consecutive`: ranges in sending order, non-reversed, each
  starting where the previous ended) and an answer that is the front request's (a success carries its last log id,
  a partial success a position strictly inside its range), `credited` is the front request's sending time.
- K row 49 is narrowed to what is outside the region: the transport returns one answer per request, in request
  order (`NetStreamAppend`'s documented contract; the sequential adapter trivially), the replication task pushes each
  request when it sends it and passes `drain_acked`'s result as `HeartbeatProgress`'s time, the target is another
  node of the universe, and the read context is that of the last read queued before the time. Under it the time is the
  answered request's, by the lemma. Upstream's crediting broke the row in F-O3's run; the fixed one does not.

**Why upstream's other unit tests keep passing.** Several of them model a cumulative answer (a response that covers
requests whose own answers were coalesced: `test_drain_acked_partial`, `test_drain_acked_all`,
`test_drain_acked_cumulative_partial`). The fixed rule still credits the latest request whose range the answer
ends or lies in, as there; only requests that end at the *same* log id as an earlier covered one are not credited.
The one upstream test that changes, `test_drain_acked_same_last_log_id`, is F-O3's situation: two requests ending at
10, the answer at 10; upstream's test expected the later one's time.

## 3. Negative controls

Run on the rolling Verus (0.2026.10.18), not committed:

| Control | Result |
|---|---|
| `next_request` with the reads in upstream's order (`read_accepted`, the check, then `read_committed`) and finding row 3 removed | the `stream_commit_ok` assertion fails (`stream_protocol.rs`, "assertion failed") |
| upstream's `drain_acked` body (credit every covered request in turn), as `drain_acked_queue_upstream`, against `requires consecutive(q), matching == q[0].last_log_id; ensures r == Some(q[0].sending_time)` | the postcondition fails at both exits |

## 4. Checks on upstream `main` 1aa68b0 with both patches

| Check | Result |
|---|---|
| F-O1 witness (`upstream/run_upstream.sh f_o1`), fixed stream | F applies only up to 8 (the run's control outcome), as on the pin |
| F-O3 witness (`upstream/run_upstream.sh f_o3`), fixed queue (the refined patch; also on the pin, `run_f_o3.sh`) | the ReadIndex read waits out its 5 s and fails with `QuorumNotEnough` (got: the leader alone); without the patch 3/3 answered |
| upstream `make verify` (format check, `clippy-basic` with `-D warnings`, `cargo test --lib`; nightly-2026-03-01, upstream's pinned toolchain) | pass; openraft's 672 library tests pass, `test_drain_acked_same_last_log_id` with the patch's new expectation |
| integration suites `replication`, `client_api`, `append_entries` | pass: 21, 42 and 13 tests (1 ignored, as on main) |

## 5. Verification

Modules touched (rolling Verus 0.2026.10.18): `shims::verus_glue`, `raft_state::io_state::{io_id, log_io_id}`,
`replication::{replication_context, stream_protocol, inflight_append, inflight_append_queue}`, 0 errors, no trigger
notes. Whole crate: 7,210 verified, 0 errors, 0 trigger notes (rolling Verus 0.2026.10.18, `verus-1018`). Gate at e1e00652 (`scripts/ci_local.sh`, `VERUS_ROLLING=verus-1018`): format, lint and drift pass; test passes on
its third run. The first two failed in `test_phase_38_10_4_a_shadow_compare_cli_contract`, in the transpiler's own
integration tests: two tests build the DPOR checker at once and race on its `target/debug/deps` (missing `.rmeta` /
`.rlib`), the known race of O10-11. The branch changes no transpiler file. The rolling job's verification is the
whole-crate run above, run directly rather than through the job.

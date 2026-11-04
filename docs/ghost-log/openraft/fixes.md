# openraft: the fixes, verified (branch `openraft-fix`)

> Started 2026-10-31 at the user's request, after the upstream check of the four findings (`findings.md`): F-O2 was
> reported by others (#2167) and fixed (#2236), F-O4 was fixed (#2194); F-O1 and F-O3 were unreported and still on
> upstream `main` 1aa68b0 (reported afterwards with these fixes, #2245 and #2246). The branch starts from `openraft` at 1d07b738. On this branch the port is no longer
> upstream's code at the two fixed sites: each fix changes the code on purpose, and the same change is the patch the
> issue proposes.

## 0. Status (2026-11-02)

F-O1, F-O3, F-O5, F-O4, #2169 and F-O2 are fixed in the port (F-O4, #2169 and F-O2 by porting upstream's fixes), and the verifier proves the property the finding broke:

| Finding | What was assumed or flagged before | Now |
|---|---|---|
| F-O1 (the stream's commit from a later term) | finding row 3: the commit a request carries is one the leader of the request's vote shares; false in F-O1's run | **proved**: finding row 3 deleted; `next_request` ensures `stream_commit_ok` from the reads in the fixed order (K row 60, a host fact about the order the core publishes in) |
| F-O3 (an acknowledgement credited with a later request's sending time) | K row 49 (the credited time is that of the RPC the follower answered), false for a pipelined stream | **proved across calls**: `push_queue` and `drain_acked_queue` keep `queue_ok`, the queue's correspondence with the stream's sent requests and the responses received, and the k-th response credits the k-th request. Not yet connected to the theorem: the lock-taking `push` and `drain_acked` are `external_body` with no contract (they pass an arbitrary ghost stream), the replication task that calls them is not ported, and the read path still assumes K row 49 as before. Connecting them would leave K row 49 with only what the replication task and the transport do. The first fix (e1e00652) was wrong and is replaced (§2) |
| F-O5 (a snapshot below a newer term's uncommitted tail fails a debug assertion) | boundary row 1: a purge past the log's last index lies above the last log id (a B row, trusted at `LogHandler::purge_log`); false in F-O5's state | **proved without it**: the assertion is removed, `LogIdList::purge` and `RaftState::purge_log` lose the precondition it needed, and row 1's call is deleted |
| F-O4 (`change_membership` without the own-term barrier; fixed upstream by #2194) | finding row 4: the proposed configuration refines the active one's quorums or an entry of the leader's term is committed | **proved** (2026-11-02): upstream's fix ported, finding row 4 deleted, the clause from `lemma_barrier` |
| #2169 (a removed leader's `append_membership` fails a debug assertion; fixed upstream by #2196) | finding row 5 (was B row 9): `append_membership` runs on a leader in its membership | **gone** (2026-11-02): upstream's fix ported, the assertions and finding row 5 deleted |
| F-O2 (a restored leader reuses log ids; fixed upstream by #2236) | finding rows 1, 2 at `ghost_restart`'s resume (the resume guard: what was sent is durable, the commit is the old one), and the gate K7 (leader restore on) | **proved** (2026-11-02): upstream's fix ported; no node resumes as leader; finding rows 1, 2 and K7 deleted; the invariant allows the demoted vote below the stored one |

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

### F-O5: drop the log-id assertion in `LogIdList::purge`

**Code** (`engine/log_id_list.rs`; upstream patch `scripts/bench/openraft/witness/upstream/f_o5_fix.patch` for main
b49795b7, with the witness test as a regression test). The branch that purges past the log's last index asserted
that the purge target's log id is greater than the last log id. A snapshot from an older leader can replace a newer
leader's uncommitted tail, and its log id is then the smaller one (`findings.md` F-O5). The branch condition already
gives the index order that the purge needs, so the assertion is removed.

**Proof.** `LogIdList::purge` and `RaftState::purge_log` had a precondition that only served this assertion, and
`LogHandler::purge_log` met it with boundary row 1. All three go. The snapshot-install path verifies without them;
the rest of that proof is unchanged.

### F-O4: take the own-term barrier on `change_membership` (upstream #2194, ported)

**Code** (`core/protocol.rs`, `change_membership`), as upstream's fix #2194 (merged 2026-10-20): the path checks
for a writable leader (`ensure_writable_leader_handler`, as `append_membership`), reads the own-term barrier
(`ensure_leader_log_committed`) before the preconditions and reports it after them, and fails with
`ChangeMembershipError` while the leader's blank entry is not committed. The barrier's documentation follows
upstream's.

**Proof.** Finding row 4 (S9's proposal guard `refines_or_barrier`: the new configuration refines the active
one's quorums, or an entry of the leader's term is committed) is deleted. The barrier passed, so
`Engine::lemma_barrier` gives `committed_at_current_term`, as on `append_membership`'s path. `core::protocol`: 22
verified, 0 errors.

### #2169: a removed leader appends a membership entry (upstream #2196, ported)

**Code** (`engine/handler/replication_handler/mod.rs`, `append_membership`), as upstream's fix #2196 (merged
2026-10-21): the two debug assertions that only a leader calls `append_membership` are removed, and with them the
unused `ServerState` import. A leader that the membership in force no longer contains still appends one
(upstream #2169, found by others; our contract audit had made the assertions' condition finding row 5).

**Proof.** Finding row 5 is deleted; nothing after the assertions used it. `engine::handler::replication_handler`:
14 verified, 0 errors.

### F-O2: re-elect former leaders during startup (upstream #2236, ported)

**Code** (`engine/engine_impl.rs`, `startup`), as upstream's fix #2236 (merged 2026-10-30), at the pin's names:
a node whose vote names it as committed leader no longer restores leadership without a vote. It demotes the vote in
memory only (`to_non_committed().into_vote()`; the stored vote stays committed, as upstream explains: no vote lies
strictly between the two), takes the following state (`Follower` or `Learner`, the pin's `is_voter` test, where
upstream calls `calc_following_state`), and, if leader restore is on and it may campaign
(`is_voter_in_effective_or_committed`, the pin's form of upstream's `is_campaigner_in_effective_or_committed`),
calls `elect()`. Upstream's expectations for the startup tests are ported to `engine/tests/startup_test.rs` (a
former leader becomes a candidate in the next term and emits `SaveVote` and `SendVote`; with restore off, or
removed from both memberships, it stays a follower or learner with the demoted vote).

**Proof.**
- `ghost_restart` records `LRestart` with `resume` false for every node (the spec's follower restart): finding
  rows 1 and 2 (the resume guard) are deleted, and so are the gate K7 (leader restore on), the precondition that a
  resuming vote is above term 0, `restart_ok`'s resume clause, and the resume machinery (`resumes`, `inv_resume`,
  `ghost_resume`, `lemma_restart_leader`, `lemma_resume_inv`). For a former leader it ensures the invariant of the
  Engine with its vote demoted (`Engine::demoted`, `lemma_restart_demoted`); `startup` produces exactly that Engine
  (`lemma_inv_vote_lease`: the vote's lease is no part of the invariant) and may then call `elect()`, whose
  membership precondition `is_leader_spec` gives. `startup` gains `elect()`'s K row that the term does not
  saturate, and loses its output-frame postcondition (it may now send vote requests).
- The invariant: after the demotion the accepted io is the stored vote's, `(L, committed)`, above the in-memory vote
  `(L, uncommitted)`. `RaftState::wf` (the accepted io at most the vote's) and `acc_ok` (the accepted io of the
  current vote) each allow that one state, `verus_glue::io_demoted` (opaque): the vote uncommitted, the accepted io
  of the same leader id, committed, naming no log id. It lasts until the next vote change: any vote above the
  demoted one is at or above the stored one, because the leader ids are totally ordered (`lemma_io_demoted_le`),
  and accepting its io either replaces the stored vote's or (the stored vote itself) keeps the same io
  (`lemma_io_demoted_accept`). Nine proofs needed the new case (`VoteHandler::update_vote` and `become_leader`,
  `ghost_ae_vote`, `ghost_become_leader`, `lemma_conflict_acc`, `lemma_acc_acc`, `lemma_acc_cc`,
  `lemma_learn_post`, `lemma_snap_post`, three `accept_vote_ok` sites); `establish_leader` takes `rlimit(30)`.
- The spec does not change. The whole openraft port: 149 modules, 1,140 verified, 0 errors, no trigger notes
  (rolling Verus 0.2026.10.18).

### F-O3: credit the answered request

**The first fix was wrong (review, 2026-10-31).** e1e00652 kept upstream's rule of dropping every request the
acknowledgement covers, and only stopped a covered request that ends at the same log id as an earlier one from
replacing the credited time. That still drops requests whose own responses have not arrived. Counterexample:
1. R1 and R2 both end at 10, sent at t1 and t2.
2. R1's response credits t1 and drops R2 as well.
3. R3, also ending at 10, is sent at t3.
4. R2's response then finds only R3 and credits t3.

The responses arrive in order, and the contract is still broken. The proof had the matching gap:
`lemma_credits_answered` assumed that a response answers the queue's front. Once the fixed code dropped R2, it no
longer maintained that relation across calls.

**Code** (port files `replication/inflight_append.rs`, `replication/inflight_append_queue.rs`; upstream patches
`scripts/bench/openraft/witness/upstream/f_o3_fix.patch` for main 1aa68b0, `witness/f_o3_fix.patch` for the pin, the
same change without main's `is_empty`).
- A request records whether its response has arrived (`InflightAppend::answered`, false when pushed).
- `drain_acked` marks the oldest unanswered request answered. With one response per request, in request order, that
  is the request the response answers.
- It returns that request's sending time if the response acknowledges any of it, that is, covers it or reaches into
  its range. This is upstream's condition.
- It then drops the *answered* requests at the front that `matching` covers. A covered request whose response has
  not arrived stays queued, so its own response is credited to it.
- Upstream's partial-success rule is kept: an answered request that `matching` reaches into but does not cover stays
  until its last log id is acknowledged.

The ported queue:
- The struct (`Arc<Mutex<VecDeque<..>>>`) is host state (`external_body`).
- `push` and `drain_acked` take the lock and call `push_queue` and `drain_acked_queue`, which are verified.
- `iter_mut().find(..)` is written as an index loop, and the update in place as `remove` then `insert` (T3: vstd has
  no `&mut` through `VecDeque` indexing).
- `drain_conflicted` is upstream's, outside the region; the stream ends after a conflict.

**Proof.**
- `queue_ok(q, sent, i0, a)`:
  - `sent` is every request the stream has sent, in order, and `a` is the number of responses received;
  - the queue is `sent[i0..]`;
  - exactly the requests before `a` are marked answered, so no request whose response has not arrived has been
    removed.
- `lemma_queue_ok_empty`: a new stream's empty queue satisfies `queue_ok`.
- `push_queue` keeps `queue_ok`, with the request appended to `sent`.
- `drain_acked_queue`, for `a < sent.len()`: the result is `sent[a]`'s sending time when the response acknowledges
  `sent[a]` (otherwise none), and `queue_ok` holds with `a + 1`. By induction over the stream's calls, the k-th
  response credits the k-th request, never a later one.
- K row 49 is narrowed to what is outside the region:
  - The transport returns one response per request, in request order. `NetStreamAppend` says "the output stream must
    return responses in the same order as the input requests"; `Raft::stream_append` answers each request through
    its own oneshot, in order; the sequential adapter does so trivially.
  - The replication task pushes each request when it sends it, calls `drain_acked` once per successful response, and
    passes its result as `HeartbeatProgress`'s time. It calls `drain_conflicted` only on a conflict, after which the
    stream ends.
  - The target is another node of the universe, and the read context is that of the last read queued before the
    time.
  - The ghost stream (`sent`, `i0`, `a`) is the host's.

**Upstream's unit tests.** Five of them modelled cumulative acknowledgements: a response covering several requests,
or two responses for one request. Neither the documented contract nor `Raft::stream_append` produces those. The five
are `test_drain_acked_inside_request`, `test_drain_acked_cumulative_partial`, `test_drain_acked_same_last_log_id`,
`test_drain_acked_partial` and `test_drain_acked_all`.
- The patch replaces them with one-response-per-request scenarios: `test_drain_acked_partial_success`,
  `test_drain_acked_one_response_per_request` and `test_drain_acked_same_last_log_id`.
- It adds `test_drain_acked_same_last_log_id_across_responses`, the counterexample above.
- The other two, `test_push_and_drain_acked_none_matching` and `test_drain_acked_with_none_log_id`, pass unchanged.

## 3. Negative controls

Run on the rolling Verus (0.2026.10.18), not committed:

| Control | Result |
|---|---|
| `next_request` with the reads in upstream's order (`read_accepted`, the check, then `read_committed`) and finding row 3 removed | the `stream_commit_ok` assertion fails (`stream_protocol.rs`, "assertion failed") |
| upstream's `drain_acked` body, as `drain_acked_queue_upstream`, against `drain_acked_queue`'s contract (`queue_ok` in and out, the result `sent[a]`'s time) | both postconditions fail |
| the first fix's body (e1e00652), as `drain_acked_queue_prev_fix`, against the same contract | both postconditions fail |
| `LogIdList::purge` with upstream's `debug_assert!(Some(upto) > self.last())` restored, without row 1's precondition | the assertion's check fails (`log_id_list.rs`, "precondition not satisfied") |

## 4. Checks on upstream `main` 1aa68b0 with both patches

| Check | Result |
|---|---|
| F-O1 witness (`upstream/run_upstream.sh f_o1`), fixed stream | F applies only up to 8 (the run's control outcome), as on the pin |
| F-O3 unit tests, the new patch (`cargo test -p openraft --lib inflight_append`, Rust 1.99.1) | 9 passed, including the counterexample |
| F-O3 witness (`upstream/run_upstream.sh f_o3`), fixed queue (the new patch, 2026-10-31) | 20/20 without the patch; with it, the ReadIndex read waits out its 5 s and fails with `QuorumNotEnough` (got: the leader alone) |
| upstream `make verify` (format check, `clippy-basic` with `-D warnings`, `cargo test --lib`; nightly-2026-03-01, upstream's pinned toolchain), both current patches | pass; openraft's 671 library tests (the F-O3 patch replaces five unit tests with four) |
| integration suites `replication`, `client_api`, `append_entries`, both current patches | pass: 21, 42 and 13 tests (1 ignored, as on main) |
| F-O5 witness (`upstream/run_n1.sh`) on main b49795b7, without the patch | debug: panics at `log_id_list.rs:283:13`; release: passes |
| F-O5 patch on main b49795b7: `make verify`, and the new test in a release build (2026-10-31) | pass with the revised test (five voters, distinct leaders): 677 library tests, the new one among them; the new test passes in release too. Without the patch the revised test panics in debug and passes in release |

## 5. Verification

Modules touched (rolling Verus 0.2026.10.18): `shims::verus_glue`, `raft_state::io_state::{io_id, log_io_id}`,
`replication::{replication_context, stream_protocol, inflight_append, inflight_append_queue}`, 0 errors, no trigger
notes. The F-O3 redo: `replication::{inflight_append, inflight_append_queue}` 7 verified, 0 errors, no trigger notes. F-O5:
`engine::{log_id_list, engine_impl}`, `raft_state`, `engine::handler::{log_handler, following_handler}` 190 verified, 0
errors, no trigger notes (default rlimit). Whole crate: 7,210 verified, 0 errors, 0 trigger notes (rolling Verus 0.2026.10.18, `verus-1018`). Gate at e1e00652 (`scripts/ci_local.sh`, `VERUS_ROLLING=verus-1018`): format, lint and drift pass; test passes on
its third run. The first two failed in `test_phase_38_10_4_a_shadow_compare_cli_contract`, in the transpiler's own
integration tests: two tests build the DPOR checker at once and race on its `target/debug/deps` (missing `.rmeta` /
`.rlib`), the known race of O10-11. The branch changes no transpiler file. The rolling job's verification is the
whole-crate run above, run directly rather than through the job.

**Merged into `main` (2026-11-02, `d1ea1b26`).** The merge of `openraft-fix` with `main` (`85e43c46`, then main's
raft-rs fixes) needed two rlimits at the default limit's edge: `lemma_lotl_same_leader` (RaftOR's log induction,
rlimit 120: main's F9 spec change met K54's widened restart) and `lemma_append_coupled` (rlimit 30: F-O2's wider
`wf`), `29202445`. Gate at `d1ea1b26` (`scripts/ci_local.sh`, `VERUS_ROLLING=verus-1018`, jobs run one at a time):
rolling 8,655 verified, 0 errors, no trigger notes, the raft-rs and kad audit surfaces match their indexes;
format, lint and drift pass; test: every test passes except the two transpiler shadow-compare tests, which build
the DPOR checker at once and race on its `target` (rustc SIGBUS); run on one thread they pass. The branch changes
no transpiler file.

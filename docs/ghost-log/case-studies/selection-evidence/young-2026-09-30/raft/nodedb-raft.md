# NodeDB-Lab/nodedb — crate `nodedb-raft`

## Identity and maturity

| Item | Value |
|---|---|
| Pinned commit | `e235fe55c67da52d80c92eda2b5c9745b8f65543` (2026-09-29) |
| GitHub | 201 stars, 18 forks, 7 contributors, 3,855 commits (whole repo, created 2026-03-16), 248 issues, 146 PRs. Licence BUSL-1.1. |
| crates.io | `nodedb-raft` 0.4.0: 525 downloads (150 recent). Reverse deps: `nodedb`, `nodedb-cluster`. |
| Nature | An "AI-agent memory" database. Raft is the replication layer of its cluster mode, not a library for others. |
| Raft history | 45 commits touching nodedb-raft (2026-03 → 2026-09-19). Pre-vote (dd91eed7), check-quorum (a369d176) and ReadIndex (e0abdbe5, f9910444) all landed in August 2026, about 5 weeks before the pin. |
| Known bugs | Issue #161 "Raft HardState (current_term/voted_for) is never persisted — split-brain on restart" (closed 2026-07-07). #162 "InstallSnapshot advances the Raft index without transferring state-machine data" (closed). Epic #165 "Cluster Consensus Safety" is still open, and it states that ReadIndex "closes the safety hole", which leads D2 and D3 below contradict. |
| Testing | 2,319 inline test lines plus 644 in `tests/`, about 1.4× the core. No model checking; a chaos suite is planned (#168, open). |

## Code shape

The core is 2,103 cloc code lines, measured over `src/` after stripping `#[cfg(test)]` items and
`test_support.rs`/`test_helpers.rs`.

| Count | Value |
|---|---|
| `async`, `.await`, `tokio::`, `unsafe`, atomics, `Mutex`/`RwLock`, `Arc<` | 0 |
| `unwrap()`, `expect(`, `panic!` | 0 |
| `std::time::Instant` in the core | 25 references. The core reads the wall clock directly for check-quorum, pre-vote stickiness and staleness; a port needs a clock parameter. |

`RaftNode<S: LogStorage>` is a single-threaded `&mut self` state machine. The driver calls `tick()`,
`handle_*` for requests and responses, and `propose`, and takes outputs from a `Ready`. Requests return
their response by value, and responses come back through `handle_*_response(peer, resp)` with no request
id. `LogStorage` is synchronous and durable on return.

Hard state is staged in `Ready`. The cluster layer persists it before replies:
- `nodedb-cluster/src/raft_loop/handle_rpc/consensus.rs:18-34`;
- `multi_raft/core.rs:223-232`.

The cluster layer is async. It spawns one tokio task per peer per tick for each AE batch
(`nodedb-cluster/src/raft_loop/tick/dispatch_outbound.rs:64-101`), so responses can arrive late, out of
order and across terms.

## Features against our spec

| Feature | Present? |
|---|---|
| Pre-vote | yes, plus a time-based leader-stickiness check (`rpc/pre_vote.rs:50-55`) |
| Check-quorum | yes (`node/quorum_contact.rs`) |
| Membership | Single-server add/remove voter and learner, plus promote. **No joint consensus**, despite `lib.rs:4`. A change is applied when committed, by nodedb-cluster (`multi_raft/conf_change.rs:114-199`). Nothing blocks a new change while one is pending. |
| Learners | yes, plus "observers" (a non-voting mirror role) |
| Snapshots / compaction | yes; compaction is gated on the durable applied index |
| ReadIndex | yes (`node/read_index.rs`); no lease reads; bounded-staleness follower reads |
| Leader transfer | yes (TimeoutNow) |

## Checklist

Verdicts come from the subagent review, which is mine to vouch for. The rows marked ✓ were also re-read
by me: I re-read `append_entries.rs:88-170` and `read_index.rs:40-95` and re-ran all 9 tests at the pin.

| # | Item | Evidence | Verdict |
|---|---|---|---|
| 1 | Higher term → step down | AE request `rpc/append_entries.rs:23-32`, AE response `:88-91`, RV `rpc/request_vote.rs:19-21,76-79`, PV response `rpc/pre_vote.rs:82-86` | OK |
| 1b | **Stale-term responses** | `handle_append_entries_response` checks only `resp.term > current_term` (append_entries.rs:88-91), never `<`. It then counts the ack and sets `match_index = resp.last_log_index` (:140-156). ✓ | **BUG (D1)** |
| 2 | Voting | Persisted before the reply (cluster). One vote per term (`request_vote.rs:42-43`). Term, then index (`:45-47`). Pre-vote changes no state. | OK |
| 2b | Same-term vote reset | `become_follower(same term)` sets `voted_for = 0` (`node/internal.rs:130`); reached from a same-term AE at a candidate or leader, and from the check-quorum step-down (`core.rs:340`) | Spec deviation, benign by the same argument as noraft N2 |
| 3 | Follower AE | Truncates only from the first conflicting term (`log.rs:121-128`). Commit = `min(leader_commit, last_index)` (`append_entries.rs:68-71`) is the classic deviation, latent because the leader always ships through its own last index. | OK / latent |
| 3b | prev below the follower's snapshot | Rejected (`log.rs:59-70`); the leader then backs off the wrong way | Liveness bug (tested) |
| 4 | Leader: ack = the follower's whole `last_log_index` | Sound within one term only (`:153-156`) | Bug ingredient for D1 |
| 5 | Figure 8 | `internal.rs:395` | OK |
| 6 | Membership | Applied at commit, no pending guard. `remove_peer(self)` is a no-op (`membership.rs:98-100`). Votes are granted to non-members. | Suspicious (design; D5) |
| 7 | Snapshot install keeps a divergent suffix | `log.rs:169-180` keeps the suffix after `last_included_index` without checking the term there | **BUG (D4)** |
| 8 | ReadIndex | `read_index = commit_index` with no current-term-commit check (`read_index.rs:49-66`) ✓. Confirmation counts any ack whose count rose, including acks for pre-probe AEs and old-term responses (`:72-90`). | **BUG (D2, D3)** |
| 9 | Persistence order | Entries: storage, then memory, then reply (`log.rs:113-143`); hard state persisted before replies (cluster) | OK (after the #161 fix) |
| 10 | Panics | Non-contiguous AE entries → slice panic (`log.rs:94`); `resp.last_log_index + 1` overflows (`append_entries.rs:156`) | Low (peers use mTLS); confirmed |

## Leads

All tests are in `repro/nodedb/bughunt.rs`. They run against a copy of the crate with unmodified `src/`,
using `cargo test --offline --test bughunt`, and all 9 pass (a pass means the bug reproduced).

- **D1. A stale-term AE success response inflates `match_index` and commits an entry that only a minority holds.** BUG, confirmed by a test (`bug1_stale_term_ae_response_commits_unreplicated_entries`, 5 nodes).
  1. n1 leads term 1 and appends 2..4.
  2. n3's term-1 success ack (`last_log_index=4`) is delayed.
  3. n1 is overwritten in term 2, then wins term 3.
  4. n1 proposes w@4, which n4 replicates.
  5. The stale term-1 ack from n3 arrives, and n1 commits and applies w with 2 of 5 real holders.
  6. The test then shows n2 collecting real votes from n3 and n5 for term 4 without w.

  The async per-tick RPC tasks in nodedb-cluster make late cross-term responses realistic. `bug1b` shows `match_index` = 50 against a 1-entry leader log, followed by a spurious snapshot request.
- **D2. ReadIndex before a current-term commit.** BUG, confirmed by a test (`bug4_read_index_before_current_term_commit`). The new leader confirms a read at index 1 although x@2 was already committed and acknowledged by the old leader. The cluster serves exactly `probe.read_index` (`nodedb-cluster/src/read_index_wait.rs:46`). No message delay is needed.
- **D3. ReadIndex confirmed by pre-probe or old-term acks.** BUG, confirmed by a test (`bug2_read_index_confirmed_by_pre_probe_response`).
- **D4. InstallSnapshot keeps a divergent suffix.** BUG, confirmed by a test (`bug3_install_snapshot_keeps_divergent_suffix`). The log becomes `[snap@4:t2, 5:t1]`, and the follower acks the stale entry. Alone it does not break commit safety (by argument); it combines with D1's "ack = last index" rule.
- **D5. Membership (suspicious from reading).** Single-server changes are applied at commit with no pending-change guard, although comments claim Raft rejects re-proposals (`raft_loop/membership_convergence.rs:209,285,379`). A partitioned node that holds two uncommitted changes could form disjoint majorities. This is contrived and untested.
- **D6. Liveness (confirmed by tests).** A snapshot never advances the leader's `next_index`, because `InstallSnapshotResponse` carries only the term. A follower whose snapshot is ahead of the leader's view is backed off in the wrong direction.

## Scores

| Criterion | Score / notes |
|---|---|
| (1) Code shape | Good. `&mut self`, synchronous storage, 0 async/unsafe/atomics/locks in the crate. It reads `Instant::now()` inside the core, and response routing is done by an async host with no request ids. |
| (2) Own logic | Yes |
| (3) Immature with users | Very young (6 months), fast-moving (3.8K commits, heavily machine-assisted by the look of the issue texts). Real safety bugs were already found and fixed (#161, #162). Some users (201 stars, a Discord, releases). |
| (4) Size | 2.1K code lines |
| Bug likelihood | **5/5** (D1–D4 confirmed) |
| Spec reuse | Medium-high. Pre-vote, check-quorum, learners, snapshots and ReadIndex are all in our spec. **Single-server membership applied at commit** is not A9-1's "effective on append" shape, so it needs a spec variant (or it is a finding in itself). Observers and the durable-apply floor need extra modelling. |
| Effort | Port 1.5–2 weeks (iterator combinators, `Instant`, `rand`, `tracing` shims). Instrumentation 2–3 weeks. The refinement fails at D1 immediately: the AE response certificate cannot relate a term-t ack to a term-t' leader. |
| Verdict | **Top-2 candidate.** It has the richest bug yield and the closest feature match to our spec. The BUSL licence is fine for research but should be noted. |

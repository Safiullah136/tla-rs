# Screened candidates: trembita-core, Aditya-1304/raft, frugalos/raftlog

These three got a screening pass from a subagent: API shape, features, and the four highest-yield error
classes, with cheap repros. I re-read the key lines for trembita (`node/append.rs:95-110`,
`node/replicate.rs:36-42`) and raftlog (`leader/mod.rs:165-172`), and re-ran both trembita tests.

The repros are in `repro/screen/`. They ran in scratch copies whose `src/` is identical to the clones,
except that raftlog has a test-only `SAVE_DELAY` knob in `test_dsl/impl_io.rs` (diff included) and a
`mod screen_test` line.

## lemarco/craft — crate `trembita-core`

| Item | Value |
|---|---|
| Pinned commit | `46da4cafeea23d78a0c6e75b3ce849f269f4c00a` (2026-09-17) |
| Users | GitHub mirror: 1★, one squashed commit. Upstream is GitLab `lemarco/trembita`: 0★, created 2026-07-05, agent-driven (AGENTS.md, "backlog B-28–B-54 wave"). **Not on crates.io**, even though the README badge claims it is. No users. |
| Core LOC | 3,127 cloc after stripping tests. The Raft-only part (`node/`, `log.rs`, `config.rs`) is about 1.65K; the rest is shard, 2PC, KV and upgrade code. |
| Shape | 0 async, unsafe, atomics or locks. `RaftNode` is `&mut self` with an outbox (`take_outputs`) and a durable delta (`take_persist`). The runtime persists before it sends (trembita-runtime `driver.rs:713-736`). |
| Features | Pre-vote with leader stickiness. No check-quorum. **Leader lease reads** with `lease_ticks = election_timeout_min/2`; real votes don't check the lease, and `campaign()` skips pre-vote. Joint consensus using the latest config in the log. Learners. Single-chunk InstallSnapshot plus `compact()`. ReadIndex. No leader transfer. |
| Testing | tests/ about 2.8K lines; a deterministic simulator (trembita-sim) with a proptest safety harness; cargo-fuzz targets. None of them caught the bugs below. |

Leads:
- **C1. Success reply → `match_index = sent_upper[peer]`, the upper bound of the newest AE sent, not the one acknowledged** (`node/append.rs:97-108`; `sent_upper` is overwritten on every send at `node/replicate.rs:40`). BUG, confirmed by a test (`trembita_screen_stale_ack.rs`, 3 nodes, FIFO delivery):
  1. A heartbeat's reply is held back.
  2. The AEs carrying X are dropped.
  3. The held heartbeat reply makes the leader commit X@2, while the follower's last index is 1.
  4. After a partition, node 3 is elected and commits a different entry at index 2.

  Nothing needs reordering: ordinary pipelining plus one lost message is enough. The InstallSnapshot reply (`node/snapshot.rs:66-78`) has the same flaw.
- **C2. `prev_log.index == 0` skips the prev check** (`append.rs:22`). A delayed duplicate of the first AE after `compact()` re-appends entries 1..2 at indices 7..8. BUG, confirmed by a test (`trembita_screen_prev0.rs`). The test asserts the correct behaviour and **fails** with `last=8, expected 6`; the failure is the reproduction.
- **Suspicious from reading:** the follower commit index can regress on a reordered older AE, because `min(leaderCommit, idx)` is assigned without a monotonicity guard (`append.rs:62-64`). The lease is not honoured by real votes.
- **OK:** Figure 8 (`replicate.rs:80`); no truncation on an all-matching stale AE; term handling; vote persisted before send; election restriction via `LogId` Ord.

| Score | Verdict |
|---|---|
| Bug likelihood **5/5** | Serious on yield, **fails the users criterion** (unpublished, agent-written, 0 users). The leases make it interesting for the spec (our spec has ReadIndex but no lease). |

## Aditya-1304/raft — `src/core`

| Item | Value |
|---|---|
| Pinned commit | `cfe0750124d7d73b136886de75144e148985fb01` (2026-09-18) |
| Users | 16★, 3 forks, created 2026-03. Not on crates.io. Used by the author's `ragnordb` (23★). |
| Core LOC | 2,718 |
| Shape | 0 async, unsafe, atomics or locks. etcd-style `Ready` with `advance_persisted`/`advance_applied`. The runtime persists, then sends, then applies (`runtime/server.rs:334-390`). |
| Features | Pre-vote (no stickiness). Check-quorum. Single-server changes (AddLearner, Promote, Remove), effective at commit, one pending at a time. Learners. Snapshots. ReadIndex with nonces. TimeoutNow. Inflight flow control. No leader no-op on election. |
| Testing | tests/ about 3.75K lines, plus its own deterministic simulator with partitions, crashes, drops and duplication, and invariant checks (election safety, log matching, …). |

Leads:
- **A1. `prev=0` below the snapshot.** `check_prev_log_match` returns Ok for prev=0 (`replication.rs:489`). A delayed duplicate first AE after compaction leaves `first=4, last=3`, so the tail regresses below `commit=6`. BUG, confirmed by a test (`aditya_screen_prev0.rs`). It needs a same-term AE delayed past a local snapshot.
- **Deviation, OK in practice.** Follower commit = `min(leader_commit, last_log_index)` (`replication.rs:194,587-593`); not reachable with an honest leader, by the subagent's argument.
- **Malformed input only.** A non-contiguous entry index reaches `panic!("non-contiguous")` (`storage/mem.rs:168`).
- **OK:** matchIndex (`prev + len`, generation-filtered); Figure 8 (`commit.rs:29`); term and vote handling.

| Score | Verdict |
|---|---|
| Bug likelihood **3/5** | Marginal: well engineered, few users |

## frugalos/raftlog

| Item | Value |
|---|---|
| Pinned commit | `25d663b3e8eda35224cd666e1f1ef05b44ace884` (2021-10-12) |
| Users | 49★. `raftlog` 0.6.0 has 18.3K downloads, and its 6 reverse deps are all frugalos crates. frugalos: last release 2020-11, last push 2022-12. **Dormant.** |
| Core LOC | 3,185 (about 2.4K protocol) |
| Shape | A futures-0.1 `Stream`. Poll-driven role machine; storage and timers are futures from an `Io` trait. The 7 `unsafe` hits are all a "be careful" marker on `unsafe fn io_mut` (`replicated_log.rs:274`, `node_state/common/mod.rs:245`) and its call sites; none is memory-unsafe. |
| Log model | Non-standard `(prev_term, index)` positions with per-term history records |
| Features | No pre-vote (a sticky-follower rule instead). Joint consensus with a CatchUp phase. Snapshots. Heartbeat-seq reads. |

Leads:
- **R1. The leader accepts any larger reported `log_tail.index` without checking prev_term** (`leader/follower.rs:177-187`), and followers report their local tail including a stale suffix (`follower/idle.rs:60-80,126-133`). BUG, confirmed by a test with the repo's own DSL (`raftlog_screen_test.rs::screen_false_ack`): two different entries end up committed at index 1, plus a livelock. This is consistent with open upstream issues #11 and #12 (busy loop).
- **R2. Figure 8 off by one.** `if committed < commit_lower_bound` (`leader/mod.rs:169`) should be `<=`, since `commit_lower_bound` is the no-op's own index. The rule violation is witnessed with the test-only `SAVE_DELAY` knob (`screen_fig8_off_by_one`). The full Figure-8 loss was not built.
- **Liveness, reading plus upstream issue #46.** A leader becomes a *candidate* on a higher-term reply, and the stricter vote order causes the liveness problems reported upstream.

| Score | Verdict |
|---|---|
| Bug likelihood **4/5** | Marginal: dead upstream, futures-0.1 poll design, non-standard log. Useful as a historical witness only. |

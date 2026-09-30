# Tuntii/KayaDB — crate `kaya-raft`

## Identity and maturity

| Item | Value |
|---|---|
| Pinned commit | `1584ffb9d2852b73e5f37f886b5ee76af043d1b2` (2026-09-25) |
| GitHub | 5 stars, 1 fork, 3 contributors, 147 commits. Created 2026-05-18. 16 issues, 55 PRs. MIT OR Apache-2.0. |
| crates.io | `kaya-raft` 0.2.1: 637 downloads (371 recent), 14 versions. Reverse deps are only its own crates (`kaya-net`, `kaya-server`, `kaya-sim`). |
| Nature | A "correctness-first" embeddable distributed KV database. Raft is its replication layer and is also offered as multi-raft. |
| Testing | 1,245 inline test lines plus 162 in `tests/`. `kaya-sim` is a seeded deterministic simulator with drop/dup/reorder/partition, 24 tests, but its oracle is only "one leader per term (sampled) + state equality"; it has no log matching, no leader completeness and no crash/restart. `kaya-jepsen-test` is an in-process bank workload, nightly, `--ignored`. There is no Raft spec (`spec/` covers WAL, txn and manifest only). |
| Bug history | No Raft bug issues or PRs. Commits are feature drops (M11–M25); the only fix-like commit is 2c842f23. |

## Code shape

The core is 2,449 cloc code lines. The protocol-relevant files — node.rs, log.rs, cluster_config.rs,
message.rs and types.rs — are about 1.6K lines; the rest is codecs and a range table.

| Count | Value |
|---|---|
| `async`, `.await`, `tokio`, `unsafe`, `Mutex`/`RwLock`, `Arc<` | 0 |
| Atomics | 0 (one textual hit in a comment) |
| `.unwrap()` | 12 (outside node.rs) |
| `.expect(` | 1 |
| `panic!` | 0 |
| Direct slice/Vec indexing | about 20 |

`RaftNode` offers `tick() -> Vec<Envelope>`, `handle(Envelope) -> Vec<Envelope>` (node.rs:342), `propose`,
`propose_read`, `propose_membership_change`, `compact`, `transfer_leadership` and `broadcast`. The log is
an in-memory `MemLog`. The host (`kaya-server/src/cluster/election.rs:87-132`) sends envelopes, applies
entries and replies to clients **before** it persists hard state and log.

## Features against our spec

| Feature | Present? |
|---|---|
| Pre-vote, check-quorum, lease | no |
| Joint consensus | Yes. The config takes effect at **apply** time (node.rs:1027-1031). The Final entry is appended when Joint is applied. |
| Learners | yes |
| InstallSnapshot / compaction | yes (single chunk) |
| ReadIndex | yes |
| Leader transfer | minimal (the leader steps down and keeps its vote; no TimeoutNow) |
| Multi-raft | yes (`multi_raft.rs`) |

## Leads

The subagent review is mine to vouch for. I re-read `cluster_config.rs:20-22` and `node.rs:780-800`, and
re-ran all 9 tests at the pin (`repro/kaya/bughunt.rs`, mini-workspace with unmodified `src/`).

- **K1. `quorum() = voters.len().div_ceil(2)` is not a majority for even n** (cluster_config.rs:20-22; used by node.rs:385,395,1045). BUG, confirmed by a test (`b1_even_cluster_two_leaders_same_term_and_divergent_commit`). With 4 voters, n1 and n3 both become leader in term 1, and index 2 is committed and applied as "from-1" on one and "from-3" on the other. `b1b`: with 2 voters, each node self-elects. This hits any 4- or 6-voter group, including the transient 3→4 add-voter.
- **K2. Committed entry lost after InstallSnapshot.** BUG, confirmed by a test (`b2`). `MemLog::install_snapshot` keeps the suffix without checking the term at the snapshot index (log.rs:129-150). A follower then acks an empty AE with `match_index = last_index` (node.rs:793), so the leader counts it for an index it does not hold. The committed entry is overwritten after the leader dies.
- **K3. ReadIndex without a current-term commit.** BUG, confirmed by a test (`b4`). `read_index = commit_index` (node.rs:299-301). Acks come from any AppendResponse, including rejections and learners (`b5`, confirmed).
- **K4. Joint-consensus election quorum.** BUG, confirmed by a test as a quorum miscount (`b8`). A {1,2,3}→{3,4,5} candidate wins with votes {3,4} and no old-config majority (cluster_config.rs:586-593, node.rs:450-456).
- **K5. Stale snapshot re-emitted to the state machine** (node.rs:1101). BUG, confirmed (`b3`). The server installs it blindly and rolls back applied state.
- **K6. Host persistence ordering.** Votes, acks and client replies leave before the flush (election.rs:114-132). Hard state and log are separate files (raft_persister.rs:45-51). BUG by reading. The crash-window index shift is confirmed as `b6`; the double-vote is by reading.
- **K7. Recovered leader ships an empty snapshot** (`b7`, confirmed; `DiskRaftStorage` does not persist snapshot bytes).
- **Suspicious from reading:** `term_at(i)` returns the snapshot term for every i ≤ `last_included` (log.rs:67-70); follower commit = `min(leaderCommit, last_index)` (node.rs:784), latent; restart forgets committed membership; stuck-in-Joint after a leader change (node.rs:488).

## Checklist summary

| Item | Verdict |
|---|---|
| Term handling | OK (minor: an equal-term InstallSnapshot does not reset the role) |
| Vote persistence | **bug (host)** |
| One vote per term | OK |
| Election restriction | OK |
| AE truncation | OK |
| Follower commit | latent (min with last_index) |
| Leader ack | **bug** (acks last_index) |
| Figure 8 | OK, but **K1** breaks the quorum itself |
| Membership | **bug** (K4) |
| Snapshots | **bugs** (K2, K5, K7) |
| ReadIndex | **bugs** (K3) |
| Panics | OK for honest peers (overflows only with u64::MAX inputs) |

## Scores

| Criterion | Score / notes |
|---|---|
| (1) Code shape | Excellent core (pure `handle -> Vec<Envelope>`). The persistence contract is violated in the host. |
| (2) Own logic | Yes |
| (3) Immature with users | Very immature (4 months old, 5 stars). **Users are effectively nil**, which fails the "not a zero-user toy" half of criterion 3. |
| (4) Size | 2.4K code lines (about 1.4K protocol) |
| Bug likelihood | **5/5**: K1 is a textbook quorum bug. |
| Spec reuse | Medium: apply-time joint config and follower-acks-last-index need spec variants |
| Effort | Port about 1 week; instrumentation 2 weeks |
| Verdict | **Rich bug source but weak on impact.** The bugs are so basic (K1) that a reviewer may call it a straw man. Good as a secondary example ("the method finds even the obvious ones"); not a headline case. |

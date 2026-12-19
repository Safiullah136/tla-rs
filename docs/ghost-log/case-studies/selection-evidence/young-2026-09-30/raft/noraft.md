# sile/noraft (formerly sile/raftbare)

## Identity and maturity

| Item | Value |
|---|---|
| Repo | https://github.com/sile/noraft. The old `sile/raftbare` URL redirects here; the clones of both names are byte-identical. |
| Pinned commit | `f21ec1664b4397899d917714a730570bf5dc4f1f` (2026-08-22) |
| GitHub | 54 stars, 1 fork, 1 contributor, 450 commits, 0 issues, 47 PRs (all by the author); not archived. `gh api repos/sile/noraft` |
| crates.io `noraft` | 0.7.1, 4,427 downloads (2,987 recent). Created 2026-02-05. Reverse deps: `rufton` and `sukari`, both by the author with 25 and 39 downloads. |
| crates.io `raftbare` (predecessor) | 0.2.2, 9,048 downloads, last release 2026-01-11. Reverse dep: `raftpico` (3,154 downloads, also by the author). |
| Author | Takeru Ohta (sile), also the author of `frugalos/raftlog` |
| Verification / testing | No TLA+, no Jepsen. Property-based tests (`pbt/`, noprop) were added 2026-08-11 (#36), with a cluster safety oracle (#45, #46). Unit tests: `tests/test_scenario.rs`. |

## Code shape

The core is 1,691 cloc code lines, measured over `src/` after removing every `#[cfg(test)]` item with
`disc/strip_tests.py` (brace-matched) and then running `cloc`. The files are `node.rs`, `log.rs`,
`action.rs`, `message.rs`, `config.rs`, `quorum.rs` and `role.rs`. Much of each file is rustdoc.

| Count (after stripping tests) | Value |
|---|---|
| `async fn`, `.await`, `tokio::`, `unsafe`, atomics, `Mutex`/`RwLock`, `Arc<` | 0. The crate is `#![no_std]` and `#![forbid(unsafe_code)]` (lib.rs). |
| `.unwrap()` | 0 |
| `.expect(` | 5 |
| `panic!` / `unreachable!` | 8 |
| `TODO` / `FIXME` | 0 |

Tests total 6,128 lines, 3.6× the core: 1,931 inline test lines, `tests/` 1,397 and `pbt/` 2,800.

The API is sans-I/O. `Node` is a plain struct; the caller invokes `handle_message(&Message)`,
`handle_election_timeout()`, `propose_command()`, `propose_config()`, `heartbeat()` and
`handle_snapshot_installed()`. Each call queues `Action`s (`SetElectionTimeout`, `SaveCurrentTerm`,
`SaveVotedFor`, `AppendLogEntries`, `BroadcastMessage`, `SendMessage`, `InstallSnapshot`), which the
caller drains. Unconsumed actions are merged ("users can achieve pipelining simply by calling multiple
Node methods", action.rs doc).

The log stores no payloads. Entries are `Term(t)`, `ClusterConfig(c)` or `Command`, and an entry's term
is implicit: it is the term of the latest `Term` marker at or before it (log.rs `get_term`).
`AppendEntriesReply` carries the follower's last log position instead of success plus match index.

## Features against our spec

| Feature | Present? | Notes |
|---|---|---|
| Pre-vote | no | `could_be_disruptive_request_vote` is a pre-filter helper only |
| Check-quorum / lease | no | |
| Membership change | joint consensus | Config takes effect when appended (`latest_config` = last config entry in the log). A second change is blocked only while the latest config is joint. The leader finalizes joint→new automatically when the joint entry commits (node.rs:941-967). A removed leader steps down when the final config commits (node.rs:948-954). |
| Learners | yes | `non_voters` |
| Snapshots / compaction | yes | Snapshot transfer is the user's job; `handle_snapshot_installed` rebases the log and the queued actions |
| ReadIndex | no | Only a documented recipe on `heartbeat()` (node.rs:1039-1066); see lead N4 |
| Persistence API | yes | `Actions` ordering contract (action.rs doc, node.rs:271-288) |
| Leader transfer | no | |

## Bug-hunting checklist

| # | Item | Evidence | Verdict |
|---|---|---|---|
| 1 | Step down on a higher term, for every message type | node.rs:1234-1238, generic in `handle_message`, covers replies too | OK |
| 1b | Ignore stale-term messages | Vote replies: node.rs:1324. AE replies: node.rs:1411. Requests get a current-term rejection: node.rs:1268-1276 and 1363-1370. | OK |
| 2 | Vote persisted before the reply | `set_voted_for` queues `SaveVotedFor`; the iterator yields storage actions before messages (action.rs `next`). This is a documented contract. | OK (contract) |
| 2b | At most one vote per term | node.rs:1291-1303 | OK, but see N2 (the vote is overwritten and cleared within a term) |
| 2c | Election restriction | node.rs:1279 compares `LogPosition` via derived `Ord` on `(term, index)` | OK at HEAD. **Fixed only 2026-07-09 (PR #22).** The published `raftbare` 0.2.2 still compares index only (raftbare-0.2.2/src/node.rs:811; see N3). |
| 3 | prev-index/term check | node.rs:1108-1142 | OK |
| 3b | A stale or duplicate AE whose entries all match must not truncate | The first branch (node.rs:1108-1111) returns without touching the log when the last position is contained | OK |
| 3c | Commit = min(leaderCommit, last new entry) | node.rs:1392-1398 uses `min(leader_commit, log.last_position)`, but only when `no_divergence`, which (node.rs:1110 and the append path) means local last == the request's last | OK |
| 3d | Divergence repair | node.rs:1113-1140 truncates the entry at `prev.index` in memory **without an `AppendLogEntries` action** and replies with the shorter last position | OK for safety (only uncommitted entries can conflict). This needs a new "truncate an uncommitted suffix" step in our spec. |
| 4 | matchIndex monotone | node.rs:1441-1451 ignores replies behind match; 1489 advances only on greater | OK |
| 4b | Reply → match | The leader accepts the follower's reported last position only if its own log contains it (node.rs:1453) | OK (log matching) |
| 5 | Figure 8 | node.rs:931-936 | OK |
| 6 | Membership: quorum config | Latest config in the log, for votes (node.rs:1334-1351) and for commit (`rebuild_quorum`) | OK. Standard dissertation choice; joint needs both majorities. |
| 6b | Leader removal | node.rs:948-954 steps down in the same term, but `transition_to_follower` clears `voted_for` (node.rs:726) | See N2 |
| 7 | Snapshot vs suffix | node.rs:1611-1618 keeps the suffix if `since(pos)` exists, else starts an empty log; stale or leader snapshots are rejected by `is_valid_snapshot` (node.rs:1657-1675) | OK |
| 8 | Reads | No ReadIndex in the core. The `heartbeat()` doc recipe omits "wait until an entry of the current term is committed" and "read at a commit index recorded at request time". | Suspicious (documentation; N4) |
| 9 | Persistence ordering | action.rs `next`: storage before network. **But merged `AppendLogEntries` can be malformed:** N1 | **BUG** |
| 10 | Panics from network input | `LogEntries::len` does an unchecked u64 subtraction (log.rs:205). The `debug_assert!(self.contains(entries.prev_position))` in `append_unchecked` (log.rs:616) is reachable from network input (N1): a debug build panics. The other `expect`/`unreachable` sites are guarded by reading. | Bug (debug panic) |

## Leads

**N1. Merged `AppendLogEntries` action loses entries and gets a wrong anchor. BUG, confirmed by a test (end-to-end safety violation).**

The mechanism:
- `Actions::set` merges a new append into a pending one with `existing.append(&log_entries)` (action.rs:135).
- `LogEntries::append` calls `append_unchecked`, whose precondition `self.contains(entries.prev_position)` is only a `debug_assert!` (log.rs:611-625).
- A follower hits this when, within one un-drained batch, it handles an AE from the deposed leader of term t and then an AE from the term t' > t leader that truncates below the anchor of the pending append.
- The README loop and `raftpico::Server::poll` both handle every received message before draining actions.

What happens:
- In a release build, the merged action keeps the old anchor, e.g. `prev=(1,5)`, gets `last=(2,4)` (`len()` wraps to 2^64-1), and yields no entries.
- The documented storage semantics ("replace the persisted suffix after prev_position") therefore write nothing. The stale term-1 entries at 4..5 stay on disk.
- Meanwhile the node replies `last_position=(2,4)` to the new leader, which counts that ack towards commit.
- In a debug build, the `debug_assert` panics.

The repro drives a 5-node cluster by hand (`repro/noraft/e2e_safety.rs`; outputs in `repro/noraft/e2e_release.out` and `e2e_debug.out`):
- n0 leads term 1 and commits index 3. Entries 4 and 5 reach only n1.
- n2 is elected in term 2 by n3 and n4.
- n1 handles n0's AE for index 6 and n2's AE carrying `Term(2)` at index 4 in one batch.
- n2 commits (2,4) with acks from n3 and n1.
- n2 and n3 crash for good; n1 restarts from its durable state.
- n0 becomes leader of term 5 with votes from n1 and n4. Its log has term 1 at index 4.
- The run prints `SAFETY VIOLATION: (2,4) was committed in term 2, but the term-5 leader's log has term 1 at index 4`.

The smaller `repro/noraft/repro_merge.rs` shows the malformed action on one node.

Why the PBT misses it: `pbt/src/lib.rs:675-686` takes `append_log_entries` only to compute latency, and snapshots the node's in-memory state as the durable state (`DurableSnapshot::from_node`). The action's contents are never checked.

The same merge exists in the published raftbare 0.2.2 (`action.rs:113`, `log.rs:437-449`). It is **confirmed at the single-node level** by `repro/noraft/raftbare022_repro.rs` (b): the release build emits `AppendLogEntries prev=(1,5) last=(2,5) entries=[]`, and the debug build panics at raftbare `log.rs:440`.

**N2. The vote is not stable within a term. Spec deviation; safe by argument; not a bug.**
- On an AE from the leader, a follower overwrites `voted_for` with the leader (node.rs:1388-1390).
- A leader that commits its own removal calls `transition_to_follower(self.current_term)`, which sets `voted_for = None` in the same term (node.rs:726, 953).

Safety still holds. Any candidate of term T has a last term < T, while the ex-leader's last entry is its own `Term(T)` marker, so the election restriction rejects the vote. Our spec keeps `voted_for` fixed once cast (`LStepAside` keeps the vote), so a port would fail refinement here. Either the coupling treats `voted_for` as a leader hint, or the spec gains a guarded vote-reset.

**N3. Election restriction by index only in the published `raftbare` 0.2.2. BUG, confirmed by a test. Known and fixed upstream in noraft (#22), still shipped.**

`raftbare-0.2.2/src/node.rs:811`:

```rust
if self.log.last_position().index > last_position.index { return; }
```

A candidate with a longer but older-term log wins votes, which violates leader completeness (the PR #22 text says so). `raftpico` 0.1.1 depends on `raftbare = "0.2.0"` and gets this version. **Confirmed by a test** (`repro/noraft/raftbare022_repro.rs` (a)): a follower with last position (2,3) grants its vote to a term-3 candidate whose last position is (1,5).

**N4. The `heartbeat()` read recipe is incomplete. Suspicious from reading.**

node.rs:1039-1048 tells integrators to heartbeat, wait for a majority and "execute the consistent query". It omits the ReadIndex conditions:
- the leader must have committed an entry of its own term;
- the read must wait for apply up to the commit index recorded when the read arrived.

A new leader following the recipe can serve a stale read. `rufton` and `raftpico` route queries through the log instead (not checked in depth).

**N5. A solo voter commits before its own append is durable. Contract-level; OK by the documented contract.**

With `solo_voter`, `append_proposed_log_entry` advances `commit_index` immediately (node.rs:1094-1102), before `AppendLogEntries` executes. `get_commit_status` then reports Committed for a non-durable entry. The action-ordering doc covers messages, not the user reading `commit_index` inside the same batch.

## History evidence of bug likelihood

Author-fixed protocol bugs in the last 3 months, from `gh pr list -R sile/noraft --state all`:
- #22: election restriction.
- #24: same-term AppendEntries handling.
- #25: log repair after a common-prefix fallback. #13 fixed the same function earlier.
- #27: persist before broadcast. This reverses #7 from 2024.
- #28 and #29: pending actions and reply terms after snapshots.
- #30: truncate overflow.
- #41: non-voter promotion.
- #42 and #43: snapshot commit index and snapshot term.
- #44: stale outbound calls on step-down.
- quorum-shrink fix `054b2e3b`.

The PBT oracle only arrived in #36/#45/#46. With N1, the fix rate says the code is still immature.

## Scores

| Criterion | Score / notes |
|---|---|
| (1) Code shape | Excellent: no_std, forbid(unsafe), sans-I/O, one `&mut self` call at a time. The only wrinkle is batched `Actions` (the persistence boundary is per batch, not per message; N1 lives exactly there). |
| (2) Own logic | Yes, entirely the author's |
| (3) Immature with users | Young (crate 2026-02), heavy recent bug-fix churn. Users are thin: the author's own crates, and about 3K recent downloads that may be mostly CI or bots. |
| (4) Size | 1.7K code lines |
| Bug likelihood | **5/5** (N1 confirmed; N3 in a published crate; 12+ recent fix PRs) |
| Spec reuse | High, with coupling work: implicit-term log (derive entry terms from markers); last-position replies instead of match (packet invariant: "sender's log ended at (t,i)"); in-memory truncate-only repair (a new spec step or a widened `LRejectAppendEntries`); vote overwrite and reset (N2); batched actions (the persistence certificate must be per batch, as for raft-rs Ready). Joint consensus and learners map onto A9-2; snapshots map onto A10. |
| Effort | Port 1–1.5 weeks (small, clean, no deps). Instrumentation and coupling 2–3 weeks. N1 shows up as the "durable log ⊑ acked log" persistence certificate failing, which is exactly where raft-rs's B45–B47 live. |
| Verdict | **Top candidate.** |

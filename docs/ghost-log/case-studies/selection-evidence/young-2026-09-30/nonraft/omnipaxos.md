# haraldng/omnipaxos — Sequence Paxos core (re-check, 2026-09-30)

**Verdict: strong candidate again. Two agreement/consistency bugs confirmed by deterministic
tests against the public API, both in OmniPaxos's own additions to Paxos (trim / log sync /
delta snapshots), which neither the paper's proof nor the TLA+ spec covers. One of them is the
root cause of open issue #152, which upstream attributes to unicache; it reproduces without
unicache.**

Earlier suitability note (read-only reference): `docs/ghost-log/case-studies/survey/omnipaxos.md`
(called the project dormant). That is now out of date: see §1.

## 1. Identity and activity

| | |
|---|---|
| Repo | https://github.com/haraldng/omnipaxos (KTH; EuroSys '23 paper) |
| Pinned commit | `e48d757fea99fdc21879680eea850deee358e1a4` (2026-09-25) |
| Stars | 224 (`gh api repos/haraldng/omnipaxos`, 2026-09-30) |
| Activity | revived: `0c40f3b` "Async Runtime (#170)" 2026-09-19, then release commits; **0.2.3 published to crates.io 2026-09-24** (first release since 0.2.2 in 2023-11). The protocol core under `omnipaxos/src` is unchanged since `bd234be` (2025-02-15) apart from `#[cfg(feature = "async_runtime")]` message plumbing (`git show --stat 0c40f3b`). |
| Downloads | `omnipaxos` 31,191 total / 5,831 recent (crates.io API) |
| Reverse deps | 6: `omnipaxos_runtime`, `omnipaxos_storage`, `omnipaxos_ui`, **`tsoracle-driver-paxos`, `tsoracle-paxos-toolkit`, `tsoracle-standalone`** (prisma-risk/tsoracle, a young timestamp oracle that uses it as its consensus driver) |

## 2. Code shape

`omnipaxos/src` stripped of test modules: **3,700 code lines / 20 files** (includes the
feature-gated `unicache/`, ≈370 lines). Greps over the stripped core: `async fn` 0, `.await` 0,
`tokio` 0, `unsafe` 0, atomics 0, `Mutex` 2 (both in `utils/logger.rs`, logging only), `Arc` 0,
`unwrap()` 33, `expect(` 34 (storage results), `panic!` 4, `TODO` 0. Integration tests
`omnipaxos/tests` = 3,418 code lines (kompact-based, timing-dependent). No model checking of
the code.

Entry points are `OmniPaxos::handle_incoming(&mut self, Message)`, `tick`, `append`,
`take_outgoing_messages` — the sans-io shape (criterion 1 fully met; the new `async_runtime`
crate is a separate host layer).

## 3. Spec situation

EuroSys '23 paper with a hand proof (P2b/P2c) and a PlusCal/TLA+ spec
(`haraldng/omnipaxos-tla`, one commit, 2023-03). Neither covers trim, snapshots, `LogSync`
deltas, flexible quorums or the session/sequence-number layer (earlier note §4). Both bugs below
sit in that uncovered part. A spec for the full feature set would have to be written (route A),
starting from the TLA+.

## 4. Bug-hunting pass

Tests: standalone crate `repro/omnipaxos-survey_repro/` (copy of
`repos/omnipaxos/survey_repro/`; depends on `omnipaxos` and `omnipaxos_storage` by path with
default features off; the workspace's own dev-dependencies need rocksdb, which does not build
here). Messages are routed by hand, BLE messages are dropped, leaders change only through the
public `try_become_leader()`, `tick()` is never called — every run is deterministic. Command:
`cargo test [--release] --test survey_repro -- --nocapture --test-threads=1`. Output:
`repro/omnipaxos-survey_repro.out` (debug: 4 pass / 1 fail; release: 2 pass / 3 fail — the
debug trim tests pass because they expect the panic).

### B1 — BUG, confirmed by a test: trim + stale follower → a decided entry changes (agreement)

`create_log_sync` (sequence_paxos/mod.rs:405-437) with snapshots disabled calls
`get_suffix(common_prefix_idx)` without comparing it to the compacted index. It is reached from
the leader's `send_accsync` "follower's decided index" branch (leader.rs:163-175) and from the
follower's `handle_prepare` (follower.rs:26-28). `trim(None)` trims up to the minimum *accepted*
index of all servers, but resynchronisation starts from the follower's *decided* index, which can
be lower. `sync_log` (storage/internal_storage.rs:319-344) then sets `decided_idx` to the max
over promises without clamping it to the adopted log.

Schedule (`trim_then_resync_stale_follower`, 3 nodes): node 1 leads round 1 and decides 10
entries; the Decide to node 3 is lost (node 3 has accepted all 10). Node 1 calls `trim(None)`
(compacted 10). Node 2 leads round 2 with node 1 only. Node 1 leads round 3; node 3 rejoins.
- debug: panic `attempt to subtract with overflow` in `MemoryStorage::get_suffix`
  (omnipaxos_storage memory_storage.rs:103);
- release (the behaviour the `Storage` contract specifies: an empty vector for a missing range,
  storage/mod.rs:169-171): node 3 receives `AcceptSync(decided 10, sync_idx 0, empty suffix)` and
  ends with `decided_idx=10 accepted_idx=0`; after one more append its decided index drops to 1
  (the clamp at follower.rs:146-151) and `read(0) = Decided(V(100))`, while the cluster decided
  `V(0)` at index 0. **Uniform agreement violated.**

Control `control_no_trim` (same schedule, no trim) passes. Variant
`trim_then_stale_node_becomes_leader` (the stale node becomes leader) ends with the new leader at
`decided_idx 10 > accepted_idx 0`. With `PersistentStorage`, `get_suffix` returns `Err` for this
range (persistent_storage.rs:342-347, by reading), which the core turns into an `expect` panic.
No upstream issue found for this (#129, #134, #96 are different).

### B2 — BUG, confirmed by a test: delta-snapshot sync snapshots non-chosen entries (root cause of open #152)

`sync_log` (internal_storage.rs:319-340) stores the **new** `decided_idx` in the state cache
(line 320) before the `Delta` arm calls `create_decided_snapshot()` (line 334), so the local
snapshot is taken up to the new decided index — over local, never-chosen entries — and the delta
is then merged on top.

Schedule (`delta_sync_snapshots_with_new_decided_idx`): 1,2,3 decided everywhere; partitioned
leader 1 appends 6,7 (never chosen); node 2 leads round 2 with node 3 and decides 4,5; node 2
starts round 3 and node 1 rejoins. Node 1 ends with
`Snapshotted{trimmed_idx: 5, WS([1,2,3,6,7,4,5])}` while nodes 2 and 3 have decided 1..5. Issue
#152 ("Fix sync_test_full", open since 2025-02-05, `gh issue view 152 -R haraldng/omnipaxos`)
shows the identical follower snapshot `[1,2,3,6,7,4,5]` at `trimmed_idx 5` and blames unicache;
this test uses no unicache. The existing tests miss it because the test snapshot's `eq` compares
only `latest_value`.

### Other leads

| # | Where | What | Verdict |
|---|---|---|---|
| O1 | util.rs:36-51 | Hand-written `PartialOrd` for `PromiseMetaData` is not an order (two peers tied on (n_accepted, accepted_idx) are each `<` the other). With `>` strict, the first registered tie wins (the leader's own promise is registered first, leader.rs:40); tied followers send equivalent syncs. But the tie-break decides the *form* of the adopted `LogSync` (plain suffix / delta snapshot / empty suffix from a trimmed log), i.e. whether B1 or B2 fires. | OK by itself (earlier note's lead downgraded) |
| O2 | leader.rs:257-285 | `decided_idx` = max over all promises, log from the max-(n_accepted, accepted_idx) promise. Without trim, quorum intersection keeps it within the adopted log; with trim it does not (B1). | bug via B1 |
| O3 | ballot_leader_election.rs:24, 53-57 | `Ballot`'s `Ord` ignores `config_id` while the derived `Eq` includes it; BLE filters by config, SequencePaxos does not — an old-configuration Prepare with higher `n` reaching a new-configuration instance would be promised. Depends on an undocumented routing contract. | suspicious |
| O4 | util.rs:110 (`pid_to_idx`) | Index out of bounds for `pid > max_pid`, underflow for `pid == 0`; reachable from `handle_preparereq`/`handle_notaccepted`. `preparereq_from_unknown_pid_panics_leader` confirms the panic with pid 4. Needs misrouted input. | confirmed panic, low severity (hardening) |
| O5 | leader.rs:316-345 | `handle_accepted`: same-ballot check, `is_chosen` with flexible quorums relies on R+W>N enforced at omni_paxos.rs:113-116. | OK |
| O6 | follower.rs:88-151, util.rs:382-390 | Sequence-number gating of AcceptDecide/Decide; a Decide above the accepted log is clamped. | OK |
| O7 | leader.rs:353, follower.rs:183 | Cached outgoing index `unwrap`: caches are reset when `take_outgoing_messages` drains (mod.rs:258-259). | OK |
| O8 | follower.rs:19-45, 56-75, 119-124; internal_storage.rs:257-268 | Promise/AcceptSync/stopsign are stored before the reply; with batching, `Accepted` only reports flushed indices. | OK |

## 5. Scores

| criterion | score | note |
|---|---|---|
| 1 shape | 5/5 | sans-io, `&mut self`, 0 async/unsafe/atomics |
| 2 own code | 5/5 | authors' own protocol (Omni-Paxos) |
| 3 young, used | 3/5 | 5 years old but pre-1.0 (0.2.3), release just revived, 31K downloads, used by tsoracle; long-open correctness issue |
| 4 size | 5/5 | 3.7K (3.3K without unicache) |
| 5 property | 5/5 | uniform agreement of decided entries + panic-freedom |
| bug likelihood | 5/5 | two confirmed bugs in uncovered features |

Effort: port ≈ 3.3K lines with generics over `Entry`/`Storage`/`Snapshot` (associated types);
spec must extend the TLA+ with trim, snapshots and `LogSync` — route A. The payoff story is
clean: "the paper proof covers the protocol, the bugs live in the engineering the proof leaves
out".

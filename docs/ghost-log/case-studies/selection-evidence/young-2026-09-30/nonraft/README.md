# Young non-Raft consensus/replication in Rust — survey + first bug-hunting pass (2026-09-30)

Scope: young/immature Rust implementations of non-Raft consensus and replication protocols, as
bug-hunting case studies for ghost-log refinement. Criteria (from the task): (1) single-threaded
sans-io core, no `unsafe`/atomics/shared memory; (2) the authors' own protocol code; (3) not very
mature but used; (4) core ≤ ~8K lines; (5) crisp safety property + panic-freedom.

Files in this directory:
- `rbft.md` — raylsnetwork/rbft (QBFT). **Confirmed fork bug.**
- `omnipaxos.md` — haraldng/omnipaxos (Sequence Paxos). **Two confirmed bugs.**
- `malachite.md` — circlefin/malachite (Tendermint).
- `iggy-vsr.md` — apache/iggy `core/consensus` (VSR).
- `others-and-rejects.md` — discovery method, shape table for all 21 measured code bases, rejects.
- `repro/` — the tests: `rbft-survey-tests.patch` + `.out`; `omnipaxos-survey_repro/` + `.out`;
  malachite tests if any (see malachite.md).

Method for counts: `../../measure_nr.sh` (strip `#[cfg(test)] mod` blocks and test files, then
`cloc`, then `grep -rE` on the stripped copy). Star/push facts from `gh api repos/…` on
2026-09-30; downloads/reverse deps from the crates.io API.

## Summary table

| candidate | protocol | pinned commit | stars / downloads / users | core LOC (non-test) | async fn / .await / unsafe / atomics / locks | bug likelihood | spec | verdict |
|---|---|---|---|---|---|---|---|---|
| raylsnetwork/rbft | QBFT (IBFT) | 9312413a | 15★ / not on crates.io / **no users found** | 2,968 | 0 / 0 / 0 / 0 / 0 | **5 — fork confirmed** | ConsenSys Dafny L1 spec **with machine-checked safety proof** (the code says it translates it) | **#1 find target**; users are the weak point |
| haraldng/omnipaxos | Sequence Paxos (+BLE, trim, snapshots, reconfig) | e48d757f | 224★ / 31K dl / tsoracle (3 crates) | 3,700 | 0 / 0 / 0 / 0 / 0 (2 logger Mutex) | **5 — two bugs confirmed** | EuroSys '23 hand proof + TLA+ (cover neither trim nor snapshots) | **#2**; revived (0.2.3 on 2026-09-24) |
| circlefin/malachite | Tendermint | 72143f6c | 459★ / 27K dl / Arc, Starknet pathfinder | 5,887 | 34 / 55 (coroutine yields) / 0 / 0 / 0 | 3 — crash-equivocation witness (known #1445) | in-repo Quint; AgreementInv never checked (#1563) | **#3**; safest "prove" target |
| apache/iggy core/consensus | VSR (TigerBeetle-style) | 3a00b5ba | 4,967★ / (SDK 317K) / Iggy server | 8,400 + ≈9.9K async host | 17/18 core, 78/278 host / 0 / 0 core / 0 (`Cell`/`RefCell` state) | 5 historically (#3824, #4073 data-loss fixes); none new | none | reject for now: shape (protocol logic across awaits) and size fail; moving target |
| NBnet/hotmint | HotStuff-2 | 3786fd2e | 4★ / 921 dl / none | 3,861 | 13 / 29 / 0 / 0 / 4 | not assessed | none | reject (no users, async engine) |
| conradludgate/paxosans | Multi-Paxos | 933cb76d | 4★ / unpublished / none | 822 | 9 / 4 / 0 / 0 / 0 | not assessed | own TLA+ + stateright | reject (no users, already model-checked) |
| hyperscalers/hyperscale-rs | Hyperscale BFT | af1f856b | 30★ / – / "Do not use" | 13,586 | 0 / 3 / 0 / 0 / 0 | not assessed | 10 Quint models | reject (size, WIP) |
| kimberlite-vsr | VSR | 96c76fad | 8★ | 11,897 | 0 / 0 / 0 / 200 / 19 | not assessed | Kani proofs exist | reject |

Full shape table (21 code bases) and one-line rejects: `others-and-rejects.md`.

## Bug leads (honest labels)

| # | candidate | file:line | what | label |
|---|---|---|---|---|
| 1 | rbft | node_auxilliary_functions.rs:617-646, 757-770 (+ fallback 1012-1040) | Fresh-block justification ignores round changes that prepared another block and those with < f+1 matching support; Dafny requires *all* RCs unprepared. Honest leader abandons a possibly committed value → **two sealed blocks at one height with 4 honest nodes and message loss only** | **confirmed by a test** (`survey_r1/r2/r3`) |
| 2 | rbft | node_auxilliary_functions.rs:617, 683-697 | f+1 / 2f+1 matching-RC requirements stronger than Dafny → blocks justification of a prepared value (liveness after fixing #1) | suspicious from reading |
| 3 | rbft | node_auxilliary_functions.rs:1113-1120, 738-747 | RC-carried prepares filtered by `round == new_round` are never usable; one conflicting-digest prepare breaks `.all()` | suspicious from reading (liveness) |
| 4 | rbft | node_auxilliary_functions.rs:1388; types/blockchain.rs:58-63 | NewBlock accepted for any height ≥ current, no parent link, seals checked against current validator set | suspicious from reading |
| 5 | rbft | rbft-node/src/rbft_consensus.rs:717 | No persistence of round/prepared state across restart | suspicious (design; outside Dafny model) |
| 6 | omnipaxos | sequence_paxos/mod.rs:405-437; leader.rs:163-175; internal_storage.rs:319-344 | trim(None) + stale follower: log sync from below the compacted index; `decided_idx` not clamped → node later reports a different decided entry at index 0 (release), panic (debug) | **confirmed by a test** (`trim_then_resync_stale_follower`, `trim_then_stale_node_becomes_leader`) |
| 7 | omnipaxos | storage/internal_storage.rs:319-340 | `sync_log` writes new `decided_idx` before creating the decided snapshot → snapshot contains never-chosen entries; exactly open issue #152's `[1,2,3,6,7,4,5]`, without unicache | **confirmed by a test** (`delta_sync_snapshots_with_new_decided_idx`) |
| 8 | omnipaxos | util.rs:110 | `pid_to_idx` panics on pid 0 / pid > max_pid from `PrepareReq`/`NotAccepted` | confirmed by a test (panic); needs misrouted input — hardening |
| 9 | omnipaxos | ballot_leader_election.rs:24, 53-57 | `Ballot` `Ord` ignores `config_id`, `Eq` includes it | suspicious from reading |
| 10 | omnipaxos | util.rs:36-51 | `PromiseMetaData` partial order invalid on ties | OK by itself (selects the LogSync form that triggers 6/7) |
| 11 | malachite | handle/sync.rs:178-184; mux.rs:285-290; driver.rs:426-429 | Sync commit certificate not WAL'd → round skip lost on replay → own conflicting prevote in the same round after crash (open #1445) | **confirmed by a test at core level**; end-to-end not shown |
| 12 | malachite | mux.rs:405-421 | `pol_round == round` proposal makes the node drop a current-round polka (paper L36 / Quint disagree) | confirmed by a test; liveness, needs Byzantine proposer |
| 13 | malachite | handle/proposal.rs:38-134 | Far-future proposals unbounded (votes capped at +10 rounds) | confirmed by a test; resource |
| 14 | malachite | threshold.rs, keeper.rs, state_machine.rs | thresholds, equivocation, locking, decision | OK |
| 15 | iggy | impls.rs:3933-3938 vs metadata.rs:1404-1430 | `assert!(header.replica < replica_count)` reachable from a member's PrepareOk (no id check on that path) | suspicious from reading (hardening) |
| 16 | iggy | impls.rs:4109-4131 | Authors' TODO: partition prepare checksum covers the header only; merge may count a divergent body as a copy | suspicious (self-reported) |
| 17 | iggy | impls.rs:2879-2960 | SVC for the current view accepted in normal status | suspicious (liveness noise) |
| 18 | iggy | impls.rs:1727-1760; metadata.rs:3831-3852 | quorum intersection; ack only on checksum-equal durable slot | OK |

## Ranked top 3

1. **rbft (QBFT)** — small (3K), pure `&mut` transitions, the authors' Dafny spec + safety proof
   to plug in, and a confirmed fork. Biggest risk: nobody uses it (no crate, no dependent repo;
   Rayls' public L1 uses bullshark; main idle since 2026-03-20), so impact rests on "a company's
   QBFT that claims to follow a verified spec forks".
2. **omnipaxos** — sans-io, 3.7K, real (if small) user base, two confirmed agreement bugs in
   features no proof covers, one explaining a 19-month-old open issue. Biggest risk: we must
   write the spec for trim/snapshot/LogSync ourselves (route A), and snapshot/storage generics
   add port cost.
3. **malachite** — cleanest engineering, real users, Quint available. Biggest risk: the
   Tendermint rules probably verify clean; the interesting finding (#1445) is known upstream and
   lives in crash/persistence, which needs a WAL-replay model in the spec.

## Could not determine

- Real users of rbft (only negative evidence: no crate, no references in the Rayls org).
- End-to-end reachability of malachite M1 through the engine/sync actor timing; Arc voting-power
  scale vs u64 overflow; pathfinder's current crate version.
- omnipaxos B1/B2 with BLE-driven (not `try_become_leader`) elections, and the PersistentStorage
  path (rocksdb did not build here); whether B2 matters for tsoracle (reading suggests benign).
- iggy: no new bug — the protocol surface (≥ 20K lines incl. async host) was only sampled.
- Upstream issues were not opened (by instruction).

# circlefin/malachite — Tendermint core (core-state-machine / votekeeper / driver / consensus)

**Verdict: best-engineered candidate; the Tendermint rules themselves look clean (thresholds,
locking, decision, equivocation all OK by reading). Three leads with core-level test witnesses:
a crash-recovery path to a conflicting own prevote (open upstream issue #1445, now with a
concrete execution), a driver/mux divergence from the paper and Quint (liveness), and unbounded
far-future proposals (resource). Bug likelihood 3/5.**

## 1. Identity

| | |
|---|---|
| Repo | https://github.com/circlefin/malachite (formerly informalsystems/malachite) |
| Pinned commit | `72143f6c99a98452b587e1c392bdb80944eb2232` (2026-08-27, "sync v0.8.0"); pushed 2026-09-15 |
| Stars | 459 |
| Crates | `informalsystems-malachitebft-core-consensus` 27,298 total / 8,132 recent downloads, reverse deps include `pathfinder-consensus` (Starknet's pathfinder node); new `arc-malachitebft-*` 0.7.0-pre (681 downloads). Workspace 0.8.0. |
| Users | README: consensus foundation of Circle's Arc; thanks Starknet/StarkWare, Farcaster, Shielded Labs (Zcash Crosslink). README says "not externally audited". |
| Activity | main: 2026-08-27, 2026-06-22 (#1567 sync fix), May 2026 ports from downstream fork |

## 2. Code shape

Four core crates, stripped of tests: **5,887 code lines / 53 files** (largest: driver.rs 651,
handle/driver.rs 394, full_proposal.rs 393, state_machine.rs 360, mux.rs 357). Greps: `async fn`
34, `.await` 55, `tokio::` 0, `unsafe` 0 (the 3 raw hits are `#![forbid(unsafe_code)]`),
atomics 0, locks 0, `Arc` 1 (an error type), `unwrap()` 0, `expect(` 5, `panic!` 5.
The async is a genawaiter coroutine: every `.await` is an effect yield (`perform!`, 47 sites;
macros.rs:66-87) or a call to another handler — no real I/O in the core. Port cost: turn effect
yields into an explicit output list (mechanical but real; resuming effects that return values,
e.g. signing/verification, become oracle calls).
Tests: core crates' `tests/` 9,731 code lines; `code/crates/test` (app + MBT harness) 15,421.
Test/core ratio ≈ 1.7 without the MBT harness.

## 3. Spec situation

In-repo Quint: `specs/consensus/quint/{consensus,driver,statemachineAsync,TendermintDSL}.qnt`.
`AgreementInv` is defined (statemachineAsync.qnt:70) but never checked to hold: CI
(`.github/workflows/quint.yml`) only typechecks and runs `quint test` on `*Test.qnt` with 100
samples; the Makefile `verify` target checks only the votekeeper invariant, manually. Open issue
#1563 (2026-06-06) proposes machine-checking `AgreementInv`. MBT (`mbt.yml`) conformance-tests
the state machine and the vote keeper, **not** `driver.qnt`/mux — lead M2 is in that layer.
Tendermint (arXiv 1807.04938) has a well-known inductive argument. Route B (Quint) with a
proof we would have to supply.

## 4. Bug-hunting pass

Tests (kept in the scratch clone, copies in `repro/malachite/`, output
`repro/malachite/malachite-survey-tests.out`, all pass — each passing test *witnesses* the lead):
`core-driver/tests/survey_pol_round.rs` (2), `core-consensus/tests/survey_sync_skip_restart.rs`,
`core-consensus/tests/survey_future_proposals.rs`. Build: `CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=cc
cargo test -p arc-malachitebft-core-driver --test survey_pol_round` etc.

| # | Where | What | Verdict |
|---|---|---|---|
| M1 | handle/sync.rs:178-184; engine/src/wal/entry.rs:71-74; core-driver/src/mux.rs:285-290; driver.rs:426-429; handle/driver.rs:403-414 | A verified commit certificate from sync is fed to the driver **without a WAL entry**; a higher-round certificate without the proposal becomes `SkipRound(cert_round)`; the node times out and votes in that round (WAL'd). On replay the skip is not reconstructed, and the only guard against a conflicting own vote (`last_prevote`) is reset by restart. Test: cert for (r=2, X) at r=0 → prevote nil at r=2 → crash → replay leaves r=0 → two peers' r=2 prevotes + proposal X → node prevotes X at r=2. Output `pre-crash prevotes at r=2: [Nil]; post-crash: [Val(ValueId(20817))]`. End-to-end also needs: propose timeout before the host decides the synced value, a crash in that window, and sync not re-delivering within `wal_replay_delay` (5 s default, config/src/lib.rs:756). Open upstream #1445 "Consensus WAL must store received certificates" ("not easy to test"). | **confirmed by a test at core level** (own-vote equivocation after crash); end-to-end reachability not shown |
| M2 | mux.rs:405-421 (also :334-346) | With a proposal whose `pol_round == round`, the L28 arm (`pol_round == threshold_round`) is checked before the L36 arm, without `pol_round < proposal_round`; yields `ProposalAndPolkaPrevious`, which state_machine.rs:56-61,133-138 rejects — the node neither precommits nor sets validValue on a current-round polka. Paper L36 accepts any vr; Quint `driver.qnt` `handlePrevote` requires `r < cs.round`. No `pol_round < round` validation on receipt (handle/proposal.rs). Needs an equivocating Byzantine proposer. | **confirmed by a test**; liveness divergence only |
| M3 | handle/proposal.rs:38-134 vs handle/vote.rs:80-97 | Votes are bounded by `MAX_FUTURE_ROUND_LOOKAHEAD = 10`; proposals are not (only 2 per (height, round)). Test: one validator's 2,000 signed proposals for rounds ≥ 1000 are all stored and WAL-appended at r=0. Network-layer rate limits not checked. | **confirmed by a test**; resource/DoS |
| M4 | core-types/src/threshold.rs:68-78; keeper.rs:220 | +2/3 is strict `weight*3 > total*2` over total voting power; f+1 is >1/3; tallies per (round, type, value); nil never counts toward a value; commit certificates keep only same-round `Val(id)` precommits (the tendermint-rs #282 analogue is OK). Unchecked `.sum()` at round_weights.rs:45 and `+` at round_votes.rs:67, but release profile has `overflow-checks = true`. | OK |
| M5 | keeper.rs:94-134; vote.rs:149-159; driver.rs:573-579 | Conflicting second vote not counted (first wins, evidence recorded); identical duplicate not re-tallied; unknown validators rejected before counting. | OK |
| M6 | state_machine.rs:336-368, 374-413, 438-466 | L22/L28/L36 locking rules match the paper; lock/valid updated only in step Prevote. | OK |
| M7 | mux.rs:130-145, 277-282, 372-378; state_machine.rs:571-589 | Decision needs a valid proposal + 2/3 precommits of the same round; at most once per height. | OK |
| M8 | decide.rs:55-57; proposal_keeper.rs:111-122 | Panics on locally built invalid certificate / two proposers per round; the latter had history (#1135, #1208) and is now guarded by the expected-proposer check (proposal.rs:201-213). | OK (not reachable from a Byzantine minority by reading) |
| M9 | handle/vote.rs:118-125; engine consensus.rs:1398-1407, 1697-1705 | Own vote: sign → WAL append → publish; engine fsyncs before any publish. | OK apart from M1 |

## 5. Scores

| criterion | score | note |
|---|---|---|
| 1 shape | 4/5 | sequential effect-based core; coroutine yields cost porting effort |
| 2 own code | 4/5 | own implementation of a well-known protocol, co-developed with Quint + MBT |
| 3 young, used | 4/5 | pre-1.0 (0.8.0), used by Arc/Starknet; not very young (2023) |
| 4 size | 5/5 | 5.9K |
| 5 property | 5/5 | agreement per height; no own equivocation across crash; panic-freedom |
| bug likelihood | 3/5 | pure rules 1-2/5; persistence/crash gaps and the un-MBT'd mux raise it |

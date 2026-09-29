# paritytech/finality-grandpa — category-1 candidate (non-Raft, but it IS consensus)

`$S` = `<scratchpad>/cat1/`.
Clone `$S/repos/finality-grandpa`, HEAD `321973e`, commit date **2025-02-12** ("Bump
actions/checkout from 3 to 4").

## 1. Identity

- `gh api`: **141 stars**, `pushed_at 2026-02-09`, not archived, created 2018-06-26.
- crates.io `finality-grandpa`: **9,825,025 total / 779,190 recent**, max 0.16.3 (2025-02-11).
- Users: every Substrate chain — `paritytech/polkadot-sdk/Cargo.toml:843`
  `finality-grandpa = { version = "0.16.3" }`, consumed by `sc-consensus-grandpa`
  (Polkadot, Kusama, parachain relay). Reverse deps (22) also include **bridge verifiers**:
  `bp-header-chain` (Parity bridges), `ismp-grandpa` (Hyperbridge), `grandpa-verifier`,
  `pallet-ibc` — they use `validate_commit` / justification checks as a light client.
- Maintenance mode: last functional change is years old; last commit is a CI bump.

## 2. Core protocol module(s)

`cloc src`: 13 files, 5,265 code lines (incl. inline tests and `testing.rs`/`fuzz_helpers.rs`,
771 code lines between them). Non-test raw line counts (first `#[cfg(test)]`):
`round.rs` 690 (vote accounting, `import_prevote`/`import_precommit`, estimate/finalized/completable),
`vote_graph.rs` 593 (GHOST over the block DAG), `voter/mod.rs` 1,077, `voter/voting_round.rs` 789
(`construct_prevote` l.670, `construct_precommit` l.740 — the voter's safety rules),
`voter/past_rounds.rs` 361, `voter_set.rs` 180, `bitfield.rs` 203, `round/context.rs` 155,
`weights.rs` 129, `lib.rs` ~700 (types + `validate_commit` l.434). Roughly **3.3K code lines of
protocol**.

Two layers with different shapes:
- `Round`, `VoteGraph`, `validate_commit`: **pure, synchronous, `no_std`-capable**
  (`lib.rs:29` `#![cfg_attr(not(feature = "std"), no_std)]`), fuzzed (`fuzz/afl_targets/{graph,round}.rs`).
- `voter/*`: a **hand-written `Future`/`Stream` state machine** — `impl Future for Voter` (`voter/mod.rs:845`),
  `fn poll(&mut self, cx: &mut Context)` in `voting_round.rs:171`, `BackgroundRound: Future`
  (`past_rounds.rs:108`), `futures::channel::mpsc`, `Arc<Mutex<InnerVoterState>>` (`voter/mod.rs:485`),
  and an `Environment` trait whose methods return futures (timers, round data). No `async fn`, but
  the control flow is poll-driven, not handler-driven.

## 3. Code-shape metrics (`$S/shape.sh src`)

| metric | count | where |
|---|---|---|
| `async fn` / `.await` / `tokio::` | **0 / 0 / 0** | poll-based instead (see above) |
| `unsafe` | 1 | `voter_set.rs:113` `NonZeroUsize::new_unchecked` |
| `Atomic*` / `Ordering::` | 2 / 0 | `bridge_state.rs:25` `task::AtomicWaker` |
| `Mutex`/`RwLock` | 22 | `parking_lot` in `voter/mod.rs`, `bridge_state.rs` |
| `unwrap()` / `expect(` / `panic!` | 124 / 53 / 10 | mostly tests |
| `dyn ` | 6 | |

## 4. Crisp safety property

Yes: **no two conflicting blocks are finalized** (by any honest voter, or accepted via any valid
commit) while byzantine weight < 1/3. For the pure layer alone: `validate_commit` accepts only
commits carrying ≥ 2/3 weight of precommits on descendants of the target (the bridge/light-client
property).

## 5. Spec availability

- Paper with pen-and-paper proofs: Stewart & Kokoris-Kogia, *GRANDPA: a Byzantine Finality Gadget*,
  arXiv:2007.01560.
- Model checking: *Formal modeling and verification of GRANDPA finalization safety in Polkadot*,
  Scientific Reports 2026 (Promela/SPIN model of authority updates, prevote/precommit, finalization).
- Web3 Foundation funded an MLabs project for Coq proofs of GRANDPA safety (W3F "Decentralized
  Futures: Introducing MLabs" post); I could not locate its repository or status.
- No TLA+/Quint from Parity; no prior work on this crate's code.

## 6. Bug signal

Issues (`gh search issues --repo paritytech/finality-grandpa`): few and old — #4 "Count weight from
equivocations", #34 "Count equivocations as voting for everything", #50 (open since 2019) "Compute
correct initial finalized number for backgrounded rounds in voter". Fix PRs: #7 "fix finality logic"
(2018), #62 "Fix primary proposal" (2019), #101 "a fix for `VoteGraph::find_ancestor`" (2019, found
by fuzzing), #122 "Fix background round pruning" (2020), #152 "Fix commit validation to allow
precommits lower than commit target" (2022). Mature, low recent churn → low bug likelihood.

## 7. Effort and biggest blocker

- Verifying `Round` + `VoteGraph` + `validate_commit` is feasible (~1.5K LOC pure), but safety of
  GRANDPA depends on the **voter's** rules (`construct_prevote`/`construct_precommit`, round
  completion) which sit inside poll-driven futures with `Arc<Mutex>` shared state. Our method needs
  those as sequential handlers → a structural rewrite of `voter/`, i.e. not near-verbatim.
- **Biggest blocker**: the poll/`Future` voter plus the fact that it is consensus (the user asked
  for non-consensus first). Secondary: the GHOST vote-graph proofs are nontrivial.

## 8. Verdict — **Optional**

Huge deployment and a crisp safety property, but it is a BFT consensus gadget (only "non-Raft"),
the safety-relevant voter is poll-driven futures, and the code is mature with little recent bug
activity. A narrower target — "`validate_commit` / justification verification as used by bridges"
— is pure and crisp but single-node and small (little to report).

**Could not determine**: status/location of the W3F-funded Coq proofs; whether
`sc-consensus-grandpa`'s `Environment` implementation (polkadot-sdk, ~50 KB `environment.rs`) adds
safety-relevant logic that would also need to be covered.

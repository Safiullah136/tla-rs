# raylsnetwork/rbft — QBFT (Istanbul BFT) core, "translated from Dafny"

**Verdict: strongest bug-hunting candidate of this pass. A confirmed agreement violation (fork)
with four honest validators and only message loss, reproduced by a test against the crate's own
swarm harness. Best spec situation of any candidate (the ConsenSys Dafny spec the code claims to
translate, with a machine-checked safety proof). Weakest point: users — none found.**

## 1. Identity

| | |
|---|---|
| Repo | https://github.com/raylsnetwork/rbft ("Rayls Byzantine Fault Tolerant consensus built on Reth") |
| Pinned commit | `9312413a2abcbd9f411eacbcf370164f37d9986c` (2026-03-20, main) |
| Stars / forks | 15 / 3 (`gh api repos/raylsnetwork/rbft`, 2026-09-30); pushed 2026-08-24 (dependabot branches only; last main commit 2026-03-20) |
| History | public history starts at `8689e71` "Initial public release" 2026-03-06; 22 commits on main (`gh api repos/raylsnetwork/rbft/commits`) |
| crates.io | not published (`crates.io/api/v1/crates/rbft` → does not exist) |
| Users | **none found.** Owner is a real company (Rayls / Parfin). `gh api search/code?q=rbft+org:raylsnetwork` returns hits only inside `rbft` itself; the org's public L1 node `raylsnetwork/axyl` (29★, pushed 2026-09-29) is "reth + bullshark + narwhal", not rbft. |
| Version | crate `rbft` 0.9.0 |

## 2. Code shape (criterion 1)

Core = `crates/rbft/src` minus `tests.rs` (measured with `measure_nr.sh`, which strips
`#[cfg(test)] mod` blocks and test files, then `cloc`):

| file | code lines |
|---|---|
| node_auxilliary_functions.rs | 1,099 |
| node.rs | 490 |
| types/qbft_message.rs | 440 |
| types/node_state.rs | 422 |
| types.rs | 342 |
| rest (blockchain, signature, configuration, lib) | 175 |
| **total** | **2,968** (9 files) |

Greps over the stripped core: `async fn` 0, `.await` 0, `tokio::` 0, `unsafe` 0,
`Atomic`/`Ordering::` 0, `Mutex`/`RwLock` 0, `Arc` 0, `RefCell` 0, `unwrap()` 0, `expect(` 14,
`panic!` 1, `TODO/FIXME` 0 (there are prose TODOs, e.g. node_auxilliary_functions.rs:323).
Tests: `tests.rs` = 1,918 code lines (a `NodeSwarm` simulator with message delays); ratio
tests/core ≈ 0.65. No model checking, no fuzzing of the core.

Shape is ideal: every transition is a pure function `upon_*(current: &mut NodeState) ->
Option<Vec<Message>>` (node.rs:29, 99, 138, 228, 320, 362, 478), dispatched by
`node_next_sub_step` (node.rs:635) exactly as Dafny's `NodeNextSubStep`. The host
(`crates/rbft-node`, 3,810 code lines, 88 `async`/`.await` hits) only feeds messages and time in
(`rbft_consensus.rs:1618-1621`: `add_messages` then `node_next`). Crypto (ECDSA recover via
alloy) must be trusted/abstracted.

## 3. Spec situation (criterion 5)

- The crate says it is a translation of the ConsenSys Dafny QBFT spec (node.rs:2 "QBFT
  Specification predicates and functions translated from Dafny node.dfy"; lib.rs:5).
- Reference: https://github.com/Consensys/qbft-formal-spec-and-verification @ `1630128e`
  (2023-02-23): `dafny/spec/L1` (spec) + `dafny/ver/L1` (machine-checked **safety** proof),
  17,664 Dafny lines in total. Liveness is not proved.
- So route B (plug in the authors' model) applies directly: the abstract spec is the Dafny L1
  node/system model, and the consistency invariant already has a checked proof. The Rust
  deviates from it in several commented places ("not in the spec", "not in the Dafny"), and
  those deviations are exactly where the bug below sits.
- Safety property: no two blocks with a valid quorum of commit seals at the same height
  (Dafny "consistency"); plus panic-freedom.

## 4. Bug-hunting pass

### L1 — BUG, confirmed by a test: the "no prepared value" branch ignores prepared round changes for other blocks → fork

`is_proposal_justification` (node_auxilliary_functions.rs:556-775), round > 0 case:

1. It groups round changes by prepared round **only if the RC's prepared value equals the digest
   of the proposed block with its round/proposer rewritten** (lines 617-635:
   `if digest(&prepared_block) != prepared_value { continue; }`).
2. It keeps a prepared round only if at least f+1 senders support it (lines 617, 637-646).
3. If no prepared round survives, it takes the **else branch at lines 757-770**, which accepts any
   fresh block that is valid for the round (`validate_block && round_number == round && height &&
   proposer == leader`).

Dafny `isProposalJustification` (`dafny/spec/L1/node_auxiliary_functions.dfy:515-562`) takes the
fresh-block branch only if **every** round change has no prepared round and no prepared value
(lines 534-535); otherwise the block must be the one named by an `isHighestPrepared` RC, backed by
a quorum of prepares. The Rust weakens this in two ways: RCs that prepared a *different* block are
invisible, and RCs that prepared *this* block but have fewer than f+1 (or, lines 683-697, fewer
than 2f+1) supporters fall through to the fresh-block branch.

Consequences:
- A proposer may propose a fresh block although a quorum of the justification reports a prepared
  value (validators accept it via `is_valid_proposal`, node_auxilliary_functions.rs:810-913).
- Even an **honest** proposer does so: `has_received_proposal_justification`
  (node_auxilliary_functions.rs:916-1051) first tries the blocks carried in the RCs; if that check
  fails (e.g. only 2 of the 3 RCs report the prepared value, below the 2f+1 required at line 683)
  it falls back to "Try with our own proposed block" (line 1012) and the fresh block passes the
  weakened else branch.

Schedule (n = 4, f = 1, quorum 3; no Byzantine node, only loss/delay of round-0 messages at
height 1): node 0 (round-0 proposer) proposes v; nodes 0,1,2 prepare v and send commits; only node 0
receives them, seals v at height 1 (seals from 0,1,2) and its NewBlock is lost; prepares never reach
node 3. Nodes 1,2,3 time out; RCs for round 1: nodes 1,2 report prepared (0,v), node 3 reports
nothing. Round-1 leader (node 1) finds only 2 < 3 RCs for v, falls back to its own block w, and
nodes 1,2,3 prepare, commit and seal w at height 1. Nodes 1 and 2 have signed commit seals for
two different blocks at the same height.

Reproduction (patch `repro/rbft-survey-tests.patch`, appended to `crates/rbft/src/tests.rs` of the
scratch clone; run with `CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=cc
CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS= cargo test -p rbft --lib survey_ -- --nocapture
--test-threads=1`; output in `repro/rbft-survey-tests.out`):

- `survey_r1_fresh_block_accepted_despite_quorum_prepared_for_other_value`: 3 RCs for round 1 all
  report prepared (0, v); a round-1 proposal of a fresh block w with those RCs as justification →
  `is_valid_proposal = true` (Dafny: false).
- `survey_r2_honest_leader_abandons_prepared_value`: RCs {leader: prepared (0,v), other:
  prepared (0,v), third: none} → `has_received_proposal_justification` returns the leader's own
  block ("test block body 1"), not v.
- `survey_r3_fork_without_byzantine_nodes`: the end-to-end schedule above in the crate's own
  `NodeSwarm`; after 40 simulated seconds node 0 has "test block body 0" (round 0, seals
  0x1a64…, 0x3325…, 0x5050…) at height 1, nodes 1-3 have "test block body 1" (round 1, seals
  0x3325…, 0x5050…, 0xc48b…) at height 1. **Agreement violated.**

Note: the crate's own test `highest_prepared_round_requires_quorum_for_same_block`
(tests.rs:1472-1558) asserts "no justification" in a similar setting, but only passes because
that proposer has no candidate block of its own (`get_new_block` returns `None`, so the fallback
at lines 1014-1017 `continue`s). With a candidate block, as in production, it returns one.

### Other leads

| # | Where | What | Verdict |
|---|---|---|---|
| L2 | node_auxilliary_functions.rs:617 (f+1 support), :683-697 (2f+1 matching RCs) | Stronger than Dafny (which needs one highest-prepared RC + a quorum of prepares). Blocks justification of a legitimately prepared value; with L1 this becomes a safety bug, after an L1 fix it is a liveness bug. | suspicious (liveness), follows from reading |
| L3 | node_auxilliary_functions.rs:1113-1120 | `is_received_proposal_justification` only takes RC-embedded prepares with `round == new_round`; the prepares that justify a prepared value are at the prepared round (< new_round), so RC-carried justifications are never used; the leader relies on its own received prepares (`valid_prepares`, :1077-1098, filters height and round but not digest), and one conflicting-digest prepare at that round makes the `.all()` at :738-747 fail. | suspicious (liveness) |
| L4 | node.rs:228-318 | Only the round's proposer seals a block on a commit quorum (`can_update_the_blockchain`); others wait for its NewBlock. Deviation from Dafny `UponCommit`. | OK for safety; liveness depends on round change |
| L5 | node_auxilliary_functions.rs:1388 + types/blockchain.rs:58-63 | `valid_new_block` accepts `height >= current` ("Allow catch-up"), no parent link, seals checked against the *current* validator set; `set_head` appends without height continuity → a node can jump heights. | suspicious |
| L6 | rbft-node/src/rbft_consensus.rs:717 | On restart `NodeState::new(..)` starts at round 0 with no prepared value and no record of sent messages: a restarted validator can report "nothing prepared" or sign a different prepare in a round it already voted in. Outside the Dafny model (crash = fault). | suspicious (design) |
| L7 | node_auxilliary_functions.rs:246-248 | `quorum(n) = (n*2-1)/3+1` underflows for n = 0. Empty validator sets are rejected before use (`validate_non_prepared_block`, :465-472), so not reachable from a proposal. | OK |
| L8 | node_auxilliary_functions.rs:322-340 | `proposer()` carries "TODO: check the dafny as this is probbaly wrong"; affects leader rotation only. | OK for safety |
| L9 | types/node_state.rs:131-164, qbft_message.rs:117-148 | Messages are deduplicated by (height, round, type, author) — a second, different message from the same author in the same round is dropped, so equivocation cannot double-count. `upon_prepare` counts messages (node.rs:166) but this key makes that equal to distinct authors. | OK |

## 5. Scores

| criterion | score | note |
|---|---|---|
| 1 shape | 5/5 | pure `&mut NodeState` transitions, 0 async/unsafe/atomics |
| 2 own code | 4/5 | authors' own translation of a published Dafny spec, with their own deviations |
| 3 young, used | 2/5 | 7 months public, 0.9.0, company-owned — but no users found and main idle since 2026-03-20 |
| 4 size | 5/5 | 2,968 core lines |
| 5 property | 5/5 | block agreement per height (Dafny consistency) + panic-freedom |
| bug likelihood | 5/5 | a confirmed fork; more deviations remain (L2, L3, L5) |

Spec: authors' Dafny L1 spec + a Dafny safety proof (route B). Effort estimate: port ≈ 3K lines
of `&mut` functions; the ghost log is natural (one `upon_*` = one Dafny step); the spec step is
transcription of `node.dfy`/`system.dfy`; crypto abstracted as an injective signer oracle. The bug
means the "prove" branch cannot close without a fix — the expected outcome is "find", then
prove the fixed version.

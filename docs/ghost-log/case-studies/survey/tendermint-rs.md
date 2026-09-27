# tendermint-rs light client — case-study suitability (popular slot)

Clone: `scratchpad/repos/tendermint-rs`, `git clone --depth 1`, HEAD
`a2aa5bffcb2a2b62f775ba0c150819ff3341f881` (commit date **2025-11-21**,
"imp(tendermint)!: add `&self` to `Verifier::verify` for stateful verifiers",
#1512). All `cloc`/grep/`sed` numbers below were run in that checkout.

## 1. Identity

- **The repo has moved**: `github.com/informalsystems/tendermint-rs` now
  301-redirects to **`github.com/cometbft/tendermint-rs`**
  (`gh api repos/informalsystems/tendermint-rs --jq .full_name` →
  `cometbft/tendermint-rs`). Informal Systems handed it to the CometBFT org.
- `gh api`: **671 stars**, 255 forks, 177 open issues, `archived: false`,
  created 2019-07-22, `pushed_at 2026-04-17`. **Last release `v0.40.4`,
  2025-05-05; last commit on `main` 2025-11-21** — roughly **10 months idle**.
  Maintenance mode, not dead, but clearly winding down. This is the weakest
  "popular" credential of the three non-Raft candidates on *activity*, and the
  strongest on *spec availability*.
- crates.io: `tendermint` 3.52 M total / 414 K recent; **`tendermint-light-client-verifier`
  1,153,389 total / 71,170 recent**; `tendermint-light-client` 517,502 / 27,091.
- **Production role**: the light-client verifier is the **IBC header
  verification path** for the Cosmos ecosystem. crates.io reverse deps of
  `tendermint-light-client-verifier` (15 total) include **`ibc-relayer` /
  `ibc-relayer-cli` (Hermes)**, `ibc-client-tendermint`,
  `ibc-types-lightclients-tendermint`, `penumbra-sdk-*`. Every IBC packet
  relayed between Cosmos chains by a Rust relayer goes through this code, and it
  guards real cross-chain value.
- Language: pure Rust workspace; `docs/spec/` carries the TLA+ (see §4).

## 2. Core protocol module(s)

`cloc` on the three light-client crates' `src/`:

| crate | files | code lines |
|---|---|---|
| `light-client-verifier/src` | 10 | **1,758** |
| `light-client/src` | 21 | **1,651** |
| `light-client-detector/src` | 8 | **652** |
| **total** | 39 | **4,061** |

Largest files (`wc -l`, raw): `light-client-verifier/src/predicates.rs` **755**,
`operations/voting_power.rs` **612**, `verifier.rs` **493**, `types.rs` 246;
`light-client/src/light_client.rs` **423**, `components/io.rs` 245,
`builder/light_client.rs` 232, `components/scheduler.rs` 127,
`store/memory.rs` 103, `contracts.rs` 46.

**This is by far the smallest core in the survey — ~2.4K lines for
verifier + client driver, ~4.1K including fork detection, vs raft-rs's ~6K.**

**Separability: excellent, and the boundary is already a trait.**
`light-client/src/components/io.rs:115`:

```rust
pub trait Io: Send + Sync {
    fn fetch_light_block(&self, height: AtHeight) -> Result<LightBlock, IoError>;
}
```

**Synchronous.** The RPC-backed implementation wraps async inside
`utils/block_on.rs`, so the whole `.await`/`tokio::` surface (4 + 3 hits) is
confined to `io.rs:205/206/230` and `block_on.rs` — i.e. **entirely on the host
side of a trait we would stub**. The driver is likewise sync
(`light_client.rs:141`):

```rust
pub fn verify_to_target(&self, target_height: Height, state: &mut State)
    -> Result<LightBlock, Error>
```

dispatching to `verify_forward` (bisection) or `verify_backward` (sequential),
and the verifier is a pure function of two block states
(`verifier.rs:53`): `trait Verifier { fn verify_update_header(&self, untrusted:
UntrustedBlockState, trusted: TrustedBlockState, options, now) -> Verdict }`.

**The structural fit to the TLA+ spec is unusually tight.** The
`VerificationPredicates` trait in `predicates.rs` has **12 methods** —
`validator_sets_match`, `next_validators_match`, `header_matches_commit`,
`valid_commit`, `is_within_trust_period`, `is_header_from_past`,
`is_monotonic_bft_time`, `is_monotonic_height`, `is_matching_chain_id`,
`has_sufficient_validators_and_signers_overlap`,
`has_sufficient_signers_overlap`, `valid_next_validator_set` — which line up
essentially one-to-one with the conjuncts of `ValidAndVerifiedPre` /
`ValidAndVerified` in `Lightclient_A_1.tla`. Rarely does a codebase hand you the
refinement mapping this directly.

## 3. Code-shape metrics

On `light-client/src` + `light-client-verifier/src` (grep, whole tree incl.
inline tests):

| metric | count | note |
|---|---|---|
| `async fn` | **0** | ✅ |
| `.await` | 4 | all in `components/io.rs:205,206,230` — inside the RPC `Io` impl, behind `block_on` |
| `tokio::` | 3 | `io.rs:13` (a `TimeoutError` type alias) + `utils/block_on.rs:14,20` |
| `unsafe` | 3 | `light-client/src/lib.rs:1` is **`#![forbid(unsafe_code)]`**; the other two are `unsafe impl<V: Send> Send` / `Sync for ProvidedVotingPowerCalculator<V>` at `voting_power.rs:194-195` — trivially auditable |
| `Atomic*` / `Ordering::` | **0 / 0** | ✅ |
| `Arc<` / `Mutex` / `RwLock` | **0 / 0 / 0** | ✅ |
| `dyn` | 35 | `&dyn LightStore`, `Box<dyn Io>`, `Box<dyn Verifier>` — the component seams; each becomes a view |
| `HashMap` | 4 | in the store, not in verification logic |
| serde | 21 | on the wire types |
| crypto | 4 (`signature::Verifier`, ed25519/secp256k1 via the `tendermint` crate) | clean trait boundary ⇒ `external_body` |
| `unwrap()` | 78 total, but **0 in the non-test body of `predicates.rs` (lines 1-265)**, **0 in `verifier.rs` before its test module at line 332**, **1** in `voting_power.rs` before line 458 | the 78 are overwhelmingly inline `#[cfg(test)]` |
| `.expect(` / `panic!` | 3 / 19 | again test-dominated |

Verdict on shape: **no async in the logic, no atomics, no locks, no `unsafe`,
almost no `unwrap` outside tests, and the one I/O dependency is a synchronous
trait.** Comparable to smoltcp and better than everything else except smoltcp.
The only real port friction is the 35 `dyn` component seams and the `tendermint`
crate's hash/signature types.

## 4. Spec & proof availability — the reason this candidate is on the list

**The TLA+ specs ship inside the repo** (`find . -name '*.tla'`):

`docs/spec/lightclient/verification/`:

| file | lines | content |
|---|---|---|
| `Lightclient_A_1.tla` | **444** | state machine of `VerifyToTarget` for one light client vs one primary: `state ∈ {working, finishedSuccess, finishedFailure}`, `nextHeight`, `fetchedLightBlocks`, `lightBlockStatus`, `latestVerified`, `nprobes`; operators `ValidAndVerifiedPre`, `ValidAndVerified`, `SignedByOneThirdOfTrusted`, `FetchLightBlockInto`, `LightStoreUpdateBlocks/States`, `CanScheduleTo`, `VerifyToTargetLoop`, `VerifyToTargetDone` — each tagged to the English spec (`[LCV-FUNC-FETCH.1::TLA.1]`, `[LCV-FUNC-MAIN.1::TLA-LOOP.1]`, …) |
| `Blockchain_A_1.tla` | **176** | the reference chain, validator sets, global clock `now`, `Faulty` set, `InTrustingPeriod` |
| `MC{4_3,4_4,4_5,4_6,4_7,5_5,5_7,7_5,7_7}_{correct,faulty}.tla` | 15 each (11 files) | instantiations of `AllNodes`, `TRUSTED_HEIGHT`, `TARGET_HEIGHT`, `TRUSTING_PERIOD`, `IS_PRIMARY_CORRECT` |
| `001bmc-apalache.csv` | 48 runs | the Apalache matrix: `--length=30`, 1h/10h timeouts |
| `verification.md` | **1,210 lines** | the English spec (`LCV-DIST-SAFE.1`, `LCV-DIST-LIVE.1`) |
| `detection/detection.md` | 730 | English only — `detection/README.md` says **"There is no TLA+ yet"** in this generation |

**Three generations exist**, and provenance matters:
- **(a) the `_A_1` generation in tendermint-rs** — carries a header:
  *"This specification is not maintained anymore. The most recent version can be
  found at github.com/tendermint/spec/tree/master/rust-spec/lightclient/verification."*
- **(b) the live `003_draft` generation**, now in `cometbft/cometbft/spec/light-client/`:
  `verification/Lightclient_003_draft.tla` **537**,
  `Blockchain_003_draft.tla` **169**, `LCVerificationApi_003_draft.tla` **220**,
  `detection/LCDetector_003_draft.tla` **373**,
  `attacks/Isolation_001_draft.tla` **159**,
  `accountability/TendermintAcc_004_draft.tla` **601** +
  `TendermintAccInv_004_draft.tla` **440**.
- **(c) a copy for test generation, inside tendermint-rs**:
  `light-client/tests/support/model_based/` — `Lightclient_003_draft.tla` **502**,
  `Blockchain_003_draft.tla` **186**, `LightTests.tla` **303** (23 `Test*`
  operators), plus `MC4_4_faulty.tla` 47 / `MC10_3_faulty.tla` 17 /
  `MC50_2_faulty.tla` 23 / `MC100_2_faulty.tla` 28.

**What was actually checked, and how far.** Everything is **Apalache bounded
model checking** (`--length=k`). **There is no inductive invariant for the light
client anywhere.**
- `001bmc-apalache.csv`: 48 runs at `--length=30` over MC4_3/MC5_5/MC7_5/MC4_7,
  checking `PositiveBeforeTrustedHeaderExpires`, `CorrectnessInv`,
  `PrecisionInv`, `SuccessOnCorrectPrimaryAndChainOfTrust`,
  `NoFailedBlocksOnSuccessInv`, `StoredHeadersAreVerifiedOrNotTrustedInv`,
  `CorrectPrimaryAndTimeliness`, `Complexity`.
- 003 generation: `002bmc-apalache-ok.csv` 53 runs at `--length=5/7/11`
  (holding: `TargetHeightOnSuccessInv`, `CorrectnessInv`,
  `NoTrustOnFaultyBlockInv`, `ProofOfChainOfTrustInv`,
  `NoFailedBlocksOnSuccessInv`, `ApiPostInv`); `003bmc-apalache-error.csv`
  44 runs **expected to produce counterexamples**;
  `detection/004bmc-apalache-ok.csv` 9 runs at `--length=10`
  (`CommonHeightOnEvidenceInv`, `AccuracyInv`, `PrecisionInvLocal`);
  `detection/005bmc-apalache-error.csv` 3 runs where `PrecisionInvGrayZone`
  **fails** (clock drift).
- **Largest configuration ever checked: 7 nodes, 7 blocks, depth ≤ 30.** That is
  the entire verification envelope.

The headline safety invariant is four lines
(`Lightclient_A_1.tla`, `[LCV-DIST-SAFE.1::CORRECTNESS-INV.1]`):

```tla
CorrectnessInv ==
    \A h \in DOMAIN fetchedLightBlocks:
        lightBlockStatus[h] = "StateVerified" =>
            fetchedLightBlocks[h].header = blockchain[h]
```

i.e. *every header the light client marks verified was really produced by
Tendermint consensus.* Crisp, safety-typed, and directly refinable.

**Papers.** *A Tendermint Light Client*, **arXiv:2010.07031** (Braithwaite,
Buchman, Khoffi, Konnov, Milosevic, Ruetschi, Widder) — formalises the dynamic
fault model, gives the TLA+ model, and reports Apalache runs at nodes ∈ {4,5,7},
blocks ∈ {3,5}. The paper is explicit: *"Although this activity can produce
counterexamples, it does not guarantee absence of bugs"* and *"we plan to
construct an inductive invariant"* — **future work, never done.**
(The ISoLA 2020 paper *Tendermint Blockchain Synchronization* — Braithwaite,
Buchman, Konnov, Milosevic, Stoilkovska, Widder, Zamfir — is about **Fastsync,
not the light client**; 1 correct + 1 faulty peer, 4 blocks, and it also closes
with "we plan to find an inductive invariant".)

**Is there a proof?** *Of the light client: no.* No Coq, Isabelle, Ivy or TLAPS
artifact exists for light-client verification or detection. Of **Tendermint
consensus** (a different layer) there are several: the **Ivy proofs** by Galois /
Giuliano Losa (`cometbft/cometbft/spec/ivy-proofs`: `classic_safety.ivy` 85
lines, `accountable_safety_1.ivy` 143, `accountable_safety_2.ivy` 52,
`tendermint.ivy` 420 — fully parameterised, EPR-decidable), an Apalache
inductive invariant for **fork accountability** at fixed n=4,5, and Konnov's
July 2026 **TLAPS + Lean 4** parameterised proof of consensus agreement
(`TypedIndInv` ~400 lines, ~4.6 KLOC TLAPS / ~7 KLOC Lean). None of these is
about the light client.

**Model-based testing into the Rust code — yes, and it is still on `main`.**
`light-client/tests/model_based.rs` is **737 lines**; the pipeline is Apalache
counterexample → **jsonatr** (`_jsonatr-lib/apalache_to_lite_test.json`) →
`tendermint-testgen` → Rust `SingleStepTestCase`. Checked-in fixtures:
`light-client/tests/support/model_based/single_step/` holds **82 files = 41 JSON
fixtures + 41 matching TLA+ counterexamples** (MC4_4 20, MC10_3 17, MC50_2 2,
MC100_2 2), plus 53 JSON files across the whole `model_based` tree. On top of
those, `model_based.rs` layers ~20 mutation fuzzers (`HeaderVersionFuzzer`,
`HeaderChainIdFuzzer`, `HeaderHeightFuzzer`, `HeaderTimeFuzzer`,
`CommitHeightFuzzer`, …) asserting the expected `LiteVerdict`. Caveat: the live
generation path is **silently skipped** if `apalache-mc` / `jsonatr` / `timeout`
are not on `PATH`, so CI in practice runs the 41 static fixtures + fuzzers.
Cost of building this: Kuprianov & Konnov (TLA+ Conf 2020) report **6 lines of
TLA+ test goal → >500 lines of JSON integration test**, and ≈ **3 person-months**
of infrastructure.

**How much does this save us?** Honestly: **it saves the *design* of the atomic
spec, not the spec and not the proof.**
- **Saved (≈ 2-4 weeks):** the state variables, the action decomposition
  (`FetchLightBlockInto`, `VerifyToTargetLoop`, `CanScheduleTo`,
  `LightStoreUpdate*`), the predicate list (12 conjuncts that map 1:1 onto the
  Rust `VerificationPredicates` trait), the invariant catalogue *and* — valuable
  and rare — the documented list of which candidate invariants are **false**
  (`StoredHeadersAreVerifiedInv`, `PositiveBeforeTrustedHeaderExpires`,
  `PrecisionBuggyInv`, `PrecisionInvGrayZone`). Not having to rediscover the
  false ones is worth real time.
- **Not saved:** (i) translating 444-537 lines of TLA+ into Verus `spec fn`s;
  (ii) **the safety proof — none exists**, only BMC to depth 30 at ≤7 nodes, and
  the authors twice wrote that the inductive invariant is future work; (iii)
  **and, critically, the spec is abstract exactly where the real bugs were.**
  `Lightclient_A_1.tla` says so in a comment inside `ValidAndVerifiedPre`:
  *"As we do not have explicit hashes we ignore these three checks of the English
  spec"* — commits are a **set of node names** (`untrusted.Commits ⊆ uhdr.VS`),
  there are **no signatures, no public keys, no validator addresses, and no chain
  ID** in the model. Both CVEs (§5) live precisely in that gap. So a faithful
  Verus spec has to be **strictly more concrete** than the TLA+ one, and that
  refinement of the spec is ours to write.
- Our repo: nothing reusable (Raft only).

## 5. Bug list (not in Specula's Table 1; this is the upstream record)

`gh api repos/informalsystems/tendermint-rs/security-advisories` returns exactly
**two** advisories, and **both are light-client safety bugs of exactly our type**:

| # | bug | class | our method? |
|---|---|---|---|
| 1 | **GHSA-6jrf-4jv4-r9mw / ISA-2025-003**, **High**, published 2025-04-08, affects `<= v0.40.2`, fixed in v0.40.3. *"Because it doesn't check that the validator address is correctly derived from the validator's public key when counting votes, it is possible to spoof votes from other validators… The light client will accept such a block, seemingly signed by 2/3+ majority."* Reported by Felix Wilhelm (Asymmetric Research); **no workaround**. The fix is the duplicate/identity checking now visible at `light-client-verifier/src/operations/voting_power.rs:313-327` (sort by `validator_id`, reject adjacent duplicates) and `:434-441` (`seen_vals` check in `voting_power_in_impl`) | **safety — voting-power over-count** | **Yes, squarely.** The spec's `has_sufficient_signers_overlap` action requires the tallied power to equal `Σ power(v)` over **distinct** validators whose signature verifies under **their own** public key. The buggy code tallies power for entries matching by address only, so the ghost segment for `VerifyCommit` cannot close: the code's tally exceeds the spec's |
| 2 | **GHSA-xqqc-c5gw-c5r5 / CVE-2022-23507**, Medium (CVSS 5.4), published 2022-12-14, `<= 0.27.0`, fixed 0.28.0. *"The light client does not check that the chain IDs of the trusted and untrusted headers match"* — cross-chain header replay. Advisory explicitly names **IBC-rs and Hermes** as affected | **safety — missing precondition** | **Yes.** `is_matching_chain_id` (now `predicates.rs:172`) is a conjunct of the spec's `ValidAndVerified`; its absence means the code takes a `Verified` step the spec forbids |
| 3 | CHANGELOG line ~1612: *"Fix bug where a commit with only absent signatures would be"* accepted | safety | yes, same obligation as #1 |
| 4 | CHANGELOG ~709: *"Fix verification of blocks between two trusted [blocks]"* | safety | yes, `verify_backward` path |

**The decisive observation for our thesis.** Both CVEs are **outside the TLA+
model's abstraction**: the spec has no chain ID and no address/pubkey
derivation (commits are node names). So **a decade of Apalache runs on
`CorrectnessInv`, plus 41 model-generated fixtures and 20 mutation fuzzers,
could not in principle have caught either.** This is the cleanest available
demonstration that spec-level model checking does not certify an
implementation — which is the entire argument for our method.

Found by: **1 by an external security researcher (Asymmetric Research), 1 by
review**. **0 by model checking**, despite the most thorough model-checking
campaign of any Rust protocol implementation in existence.

## 6. Effort estimate for our pipeline

| stage | estimate | notes |
|---|---|---|
| spec writing | **3-5 wk** | the TLA+ gives the action decomposition and the predicate list for free, and tells us which candidate invariants are false — but 444-537 lines must be translated to Verus, **and made concrete** where the TLA+ abstracts (validator identity = pubkey-derived address, chain ID, signature verification as an uninterpreted predicate over sign-bytes, `Commits` as a multiset of (validator, signature) rather than a set of names). The concretisation is the part that would have caught both CVEs |
| safety proof | **3-6 wk** | **no proof exists**, only BMC to depth 30 at ≤7 nodes; the authors twice named the inductive invariant as future work. But the property is small: `CorrectnessInv` over a chain of `ValidAndVerified` steps, with the >2/3 / >1/3 counting argument as the only quantitative reasoning. `ProofOfChainOfTrustInv` is the natural strengthening and is already known to hold |
| Verus port | **2-3 wk** | ~2.4K LOC (verifier 1,758 + client 1,651, minus stores/builders/errors), 0 async in logic, 0 atomics, 0 locks, `#![forbid(unsafe_code)]`, ~0 non-test `unwrap`. Friction: 35 `dyn` seams, and hashes/signatures/`Time`/`Duration` from the `tendermint` crate go behind `external_body` |
| ghost-log instrumentation | **1 wk** | one `verify_update_header` per step, one `verify_to_target` loop; the `Io` trait is already the network boundary |
| composition | **1-2 wk**, *but see the caveat* | the light client is a **single-node** algorithm against one primary; there is no quorum of our own nodes to compose. The composition theorem degenerates to "one client + an adversarial primary + an assumed-correct blockchain". Adding `light-client-detector` (652 lines, primary + secondary + evidence) restores a genuine multi-party argument |
| **total** | **≈ 2.5-4 months** | the cheapest full pipeline of any candidate |

## 7. Story value

- **Family: different from Raft** — BFT light-client header verification with a
  >2/3 signing / >1/3 trust-threshold counting argument and a trusting-period
  time model. Genuinely not consensus, though adjacent to it.
- **Notability: real but narrowing.** It guards IBC relaying for the Cosmos
  ecosystem (Hermes, `ibc-client-tendermint`, Penumbra) and
  `tendermint-light-client-verifier` still pulls 71 K downloads a quarter — but
  the repo has moved orgs, has not released since May 2025, and has not seen a
  commit since November 2025. A reviewer may ask why we verified a project its
  authors have stepped back from.
- **Specula overlap: none.**
- **The unique angle**: this is the *most formally-specified* Rust protocol
  implementation in existence — TLA+ in-repo, Apalache matrices checked in as
  CSV, model-based test generation wired into `cargo test` — **and it still
  shipped two exploitable safety bugs, both in the gap between the model's
  abstraction and the code.** Our method's pitch is exactly "close that gap",
  and here we can name the gap, name the two CVEs that fell into it, and show
  that our obligations would have failed on both. That is the sharpest
  *methodological* story available.
- Bugs are safety-typed, high-severity, and involve real cross-chain value.

## 9. Bug-likelihood assessment — **2 / 5** (for *new* bugs)

### Maturity signals
- **Age / churn**: the verifier has been stable for years; last commit
  2025-11-21, last release 2025-05-05. Low churn ⇒ few new bugs.
- **Release status**: `v0.40.4`, still 0.x, but the README's SemVer note says
  MINOR = breaking, PATCH = features/fixes — i.e. 0.x by policy, not immaturity.
- **Test suite vs core**: `cloc light-client/tests` = **2,647 code lines / 13
  files** against ~2.4K core lines (≈ 1.1 : 1), **plus** 41 model-generated
  fixtures × ~20 mutation fuzzers, **plus** the inline `#[cfg(test)]` modules
  that dominate `predicates.rs` (lines 266-755), `verifier.rs` (332-493) and
  `voting_power.rs` (458-612).
- **Model checking**: the **most model-checked** Rust protocol implementation
  there is — 48 + 53 + 44 + 9 + 3 Apalache runs across three spec generations,
  and MBT wired into the test suite.
- **Formal-methods study**: yes, repeatedly (arXiv:2010.07031; TLA+ Conf 2020;
  Galois Ivy proofs on the consensus layer).
- **Closed correctness bugs**: 2 advisories, plus a handful of CHANGELOG
  safety fixes (commit with only absent signatures; verification of blocks
  between two trusted blocks).

### Structural signals
- **Own invention vs reference**: the algorithm is *specified first* (English
  spec `verification.md` 1,210 lines with tagged requirements, then TLA+, then
  Rust). This is the **opposite** of the raft-rs pattern that predicted bugs —
  the code is a translation of a written spec, which historically means the
  trunk is clean and the bugs live in what the spec **omitted**. And that is
  exactly what happened: both CVEs are in the omissions (chain ID, validator
  address derivation), not in the algorithm.
- **The omission surface is where to hunt**, and it is enumerable: everything
  the TLA+ abstracts away — hashes (the spec says so in a comment), signature
  verification, sign-bytes construction (`SIGN_BYTES_INITIAL_CAPACITY = 166`,
  a hand-computed bound), chain ID, validator address ↔ pubkey, `Time`
  arithmetic and clock drift, and `Paging`/batching in `Io`.
- **Rarely exercised paths**: `verify_backward` (sequential backward
  verification, added late and behind an `unstable` feature at one point),
  `verify_misbehaviour_header`, the detector's gray-zone clock drift (where
  `PrecisionInvGrayZone` is **known to fail**), and the `sled` store.
- **TODO in a protocol path**: `voting_power.rs` carries
  *"TODO: We plan to add Lightweight MBT for `voting_power_in` in the near
  future"* — i.e. the maintainers themselves flagged the function that later
  produced the High-severity CVE as under-tested. It is still a TODO.

### Property signals
`CorrectnessInv` is four lines and safety-typed. Also available:
`ProofOfChainOfTrustInv`, `NoFailedBlocksOnSuccessInv`, and — for the detector —
`AccuracyInv`, `PrecisionInvLocal`, `CommonHeightOnEvidenceInv`. No liveness
needed. Best-specified property set in the survey.

### Score
**2 / 5 for finding a *new* bug**, but **5 / 5 for a retrospective
demonstration**. The code is small, spec-derived, exhaustively model-checked at
small scale, and barely changing. What remains is the abstraction gap, and the
two known CVEs already occupy the two most obvious spots in it. The realistic
outcome is "everything closes", with the paper's force coming from the fact that
the obligations **would have failed** on both historical CVEs.

### Three prove-or-find targets
1. **`light-client-verifier/src/operations/voting_power.rs:280-330`
   (`NonAbsentCommitVotes::new`) and `:420-460` (`voting_power_in_impl`)** —
   the site of ISA-2025-003, still carrying the maintainers' own
   *"TODO: add Lightweight MBT for `voting_power_in`"*. **Prove-or-find**: the
   tallied power equals the spec's sum over **distinct validators whose
   signature verifies under their own pubkey**, where validator identity is
   `address = derive(pubkey)`. Note the two `unsafe impl Send/Sync` at
   `voting_power.rs:194-195` sit in this same file.
2. **`light-client-verifier/src/predicates.rs` (12 trait methods, lines 39-236)
   vs `ValidAndVerifiedPre`/`ValidAndVerified` in `Lightclient_A_1.tla:74-119`**
   — the CVE-2022-23507 site (`is_matching_chain_id`). **Prove-or-find**: the
   conjunction of the 12 Rust predicates is *equivalent to* (not merely implied
   by) the spec's precondition, with the spec made concrete over hashes and
   chain ID. Any conjunct present in one and absent in the other is a finding.
3. **`light-client/src/light_client.rs:258-366 verify_backward`** plus
   `components/scheduler.rs` (127 lines, the bisection height chooser) —
   `verify_backward` verifies *below* the trusted height by hash-chaining
   `last_block_id`, a path the `_A_1` TLA+ does not model at all
   (`CanScheduleTo` only schedules forward). **Prove-or-find**: state a backward
   action in the spec and show the segment closes; an unmodelled path in the
   most-specified codebase in the survey is the highest-value place to look.

## 10. What would our result look like?

**(a) Everything closes.** *"The Tendermint light client — the header
verification path every Rust IBC relayer runs — is the most formally specified
protocol implementation in Rust: TLA+ specs ship in the repository, Apalache run
matrices are checked in as CSV, and model-generated tests run under `cargo
test`. We give it the first machine-checked safety proof: its 2.4 K-line
verifier is proved in Verus to refine a concretised `Lightclient_003_draft`
specification satisfying `CorrectnessInv`, unboundedly in the number of nodes
and heights, where the published result is bounded model checking at ≤ 7 nodes
and depth ≤ 30 with the inductive invariant left as future work in both papers.
Re-running the obligations against v0.40.2 and v0.27.0, the proof fails exactly
at the two historical CVEs — ISA-2025-003 (validator-address spoofing, High) and
CVE-2022-23507 (missing chain-ID check) — neither of which the TLA+ model could
express, because it abstracts commits to a set of node names with no
signatures, no public keys and no chain ID."*

**(b) Something does not close.** *"`verify_backward`, which verifies headers
below the trusted height by hash-chaining `last_block_id`, has no counterpart in
any published TLA+ generation of the light client, and its segment does not
refine any verification action of the specification."*

**This is the only candidate where (a) is a strong result rather than a
consolation.** Branch (a) is not "we proved a mature system safe and found
nothing" — it is "we proved it unboundedly where the state of the art was
bounded, *and* we can point at two real CVEs our obligations catch and their
model checking structurally could not." The retrospective is a genuine
experimental result, not a fallback. The risk is the opposite one: a reviewer
saying we only reproved bugs someone else already found.

## 8. Verdict: **Recommended (co-recommended)** — smallest, cheapest, best-specified;
weakest on project vitality

Everything about the engineering is favourable: **~2.4 K LOC core** (smallest in
the survey), synchronous `Io` trait as the only I/O boundary,
`#![forbid(unsafe_code)]`, zero atomics/locks/async in the logic, ~zero non-test
`unwrap`, a `VerificationPredicates` trait whose 12 methods map one-to-one onto
the TLA+ conjuncts, a four-line safety invariant, and **2.5-4 months** for the
whole pipeline — the cheapest of any candidate. The TLA+ saves us the spec's
*design* (and the list of invariants known to be false) but not its translation
and not the proof, which does not exist: the published work is Apalache BMC at
≤ 7 nodes, depth ≤ 30, with "construct an inductive invariant" named as future
work in both papers.

**Biggest risk: project vitality, and the framing that follows from it.** The
repo has moved to the CometBFT org, has not released since 2025-05-05, and has
not seen a commit since 2025-11-21. Combined with a bug story that is
retrospective by construction, the result is a *methodological* contribution
("spec-level model checking cannot see the abstraction gap; here are two CVEs
that fell into it") attached to a system whose own maintainers have moved on.
That framing is defensible and sharp — but it is a weaker "popular system"
claim than smoltcp's 1.58 M downloads a quarter and active development.

# Helios Ethereum light client (`helios-consensus-core`) — category-1 candidate

`$S` = `<scratchpad>/cat1/`.
Clone: `$S/repos/helios`, `git clone --depth 1 https://github.com/a16z/helios`, HEAD `21b6d56`,
commit date 2026-09-24.

Discovered during this survey (not on the original list). It is the Ethereum analogue of the
tendermint-rs light client that was co-recommended earlier, with a larger and more active user base.

## 1. Identity

- `gh api repos/a16z/helios`: **2,186 stars**, `pushed_at 2026-09-25`, not archived. Releases
  0.10.2 (2025-11-05), 0.11.0 (2025-12-16), 0.11.1 (2026-02-27). Active.
- crates.io: effectively **not published** (`helios-core` 1,071 / `helios-ethereum` 1,091 total
  downloads, both a 0.1.0 placeholder; `helios-consensus-core` not on crates.io). Users take it as
  a git dependency, so downloads understate use.
- **Production use**: `succinctlabs/sp1-helios` (83 stars, pushed 2026-09-11) runs
  `helios-consensus-core` inside the SP1 zkVM to maintain an **on-chain Ethereum light client** on
  other chains; Across Protocol maintains a fork (`github.com/across-protocol/sp1-helios`) for its
  ZK message bridge; Nori bridge (`Nori-zk/nori-bridge-head`) uses it too (web search, see
  sources). Here the verifier guards bridge funds, and there is no fallback (a malicious update
  that passes `verify_update` is proven into the destination chain).

## 2. Core protocol module(s)

`ethereum/consensus-core/src` — `cloc`: **11 files, 1,760 code lines**; `wc -l`:
`consensus_core.rs` 549, `types/mod.rs` 841 (SSZ containers via `superstruct`), `types/bls.rs` 137,
`utils.rs` 113, `proof.rs` 111 (Merkle branch checks), `consensus_spec.rs` 92.

`consensus_core.rs` is a set of **pure functions over a `LightClientStore`** that mirror the
consensus-specs Altair→Fulu sync protocol one-to-one:
`verify_bootstrap`, `verify_generic_update` (comment: "implements checks from
validate_light_client_update and process_light_client_update in the specification"),
`apply_generic_update`, `apply_update_no_quorum_check`, `is_better_update`, `force_update`,
`safety_threshold`, `is_valid_header`. The async driver (RPC fetching, timers) lives separately in
`ethereum/src` (3,047 code lines, 53 `async fn`, 77 `.await`) and only *calls* these functions —
the same "async shell around a sync core" shape as tendermint-rs's `Io` trait.

## 3. Code-shape metrics (`$S/shape.sh ethereum/consensus-core/src`)

| metric | count |
|---|---|
| `async fn` / `.await` / `tokio::` | **0 / 0 / 0** (tokio is a dev-dependency only) |
| `unsafe` | **0** |
| `Atomic*` / `Ordering::` | **0 / 0** |
| `Mutex`/`RwLock` | **0** |
| `unwrap()` / `expect(` / `panic!` | 8 / 0 / 0 |
| `dyn ` | 0 |

Trusted leaves: BLS aggregate verify (`bls12_381`), SSZ `tree_hash_root`, SHA-256 Merkle branch
checks (`proof.rs`) — all behind small function boundaries. `SystemTime` only in
`expected_current_slot`.

## 4. Crisp safety property

Yes. Under the trust assumption "every sync committee has an honest 2/3 supermajority, and honest
members sign only canonical headers", **every header the store ever holds as `finalized_header`
is a finalized canonical beacon header, and `current_sync_committee` / `next_sync_committee` are
the real committees of their periods** (the latter is what makes the former inductive).
`force_update` deliberately breaks this (documented "WARNING: allows Helios to accept a header with
less than a quorum of signatures") and would be modeled as an explicit extra trust assumption or
excluded.

## 5. Spec availability

- **Normative, executable spec**: ethereum/consensus-specs `specs/altair/light-client/sync-protocol.md`
  (+ Capella/Deneb/Electra/Fulu deltas) — Python functions `validate_light_client_update`,
  `process_light_client_update`, `apply_light_client_update`, `is_better_update`,
  `process_light_client_store_force_update`. Sequential and small; transcribing it into a Verus
  atomic spec is route A-light (the spec text already is a state machine).
- **No TLA+/Quint/Dafny model of the sync protocol found** (web search; the Dafny work on the
  beacon chain by ConsenSys covers the state transition, not the light client). Adjacent: TLA+ +
  Apalache inductive invariant for Polkadot's BEEFY light-client protocol (Springer 2026, "Formal
  Modeling of Beefy, a Protocol for Supporting Light Clients") — a template, different protocol.
- **Official spec tests are not run**: Helios's own tests are `ethereum/tests/{checkpoints,sync}.rs`,
  **78 code lines** total (`cloc ethereum/tests`); `grep -rn "consensus-spec-tests"` finds nothing.
  Some deviations are documented in-code (`is_valid_header`: "This deviates from the spec…").
- Prior formal work on this code: none found.

## 6. Bug signal

- **A real safety bug in exactly this code, fixed 2024-09-10: PR #366 "fix: reject updates without
  required branches"** (`gh api repos/a16z/helios/pulls/366/files`). Before it,
  `verify_generic_update` checked the finality and next-committee Merkle proofs only
  `if update.finalized_header.is_some() && update.finality_branch.is_some()` (resp. committee +
  branch); an update carrying a `finalized_header` or `next_sync_committee` **without** its branch
  skipped the check, and the pre-fix apply path (base commit `7c706a3`, `consensus_core.rs:157-172`)
  copied `update.next_sync_committee` into the store and set
  `store.finalized_header = update.finalized_header` unconditionally. I.e. the verifier function
  accepted an unproven finalized header / sync committee (attached to a correctly signed attested
  header). I did **not** determine whether the RPC decoding path could actually produce such an
  update, so treat it as a verifier-level bypass, not a demonstrated exploit.
- Other consensus-core fixes: #747 (2026-01) swapped arguments in `InvalidHeaderHash` in
  `verify_bootstrap` (cosmetic); #746→#769 (2026-01) a regression in `is_valid_header` that caused
  sync failures ("electra/deneb headers are the same"); #706 (2025-10) "select correct fork version
  in fulu" (fork-version selection feeds the signing domain); sync-period liveness bugs #243, #361,
  #388 → PR #528 "Sync failing for checkpoint > 128".
- No GitHub security advisory published (`gh api repos/a16z/helios/security-advisories` empty; #789
  "Security" is an auditing-firm sales pitch).
- Continuous fork churn (Deneb → Electra → Fulu each touch header validity and fork versions) keeps
  producing new code in the verified path.

## 7. Effort and biggest blocker

- Smallest core in the slice after negentropy: ~550 lines of logic + ~300 of helpers, pure. A
  one-node refinement against a "beacon chain + sync committees" environment spec, exactly the
  tendermint-rs light-client shape. Port: 1–2 weeks; spec + proof: a few weeks.
- **Biggest blocker: it is not a distributed protocol in our sense.** The light client is a single
  node consuming signed data; the "composition theorem" degenerates to one node plus an
  adversarial/honest-committee environment. It demonstrates the trust-model style of safety well,
  but does not exercise multi-node composition. Secondary: SSZ/`superstruct` fork-variant types
  (`LightClientHeader::{Bellatrix,Capella,Deneb,Electra…}`) need flattening for Verus.

## 8. Verdict — **Recommended (as the light-client entry; alternative to tendermint-rs)**

Tiny, pure, active, with a normative executable spec, users whose funds depend on it (zk bridges),
thin testing (78 lines of tests, no official spec tests), and a documented verifier-bypass bug fixed
only in 2024 — a strong "prove-or-find" target. If the user wants one light-client study, Helios
beats tendermint-rs on vitality and user stakes, loses on authors' TLA+ availability. It shares
tendermint-rs's weakness: a single-node verifier does not showcase the composition theorem.

**Could not determine**: how much value SP1-Helios/Across secure today; whether Across's fork
diverges in `consensus-core`; whether #366 was reachable from Helios's RPC decoding.

Sources: [across-protocol/sp1-helios](https://github.com/across-protocol/sp1-helios),
[Nori-zk/nori-bridge-head](https://github.com/Nori-zk/nori-bridge-head),
[Altair sync protocol](https://ethereum.github.io/consensus-specs/specs/altair/light-client/sync-protocol/),
[Formal Modeling of Beefy](https://link.springer.com/chapter/10.1007/978-3-032-28187-6_6).

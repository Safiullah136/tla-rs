# lightningdevkit/rust-lightning (LDK) — case-study suitability (popular slot)

Clone: `scratchpad/repos/rust-lightning`, `git clone --depth 1`, HEAD
`512a726900ed042fd98c570d491e158a11b50052` (2026-09-08, "Pin honggfuzz on a
stable-toolchain fuzz CI job", PR #4978). All `cloc`/grep numbers below were run
in that checkout.

## 1. Identity

- https://github.com/lightningdevkit/rust-lightning — "LDK", a Lightning Network
  node **library** (not a daemon). `gh api repos/lightningdevkit/rust-lightning`:
  **1,372 stars**, 479 forks, `archived: false`, `pushed_at 2026-09-09`, 274 open
  issues, created 2018-02-16. Note the repo description: *"Active development
  happens on git.rust-bitcoin.org, this repo is a mirror"* — GitHub stars
  therefore **understate** the project.
- crates.io `lightning`: **1,976,254 total / 312,793 recent downloads**; stable
  `0.2.5`, newest `0.3.0-rc1` (`curl crates.io/api/v1/crates/lightning`). **Still
  0.x after 8 years.**
- Production users (LDK discussion #1554 + LDK blog): **Cash App / Block**
  (Lightning deposits+withdrawals; Cash App has tens of millions of users),
  **Mutiny**, **Bitkit/Synonym** (`react-native-ldk`), **BlueWallet**, **Lexe**
  (LDK inside SGX), **Voltage**, **Fedimint**'s Lightning gateway, **Alby Hub**,
  **Kuutamo**, **C=**. LDK is credibly estimated at ~25 % of Lightning volume.
  **Real money at risk** — this is the strongest "popular" credential of any
  candidate.
- Language: pure Rust workspace, 15 member crates. `cloc lightning/src` =
  **198,182 Rust code lines in 138 files** (tests colocated).

## 2. Core protocol module(s)

`lightning/src/ln/` (`wc -l`, raw lines):

| file | raw lines | role |
|---|---|---|
| `channelmanager.rs` | 22,892 | owns all channels, routes/forwards payments, event dispatch |
| **`channel.rs`** | **20,487** | the channel state machine |
| `msgs.rs` | 7,065 | BOLT wire messages |
| `peer_handler.rs` | 5,099 | BOLT-8 transport, message routing |
| `onion_utils.rs` | 4,719 | onion construction/failure processing |
| `funding.rs` | 3,862 | funding / interactive funding |
| `interactivetxs.rs` | 3,633 | dual-funding / splicing tx negotiation |
| `chan_utils.rs` | 3,001 | commitment/HTLC transaction construction, key derivation |
| `resource_manager.rs` | 2,708 | |
| plus `chain/channelmonitor.rs` | 7,625 | on-chain watchtower: punishment, claim, force-close |
| `chain/package.rs`, `chain/onchaintx.rs` | 2,284 + 1,487 | on-chain claim aggregation |

**Non-test size of the core.** `channel.rs`'s inline test module starts at
line 18,026 (`grep -n '^#\[cfg(test)\]'`); `cloc` on lines 1-18,025 gives
**14,253 code lines** (1,561 blank, 2,211 comment). Adding `chan_utils.rs`
(3,001 raw) and `channelmanager.rs` (22,892 raw) the honest "core" figure is
**≈ 35,620 code lines for `channel.rs`+`channelmanager.rs`+`chan_utils.rs`**
(`cloc` on the three files) — and a fund-safety story additionally needs
`chain/channelmonitor.rs` (7,625) because that is where "punish a revoked
commitment" lives.

**Answer to "is the core 20K+ LOC?" — yes, and the honest number is worse:
~35K excluding the monitor, ~43K including it, i.e. 6-7× raft-rs's 6K.**

**Is it separable and synchronous?** Separable-ish and synchronous — but the
separation is not `step(msg) -> outputs`. `ARCH.md` states the design intent
plainly: *"The library does not rely on the presence of a runtime environment
outside of access to heap, atomic integers, and basic Mutex primitives. This
means the library will never spawn threads or take any action whatsoever except
when you call into it."* So there is no executor to model away. But:

- `Channel`'s handlers **return `Result<…, ChannelError>` and mutate `self`**;
  outputs come back as several different structured types
  (`MonitorRestoreUpdates`, `SignerResumeUpdates`, `ReestablishResponses`,
  `TxCompleteResult`, `FundingTxSigned`, `SpliceFundingNegotiated`, …) rather
  than one message queue.
- The channel is **not the whole state machine**: `ChannelManager` decides
  forwarding, HTLC failure/fulfillment routing, and monitor-update ordering, and
  the `ChannelMonitor` is a *second, persistent* state machine that must agree
  with the first. LDK's own safety property (see §4) is a property of
  channel ⊗ monitor ⊗ manager, not of `channel.rs`.

Explicit state machines do exist in code (this is a genuine plus): `ChannelState`
{`NegotiatingFunding`, `FundingNegotiated`, `AwaitingChannelReady`,
`ChannelReady`, `ShutdownComplete`} with bitflag sub-states
(`AwaitingRemoteRevoke`, `MonitorUpdateInProgress`, `LocalShutdownSent`), and
per-HTLC 4-state machines `InboundHTLCStateDetails` /
`OutboundHTLCStateDetails` (`AwaitingRemoteRevokeToAdd` → `Committed` →
`AwaitingRemoteRevokeToRemoveFulfill/Fail`).

Message entry points on the channel (`grep -nE 'fn (update_add_htlc|…)'`):
`open_channel`/`accept_channel`, `funding_created`/`funding_signed`,
`channel_ready`, `update_add_htlc`, `update_fulfill_htlc`, `update_fail_htlc`,
`update_fail_malformed_htlc`, `commitment_signed`, `commitment_signed_batch`,
`revoke_and_ack`, `update_fee`, `channel_reestablish`, `shutdown`,
`closing_signed`, plus `tx_add_input`/`tx_complete` and
`splice_init`/`splice_ack`/`splice_locked`. `channel.rs` declares **500 `fn`s**
(`grep -c 'fn '`).

## 3. Code-shape metrics

On `lightning/src/ln/channel.rs` (grep counts, whole file incl. tests):

| metric | count | note |
|---|---|---|
| `async fn` | **0** | ✅ |
| `.await` | 4 | in doc comments / the 3 `async` sites in `funding.rs` neighbours |
| `tokio::` / `futures::` | 0 / 0 | ✅ async lives in `lightning-net-tokio` |
| `unsafe` | 2 | ✅ |
| `Atomic*` | **0** | ✅ in `channel.rs` |
| `Ordering::` | 2 | `cmp::Ordering` |
| `Arc<` | 0 | |
| `Mutex` | 30 | via `crate::sync`, mostly signer access |
| `dyn` | 1 | ✅ |
| `HashMap` | 0 | uses `IndexedMap`/`Vec` — no iteration-order hazard |
| generics | 23 `impl<`, 31 `where` | every handler is generic over `SP: SignerProvider`, `F: FeeEstimator`, `L: Logger`, `NS: NodeSigner` |
| `unwrap()` / `.expect(` | **189 / 80** | ⚠ 269 panic obligations in one file |
| `panic!` | 29 | |
| `debug_assert*` | **164** | ⚠ release-silent invariants |
| crypto | 235 lines matching `secp256k1\|sign_\|Signature\|PublicKey\|SecretKey`; `chan_utils.rs` 94 | ECDSA + BIP32-ish key derivation, taproot/musig2 in newer paths |
| bitcoin objects | 156 lines matching `bitcoin::\|Transaction\|TxOut\|ScriptBuf\|Witness` | **transaction construction is inside the state machine** |

Whole `lightning/src` (incl. tests): `async fn` 30, `.await` 90, `unsafe` 106,
`Atomic*` 144, `Ordering::` 222. The atomics concentrate in
`channelmanager.rs` (22), `util/wakers.rs` (20), `peer_handler.rs` (19);
`unsafe` concentrates in `chain/channelmonitor.rs` (13) — i.e. **exactly the two
files a fund-safety story needs**.

Blockers for a Verus port, ranked:
1. **Scale** — 14K (channel) / 35K (channel+manager+utils) / 43K (with monitor).
2. **Bitcoin transaction semantics inside the logic.** Unlike Raft, the safety
   property is not about the message log; it is about *what a Bitcoin script
   will let you spend*. You cannot push this behind `external_body`: the
   commitment-transaction layout **is** the invariant. A Verus spec would need a
   model of Bitcoin script/UTXO semantics — work nobody has done.
3. **Two coupled state machines + persistence.** `ChannelMonitor` is a second
   state machine with its own on-disk update stream; the interesting bugs live in
   their interleaving under persistence failure (§5).
4. 269 `unwrap`/`expect` + 164 `debug_assert` in `channel.rs` alone.
5. Heavy trait-generic parameterisation (`SignerProvider`, `NodeSigner`,
   `FeeEstimator`, `Logger`) — views for each.

## 4. Spec & proof availability

**A real TLA+ artifact exists, and it is closer to our method than anything
else in this survey — but it is not connected to any implementation.**

- **Grundmann & Hartenstein (KIT/KASTEL)**, *"Security of the Lightning
  Network: Model Checking a Stepwise Refinement with TLA+"*, **iFM 2025**
  (arXiv:2505.15568; earlier arXiv:2307.02342). Spec public and MIT-licensed:
  **https://github.com/kit-dsn/lightning-tla**. Modules include
  `PaymentChannelUser.tla`, `HTLCUser.tla`, `PCAbstract.tla`, `LedgerTime.tla`,
  `MultiHopMock.tla`. It models channel open, commitment transactions, HTLCs
  (preimage/fulfill/timeout), **revocation keys and punishment**, multi-hop
  routing, a blockchain, and block height as logical time. **Five levels
  (I → V) with four refinement steps**, and — directly relevant — it uses
  **IronFleet-style reordering** for the II→III channel-abstraction step.
  It found **two flaws in the Kiayias-Litos UC proof**.
  - TLC cost (their numbers): single-hop ~10⁵ states / ~3 min; two sequential
    payments ~10⁷ / **~9 h**; **two concurrent payments ~10⁹ / ~1 month**; full
    suite quoted at **up to ~8 weeks on 96 cores**. Exhaustive checking reaches
    4 hops / 2 concurrent payments, then falls back to simulation.
  - Explicitly **not** modelled: fees, cryptography (perfect-crypto abstraction),
    an adversary sending arbitrary message content, dual funding, connectivity
    failures; blockchain inclusion is instantaneous. LDK's real bugs live in
    fees (v0.1.4 overdraw), dual funding/splicing, and persistence — i.e. **in
    exactly the parts this spec abstracts away**.
- **Kiayias & Litos**, *A Composable Security Treatment of the Lightning
  Network*, CSF 2020 (eprint 2019/778) — the reference UC ideal functionality.
  Pen-and-paper, not machine-checked, **not operational**; its two flaws were
  only found when re-done in TLA+. Not directly reusable.
- **Fabiański, Stefański & Litos**, *A Formally Verified Lightning Network*
  (arXiv:2503.07200, Mar 2025) — **Why3/WhyML**, SMT-backed, first machine-checked
  proof that LN protects honest users' funds — but over **their own toy
  implementation**, not LDK.
- **Weintraub et al.**, *Payout Races and Congested Channels*, **ACM CCS 2024**
  (arXiv:2405.02147) — **Spin/Promela** model of single-hop payment *derived from
  the BOLTs*, including concurrency and error handling; found a novel "Payout
  Race" losing funds. Closest thing to a BOLT-faithful state machine.
- **No Coq / Isabelle / F* / Ivy model of Lightning channels. No Verus or Kani
  work on Lightning at all.**
- **The BOLTs contain no normative state machine.** BOLT #2 has message-sequence
  ASCII diagrams and 100+ per-message MUST/SHOULD prose obligations, but **no
  enumerated states and no transition table**. Every implementation invents its
  own state machine — which is a real research gap, and also means *our* atomic
  spec would be a from-scratch artifact with no authority behind it.
- Our repo: nothing reusable (Raft only).

**Candidate safety properties.** In rough order of how refinement-shaped they are:
1. **Cross-peer state consistency** — LDK's own choice (see §5): under arbitrary
   message reordering, monitor-persistence failure and restart, the two peers'
   channel views never diverge; **any force-close is a bug**.
2. **Monotone commitment number / never release a revocation secret for a
   commitment ≥ the current one** — the crispest purely local invariant.
3. **Balance conservation**: `local + remote + pending HTLCs + fees == capacity`
   at every commitment. This is exactly the invariant the **v0.1.4 overdraw**
   bug violated.
4. **Balance security** (Grundmann's top level): an honest user eventually gets
   paid out on-chain at least their correct balance. Requires a Bitcoin ledger
   model and is liveness-flavoured — out of reach for us.

## 5. Bug list (LDK is not in Specula's Table 1; this is the upstream record)

There are **no published GitHub security advisories** (`gh api
repos/lightningdevkit/rust-lightning/security-advisories` → empty);
`SECURITY.md` routes disclosures to `security@lightningdevkit.org` and they land
in release notes and researcher blogs.

| # | bug | class | our method? |
|---|---|---|---|
| 1 | **v0.1.4 (May 2025), "Careful Validation of Bogus States"** — *funds theft*: a malicious peer sets the LDK node's channel reserve to zero on an anchor channel; on a feerate increase the LDK node **overdraws its total balance**, leaving it with no valid commitment transaction to claim a forwarded HTLC (#3796) | **safety** (balance conservation) | **Yes**, and this is the poster child: a spec action `UpdateFee` with precondition `local + remote + htlcs + fee ≤ capacity` would refuse to close |
| 2 | v0.1.4 — channels left in **invalid states** under synchronous persistence with high latency (#3790) | safety / crash-recovery | partly — needs a persistence model in the spec |
| 3 | v0.1.4 — MPP hang → force-close via timed-out HTLCs (#3680) | liveness | no |
| 4 | v0.1.1 — **Duplicate HTLC Force Close Griefing** (M. Morehouse): counterparty sacrificing ≥1 % of channel funds force-closes **unrelated** channels | safety-adjacent (cross-channel) | only if the spec spans channels — i.e. `ChannelManager`, not `channel.rs` |
| 5 | ≤0.0.125 — **Invalid Claims Liquidity Griefing** (Morehouse, Jan 2025) | griefing | marginal |
| 6 | fixed in 0.1 — claim processing during unilateral close with many pending HTLCs failed to update affected batches ⇒ **stuck funds and theft risk** | **safety**, but in `channelmonitor.rs`/`package.rs` | only if the monitor is in scope |
| 7 | CVE-2020-26895 (Riard) — LN-wide, direct fund loss | safety | historical |

Every one is a **state-machine or claim-logic bug**, never a memory-safety bug —
exactly the class Rust's type system misses and refinement catches. Found by:
**code review by one dedicated researcher (Matt Morehouse, OpenSats LTS grant)**
and by fuzzing; **none by model checking**.

**Prior bug-finding effort is heavy.** `fuzz/src/` has **26 targets** run under
honggfuzz + libFuzzer + AFL in CI (`ci/ci-fuzz.sh`); `cloc fuzz/src` = **8,657
Rust code lines**. `chanmon_consistency.rs` alone is **4,624 lines** and is a
hand-rolled stateful model checker: 3 nodes in an A↔B↔C line, injected monitor
persistence failures (`InProgress`/`Completed`), message reordering, node
restart/reload from various monitor snapshots, a mempool/block harness, and
**"any force-close is a bug"** as the oracle. Colocated functional tests are
another **~75,360 raw lines** (`wc -l lightning/src/ln/*tests*.rs`). LDK is
**not** in OSS-Fuzz.

## 6. Effort estimate for our pipeline

| stage | estimate | notes |
|---|---|---|
| spec writing | **6-10 wk** | no normative state machine exists (BOLT #2 is prose); kit-dsn's TLA+ is a *protocol*-level model that abstracts fees, crypto and persistence, so it seeds the HTLC/revocation structure but not the parts where LDK's bugs are. A Bitcoin script/UTXO model is needed for anything fund-related |
| safety proof | **8-16 wk** | balance conservation across two coupled state machines (channel ⊗ monitor) with a persistence model; nobody has an inductive invariant for this |
| Verus port | **16-30 wk** | 14K LOC for `channel.rs` alone, 35K with manager+utils, 43K with the monitor; plus 269 `unwrap`/`expect` + 164 `debug_assert` in `channel.rs`, secp256k1/ECDSA behind `external_body` (fine) but **transaction layout inside the invariant** (not fine) |
| ghost-log instrumentation | 4-6 wk | ~18 message handlers, but outputs are 6+ heterogeneous struct types rather than one queue |
| composition | 2-4 wk | genuinely 2-party (not N-node quorum); our composition theorem generalises but the "cluster" is a channel pair plus a blockchain |
| **total** | **≈ 9-15 months** | raft-rs was ~1 wk with spec+proof pre-existing |

## 7. Story value

- **Family: completely different from Raft** — a 2-party cryptographic payment
  channel with punishment, not a quorum consensus protocol. Maximum novelty.
- **Notability: the highest of any candidate.** Cash App, ~25 % of Lightning
  volume, real money. "We machine-checked the channel state machine that moves
  real bitcoin" is the best headline in this survey.
- Specula overlap: **none** (LDK is not in Table 1) — so no direct comparison,
  which cuts both ways.
- Bugs are safety-typed and there is a live, high-quality bug stream. But the
  bugs sit in fees, splicing, persistence and on-chain claim logic — the parts
  furthest from a clean `channel.rs` port.

## 8. Verdict: **No for a single case-study slot** (Recommended as a multi-year program)

`channel.rs` really is synchronous, `no_std`-capable, atomic-free, `HashMap`-free
and has an explicit `ChannelState` enum plus 4-state per-HTLC machines — the
micro-shape is good. But the honest core is **14K LOC in one file, 35K with the
manager, 43K with the monitor**, its safety property is about **what a Bitcoin
script will let you spend** (so the commitment-transaction layout is inside the
invariant and cannot be `external_body`'d), the interesting bugs live in the
channel ⊗ monitor ⊗ persistence interleaving rather than in one handler, and the
best existing spec (kit-dsn/lightning-tla, iFM 2025) abstracts away fees, crypto
and persistence — i.e. exactly the three places LDK's real bugs were. Nine to
fifteen months for one case study is not a case study, it is a thesis.

**Biggest risk:** committing 6-10 weeks to a from-scratch Bitcoin-semantics spec
that no one else endorses (the BOLTs define no state machine), then discovering
that the property we can actually state — cross-peer state consistency on
`channel.rs` in isolation — is strictly weaker than what
`fuzz/src/chanmon_consistency.rs` already checks in CI, so a clean proof adds no
information the maintainers do not already have.

# ibc-rs (IBC core handlers: ICS-02/03/04) — category-1 candidate

Scratch paths below are relative to
`<scratchpad>/cat1/`
(`$S`). Clone: `$S/repos/ibc-rs`, `git clone --depth 1 https://github.com/informalsystems/ibc-rs`,
HEAD `be82d12`, commit date **2025-01-29** ("Release v0.57.0 (#1398)").

## 1. Identity

- `github.com/cosmos/ibc-rs` now **redirects to `informalsystems/ibc-rs`**
  (`gh api repos/cosmos/ibc-rs --jq .full_name` → `informalsystems/ibc-rs`).
- `gh api`: **223 stars**, created 2022-09-28 (split out of the Hermes monorepo; code dates back
  to 2020), `pushed_at 2025-07-10`, not archived, 117 open issues.
- **Vitality is low**: last commit on `main` 2025-01-29 (v0.57.0), last release v0.57.0
  (2025-01-29); the 8 most recent PRs (`gh api repos/informalsystems/ibc-rs/pulls?state=all`)
  are 2 closed "[show]" PRs (2026-04-30) and 6 open, unmerged dependabot/docs PRs from 2025-03 to
  2026-03. ~20 months without a merge. Same winding-down profile as tendermint-rs.
- crates.io: `ibc` **343,079 total / 18,287 recent**; `ibc-core` 171,048 / 15,075;
  `ibc-core-channel` 171,614 / 15,123; `ibc-core-client` 318,566 / 23,067.
- **Production users** (crates.io reverse deps of `ibc`, 13 total): **`namada_ibc`,
  `namada_core`** (Namada mainnet; `namada-net/namada/Cargo.toml:167` pins `ibc = "0.57.0"`),
  Hermes v2 components (`hermes-cosmos-relayer`, …), `ibc-client-cw` (CosmWasm light clients),
  `valence-domain-clients`. Penumbra uses a **fork**, `ibc-types` 0.15.1
  (`penumbra-zone/penumbra/Cargo.toml:144`) and its own async handlers (see §8).

## 2. Core protocol module(s)

`cloc` per sub-crate (`$S/repos/ibc-rs/ibc-core`):

| sub-crate | files | code |
|---|---|---|
| `ics02-client/src` (create/update/upgrade/recover handlers) | 6 | 282 |
| `ics03-connection/src` (conn_open_{init,try,ack,confirm}, delay) | 7 | 655 |
| `ics04-channel/src` (chan open/close ×6, send/recv/ack/timeout/timeout_on_close) | 14 | 1,689 |
| `ics24-host/src` (`ValidationContext` / `ExecutionContext` traits, 39 `fn`) | 3 | 193 |
| `ics25-handler/src` (`dispatch` / `validate` / `execute`) | 2 | 190 |
| `ics26-routing/src` (`Module` callback trait, `Router`) | 3 | 160 |
| **handler logic total** | 35 | **3,169** |
| `ics02-client/context` (client-state traits) | 5 | 306 |
| types: `ics02/03/04/24 types` + `ics23-commitment/types` | 72 | 10,226 (much of it proto/serde conversion) |

Largest handler files (`wc -l`): `acknowledgement.rs` 301, `recv_packet.rs` 255, `timeout.rs` 254,
`conn_open_try.rs` 206, `conn_open_ack.rs` 204, `chan_open_try.rs` 182.

**Shape — this is the best-shaped protocol code in the slice.** Every message type is a pair of
plain functions over a host-store trait, e.g. `recv_packet.rs`:

```rust
pub fn recv_packet_validate<ValCtx: ValidationContext>(ctx_b: &ValCtx, msg: MsgRecvPacket) -> Result<(), ChannelError>
pub fn recv_packet_execute<ExecCtx: ExecutionContext>(ctx_b: &mut ExecCtx, module: &mut dyn Module, msg: MsgRecvPacket) -> Result<(), ChannelError>
```

and `ics25-handler/src/entrypoint.rs` defines `dispatch(ctx, router, msg) = validate(...)?; execute(...)`,
with the doc comment requiring `validate(m_1), execute(m_1), …` per transaction — i.e. **one
message = one atomic step of a chain**. The chain's provable store is reached only through
`ValidationContext`/`ExecutionContext` getters/setters keyed by ICS-24 paths
(`ChannelEndPath`, `ReceiptPath`, `SeqRecvPath`, `CommitmentPath`, `AckPath`) — a spec-level
`Map<Path, Value>`. Cross-chain information enters **only** via
`client_state.verify_membership / verify_non_membership(prefix, proof, root, path, value)`; that is
exactly the trusted boundary (light-client soundness) we would assume.

## 3. Code-shape metrics

`$S/shape.sh` (grep over `*.rs`, inline tests included) on the 6 handler `src` dirs:

| metric | handlers (3,169 LOC) | types + client context |
|---|---|---|
| `async fn` / `.await` / `tokio::` | **0 / 0 / 0** | 0 / 0 / 0 |
| `unsafe` | **0** (`ibc-core/src/lib.rs:3` and `ics04-channel/src/lib.rs:5` are `#![forbid(unsafe_code)]`) | 0 |
| `Atomic*` / `Ordering::` | **0 / 0** | 0 / 0 |
| `Mutex`/`RwLock` | **0** | 0 |
| `unwrap()` / `expect(` / `panic!` | **0 / 0 / 0** | 39 / 19 / 0 |
| `dyn ` | 19 — all `&dyn Module` / `&mut dyn Module` (17) + 2 in `Router` | 4 |
| indexing `[0]` in ics04 handlers | 24 (mostly `connection_hops()[0]`) — a proof obligation, see §6 | |

Port friction is **not** concurrency; it is (a) heavy trait generics with associated-type bounds
(`<<Ctx::V as ClientValidationContext>::ClientStateRef as TryFrom<Any>>::Error: Into<ClientError>`
in `entrypoint.rs`), (b) `String`-carrying error enums (`displaydoc`/`derive_more`), (c) protobuf
`Any` conversions in the types crates. All three are mechanical but tedious.

## 4. Crisp safety property

Yes — several, all two-chain trace properties with a textbook statement in ICS-04/ICS-03:
- **At-most-once delivery**: for every channel end and sequence, `on_recv_packet_execute` (the
  application callback) is invoked at most once, and only for a packet whose commitment was
  written by `send_packet` on the counterparty (no fabrication, given light-client soundness).
- **Ordered delivery** on ORDERED channels: packets are delivered in `seq_on_a` order with no gaps.
- **Ack/timeout exclusivity**: a packet is never both acknowledged and timed out at the sender, and
  a timed-out packet was never received.
- **Handshake agreement**: when both connection (channel) ends are OPEN they name each other as
  counterparty, and agree on version/ordering.
- (ICS-20, one layer up) **supply preservation**: escrowed native amount = in-flight + vouchers.

## 5. Spec availability

- **Normative English spec**: `cosmos/ibc` repo (`spec/core/ics-003-…`, `ics-004-…`), still active
  (last commit 2026-09-29, `$S/repos/ibc-spec`). No TLA+/Quint there
  (`find . -name '*.tla' -o -name '*.qnt'` → nothing in `spec/`).
- **Authors' TLA+ (Informal Systems)** — lives in the **Hermes** repo, not ibc-rs
  (`$S/repos/hermes/docs/spec/`, `find -name '*.tla'`):

  | dir | .tla lines | content | checked invariants |
  |---|---|---|---|
  | `tla/ibc-core/` | **3,004** | 2 chains, 2 relayers; `ICS02ClientHandlers`, `ICS03ConnectionHandlers` (167), `ICS04ChannelHandlers` (275), `ICS04PacketHandlers` (368), `ICS18Relayer` (448), `IBCCore` (610) | `TypeOK`, `IBCInv` (`IBCCore.cfg`) = state-monotonicity only ("once OPEN never back to INIT/TRYOPEN"); `IBCSafety`/`IBCDelivery` commented out — README: "we have not conducted extensive experiments to check IBCSafety and IBCDelivery"; TLC 11–14 min at **MaxHeight=2, MaxPacketSeq=1, UNORDERED** |
  | `tla/fungible-token-transfer/` | 1,773 | ICS-20 over ICS-04 | `ICS20Inv` = `PreservationOfTotalSupplyLocal` ∧ `…Global`; MaxHeight=5, MaxPacketSeq=5, MaxBalance=5 |
  | `tla/packet-delay/` | 1,326 | connection delay period | `PacketDatagramsDelay` |
  | `tla/client/` | 666 | ICS-02 single / two chains | `ICS02SingleChainInv`, `ICS02TwoChainsInv` |
  | `connection-handshake/L2-tla/` | 1,388 | ICS-03 handshake | `ConsistencyProperty` (`Environment.tla:380`) |

  All written 2020–2021 (`Last modified … Apr 2021 by ilinastoilkovska`). They model **one
  connection and one channel per chain**, abstract packet data, and the strongest thing checked on
  the core is monotonicity. The at-most-once / ordering / agreement properties of §4 are **not**
  stated as checked invariants there. So this is "route A" (we write the atomic spec and prove it),
  with the Informal TLA+ as a structural template; route B (plug in their model-checked invariant)
  would only give monotonicity.
- **Independent TLA+**: Wei, Zhao, Zhu, Zhang, *Formal Analysis of IBC Protocol*, IEEE ICNP 2023
  (`github.com/michwqy/IBC-TLA`, 7 stars; paper text extracted to `$S/ibc-tla-paper.txt`). TLC on
  ICS-03/04/20/721 against the **spec** (cosmos/ibc commit 3535456), two chains. Safety-type
  requirements (handshake order, channel-end consistency, ordered delivery, "not both received and
  timed out") **held**; violations were liveness (incomplete handshakes from duplicate OpenTry,
  trapped packets on `ORDERED_ALLOW_TIMEOUT` and on close) and were reported upstream
  (cosmos/ibc #960, #961, #965, #968, #1001 per the references). **No one has model-checked or
  verified the ibc-rs code itself**; ibc-rs once had modelator-based MBT for ICS-02/03
  (`CHANGELOG.md:2004` "MBT: use modelator crate (#761)"), since removed.

## 6. Bug signal

`gh search issues --repo informalsystems/ibc-rs --label "A: bug"` → **95** issues
(2021: 7, 2022: 34, 2023: 33, 2024: 21; full list `$S/ibcrs_bugs.tsv`). A large fraction are
**protocol-logic bugs in exactly the handlers we would verify** (not I/O, not codecs):
- **#54** "Missing check for already received packets on ordered channels" (at-most-once).
- **#40** "`recv_packet` handler incorrectly queries `packet_receipt` and `next_sequence_recv` using
  packet's `source_{port, channel}`"; **#35** same class for `write_acknowledgement`.
- **#66** "Call `delete_packet_commitment` instead of `delete_packet_acknowledgement` after
  receiving acknowledgement packets".
- **#274** "`ConnOpenAck` handler verifies incorrect counterparty `ConnectionId`";
  **#396** "`ChanOpenConfirm` handler set the expected counterparty channel id incorrectly to None"
  (handshake agreement).
- **#1198** (2024-04) "Packet timeout isn't checked when sending"; **#1217** (2024-05)
  "`MsgTimeoutOnClose` verifies wrong proof for closed channel state" (used `proof_unreceived_on_b`
  instead of `proof_close_on_b`); **#1336** (2024-09) "Faulty receipt check during receive packet
  validation"; **#1303** (2024-08) "upgrade client bypasses the user-defined upgrade path".
- Tendermint-client side (outside the ICS-04 core, relevant if the light client is included):
  #583 missing `trusted_validator_set` hash check, #598 missing timestamp-monotonicity freeze,
  #911 incorrect header validation.

GitHub security advisories: `gh api graphql … securityVulnerabilities(ecosystem:RUST, package:"ibc")`
→ none; `repos/informalsystems/ibc-rs/security-advisories` → none published.
Tests: `ibc-testkit` 7,981 LOC + `tests-integration` 5,315 LOC (`cloc`).

The bug rate stayed at ~20/year through 2024 and development then stopped — so the code is
neither frozen-mature nor under active fixing. A proof has a real chance to find something in the
newer paths (`timeout_on_close`, `Order::None` handling, client recovery/upgrade).

## 7. Effort and biggest blocker

- Node = one chain; step = `dispatch(ctx, router, msg)` (validate+execute), atomic by construction.
  The `ValidationContext`/`ExecutionContext` implementation becomes a ghost `Map<Path, Value>`
  (plus host height/timestamp); `Module` callbacks become an opaque application.
- **Composition is different from raft-rs**: chains do not exchange messages; a relayer carries
  *proofs of the counterparty's past store*. The trusted axiom is "if `verify_membership(prefix,
  proof, root(h), path, v)` succeeds then chain A's store at height `h` had `path ↦ v`". The
  composition theorem therefore needs each chain's ghost store *history* (per height) rather than a
  message multiset. This is a genuine extension of the method (not a blocker, arguably a
  contribution), and the spec side is a two-chain state machine of the Informal TLA+ shape.
- Estimated port: ~3.2K handler LOC + ~3–4K LOC of the types actually touched (channel/connection
  end, packet, msgs, paths, height/timestamp) after stripping proto/serde — similar in size to
  raft-rs's core. Spec: ~1–1.5K lines of Verus (the Informal TLA+ is 3K lines incl. relayer).
- **Biggest blocker**: the generic-trait architecture (associated-type bounds on
  `ClientValidationContext`, `TryFrom<Any>` everywhere) — Verus handles traits, but the port will
  need to monomorphise to one client type (Tendermint) and one host. Secondary: project vitality
  (no merges since 2025-01) — upstreaming a fix may not be possible, though Namada would care.

## 8. Related / alternatives checked

- **Penumbra IBC** (`penumbra-zone/penumbra/crates/core/component/ibc`): own handlers over the
  `ibc-types` fork; `msg_handler/recv_packet.rs` alone has 13 `async fn`/`.await` lines (via
  `gh api …/contents`); Penumbra last push 2026-01-24. **No** — async.
- **Union `ibc-union` CosmWasm core** (`unionlabs/union/cosmwasm/core/src/contract.rs`, sparse
  clone `$S/repos/union-sparse`, HEAD 2026-07-25): 3,034 code lines, 0 async/unsafe/atomic, one
  sync `execute` entrypoint — shape as good as ibc-rs and actively developed. But it is Union's own
  IBC variant (no ORDERED channels — `grep -i ordered contract.rs` finds nothing; batched packets;
  "intent" receives that skip proof verification), no TLA+/Quint, and the repo's **73,786 stars**
  sit oddly next to its top-5 contributor count and tiny crate usage — treat that number as
  unreliable. **Optional backup**, not preferred.
- **ics23** (`cosmos/ics23`, 129 stars, crate `ics23` 2,090,193 / 345,578): Merkle proof
  verification used by `verify_membership`. Crisp property, Quint spec exists
  (`quint-co/quint/examples/cosmos/ics23/ics23.qnt`), but it is a data-structure/crypto check,
  not a distributed protocol — fits as a trusted leaf of the IBC study, not as its own case study.

## 9. Verdict — **Recommended (top of this slice)**

Pure, synchronous, `forbid(unsafe_code)` handler functions with zero `unwrap`, one atomic step per
message, a trait-shaped store boundary, crisp two-party safety properties from a normative spec,
an authors' TLA+ model to start from (checking only weak invariants, so our proof adds real value),
a real production user (Namada mainnet) and a documented history of ~95 bugs, many of them exactly
the handler-logic mistakes a refinement proof catches. Main risks: stalled project, and generic
trait plumbing. It also pairs naturally with tendermint-rs (already co-recommended): IBC's trusted
`verify_membership` is discharged by the Tendermint light client, giving a two-layer story.

**Could not determine**: how many IBC channels/value Namada currently moves through ibc-rs; whether
private audit reports of ibc-rs exist (none linked in the repo); per-file age of the handlers
(shallow clone; the repo was split from Hermes in 2022 so `git log --follow` would stop there anyway).

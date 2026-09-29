# project-chip/rs-matter: Matter secure-session transport (message counters, MRP, exchanges)

Surveyed 2026-09-29, clone `repos/rs-matter` at 1570356 (2026-09-29).

## Identity
| | |
|---|---|
| URL | https://github.com/project-chip/rs-matter (under the CSA's project-chip org), Apache-2.0 |
| Stars / last push | 588 / 2026-09-29 |
| crates.io | `rs-matter` 6,411 total / 4,380 recent, 1 reverse dep; `rs-matter-stack` 2,841; `rs-matter-embassy` 336; `esp-idf-matter` 336. Most users pull git revisions, so downloads understate use. |
| Satellites | sysgrok/rs-matter-embassy 117★, sysgrok/esp-idf-matter 78★ (ESP32 / nRF / RP via embassy) |
| Activity | 213 commits since 2025-09-29, 41 contributors |
| Users | Hobby and pre-product devices (ESP32, Linux); commissioning with Apple/Google/Alexa ecosystems (issues #264, #269, #270). Certification of a product is stated as an ongoing objective; no certified product found. |

## Code shape
- `#![cfg_attr(not(feature = "std"), no_std)]` (`lib.rs:26`), no-alloc, async-first on embassy primitives.
- The transport is several concurrent futures (`transport.rs:1513 process_rx`, `process_orphaned` which
  `select3`s three loops at `:1553-1560`, `process_dropped_exchanges`) sharing a single rx/tx buffer
  (`IfMutex<Packet>`, `transport.rs:122-128`) and state in `Mutex<RefCell<..>>` (`:163`,
  `self.matter.with_state(|state| ...)`). Single-threaded executor, so interleaving happens only at awaits,
  but the state is shared across tasks: the same pattern that sank h2/yamux in round 3. The raw mutex is
  `NoopRawMutex` by default (`utils/sync/blocking.rs:121-122`, so single-threaded); the opt-in `sync-mutex`
  feature (`Cargo.toml:189`, not in `default`) switches to `CriticalSectionRawMutex` / `std::sync::Mutex`.
- There is a synchronous kernel: `decode_packet` (called at `transport.rs:1642`) runs decryption, the
  counter check and the MRP ack bookkeeping inside one `with_state` closure; `transport/dedup.rs`
  `RxCtrState::post_recv` and `transport/mrp.rs` are plain sync code.
- Sizes (`notest.py`, `#[cfg(test)] mod` stripped):

  | Part | lines |
  |---|---|
  | mrp.rs + dedup.rs | 333 |
  | session.rs | 1,441 |
  | exchange.rs | 1,036 |
  | transport.rs | 1,949 |
  | headers/packet/network (codec) | 990 |
  | PASE (sc.rs, pase.rs, pase/initiator, responder) | 1,229 (+517 spake2p) |
  | CASE (casep, initiator, responder, resumption) | 1,756 |

  A cut "session layer + MRP + dedup + the sync part of transport.rs" is roughly 3-4K lines.
- Shape greps (`shape.sh`):

  | Scope | async fn | .await | tokio | unsafe | atomic | Mutex | Rc/RefCell |
  |---|---|---|---|---|---|---|---|
  | mrp.rs + dedup.rs | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
  | session.rs | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
  | exchange.rs | 21 | 24 | 0 | 0 | 0 | 0 | 0 |
  | transport.rs | 27 | 55 | 0 | 0 | 0 | 4 | 4 |
  | PASE + CASE | 24 | 68 | 0 | 0 | 0 | 0 | 0 |

## Safety properties
1. Anti-replay: on a secure unicast session, a message counter is delivered to the exchange layer at most
   once (`dedup.rs` window; Matter Core §4.6.5 message counters).
2. MRP: an entry leaves the retransmission table only on an ack carrying its counter; an ack for counter c is
   sent only after c was received; a duplicate is re-acked, never re-delivered (`transport.rs:1649-1685`).
3. Session establishment (PASE/CASE): a secure session is installed at the responder only after the
   Sigma3/Pake3 step; the correspondence properties are crypto, and are already covered symbolically (below).

(1) is thin on its own (compare boringtun's replay window, judged "thin" in round 3). (2) over two endpoints
and a lossy duplicating network is the more interesting target.

## Spec source
CSA Matter Core Specification (normative; §4.6 message counters, §4.12 MRP, §4.13-4.14 PASE/CASE). The C++
reference `connectedhomeip` fixes `CHIP_CONFIG_MESSAGE_COUNTER_WINDOW_SIZE 32`
(`src/lib/core/CHIPConfig.h:326`); rs-matter uses a 16-bit bitmap (`dedup.rs` `MSG_RX_STATE_BITMAP_LEN = 16`):
stricter than the spec, so safe, but a conformance difference. Prior formal work: "What's the Matter? An
In-Depth Security Analysis of the Matter Protocol" (IACR ePrint 2025/1268, KU Leuven COSIC) models PASE, CASE and
CASE Resumption in ProVerif; nothing on MRP/counters, nothing code-level on rs-matter.

## Bug signal
124 issues, 15 `label:bug`; 76 merged PRs with "fix" in the title; 42 merged PRs match dedup/duplicate/replay, 74 match session.
- PR #462 (merged 2026-05-25) "Fix potential panic on sub of max_ctr and msg_ctr; fix logic for group
  counters which can rollover": the counter-window arithmetic was wrong.
- #261 (2025-06) "Re-transmitting a CASE-Sigma2 message causes the controller to return a failure status
  report"; fixed later by PR #520 (2026-07) "Fix CASE Sigma2 retransmissions with randomized ECDSA".
- #255 MRP parameters from Sigma1 discarded; PR #538 (2026-08) "Fix RX and TX timeouts handling";
  #292 exchange atomicity vs the spec.
- Group counters: `GroupCtrStore` evicts entries LRU and a re-created entry trusts the first counter
  (`dedup.rs`, `RxCtrState::new(msg_ctr)`): a replay window after eviction, arguably spec-sanctioned
  (trust-first), a lead only.

## Evaluation
Replace the transport/session layer in `rs-matter`'s `onoff_light` example (or `esp-idf-matter` on an
ESP32-C6), commission it from chip-tool / Apple Home, and drive it with the CHIP YAML/Python test harness the
project already runs (#298, #426) plus a chip-tool loop of attribute reads. Real system, not under
production load.

## Criteria
| # | | Evidence |
|---|---|---|
| 1 | △ | sync kernel (dedup/mrp/decode) exists, but exchanges are futures sharing `Mutex<RefCell>` state and one rx buffer |
| 2 | ✓ | anti-replay and MRP at-most-once delivery / ack soundness |
| 3 | ✓ | CSA Matter Core spec (normative), C++ reference implementation |
| 4 | ✓ | ~3-4K for session+MRP+transport kernel |
| 5 | △ | 588★, 41 contributors, CSA-hosted; downloads 6.4K, no certified product |
| 6 | △ | commissioning + CHIP test harness on real ecosystems; no fleet |
| 7 | △ | #462 counter arithmetic, #261/#520 retransmission, #255; none a confirmed replay |
| 8 | ✓ | only ProVerif models of PASE/CASE (ePrint 2025/1268) |
| 9 | ✓ | IoT secure session + reliable messaging is new |

## Verdict: **Optional (strongest of this slice on spec and family)**. Risk: the cut. Either the exchange layer
is host (and the property shrinks to counters + MRP tables), or we verify across futures sharing state, which
is out of scope.

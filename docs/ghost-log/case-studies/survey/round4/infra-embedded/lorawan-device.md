# lora-rs/lora-rs `lorawan-device`: LoRaWAN end-device MAC (frame counters, join)

Surveyed 2026-09-29, clone `repos/lora-rs` at 2c0a9fd (2026-09-23).

## Identity
| | |
|---|---|
| URL | https://github.com/lora-rs/lora-rs (monorepo: lora-phy, lorawan-encoding, lorawan-device), MIT/Apache-2.0 |
| Stars / last push | 473 (whole monorepo) / 2026-09-23 |
| crates.io | `lorawan-device` **19,948 total / 936 recent**, 3 reverse deps, last release 0.12.2 (2024-08-12); `lorawan` (encoding) 50,712 |
| Activity | 93 commits since 2025-09-29, 39 contributors |
| Users | Hobby / embassy-based nodes; no named product found. |

## Code shape: good
- Sync MAC: `mac/*` (session.rs, otaa.rs, multicast.rs, uplink) **1,530** lines (`notest.py`), 0 async / unsafe /
  atomic / Mutex. `nb_device/*` (non-blocking state machine driver) 603 lines, also 0 of each.
  `async_device/*` 654 lines (21 async fn) is the embassy wrapper: host.
- Region tables (`region/*`, ~2K) are data.

## Safety properties
1. FCntUp is never reused under one session key (reuse = AES-CTR keystream reuse): `mac/session.rs:227-310`
   increments and expires the session at `0xFFFF_FFFF`; NbTrans retransmissions reuse the same FCntUp by design
   (`:292-297`).
2. FCntDown strictly increases: a downlink is accepted only if its 32-bit reconstructed counter
   (`next_fcnt_down`, `:608-627`: `gap > 0 && gap <= MAX_FCNT_GAP`) exceeds the last accepted one and the MIC verifies (`:187-193`).
3. DevNonce is never reused for a JoinEUI (LoRaWAN 1.0.4, as quoted in issue #335: "SHALL never be reused ... SHALL be
   persistent").

## Spec source
LoRa Alliance LoRaWAN L2 1.0.4 (normative, free) and Regional Parameters. Prior formal work: symbolic
analyses of the LoRaWAN 1.0/1.1 join procedure (ProVerif/Tamarin-style), none code-level on this crate.

## Bug signal
96 issues; 5 mention fcnt/counter, 18 nonce/join.
- **#335 (open since 2025-02)** "LoRaWAN 1.0.4 support (DevNonce storage)": `mac/otaa.rs` draws DevNonce at
  random (`mac/otaa.rs:36` `DevNonce::from_value(rng.next_u32() as u16)`), violating property 3 at HEAD.
- **#425 (open 2026-03)**: random 16-bit DevNonces collide after ~320 joins on average (birthday bound), so the
  Join Server rejects joins; proposes a monotonic counter.
- #136 creators left unwritten bytes non-zero (encoding).

## Evaluation
Run on a LoRa board (e.g. STM32WL / RAK3172) against ChirpStack or The Things Stack, with forced rejoins and
downlink replays. A real network, not load.

## Criteria
| # | | Evidence |
|---|---|---|
| 1 | ✓ | `mac` + `nb_device` sync, 0 unsafe/atomic |
| 2 | ✓ | counter monotonicity / non-reuse |
| 3 | ✓ | LoRaWAN 1.0.4 normative |
| 4 | △ | ≈2.1K core: small, the properties are mostly single-node |
| 5 | ✗ | 19.9K downloads, 936 recent, no release since 2024-08 |
| 6 | △ | real network server, but one device |
| 7 | ✓ | #335 / #425: a known spec violation open at HEAD |
| 8 | ✓ | none code-level |
| 9 | ✓ | LPWAN MAC is new |

## Verdict: **No (impact)**. Nice shape and an open, spec-level violation that the method would flag
immediately, but the crate is small in use and the properties are one-node counters, so it would not carry a
case study on its own.

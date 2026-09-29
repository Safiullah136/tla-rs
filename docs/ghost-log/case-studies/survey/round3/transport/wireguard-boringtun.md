# WireGuard: cloudflare/boringtun and its forks (mullvad/gotatun, NordSecurity/NepTUN, firezone/boringtun)

Surveyed 2026-09-29. Clones (depth 1): `repos/boringtun`, `repos/gotatun`, `repos/NepTUN`.

## Identity
| Repo | Stars | Last push | crates.io (total / recent) | Notes |
|---|---|---|---|---|
| cloudflare/boringtun | 7203 | 2026-06-29 | `boringtun` 1,214,621 / 814,459; 22 reverse deps | Last commits: 2026-06-15 (NetBSD), 0.7.1 prepared 2026-05-01. README: "deployed on millions of iOS and Android consumer devices [Cloudflare 1.1.1.1/WARP] as well as thousands of Cloudflare Linux servers". Maintenance is slow: open regression #495 (2026-08-29) has 0 comments. |
| mullvad/gotatun | 1371 | 2026-09-16 | `gotatun` 212,058 / 104,691 | Fork of boringtun (README line 3). Announced 2025-12-19 (mullvad.net blog). Rolled out to all Mullvad Android users; iOS/desktop planned. MPL-2.0 since 2026-03. Actively maintained, v0.9.2 on 2026-08-31. |
| NordSecurity/NepTUN | 16 | 2026-09-29 | not on crates.io | boringtun fork used in NordVPN's libtelio (my inference from the org; not verified). |
| firezone/boringtun | 24 | 2026-09-29 | git dependency | Fork; `firezone/rust/Cargo.toml:304` patches `boringtun` to it. |

## Core and shape
- The core is `boringtun/src/noise/`: `Tunn` with `encapsulate(&mut self, src, dst)`, `decapsulate(&mut self, addr, datagram, dst)` and `update_timers(&mut self, dst)`, which return `TunnResult`. This is sans-IO. The `device/` module (epoll/kqueue threads) and gotatun's tokio device are host.
- Size without inline tests (cut at the column-0 `#[cfg(test)]` module, then `cloc`):

  | File | LOC |
  |---|---|
  | handshake.rs | 635 |
  | mod.rs | 456 |
  | session.rs | 211 |
  | timers.rs | 239 |
  | rate_limiter.rs | 135 |
  | errors.rs | 20 |
  | **total** | **1,696** |

  gotatun `noise/` is 1,790 LOC and NepTUN `noise/` is 2,395.
- Shape of boringtun `noise/` (`shape.sh`, 1,961 LOC including inline tests): async 0, await 0, unsafe 0, atomic 12 lines (`AtomicU64` ×8, `Relaxed` ×2, `SeqCst` ×2), Mutex 6 lines, unwrap 34, dyn 0. gotatun `noise/` is 0/0/0 with 10 atomic lines. The atomics are:
  - `session.rs`: `sending_key_counter: AtomicU64` with `fetch_add(1, Relaxed)`, and `receiving_key_counter: Mutex<ReceivingKeyCounterValidator>`. Both are **vestigial**: sessions live in `Tunn::sessions: [Option<Session>; 8]` and every entry point takes `&mut self`, so the port can use a plain `u64` and a plain struct.
  - `rate_limiter.rs`: an `Arc<RateLimiter>` shared across tunnels, with genuinely concurrent `AtomicU64`s. This is the cookie/DoS path, so it can be trusted behind a trait.
- The whole gotatun crate (async device included) has 104 async fn and 251 `.await`. That is host code outside `noise/`.
- Crypto (X25519, BLAKE2s, ChaCha20-Poly1305 via `ring`/`chacha20poly1305`) is called from `handshake.rs` and `session.rs` through narrow function calls, so it can be trusted.

## Safety properties
Trace properties the method can prove:
1. **Anti-replay:** within one session (receiver index + key), a transport counter is accepted at most once. Only counters above `next - N_BITS` are accepted, with `N_BITS = 1024` (`session.rs` `ReceivingKeyCounterValidator`, the RFC 6479 bitmap algorithm).
2. **Key lifetime:** no transport data is sent or accepted under a session older than REJECT_AFTER_TIME (180 s) or beyond REJECT_AFTER_MESSAGES. Rekey happens after REKEY_AFTER_TIME (120 s). This holds if time is modelled as a host input.
3. **Handshake replay protection:** the responder accepts an initiation from a peer only if its TAI64N timestamp is strictly greater than the last accepted one (`handshake.rs` `last_handshake_timestamp`).
4. **Session state machine:** transport data is sent only on a session derived from a completed handshake. An initiator uses a new session only after receiving a transport message confirming it (key confirmation).

The protocol's **headline properties are secrecy, authentication and forward secrecy**. Those are cryptographic, and the method cannot prove them. Once crypto is trusted, what remains is (1)-(4). They are real but modest, a small state machine around a counter window.

## Spec
- WireGuard whitepaper (Donenfeld, NDSS 2017). Not an RFC. The protocol constants and timer rules are in §6.
- Formal models, all of the protocol and none of boringtun:
  - Donenfeld & Milner, Tamarin (2017/2018): secrecy, authentication, KCI, identity hiding (security).
  - Lipp, Blanchet, Bhargavan, CryptoVerif, EuroS&P 2019: computational proof including transport messages. Covers **replay protection of transport data**, a correspondence property.
  - Dowling & Paterson, ACNS 2018.
  - Kobeissi et al., Noise Explorer (ProVerif).
  - Arquint et al., "Sound Verification of Security Protocols: From Design to Interoperable Implementations" (S&P 2023, Tamarin + Gobra-verified **Go** implementation; github.com/SoundVerification/wireguard). This is the closest prior art: the key exchange implementation is verified against Tamarin I/O specs. Not Rust, and not boringtun.
- The RFC 6479 anti-replay algorithm gives the counter window a precise reference.

## Bug signal
- boringtun `label:bug`: 18 issues (9 open) of 198. Most are device/OS issues (#205 privilege drop, #170 fd leak). Protocol-relevant ones:
  - **#64 "Missing check for message limits"** (open since 2019). Verified on HEAD: `grep -rn REJECT_AFTER_MESSAGES boringtun/boringtun/src` returns nothing. `mark_did_receive` computes `counter + N_BITS` and `self.next = counter + 1`, which can overflow for `counter` near `u64::MAX`. In release builds `next` wraps to 0, which re-opens the window. Reaching this needs an authenticated packet, so only a key holder (the peer) can trigger it.
  - gotatun fixed this: `REJECT_AFTER_MESSAGES = u64::MAX - (1<<13)` checked on both send and receive (`gotatun/src/noise/session.rs:29,232,292`).
  - **#495 "0.7.1 regression: sessions go one-way deaf ~15-30s after handshake"** (2026-08-29, open, 0 comments).
  - #363 "Intermittent connection loss with HANDSHAKE(REKEY_TIMEOUT)" (open).
  - #493 "Persistent keepalive waits a full interval before the initial send" (open).
- The key-lifetime check lives in `update_timers` (clears sessions older than REJECT_AFTER_TIME, `timers.rs:156`), not on the decapsulate path. So acceptance up to one timer tick after expiry is possible. I read this in the code but did not test it.
- gotatun: 12 issues total, 0 labelled bug. No RustSec advisories for `boringtun` or `gotatun`.

## Effort and blocker
- Port about 1.7K LOC (`noise/` minus crypto). The spec is the two-peer WireGuard state machine with a lossy, replaying network and an abstract clock. About 3-5 weeks.
- **Biggest blocker:** the interesting guarantees are cryptographic. Under trusted crypto the provable properties are replay and lifetime bookkeeping. Reviewers may see that as thin next to the Tamarin/CryptoVerif/Gobra work. The upstream choice is also awkward: boringtun is famous but stagnating, while gotatun is active and deployed (Mullvad Android) but young.

## Verdict: **Optional (strong shape, thin property)**
Near-perfect shape: sans-IO `&mut self` handlers, zero async or unsafe, vestigial atomics, and massive deployment through Cloudflare WARP, Mullvad and Firezone. The provable safety content (anti-replay window, key-lifetime limits, initiation-timestamp monotonicity) is crisp, and it already exposes an open 2019 bug (#64) that a fork had to fix. If chosen, target **gotatun** (maintained and deployed) and cite boringtun #64 as the motivating bug. It works well as a second, small case study next to a meatier one.

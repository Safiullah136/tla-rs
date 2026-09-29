# SCTP: algesten/sctp-proto (sans-IO SCTP used by str0m); related: webrtc-rs `rtc-sctp`, webrtc/dcsctp (Rust)

Surveyed 2026-09-29. Clones: `repos/sctp-proto`, `repos/str0m`, `repos/webrtc`, `repos/dcsctp`.

## Identity
| | |
|---|---|
| URL | https://github.com/algesten/sctp-proto (crate repository field). Originally webrtc-rs/sctp-proto; `SYNC-RTC-SCTP.md` documents syncing with webrtc-rs's `rtc-sctp`. |
| Stars / last push | 11 / 2026-09-27 (small repo; the influence comes through dependents) |
| crates.io | `sctp-proto` 3,066,681 total / 1,020,031 recent; 3 reverse deps. The main one is `str0m` (2,322,436 / 962,584; 628 stars), a sans-IO WebRTC stack. |
| Sibling code | webrtc-rs `webrtc` 0.21 now wraps the sans-IO `webrtc-rs/rtc` monorepo (164 stars), whose `rtc-sctp` is a fork of the same code. The older async `webrtc-sctp` has 6,476,196 downloads. |
| Activity | Very active: fix PRs #53, #54, #55, #57, #58, #59 between July and September 2026. |

## Core and shape
- sans-IO in the quinn-proto style. `Endpoint::handle(...)` routes datagrams. `Association::handle_event(AssociationEvent)`, `handle_timeout(now)`, `poll_transmit(now)` and `poll()` (`association/mod.rs:786,762,732,623`) run a single association. `lib.rs:49` has `#![forbid(unsafe_code)]`.
- Size without inline tests:

  | Part | LOC |
  |---|---|
  | association/* (mod 3,282, stream 431, state, timer, stats) | 4,041 |
  | queue/* (reassembly 497, payload 146, pending 102) | 750 |
  | **total** | **4,791** |

  Chunk and param codecs are the other ~4.3K of the 9,139-LOC crate, and can be trusted.
- Shape of association + queue (`shape.sh`): async 0, await 0, tokio 0, unsafe 0 (the single grep hit is a comment), atomic 0, Mutex 0, unwrap 2, expect 4, panic-family 1, dyn 8 (`Box<dyn Chunk>` in packet assembly).
- The handlers are one function per chunk type: `handle_init`, `handle_cookie_echo`, `handle_cookie_ack`, `handle_data`, `handle_sack`, `handle_reconfig`, `handle_forward_tsn` (`association/mod.rs:1655-2575`). The association state is the RFC 9260 enum `Closed / CookieWait / CookieEchoed / Established / Shutdown*` (`association/state.rs`).

## Safety properties
1. **Reliable-stream delivery:** for each stream, user messages are delivered whole, in SSN order for ordered streams, at most once. Only TSNs the peer sent are delivered (RFC 9260 §6.5-6.6).
2. **TSN/SACK consistency:** the cumulative TSN ack point is monotone and never exceeds the highest TSN sent. A TSN acked in a SACK is never retransmitted as new data (§6.2-6.3).
3. **Association state machine:** DATA is only accepted in Established or Shutdown-pending states. The four-way handshake with cookie follows §5.1 / Figure 3.
4. **Stream reset (RFC 6525):** data already delivered is not discarded, and SSNs restart only after both sides agree.

Partial reliability (PR-SCTP, RFC 3758, FORWARD-TSN) weakens (1) to "delivered messages are a subsequence, in order, each at most once". The spec must model abandonment explicitly.

## Spec and prior formal work
- RFC 9260 (obsoletes 4960), RFC 3758 (PR-SCTP), RFC 6525 (stream reconfiguration), RFC 8831 (data channels).
- **Ginesin, von Hippel, Defloor, Nita-Rotaru, Tüxen, "A Formal Analysis of SCTP: Attack Synthesis and Patch Verification", USENIX Security 2024** (arXiv 2403.05663). Promela/SPIN models of RFC 9260 with LTL properties: establishment and teardown, cookie timer, half-open. It found an ambiguity that enables an attack and produced an accepted RFC errata. This is ready-made, model-checked route-B material for the association state machine.
- Coloured Petri net models of association management (IEEE 2008 and a Timed-CPN follow-up; "Validating SCTP Simultaneous Open Procedure", Springer 2013) found a Tie-Tag description error and a simultaneous-open deadlock in RFC 4960.
- Formal work on this Rust code itself: none found. The repo has a `fuzz/` directory.

## Bug signal (active, and it concerns correctness, not only DoS)
- sctp-proto fix PRs (`repo:algesten/sctp-proto is:pr fix`, 22):
  - #55 "bound FORWARD-TSN cumulative advance"
  - #53 "fix: stream reset handshake"
  - #54 "Fix stream reset completion and request serialization"
  - #57/#58 "Fix PR-SCTP abandonment" (open)
  - #49 "differentiate Association and Stream loss"
- The same code lineage in webrtc-rs (`repo:webrtc-rs/webrtc is:issue sctp`, 61):
  - **#914 "one bad SACK permanently stalls the association"** (2026-09-28, open). `process_selective_ack` pops inflight chunks before the SACK is validated.
  - **#916 "Rexmit chunks are abandoned at their first transmission, so FORWARD TSN overtakes in-flight data"** (open)
  - **#816 "incoming stream reset discards data already delivered to the reassembly queue"**
  - #822 "permanent zero-window deadlock"
- Does #914 carry over to sctp-proto? By reading, not directly. sctp-proto's `process_selective_ack` (`association/mod.rs:2953`) has the same pop-then-`Err(ErrInflightQueueTsnPop)` structure. `handle_sack` also has no "cum-ack beyond highest TSN sent" guard (RFC 9260 §6.2.1). But `Association::handle_event` turns any inbound error into `self.close()` (`mod.rs:813-815`), so the effect is an abort, not a silent stall. Time is a passed-in `Instant`, so the wall-clock cause in #914 does not exist here.
- str0m issues: 22 mention SCTP. **#977 "Evaluate and possibly move from sctp-proto to dcsctp"** (open) is a risk for sctp-proto's future influence.

## Alternative: webrtc/dcsctp (Rust)
- The Google WebRTC authors' Rust "spiritual successor" to the C++ dcSCTP. 34 stars, crates.io `dcsctp` 4,031 downloads.
- rx + tx + socket is 5,474 non-test LOC; async 0, unsafe only in `ffi.rs`.
- **Firefox uses the C++ dcSCTP, not the Rust one**: `mozilla-firefox/firefox/third_party/libwebrtc/net/dcsctp` exists, and there is no `third_party/rust/dcsctp`.
- So its influence is currently small. Worth watching if str0m switches (#977).

## Effort and blocker
- Port about 4.8K LOC, the same scale as raft-rs. The spec is two associations over a lossy, reordering network with streams, and the RFC 9260 FSM can be seeded from the Ginesin et al. Promela model. About 3-4 months including PR-SCTP and stream reset. Without PR-SCTP and reset it is about 2 months.
- **Biggest blocker:** feature surface. PR-SCTP abandonment and RFC 6525 stream reset are where the bugs are, and they complicate the delivery invariant. The second risk is influence: 11 stars, and str0m may migrate to dcsctp.

## Verdict: **Recommended (second choice)**
The closest analogue to smoltcp TCP in this slice: sans-IO, `forbid(unsafe_code)`, zero async or atomics, and per-chunk handlers matching RFC 9260 sections. It has a crisp reliable-delivery invariant and an existing model-checked Promela model. Its lineage shows a steady 2026 stream of real correctness bugs (SACK processing, FORWARD-TSN, stream reset) of exactly the kind a delivery invariant would rule out. Influence is moderate (3M downloads via str0m/webrtc) rather than high.

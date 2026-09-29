# Category 1 survey: transport, session, messaging and network-infrastructure protocols (Rust)

Surveyed 2026-09-29. Clones are depth-1 under `../../repos/<name>`.

Tools used:
- `shape.sh`: grep counts over `*.rs`, excluding `tests/`, `benches/`, `examples/`, `*_test.rs` and `tests.rs`. Regexes: `\basync fn\b`, `\.await\b`, `tokio::`, `\bunsafe\b`, `\bAtomic(U8|…|Bool|Ptr)\b|std::sync::atomic|Ordering::(Relaxed|SeqCst|Acquire|Release|AcqRel)`, `\b(Mutex|RwLock)\b`, `\.unwrap\(\)`, `\.expect\(`, `(panic|unreachable|unimplemented|todo)!`, `\bdyn `.
- `nt.sh`: cloc code lines with the column-0 inline `#[cfg(test)] mod` cut off.
- Raw shape output: `shape_final.txt`. Bug counts: `bug_counts.txt`.
- Stars and push dates: `gh api repos/o/r`. Downloads and reverse deps: crates.io API.

Per-candidate notes: `mqtt-rumqttc.md`, `sctp-proto.md`, `wireguard-boringtun.md`, `quic.md`, `tls-dtls-noise.md`, `ntp-ptp.md`, `quick-assessments.md`.

## Summary table
| Candidate | Stars / crates.io downloads (total) | Core (non-test LOC) | async fn / await / unsafe / atomic lines in core | Crisp safety property | Spec source | Bug signal | Verdict |
|---|---|---|---|---|---|---|---|
| **rumqttc** MQTT client `MqttState` | 2171 / 8.59M (207 rev-deps) | 361 (v4) + 521 (v5) | 0/0/0/0 | pkid never reused while in flight [MQTT-2.3.1-2]; QoS2 delivered once before PUBREL [MQTT-4.3.3-2] | OASIS MQTT 3.1.1/5.0 normative statements; process-algebra, UPPAAL, PlusCal and CPN models (bounded) | Open 2026 bugs #1057, #1056, #1060, #664. **Two more witnessed here** (pkid reuse during a QoS2 PUBREL flow; QoS2 duplicate delivery) | **Recommended** |
| **sctp-proto** (str0m's SCTP) | 11 / 3.07M (+ webrtc-sctp 6.48M in the same lineage) | 4,791 | 0/0/0/0 (`forbid(unsafe_code)`) | per-stream in-order at-most-once message delivery; cum-TSN monotone; RFC 9260 FSM | RFC 9260/3758/6525; **Promela/SPIN model, USENIX Sec 2024**; CPN models | Fix PRs #53-#59 (2026); webrtc-rs #914/#916/#816/#822 (2026) | **Recommended** |
| **boringtun / gotatun** WireGuard `Tunn` | 7203 / 1.21M (gotatun 1371 / 0.21M) | 1,696 (gotatun 1,790) | 0/0/0/12 (vestigial `AtomicU64` under `&mut`) | anti-replay window: counter accepted at most once; key-lifetime limits; initiation timestamps monotone | Whitepaper; Tamarin, CryptoVerif, Gobra-verified Go (security, protocol-level) | boringtun #64 (open since 2019): REJECT_AFTER_MESSAGES never checked (verified; gotatun fixed it); #495 regression | **Optional** (strong shape, thin property) |
| **quinn-proto** QUIC streams | 5273 / 334.8M (93 rev-deps) | 2,034 streams + 3,204 `Connection` | 0/0/5 (`VarInt::from_u64_unchecked`)/0 | stream bytes delivered = a prefix of what was sent, once; never exceed MAX_STREAM_DATA/MAX_DATA | RFC 9000/9002; Ivy spec (SIGCOMM'19); Ivy testing of quinn (EPIQ'21) | 55 `bug`; RUSTSEC-2026-0185 (reassembly), 2026-0037; #2809, #2650 | **Optional** (costly Connection cut) |
| neqo (Firefox QUIC) | 2243 / not on crates.io | 3,379 streams + fc | 0/0/0/0 | same as quinn | same | 23 `bug`; #3208 fc.rs subtract overflow | Optional |
| quiche | 12715 / 2.70M | 1,248 streams + 4,930 lib.rs | 0/0/3 in stream (intrusive RB-tree)/0 | same | same | 2 labelled | No (for now) |
| s2n-quic | 1371 / 0.75M | 5,241 stream + 3,380 reassembler | 0/1/26 (+63 in core buffer)/21 | same | Duvet (1,178 RFC citations), 40 Kani harnesses | 19 `bug` | No (as port target) |
| rustls handshake | 7644 / 953M (4,563 rev-deps) | ~9K | 0/0/0/3; **dyn 256** | RFC 8446 App. A FSM; no key change inside a record | RFC 8446; Tamarin; miTLS (other implementation) | **RUSTSEC-2026-0285** handshake messages accepted across encryption levels | Optional (big, `Box<dyn State>`) |
| dimpl DTLS 1.2/1.3 | 19 / 1.33M (via str0m) | 3,715 (1.2 FSM) + 4,595 (1.3) | 0/0/0/35 (single-thread `AtomicBool` flags) | record anti-replay per epoch; handshake flight FSM | RFC 6347/9147 | 1 `bug` / 32 (young) | Optional |
| snow (Noise) | 1099 / 27.6M | 1,468 | 0/0/0/0 | nonce never reused; advanced only on successful decrypt | Noise rev 34; Noise Explorer; Noise\* | **RUSTSEC-2024-0011** nonce increment on failed decrypt | Optional (small, low novelty) |
| ntpd-rs `ntp-proto` | 1147 / 67K (Let's Encrypt prod; Ubuntu default from 27.04) | ≤1,422 source.rs; selection in statime-algo (float) | source: 0/0/0/0 (tokio Instant); crate 38/166/0/3 | response accepted only for the outstanding request, once (small); selection is numerical | RFC 5905/8915 | 6 `bug` (operational) | No |
| statime (PTP) | 318 / 1.83M | 2,390 (BMCA + port) | 0/0/0/3 | local FSM conformance only; "one grandmaster" is convergence | IEEE 1588-2019 | 0 `bug` | No / weak Optional |
| h2 | 1556 / 844M | 4,989 streams | streams 0/0/0/0 but `Arc<Mutex<Inner>>` + Wakers; crate 34/44/2/12 | RFC 9113 stream FSM, flow-control windows | RFC 9113 | 31 `bug`; 4 RustSec DoS | No |
| rust-yamux | 250 / 28.7M | 1,281 | 0/4/0/12, 20 Mutex lines | receive window never exceeded | yamux spec (Hashicorp) | #233 split-stream deadlock | No |
| russh | 1886 / 7.56M | 20,533 | **217/490**/1/0 | transport FSM, strict-kex seq numbers | RFC 4253 | 9 `bug`; RUSTSEC-2026-0154 | No |
| hickory-dns | 5431 / 85.1M | resolver 12,401 | 119/178/6/43 | query/response matching; DNSSEC chain | RFC 1035/4033-5 | RUSTSEC-2025-0006, 2026-0118 | No |
| zenoh | 3225 / 3.18M | transport 15,431 | 226/299/4/69 | reliable in-order channel | none formal | n/a | No |
| holo (BGP/BFD/…) | 541 / not on crates.io | bgp 9,691; bfd 2,245 | bgp 5/26/0/6 (I/O only) | RFC FSM conformance (local) | RFC 4271/5880 | 6 `bug` | No / weak Optional |
| kcp, rusty_enet, dcsctp (Rust) | 218 / 0.10M; 23 / 25K; 34 / 4K | 1,190; 8,419; 5,474 | kcp 6/10/1/0; enet 158 unsafe; dcsctp ffi-only | ARQ / SCTP delivery | none / none / RFC 9260 | low | No / watch-list |

## Ranked top 3 for this slice
1. **rumqttc (MQTT client state machine): Recommended.**
   - Why: a sans-IO `handle_incoming_packet` / `handle_outgoing_packet` over a 361/521-LOC core with zero async, unsafe or atomics. Numbered normative statements serve as B-row anchors. Real influence (8.6M downloads, 207 dependent crates). Four open 2026 state-machine bugs, plus two violations this survey witnessed with unit tests (`rumqttc_probe_tests.rs`).
   - **Biggest risk:** the upstream maintainer is inactive (last commit 2026-05-01; an active fork `rumqttc-next` exists), and the core is small enough that the study may look easy. The fix: take v4 and v5 together, and add reconnect/session persistence to the spec.
2. **sctp-proto (SCTP association): Recommended.**
   - Why: the smoltcp analogue of this slice. sans-IO with `forbid(unsafe_code)`, 4.8K LOC (raft-rs scale), per-chunk handlers matching RFC 9260. It has a crisp reliable-delivery invariant, an existing Promela model (USENIX Sec'24), and a 2026 stream of real correctness bugs in its lineage (SACK, FORWARD-TSN, stream reset).
   - **Biggest risk:** influence and continuity (11 stars; str0m #977 is considering a move to dcsctp). Second risk: PR-SCTP and stream reset complicate the delivery invariant.
3. **gotatun / boringtun (WireGuard data plane): Optional, the best of the rest.**
   - Why: ideal shape (`&mut self` sans-IO, 0 async or unsafe, atomics vestigial) and enormous deployment (Cloudflare WARP, Mullvad Android, Firezone). A long-open real bug: boringtun #64, the missing REJECT_AFTER_MESSAGES check, confirmed by grep and fixed only in the gotatun fork.
   - **Biggest risk:** the provable part (anti-replay window, key lifetimes, timestamp monotonicity) is thin next to WireGuard's cryptographic guarantees, and reviewers may discount it.

Runner-up: **quinn-proto streams**. It is the highest-influence target (335M downloads) and has the right shape. Its blocker is that stream frames are dispatched from a 3.2K-line `Connection` monolith, so a sound cut costs about 7-8K ported LOC.

## Could not determine
- Production users of s2n-quic and statime. Whether quiche really runs in Android DoH3 and curl (widely reported, not re-verified). Whether NordVPN's libtelio uses NepTUN.
- Whether ntpd-rs has had a security audit.
- Full title and year of the journal version of Aziz's MQTT model.
- Exactly which bugs McMillan & Zuck's Ivy tester found in which implementation. I only confirmed that Crochet et al. (EPIQ'21) tested quinn and quiche.
- The GitHub search API rate-limited part of the run. Counts marked `label:bug` depend on each repo's labelling discipline (rustls, snow and quiche barely use the label). They are a weak signal compared with the named issues and RustSec advisories.
- The two rumqttc violations were witnessed at the `MqttState` API level, not end-to-end against a broker. Whether a real broker loses a message in probe 1 depends on the broker's QoS 2 method.
- The webrtc-rs `rtc` monorepo (sans-IO `rtc-sctp`) was not measured, because it is a submodule and empty in the shallow clone.

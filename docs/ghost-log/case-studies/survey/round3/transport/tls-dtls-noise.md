# Handshake protocols: rustls (TLS), algesten/dimpl (DTLS 1.2/1.3), mcginty/snow (Noise)

Surveyed 2026-09-29. Clones: `repos/rustls`, `repos/dimpl`, `repos/snow`.

All three are sans-IO and synchronous. What they share: the handshake state machine is a trace property (accept only the messages the RFC allows in each state), while their headline guarantees (secrecy, authentication) are cryptographic and out of scope for the method.

## rustls
- **Identity.** 7644 stars, pushed 2026-09-24. crates.io 952,950,966 total / 213,060,150 recent, 4,563 reverse deps. It is the dominant Rust TLS stack, and Let's Encrypt is replacing OpenSSL with it (Prossimo).
- **Core.** Handshake state machines without inline tests:

  | Part | LOC |
  |---|---|
  | `client/{hs,tls12,tls13}.rs` | 3,419 |
  | `server/{hs,tls12,tls13}.rs` | 3,137 |
  | `common_state.rs` | 286 |
  | `conn/*` | 2,113 |
  | **total** | **~9K** |

  The whole `rustls/src` is 30,659 LOC.
- **Shape** of client + server + common_state + conn: async 0, unsafe 0 (`lib.rs:305` `#![forbid(unsafe_code)]`; the single grep hit is a comment), atomic 3 lines, Mutex 14 lines (session caches), **dyn 256 lines**. States are structs implementing `State<Data>` (32 `impl State<` blocks), moved as `Box<dyn State<…>>`, and crypto goes through `dyn` provider traits.
- **Safety property.** The RFC 8446 Appendix A handshake FSM: each state accepts only the allowed message types at the allowed encryption level, and a key change aligns with record boundaries (§5.1).
- **Bug signal.** **RUSTSEC-2026-0285 (2026-09-14): "TLS 1.3 handshake messages incorrectly accepted across encryption level boundaries"**, affecting 0.23.13 to 0.23.44. This is exactly this kind of trace-safety bug (the same bug as Go CVE-2025-61730). Also RUSTSEC-2024-0336 (complete_io infinite loop) and 2024-0399 (panic in `Acceptor::accept`). There are 959 issues in total and no `bug` label in use.
- **Spec and prior work.**
  - RFC 8446.
  - Tamarin TLS 1.3 model (Cremers et al., CCS 2017).
  - miTLS / Project Everest (F\*), a verified TLS implementation, not this one.
  - rustls runs BoGo (BoringSSL's conformance tests) in CI (`bogo/`).
- **Effort and blocker.** A large port (~9K LOC). The blocker is trait-object state (`Box<dyn State>`), which Verus supports poorly: it needs an enum rewrite, which is no longer a near-verbatim port. Crypto-provider `dyn` would need trusting.
- **Verdict: Optional (high value, high cost).** The influence and a 2026 state-machine advisory make it attractive. The size and the `dyn`-state architecture make it a multi-month effort with a non-verbatim port.

## dimpl (DTLS 1.2/1.3, sans-IO; used by str0m)
- **Identity.** algesten/dimpl: 19 stars, created 2025-01, pushed 2026-09-18. crates.io 1,332,106 total / 1,072,129 recent, 11 reverse deps. Almost all of this comes through str0m. The crate description is "DTLS 1.2/1.3 implementation (Sans-IO, Sync)".
- **Core.**
  - API: `Dtls::handle_packet`, `poll_output`, `handle_timeout` (`lib.rs:671,795,806`), with explicit `enum State` handshake FSMs (`dtls12/client.rs:290`, 17 states).
  - DTLS 1.2: client + server + engine + context + incoming is 3,715 non-test LOC. DTLS 1.3: 4,595. The whole crate is 23,896.
  - Anti-replay `ReplayWindow` (`window.rs`) is 39 LOC.
  - Shape: async 0, await 0, unsafe 0 (`#![forbid(unsafe_code)]`, `lib.rs:214`; the one grep hit is a comment), Mutex 0. There are **35 atomic lines**: `AtomicBool` "handled" flags with `Relaxed`, used for interior mutability on `&` references in single-threaded code (`dtls12/incoming.rs:242-290`). A `Cell<bool>` would replace them. Earlier `.await` hits were false positives from `State::Await*` names.
- **Safety properties.** Record anti-replay (RFC 6347 §4.1.2.6 / RFC 9147 §4.5.1: a sequence number is accepted at most once per epoch within the window), epoch discipline, and handshake-message acceptance per state including retransmission and flight handling.
- **Bug signal.** 32 issues, 1 labelled bug. The project is young, so the signal is thin.
- **Verdict: Optional.** Excellent shape (explicit enum FSM, sans-IO, forbid-unsafe) and crisp record-layer anti-replay plus flight properties. But the project is young (19 stars) and its influence is entirely borrowed from str0m.

## snow (Noise Protocol Framework)
- **Identity.** mcginty/snow: 1099 stars, pushed 2026-07-06. crates.io 27,599,816 / 4,051,971, 111 reverse deps (e.g. libp2p-noise).
- **Core.**
  - `handshakestate` + `cipherstate` + `symmetricstate` + `transportstate` + `stateless_transportstate` + `params/patterns` = 1,468 non-test LOC. The whole crate is 3,539.
  - Shape: async 0, unsafe 0, atomic 0, Mutex 0, dyn 43 (crypto resolver traits).
- **Safety properties.**
  - Handshake: messages are written and read strictly in pattern order, alternating by role.
  - Transport: **nonces never reused and advanced only on successful decryption**.
- **Bug signal.** **RUSTSEC-2024-0011 "Unauthenticated Nonce Increment in snow"**: `TransportState` bumped the nonce on a failed decrypt, letting an injector desync the channel. This is exactly a trace-safety bug, patched in 0.9.5.
- **Spec.** Noise spec rev 34. Noise Explorer (ProVerif models of all patterns). Noise\* (F\*, S&P 2022) produces verified Noise implementations.
- **Verdict: Optional (small, crisp, low novelty).** Very clean fit and a real past bug. But the protocol logic is a pattern interpreter of about 1.5K LOC. Its distributed content is two parties executing a fixed script, so the composition theorem adds little. Good as a small warm-up or a component of a libp2p study.

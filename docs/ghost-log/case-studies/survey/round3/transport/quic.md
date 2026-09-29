# QUIC: quinn-rs/quinn (`quinn-proto`), cloudflare/quiche, mozilla/neqo, aws/s2n-quic

Surveyed 2026-09-29. All four are sans-IO state machines at the transport layer. The question is which sub-layer is a tractable target.

## Identity
| Impl | Stars / last push | crates.io total / recent | Reverse deps | Production users (source) |
|---|---|---|---|---|
| quinn (`quinn-proto`) | 5273 / 2026-09-28 | 334,776,593 / 115,444,915 | 93 | The default Rust QUIC stack: reqwest HTTP/3, hickory, iroh, and more (download count). |
| quiche | 12715 / 2026-09-29 | 2,695,809 / 504,059 | 32 | Cloudflare edge HTTP/3; Android DoH3 and curl's HTTP/3 backend (widely reported, not re-verified here). |
| neqo | 2243 / 2026-09-29 | not on crates.io | n/a | Firefox HTTP/3. Verified: `mozilla-firefox/firefox/third_party/rust/` contains `neqo-transport` etc. |
| s2n-quic | 1371 / 2026-09-28 | `s2n-quic` 747,994 / 199,792 | 28 | AWS (not verified here). |

## Code shape (commands: `out/transport/shape.sh <dir>`, `nt` = cloc without the inline test module)
| Impl | Whole transport crate | async / await / unsafe / atomic lines | Candidate sub-layer (non-test LOC) |
|---|---|---|---|
| quinn-proto `src` | 19,529 LOC | 0 / 0 / 5 / 0 | Streams: assembler 284 + streams/recv 298 + streams/send 201 + send_buffer 125 + streams/state 777 + streams/mod 349 = **2,034**. `connection/mod.rs` 3,204; `spaces.rs` 601; `cid_queue` 82; `cid_state` 147. |
| quiche `quiche/src` | 41,538 | 0 / 0 / 206 / 4 | stream/mod 616 + recv_buf 238 + send_buf 333 + flowcontrol 61 = **1,248**. `lib.rs` 4,930 non-test (the monolithic `Connection`). |
| neqo-transport `src` | 29,992 | 0 / 0 / **0** / 0 | recv_stream 1,062 + send_stream 1,780 + fc 537 = **3,379**. `connection/mod.rs` 3,188; `recovery/mod.rs` 1,717; `tracking.rs` 436. |
| s2n-quic-transport `src` | 26,111 | 0 / 1 / 26 / 21 | `stream/` 5,241, plus s2n-quic-core `buffer/`+`stream/` 3,380 (reassembler). |

Notes on the shape numbers:
- **quinn's 5 `unsafe`** are all `VarInt::from_u64_unchecked` (`lib.rs:281`, `send_buffer.rs:103,122`, `connection/mod.rs:3429`, the definition `varint.rs:44`). They are trivially replaceable.
- quinn has `Mutex` only in `token_memory_cache.rs`, `bloom_token_log.rs` and `qlog.rs`, none in the stream path.
- **quiche's stream `unsafe`** is intrusive RB-tree cursors for the priority queues (`stream/mod.rs:411,440,463`, `RBTreeAtomicLink`). They serve scheduling only and could be abstracted. Its other `unsafe` is FFI and BoringSSL (`ffi.rs` 88, `tls/mod.rs` 65).
- **s2n-quic's `unsafe`** is concentrated in the reassembler (`buffer/reassembler/slot.rs` 11, `reassembler.rs` 7, `deque.rs` 7).
- Handler shape:
  - quinn: `Connection::handle_event(ConnectionEvent)`, `handle_timeout(now)`, `poll_transmit(now, …)`, `poll()` (`connection/mod.rs:1150,1222,466,402`).
  - neqo: `process_input(d, now)` / `process_output(now)` (`connection/mod.rs:1138,1239`).
  - quiche: `conn.recv(buf, info)` / `conn.send(out)`.

## Crisp safety properties (RFC 9000 / 9002)
1. **Stream data integrity:** bytes delivered to the application on stream *s* are exactly a prefix of what the peer wrote on *s*, in order, each once. The final size never changes once known (RFC 9000 §2.2, §4.5).
2. **Flow control:** a sender never sends stream data beyond the peer's advertised MAX_STREAM_DATA or MAX_DATA (§4.1). A receiver treats a violation as FLOW_CONTROL_ERROR.
3. **Stream state machines:** RFC 9000 §3, Figures 2-3 (Ready/Send/DataSent/DataRecvd/ResetSent…). Frames are only sent or accepted in allowed states.
4. **Packet numbers:** never reused within a packet-number space (§12.3). A packet declared acknowledged was actually sent, and ACK ranges only cover sent packets (§13.1).

(1) and (2) are the smoltcp-TCP-style properties and fit the ghost-log method well.

## Spec and prior formal work
- RFC 9000/9001/9002.
- **Ivy formal specification:** McMillan & Zuck, "Formal specification and testing of QUIC", SIGCOMM 2019; github.com/microsoft/ivy/tree/master/doc/examples/quic. It is a compositional, spec-based tester and found bugs in several implementations.
- Crochet, Rousseaux, Sambon, Piraux, Legay, "Verifying QUIC implementations using Ivy", EPIQ 2021 (arXiv 2503.01374). Tested **quinn and quiche** among 7 implementations and noted quinn sends some errors at the wrong encryption level (pdftotext of the paper, lines 838-845).
- F\*-verified QUIC record layer: Delignat-Lavaud et al., S&P 2021 (not these implementations).
- s2n-quic uses **Duvet**, which annotates code with RFC text: 1,178 `//= https://www.rfc-editor.org` citations (`grep -rc`). It also has 40 `#[cfg_attr(kani, kani::proof…)]` harnesses in 24 files, plus bolero fuzzing.

## Bug signal
- quinn: `label:bug` 55 (9 open) of 812 issues. Examples:
  - #2809 "TooManyChunks can be triggered by contiguous stream data with no actual gaps" (2026-08)
  - #2650 "Raise a transport error on out-of-bounds STOP_SENDING and MAX_STREAM_DATA" (open)
  - #2309 "Underflow in InFlight::remove"
  - #1861 "ReadExactError::FinishedEarly byte count is sometimes incorrect"
  - RustSec: RUSTSEC-2023-0063, 2024-0373, 2026-0037 (panic on invalid transport params), **2026-0185** (unbounded out-of-order reassembly memory).
- neqo: `label:bug` 23 of 852. Example: #3208 "transport/fc.rs: Hit MOZ_CRASH(attempt to subtract with overflow)" (2025-12, flow control).
- s2n-quic: 19 of 708. Example: #3053 "Stateless Reset token isn't marked as lost until after handshake completion".
- quiche: 2 labelled (the label is barely used).

## Effort and blocker
- **Blocker, common to all four:** the stream layer is not a separately-driven handler. STREAM, MAX_STREAM_DATA and RESET_STREAM frames arrive inside packets processed by a 3-5K-line `Connection`. That code also runs crypto levels, loss detection, paths and CIDs. Retransmission of lost stream data is driven from packet-level loss detection (quinn `spaces.rs` `Retransmits`; neqo `recovery/`).
- To get a sound per-node certificate, either:
  - port `Connection` too (about 7-8K LOC for quinn, more than raft-rs), or
  - argue a frame-level cut in which `Connection` is host. That is weaker, because the host is the implementation itself.
- 0-RTT rejection resetting stream state adds a spec corner.
- Estimate: 3-5 months for quinn streams + flow control with the Connection frame-routing ported.

## Verdict
- **quinn-proto: Optional (high influence, costly cut).** It is the most influential target in this slice (335M downloads) with the right sans-IO shape and near-zero unsafe. The stream plus flow-control core (~2K LOC) has smoltcp-grade properties. The obstacle is the 3.2K-line `Connection` monolith between the frames and the stream code.
- **neqo: Optional.** Cleanest code (0 unsafe) and Firefox deployment, but a bigger stream core (3.4K) and not published on crates.io.
- **quiche: No (for now).** Smallest stream core, but intrusive-collection `unsafe` sits in the stream module and `lib.rs` is a 4.9K-LOC monolith.
- **s2n-quic: No as a port target**, because of its size, reassembler `unsafe`, and generic/provider-heavy code. Its Duvet citations are a model for B-row anchoring.

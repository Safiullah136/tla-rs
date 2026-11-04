# Round 8, network slice: production network-protocol cores (2026-11-03)

**Scope.** Rust network-protocol cores in production that could become one of the four remaining case studies,
under the criteria of 2026-11-03:
- impact first;
- a core of a few thousand lines;
- lock-based concurrency now allowed;
- a crisp safety property with a spec source and a proof we can write in one to two weeks;
- a bug story;
- no prior code-level proof;
- a performance route.

This round also runs phase 0 for two candidates the user already accepted, quinn-proto streams and flow control (§3)
and rumqttc (§4). Blockchain systems are out.

**Read first, not redone.** `../../selection.md` §1–§2 and §4.8–§4.9, `../round7/network.md` and its leads L1–L15.
Facts from round 7 are cited as such. They were refreshed at HEAD where this round depends on them; §6 gives the
current status of the round-7 leads.

**Method.**
- **Clones.** Shallow blobless clones, sparse where the repository is large, in the session scratchpad; all were
  deleted after measuring. Fuchsia was read through gitiles archives of single directories.
- **Code lines.** Inline `#[cfg(test)] mod` blocks were stripped first, then `cloc` code lines were counted, excluding
  `tests/`, `*test*.rs`, benches and examples.
  - The stripper is `../../selection-evidence/strip_test_modules.py`, with one change to its regex: it also accepts
    attribute lines between `#[cfg(test)]` and `mod`. Without that change it misses neqo's
    `#[cfg(test)] #[cfg_attr(..)] mod tests`.
  - Counts are code lines only; comments and blanks are excluded.
  - Sizes taken from line ranges inside a larger file are marked "approx.".
- **Shape.** grep counts in the core for `unsafe`, `async fn`/`.await`, `Mutex`/`RwLock`, `Atomic`, `Arc`,
  `Rc`/`RefCell`. Comment hits were checked by hand where they mattered.
- **Impact.**
  - GitHub stars and `pushed_at` come from `gh api`.
  - crates.io all-time and recent (90-day) downloads were taken on 2026-11-03. As in selection.md §2, downloads
    include CI and are not users.
  - Production users are named only with a link: a lockfile, a manifest, or the vendor's own page.
- **Bugs.** Security advisories from `gh api .../security-advisories`, fix commits from `gh api .../commits?path=`,
  plus issues and PRs.
  - An issue or PR is a **lead**.
  - It is evidence only with a legal input, a known affected version, and a location inside the verified scope.
  - "Read" means read in the code, not run. Nothing was run in this round.
- **Prior work.** We write "no public code-level proof found", never "none exists".
- **Sub-reports.** Four sub-reports ran in parallel on the same method:
  - **Q:** quiche, neqo, s2n-quic, tquic, noq.
  - **T:** netstack3, Firecracker dumbo and vsock.
  - **W:** WireGuard implementations.
  - **M:** tungstenite, yamux, russh, zenoh.
  
  Their figures are labelled with the letter where only they measured something.

**Pinned commits.**

| System | Commit (date) | | System | Commit (date) |
|---|---|---|---|---|
| quinn | `aea1e538` (2026-11-03) | | rumqtt | `e886a788` (2026-05-01, = HEAD) |
| h2 | `e64c1662` (2026-10-09) | | rustls `rel-0.23` | `9cff01a6` (2026-10-26) |
| tungstenite-rs | `2f20dc53` (2026-10-24) (M) | | mullvad/gotatun | `056de460` (2026-11-02) (W) |
| cloudflare/boringtun | `6dcc889a` (2026-06-15) (W) | | firecracker | `e3931a50` (2026-11-03) (T) |
| rust-vmm/vhost-device | `79bccc0e` (T) | | cloud-hypervisor | `2850567a` (T) |
| fuchsia (netstack3) | `fb272c1c` (2026-11-03) (T) | | quiche | `d7387df4` (2026-11-03) (Q) |
| neqo | `7279e4b6` (2026-11-03) (Q) | | s2n-quic | `a01e5724` (2026-10-30) (Q) |
| tquic | `938e90ad` (2026-10-08) (Q) | | noq | `70fdbfa2` (2026-10-28) (Q) |
| yamux | `6610cff7` (2026-09-21) (M) | | russh / zenoh | `06812736` / `9c47e3d8` (M) |
| sctp-proto | `da1ac299` (2026-11-01) | | NepTUN / sanstun | `3a31f89e` / `35cb1932` (W) |

## 0. Ranked table

**Ordering.** Impact first, then whether the case fits three weeks.

**Accepted candidates.** quinn-proto (§3: **go**) and rumqttc (§4: **conditional go**) are already accepted and are
not repeated in the table.

| # | System and core | Impact | Core size (code lines) | Shape | Safety property | Spec, proof cost, reuse | Bug evidence | Perf route | 3 weeks | Main risks |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | **h2** (hyper's HTTP/2): `src/proto/streams` | 1,556★; 941.9M / **213.6M** recent; under hyper, reqwest, tonic, [pingora](https://github.com/cloudflare/pingora/blob/HEAD/pingora-core/Cargo.toml), [linkerd2-proxy](https://github.com/linkerd/linkerd2-proxy/blob/HEAD/Cargo.lock), [Deno](https://github.com/denoland/deno/blob/HEAD/Cargo.lock) | 5,018 | one coarse `Arc<Mutex<Inner>>` monitor (plus the `SendBuffer` lock); no `unsafe`, atomics or `async`; `poll_*`/`Waker` signatures (62 hits) | RFC 9113 §5.1 stream states; §6.9 window conservation (`available + in_flight == target`); END_STREAM never lost | RFC 9113; we write it. **Moderate.** Flow-control half shared with QUIC (§2) | about 20 fixes in 2026, and still landing in October: [#977](https://github.com/hyperium/h2/pull/977) END_STREAM lost on GOAWAY/EOF (10-09), [#968](https://github.com/hyperium/h2/pull/968) reserved streams not counted, #930/#894/#895/#893 capacity leaks, #922, #899, #875. Release-mode `assert!(…"negative Window")` (`flow_control.rs:211`) | `[patch.crates-io] h2` under hyper; h2spec; hyper's benches | **stretch** | 5.0K lines; slab `Store` with `Ptr` deref handles and key-linked queues; the two lock sections of `poll_complete` (#918) |
| 2 | **rustls TLS 1.3 client handshake** (`rel-0.23`) | 7,734★; 1,077M / **264.7M** recent; [linkerd2-proxy](https://github.com/linkerd/linkerd2-proxy/blob/HEAD/Cargo.lock) (0.23.43), [Deno](https://github.com/denoland/deno/blob/HEAD/Cargo.lock) (0.23.46) | 4,702 (client `tls13` 1,490, `hs` 949, `common_state` 805, key schedule 811, deframer 462, transcript 124, `check` 61); about 3.9K with the key schedule trusted | sans-IO; `#![forbid(unsafe_code)]`; handshake states are `Box<dyn State>` | message accepted only in the right state and epoch (RFC 8446 App. A, §5.1); negotiated ⊆ offered; app data only after authenticating the intended name (ECH); no record past the AEAD limit | RFC 8446/9846. Protocol models (Tamarin, ProVerif, miTLS) are sources only. **Moderate** with crypto as an oracle | [RUSTSEC-2026-0285](https://github.com/rustls/rustls/security/advisories/GHSA-2mjx-qc3c-rqvc); four GHSAs on 2026-10-14, among them [GHSA-vp88](https://github.com/rustls/rustls/security/advisories/GHSA-vp88-798v-h67f) (= round-7 L2) and GHSA-w44r (unauthenticated ServerHello poisons the KX hint); after 0.23.46, [`9cff01a6`](https://github.com/rustls/rustls/commit/9cff01a6) EndOfEarlyData alignment (round-7 L3's family) and `74343e70` key update at the AEAD limit | BoGo in CI; `[patch]` under tokio-rustls (Deno, linkerd) | **stretch** | `dyn State` → enum (T ledger); crypto abstraction; **swept by others within weeks** (§6) |
| 3 | **tungstenite** WebSocket core (M) | 2,401★; 381.1M / **117.7M** recent (tokio-tungstenite 341.9M / 106.2M); axum `ws`, warp, poem, rocket_ws, serenity, bollard, livekit (crates.io reverse deps) | 2,061 (`protocol/`, frame, message, mask, utf8, buffer) | sequential `&mut self` `WebSocketContext` over `Read + Write`, `WouldBlock` retry; no `async`, locks, atomics or `Arc`; 5 `unsafe` lines in `mask.rs`/UTF-8 (open PR #576 removes them) | RFC 6455 §5: fragments in order, no data frame interleaved; control frames ≤125 bytes and unfragmented; nothing after Close; Close answered once; client frames masked, server frames not; size limits | RFC 6455. **Cheap–moderate.** fastwebsockets would be a second (async) implementation | `b9b9d753` (2024-12) and `16ca0fc8` (2026-05, #545): size limits bypassed. Five open core PRs (Sep–Oct 2026, with reproducers): [#563](https://github.com/snapview/tungstenite-rs/pull/563) Close reply not flushed, #564 control frames >125 bytes sent, #566 forbidden close codes sent, #567, #572 | `[patch.crates-io]` makes axum and tokio-tungstenite use the port unchanged; Autobahn; fastwebsockets' load test | **yes** | the obvious violations are already reported (labelled "known"); `Bytes` and generic streams in Verus |
| 4 | **WireGuard session/handshake state: GotaTun** (Mullvad), with upstream boringtun as a second refinement (W) | GotaTun 1,397★, 418K / 295K recent; [shipped in the Mullvad app](https://mullvad.net/en/blog/announcing-gotatun-the-future-of-wireguard-at-mullvad-vpn) (`gotatun = "0.10.2"`). boringtun 7,247★, 1.86M / 1.33M recent; Cloudflare WARP (2019 blog; current use not re-verified) | `noise/` 1,798 (GotaTun) / 1,696 (boringtun) | `Tunn` is sequential `&mut self`; a vestigial `AtomicU64` send counter and `parking_lot::Mutex` replay window (one line each to remove); GotaTun adds an `Arc<Mutex>` index table and reads the clock and RNG internally | counter never accepted twice (§5.4.6); send counter monotone and below Reject-After-Messages; TAI64N strictly increasing per peer; key confirmation before the responder sends; no use after Reject-After-Time | WireGuard whitepaper (+ RFC 6479 window). **Cheap–moderate**; timer/keepalive rules **hard** (left out) | GotaTun [GHSA-m2rr](https://github.com/mullvad/gotatun/security/advisories/GHSA-m2rr-7rr7-vmp7) (2026-10-15, rate-limiter map, DoS). Upstream [#478](https://github.com/cloudflare/boringtun/pull/478) Reject-After-Messages not enforced (GotaTun `e4360e78`); open [#495](https://github.com/cloudflare/boringtun/issues/495) "one-way deaf" (lead: the timer all forks changed); fork fixes `b0751317` (responder started handshakes: two sessions), `935d9ec7` | GotaTun `benches/throughput_benches`; iperf3 through a TUN device (root; AWS) | **yes** (GotaTun) | **OwlC (USENIX Sec 2025) verified WireGuard routines in Verus**: we must stay on the stateful part it left out (§1.4); forks share one lineage (61% of lines) |
| 5 | **virtio-vsock connection state machine: Firecracker**, with rust-vmm `vhost-device-vsock` as an independent second refinement (T) | Firecracker 37.8K★ (Lambda and Fargate per its README); Kata Containers' [hybrid vsock](https://github.com/kata-containers/kata-containers/blob/34bcef8846c04615c8a4c028670e42c9a94c6f28/src/tools/agent-ctl/README.md) on Firecracker and cloud-hypervisor; vsock use inside Lambda **not verified** | `csm/` 522 + muxer 747 + packet 223. vhost-device: connection 299 + about 120 | one epoll thread; no locks or atomics in Firecracker's vsock; 6 `unsafe` in packet/muxer. vhost-device: `RwLock` and atomics only on the CID map; the connection is lock-free | never send past peer credit (bytes sent − peer `fwd_cnt` ≤ peer `buf_alloc`, §5.10.6.3); guest→host bytes in order, exactly once; shutdown and reset transitions per virtio 1.3 §5.10.6 | OASIS virtio 1.3 §5.10 (normative). **Cheap–moderate.** The two-endpoint stream template of our TCP spec carries over; the endpoint spec does not | vhost-device [`e0863e04`](https://github.com/rust-vmm/vhost-device/commit/e0863e0459fb3220522902aa0191c27a27b75d16) TX ring wrap **duplicated data** (2025-05); cloud-hypervisor [`01593ad1`](https://github.com/cloud-hypervisor/cloud-hypervisor/commit/01593ad18181854ef6a5a3d5d96916855983c608) half-close as full shutdown (2026-06); Firecracker [`65c2ec47`](https://github.com/firecracker-microvm/firecracker/commit/65c2ec472c5814883d7c13da8845ce22629f318f) `kill()` kept the TX buffer, event-loop spin (2026-08) | Firecracker `test_vsock.py` (iperf3-vsock); `/dev/kvm` exists on this machine | **yes** | small (the muxer must be in scope); "production" rests on Firecracker's reach; cloud-hypervisor's copy is a fork (66% identical lines), not a third implementation |
| 6 | **Fuchsia netstack3 TCP** (Google) (T) | default netstack since [fxrev 1128734](https://fuchsia-review.googlesource.com/c/fuchsia/+/1128734) (2024-12-05); Netstack2 deleted in [fxrev 1877127](https://fuchsia-review.googlesource.com/c/fuchsia/+/1877127) (2026-10-15); shipping on Nest Hub is **inferred, not verified** | minimal cut 4,465 (`state.rs` 2,833 + segment/seqnum + buffer traits); 6,110 with congestion, RTT, SACK; `on_segment` is one ~800-line function | `State::on_segment(seg, now)` / `poll_send(now)` are pure and sequential; locks only in `socket.rs`/demux; 1 `unsafe`; `AtomicU64` stats counters | **our RFC 9293 endpoint spec**: R1–R4 robustness and S1–S3 byte stream | **Reuse of our TCP spec** (all 15 actions; SACK, congestion and PAWS fall under the declared widenings). **Moderate**: the coupling is the work | [1640034](https://fuchsia-review.googlesource.com/c/fuchsia/+/1640034) SACK validation off by one at 2^31; [1249108](https://fuchsia-review.googlesource.com/c/fuchsia/+/1249108) panic on an ACK below SND.UNA; [1258625](https://fuchsia-review.googlesource.com/c/fuchsia/+/1258625) CUBIC overflow; about 100 TCP changes a year | weak: GN/Bazel, no Cargo manifests; an in-process two-stack benchmark needs our own manifests; end to end needs a Fuchsia build | **stretch** | size; const-generic typestate `Send<…, FIN_QUEUED>`, GATs, `replace_with`; churn |
| 7 | **quiche streams + flow control** (Cloudflare), as a **second refinement of the quinn spec** (Q) | 12,842★; 2.98M / 614K recent; [Cloudflare edge HTTP/3](https://blog.cloudflare.com/http3-the-past-present-and-future/), [Android DoH3](https://security.googleblog.com/2022/07/dns-over-http3-in-android.html), [curl](https://github.com/curl/curl/blob/master/docs/HTTP3.md) | 1,783 (`stream/`, `flowcontrol`, ranges) + about 1,200 approx. of arms inside the 9,807-line `Connection` | no `async`, locks or `Rc`; 4 `unsafe` (intrusive RBTree cursors in the priority scheduler); the FFI's 88 are outside | the same properties as quinn (§2, §3.3) | RFC 9000; **shared with quinn**: the extra cost is the coupling | October 2026 wave: `e4966ce` MAX_STREAMS credit returned while RESET_STREAM was in flight; `2f21a5b` reset after FIN never shown, flow-control check now before state change; `a237d40` FIN lost; `a64d972` (09-17) zero-length STREAM double-counted. Open #2675/#2676/#2800/#2814 | `apps/` server/client; tokio-quiche | **stretch** (as part of the QUIC case) | the slices must be extracted from `Connection` (not a verbatim port); reviewers will count it with quinn as one case (padding) |

**Not in the table but close.**
- **Firecracker dumbo TCP** (1,177 lines; reuses our TCP spec as a passive-open subset; cheap). MMDS has no named
  production user, and the case would repeat smoltcp's story. It is a possible add-on to row 5.
- **yamux** (2,527 lines; fits technically). Its named users are blockchain clients (§5).

## 1. Evidence notes for the top candidates

### 1.1 h2 (row 1)

- **Measured at `e64c1662`.**
  - `streams.rs` 1,379 (lock wrapper and dispatch), `recv.rs` 874, `prioritize.rs` 603, `send.rs` 473,
    `stream.rs` 391, `state.rs` 372, `store.rs` 344, `counts.rs` 236, `flow_control.rs` 171. Total 5,018.
  - The only `unsafe` hit is a comment. 75 `assert!`/`panic!`/`unreachable!` sites.
- **Why the shape now passes.** Every public entry point takes `Arc<Mutex<Inner>>` and runs to completion. This is
  the TiKV-style coarse monitor that the relaxed criterion 3 admits: each locked section is one action of a
  sequential state machine.
  - Caveat from round 7: `poll_complete` takes the lock twice (#918, 2026-08), so it is two actions.
  - `perf: remove need to lock for pending_refusal` (#969, 2026-10-05) moved more work out of the lock. Every such
    change must be re-checked against the one-monitor reading.
- **Bug flow since round 7** (2026-09-14 → 10-09):
  - `e8b92c92` [#977](https://github.com/hyperium/h2/pull/977): a full response's END_STREAM was lost when the
    connection got GOAWAY or EOF. #922 had fixed only the RST_STREAM path.
  - `a26b4274` #968: reserved push streams were not counted against concurrency.
  - `d96d3475` #967: differing duplicate content-lengths were accepted.
  - `96c15eb0` #965, `8e9655f8` #966.
  - Open: #878 (a debug assertion in `try_assign_capacity`) and #964 (a regression of the DATA budget).
- **Target theorem.**
  - Per-stream RFC 9113 §5.1 state.
  - Connection and stream windows conserved: capacity assigned + in flight + available equals the target, each byte
    released once.
  - A received END_STREAM is observable by the application whatever closes the connection.
  
  The release-mode `assert!(self.0 >= 0, "negative Window")` is either proved unreachable or yields a crash input
  (round-7 L7).
- **Prior work.** h2spec conformance in CI; not in OSS-Fuzz. No public code-level proof found.

### 1.2 rustls TLS 1.3 client handshake (row 2)

- **Measured on `rel-0.23` at `9cff01a6`,** the branch that ships. `main` (0.24-dev) is a moving API rework.
  - The closure in the table excludes `conn.rs` (848), `conn/unbuffered.rs` (411) and the server (1,975).
- **Bugs.**
  - Round 7's lead L2 (ECH rejection checked after `start_traffic()`) is now
    [GHSA-vp88-798v-h67f](https://github.com/rustls/rustls/security/advisories/GHSA-vp88-798v-h67f), published
    2026-10-14 and fixed in 0.23.46. It was reported by someone else.
  - Round 7's L3 predicted further alignment gaps at other key changes. `9cff01a6` (2026-10-26, after 0.23.46) adds
    the alignment check at the end of early data on the server.
  - `74343e70`/`2b82b814` (2026-10-13): a write spanning the AEAD confidentiality limit kept encrypting under
    exhausted keys. That is a clean safety property: no record past the limit.
- **Prior work.** No public code-level proof of the rustls handshake found. Related: SAW proofs of s2n-tls's
  handshake state machine (C), and an INFOCOM 2025 Cryptol/SAW comparison of OpenSSL's TLS 1.3 state machine with
  the RFC.
- **Verdict: stretch.** The bug class fits the method exactly: acceptance per state and epoch is a ghost-log
  property. But this code is under active outside review, and our two round-7 leads were both closed by others
  within a month. A proof here would mostly confirm known fixes unless it covers the unreleased paths.

### 1.3 tungstenite (row 3, sub-report M)

- **Shape.** The core is a small, sequential state machine: Active → ClosedByUs / ClosedByPeer →
  CloseAcknowledged → Terminated. It has an `incomplete` reassembly buffer and a one-slot `additional_send` for
  Pong/Close.
- **Async boundary.** tokio-tungstenite's `AllowStd` maps `poll` to `WouldBlock`, and its `AtomicWaker` proxies stay
  in the host.
- **Spec.** RFC 6455 §5 gives a crisp, local spec. The proof is cheap except for the UTF-8 streaming validator,
  which can be trusted as a library or proved separately.
- **Bug evidence.** Two fixed core bugs (size limits bypassed, 2024 and 2026). Five open PRs from one outside
  contributor (Sep–Oct 2026) each carry a reproducer for an RFC 6455 violation in the core. Under our counting rules
  they are known findings if the verifier flags them.
- **Leads from sub-report M, not checked.** `close()` buffers Close ahead of a pending Pong, so a Pong could follow
  Close. Raw `Message::Frame` lets callers interleave fragments, which is a caller-contract question.
- **Perf route.** The best of the slice: one `[patch.crates-io]` line puts the port under axum, warp and
  tokio-tungstenite unchanged. Autobahn checks conformance.
- **Prior work.** Autobahn and 3 cargo-fuzz targets. No public code-level proof found.

### 1.4 WireGuard: GotaTun and boringtun (row 4, sub-report W)

- **Implementations.**
  - GotaTun replaced wireguard-go in Mullvad's app on Android in 2025.10 and is the `gotatun = "0.10.2"` dependency
    of `mullvadvpn-app`. It was audited by Assured (2026-03-06).
  - NordVPN ships its own fork, NepTUN, through libtelio.
  - Firezone archived its fork (2026-10-20) for a new sans-IO rewrite, `firezone/sanstun`. sanstun is the best Verus
    fit, but its crate is two weeks old.
  - All forks descend from boringtun: about 60% of `noise/` lines match upstream, and `timers.rs` only 31–67%. They
    are one lineage with divergent timer and session code, **not independent implementations**.
- **Safety properties, crypto as an oracle.**
  - **Cheap:** receive window never accepts a counter twice; send counter monotone and below Reject-After-Messages;
    TAI64N strictly increasing per peer.
  - **Moderate:** responder sends only after key confirmation; only the initiator rekeys on time; receiver-index
    uniqueness; cookie and mac1 rules.
  - **Hard, left out:** the keepalive and jitter rules.
  - Reject-After-Time is enforced only when the host calls `update_timers`, so it is a host-contract property.
- **Overlap: OwlC** ([USENIX Security 2025](https://www.usenix.org/conference/usenixsecurity25/presentation/singh)).
  - It produced **Verus-verified Rust** WireGuard handshake and transport routines, linked into wireguard-rs and
    wireguard-go.
  - It leaves timers, rekeying and demultiplexing unverified, and says it does not verify that a message is received
    only once.
  - The case is publishable only as "the stateful protocol layer of shipping code, which OwlC left out", and the
    paper must cite OwlC prominently.
  - Other prior work is protocol-level: Tamarin (Donenfeld and Milner), CryptoVerif (Lipp, Blanchet, Bhargavan),
    Gobra-verified Go WireGuard (Arquint et al., S&P 2023). No public code-level proof of boringtun or its forks was
    found.
- **Bug story.**
  - Upstream boringtun has had no commits since June and unanswered issues: #495, #478, #494 (no padding), #502
    (small-order keys accepted), #496 (a forged cookie reply changes the endpoint).
  - The forks fixed several of these. Upstream is therefore the natural "pre-fix" refinement target, and GotaTun the
    "post-fix" one.
  - NepTUN still uses an `AtomicUsize` nonce counter on 32-bit targets, which upstream widened in #468. This is a lead,
    needing about 24M packets/s within 180 s.

### 1.5 virtio-vsock (row 5, sub-report T)

- **Why it is here.** It is a credit-flow-controlled byte stream with a normative spec (virtio 1.3 §5.10) and a
  small, single-threaded core, inside the most deployed Rust VMM.
- **Implementations.**
  - `vhost-device-vsock` is an independent implementation of the same spec: 11% of lines identical, but the same
    `peer_avail_credit` formula. That makes "one spec, two implementations" real here, unlike WireGuard.
  - cloud-hypervisor's copy is a fork of Firecracker's (66% identical).
- **Best evidence.** The vhost-device TX-ring wrap bug delivered duplicated bytes (2025-05), a direct violation of
  the exactly-once stream property. The other bugs are lifecycle bugs: half-close taken as full shutdown, a spin
  after `kill()`.
- **Scope.** It must include the muxer, where connection lifecycle and the connection table live; `csm/` alone is too
  thin.
- **Prior work.** Firecracker's Kani harnesses cover the virtio queue, iovec, rate limiter, ethernet PDU and arch, not
  vsock. No public code-level proof of vsock found.
- **Performance.** iperf3 over vsock in Firecracker's own performance tests. `/dev/kvm` is present here, so a local
  baseline is possible.

### 1.6 Fuchsia netstack3 TCP (row 6, sub-report T)

- **Spec reuse.** The strongest of any candidate: a second production TCP for our RFC 9293 endpoint spec, from
  Google, and a pure `on_segment`/`poll_send` API.
- **Against it.**
  - Size: 4.5–6.1K.
  - Port friction: const-generic typestates, GATs, about 59 closures.
  - The 800-line `on_segment`.
  - No Cargo build: the performance route has to be built by us.
  - The netstack2 deletion (2026-10-15) confirms production status. That netstack3 ships on Nest Hub firmware was
    not verified.
- **Prior work.** Unit tests, proptest, loom models of socket races, a whole-stack libFuzzer target and ANVL (TCP
  coverage unverified). No public code-level proof found.

### 1.7 quiche (row 7, sub-report Q)

quiche is listed only as an extension of the quinn case, not as a case of its own.
- It has the most recent bug activity of the four Rust QUIC stacks: eight stream-lifecycle fixes in October 2026.
- It has the strongest production list: Cloudflare edge, Android's DNS resolver, curl.
- Its stream code is clean apart from the priority scheduler's intrusive tree (trusted shim). But the frame arms and
  the connection counters live inside a 9,807-line `Connection`, so the port would extract about 1,200 lines.

## 2. A cross-protocol option: one credit-flow-control spec

QUIC (quinn, quiche), HTTP/2 (h2), yamux and virtio-vsock share one sub-protocol: a multiplexed byte stream with
credit-based flow control.

**Common properties.**
- **(a) Send side:** never send past the peer's credit, per stream and per connection.
- **(b) Receive side:** the sum of per-stream high-water marks (or final sizes) stays within the credit advertised.
- **(c) Credit returned once:** advertised credit ≤ initial window + bytes consumed or discarded, each byte credited
  once.
- **(d) Delivery:** bytes are delivered to the application in order, each at most once.

**The same bug class fixed in all of them in 2025–2026.**
- quinn `10ba6970` and `6c69f9f4` (double credit);
- quiche `a64d972` (double charge) and `e4966ce` (MAX_STREAMS credit returned early);
- s2n-quic `9df0c649`;
- h2's capacity leaks;
- vhost-device's duplicated bytes.

**One abstract spec of this layer**, refined by quinn (QUIC) and, for example, h2 or vsock, would show spec reuse
across protocols rather than across implementations of one protocol. That carries less padding risk than several QUIC
stacks.

**What it does not cover.** Each protocol's stream-lifecycle state machine (RFC 9000 §3, RFC 9113 §5.1, virtio
§5.10.6) needs its own spec on top. This is a design option, not a measured result.

## 3. Phase 0: quinn-proto streams and flow control (accepted candidate)

### 3.1 Code, size, shape (quinn `aea1e538`, 2026-11-03)

| File | Code lines | Role |
|---|---|---|
| `connection/streams/state.rs` | 779 | `StreamsState`: limits, connection credit, stream maps, frame handlers, frame writers |
| `connection/streams/mod.rs` | 349 | application handles `Streams<'a>`, `RecvStream<'a>`, `SendStream<'a>` |
| `connection/streams/recv.rs` | 301 | `Recv`: per-stream receive state, `Chunks<'a>` reader |
| `connection/streams/send.rs` | 201 | `Send`: per-stream send state |
| `connection/assembler.rs` | 284 | reassembly (rewritten 2026-08-30, #2803, then 11 refactors on 09-21) |
| `connection/send_buffer.rs` | 125 | unacked send data |
| **core total** | **2,039** | |
| `range_set/` | 414 | ranges (array and B-tree), needed by send/recv |
| `frame.rs` | 837 | codec: trusted, like smoltcp's wire layer |
| `connection/mod.rs` | 3,215 | `Connection`: the caller; out of scope except the dispatch arms |

**Shape of the core (2,039 lines).**
- 2 `unsafe` (`VarInt::from_u64_unchecked` in `send_buffer.rs:103,122`; trivially replaced by the checked
  constructor). Whole crate: 5 `unsafe` lines.
- No `async`, `Mutex`, atomics, `Arc`, `Rc`/`RefCell` or `Instant`.
- `Bytes` appears 34 times, in frames, assembler chunks and the send buffer. It needs the shim we already use for other
  cases, listed as a trusted library under §2.
- The crate's `Mutex`es are in `token_memory_cache.rs`, `bloom_token_log.rs` and the qlog sink; all are outside the
  core.

**Port friction.** Each item becomes a T-ledger change.
- The application handles hold `&'a mut StreamsState`.
- `Chunks<'a>` also holds `&'a mut Retransmits` and has a `Drop` impl that finalizes the read and issues flow-control
  credit (`recv.rs:387`). In the port, the read becomes `begin / next / finalize` functions on `StreamsState`, with
  the `Drop` behaviour made explicit.
- `FxHashMap` and the `BinaryHeap` pending queue need shims.
- `tracing` macros are dropped.

### 3.2 Entry points from `Connection`

The dispatch is one call per frame. This is the cleanest boundary among the QUIC stacks after neqo (sub-report Q).

- **Frames received** (`connection/mod.rs:2968–3058`):
  - STREAM → `received`;
  - MAX_DATA → `received_max_data`;
  - MAX_STREAM_DATA → `received_max_stream_data`;
  - MAX_STREAMS → `received_max_streams`;
  - RESET_STREAM → `received_reset`;
  - STOP_SENDING → `received_stop_sending`. Its recv-only and unopened checks sit in `Connection` itself (about 15
    lines). They move into the verified wrapper.
  - STREAM_DATA_BLOCKED and STREAMS_BLOCKED are validated in `Connection` and change no state.
- **Loss and acks:** `received_ack_of`, `reset_acked`, `retransmit`, `retransmit_all_for_0rtt`, `zero_rtt_rejected`.
- **Transmission:** `write_stream_frames`, `write_control_frames`.
- **Configuration:** `set_params`, `set_max_concurrent`, `set_receive_window`, `set_send_window`.
- **Application:** the handles of `streams/mod.rs` and `recv.rs`.
- **Contracts for the unverified caller:**
  - frames come from the trusted codec;
  - every ack or loss callback refers to a frame previously written;
  - written frames are either sent or reported lost.

### 3.3 RFC 9000 properties to state

- **P1. Stream limit (§4.6).** Peer-initiated streams opened ≤ the MAX_STREAMS we advertised, per direction. Any
  frame naming a peer stream above the limit closes the connection with STREAM_LIMIT_ERROR.
- **P2. Receive credit (§4.1).** For each stream, take the highest received offset, or its final size once known.
  The sum stays ≤ the MAX_DATA we advertised, and each stream stays ≤ its MAX_STREAM_DATA. Otherwise
  FLOW_CONTROL_ERROR.
- **P3. Credit returned once.** Advertised MAX_DATA ≤ initial window + bytes consumed (read, or discarded on
  stop/reset), each byte counted once.
- **P4. Send credit.** Bytes sent ≤ the peer's MAX_DATA and MAX_STREAM_DATA.
- **P5. Final size (§4.5).** It is fixed once known and ≥ every received offset, otherwise FINAL_SIZE_ERROR.
- **P6. Delivery.** Bytes handed to the application are the peer's bytes: in order in ordered mode, as
  non-overlapping ranges in unordered mode, each byte at most once.
- **P7. Stream states (§3.1–3.2).** No STREAM frame after our RESET_STREAM; RESET_STREAM retransmitted until acked.
- **Panic freedom** of the assembler. A bound on buffered chunks relative to accounted data counts only if the spec
  carries it (DoS otherwise).

**Proof cost: moderate.** Sums over a map of streams within one connection; no distributed reasoning. The two-endpoint
byte-stream theorem can follow our TCP `stream.rs` template if wanted.

### 3.4 Advisories and fixes against the scope

| Item | In scope? | Property | Status |
|---|---|---|---|
| [GHSA-53rm-773f-4q8c](https://github.com/quinn-rs/quinn/security/advisories/GHSA-53rm-773f-4q8c): one MAX_STREAM_DATA frame opens 2^40+1 streams (0.11.0–0.11.18) | **yes** (`received_max_stream_data`) | P1 | fixed `3eb7465d` (2026-09-30); replay 0.11.18 vs 0.11.19 |
| [#2650](https://github.com/quinn-rs/quinn/issues/2650) (open, 2026-05-20): STOP_SENDING / MAX_STREAM_DATA above the limit must raise an error | **yes** | P1 | the **STOP_SENDING half is still open at HEAD**: `insert_remote` returns early when `id.index() >= max_remote`, with the comment "STOP_SENDING does not [enforce this]" (`state.rs` ~950). It is ignored, not rejected. A proof of P1 cannot close on HEAD: a known conformance departure, no DoS |
| [GHSA-465w-v9q3-7j98](https://github.com/quinn-rs/quinn/security/advisories/GHSA-465w-v9q3-7j98): five small STREAM frames panic in unordered reads (> 0.7.0) | **yes** (assembler) | panic freedom, P6 | patched in 0.11.18 |
| [GHSA-4w2j-m93h-cj5j](https://github.com/quinn-rs/quinn/security/advisories/GHSA-4w2j-m93h-cj5j) (2026-06-22) and its bypass [GHSA-qfwj-vfxf-92j2](https://github.com/quinn-rs/quinn/security/advisories/GHSA-qfwj-vfxf-92j2) (2026-08-17): reassembly memory | **yes** (assembler) | only as a stated bound | fixed `fed0321a`, `4b88c940`; DoS |
| `10ba6970` (2026-09-09): STOP_SENDING then RESET_STREAM credited unread bytes twice | **yes** | P3 | fixed |
| [`6c69f9f4`](https://github.com/quinn-rs/quinn/commit/6c69f9f4) (**2026-10-26**): RESET_STREAM then `stop()` credited them again — "the local connection window grew past what the peer had actually sent" | **yes** | P3 | fixed on main only. **The latest release, 0.11.19, has it:** at tag `quinn-proto-0.11.19`, `Recv::stop` (`recv.rs:89–103`) credits `end − bytes_read` in every state, including after a reset (checked) |
| [#2885](https://github.com/quinn-rs/quinn/issues/2885): ordered then unordered reads returned a stale duplicate; `RecvState::stop` underflowed | **yes** | P6 | fixed `38b9f52f` (2026-10-08) |
| `83701a58` (10-12) receive state preserved on illegal ordered reads; `b11945cb` (09-08) send window released on 0-RTT rejection; `bf606080`/`2a3ba2dd` (09-10) send buffer budgets | yes | P3/P4, P7 | fixed |
| GHSA-wppq (Retry token), GHSA-3g6h (ACK_FREQUENCY), GHSA-ppcp (datagrams), GHSA-2hv7 (DATAGRAM), GHSA-hmxj (retire_cids), GHSA-6xvm (transport parameters), GHSA-6pp4 (quinn-udp) | no | — | outside the stream core |

**Summary.** Of quinn's 13 advisories (11 in 2026), **four fall inside the scope**:
- GHSA-53rm;
- GHSA-465w;
- GHSA-4w2j and GHSA-qfwj, which are DoS.

**The P3 class recurred:** two double-credit fixes in seven weeks, in opposite orders. noq fixed the same class
independently (`13b93f70`, 2026-10-19, sub-report Q).

### 3.5 Impact, prior work, performance

- **Impact.** 5,330★. quinn-proto has 404.9M downloads, **146.6M recent**; quinn 395.2M / 143.1M. Production
  lockfiles carrying quinn-proto 0.11.19:
  - [Mullvad VPN app](https://github.com/mullvad/mullvadvpn-app/blob/HEAD/Cargo.lock), through
    `mullvad-masque-proxy` → `h3-quinn`;
  - [Deno](https://github.com/denoland/deno/blob/HEAD/Cargo.lock), through `deno_net` and `deno_tunnel`;
  - Lighthouse, through libp2p-quic (blockchain; not counted).
  
  Zed's lockfile has 0.11.18, through reqwest. hickory DoQ/DoH3 also uses it.
- **Prior work.** All of it is testing, not proof. No public code-level proof found.
  - Ivy/NCT testing ([Crochet et al., EPIQ 2021, arXiv 2503.01374](https://arxiv.org/html/2503.01374v1)) tested
    quinn as both client and server against draft-29. It reported wrong encryption levels for errors and low
    success on some error tests.
  - QUICtester ([arXiv 2505.12690](https://arxiv.org/abs/2505.12690)) learns models of quinn, but says it cannot see
    open-stream state (sub-report Q).
  - In-repo fuzz targets: `streams`, `streamid`, `packet`, `params`.
- **Performance.**
  - `perf/` (quinn-perf server and client: bulk and many-stream transfers, with a `noprotection` mode that isolates
    protocol cost from crypto).
  - `bench/` (bulk).
  - Both swap the port in through `[patch.crates-io] quinn-proto`.
  - Deno or Mullvad's MASQUE proxy could serve as a real deployment if needed.

### 3.6 Phase-0 verdict: **go**

**Scope.** `StreamsState` + `Send`/`Recv` + assembler + send buffer + range sets, about 2.45K lines, behind the frame
calls of §3.2.

**Expected outcomes.**
- **Everything closes on a fixed version:** a verified stream layer that excludes four in-scope advisories and the P3
  class.
  - Replays: GHSA-53rm on 0.11.18, and the reset-then-stop double credit on the current release 0.11.19.
  - The second is in a shipped version and inside the scope, and its input is legal: the peer resets, then the
    application stops.
- **P1 does not close on HEAD:** #2650's STOP_SENDING half, a known open departure.

**Main risks.**
- The `&mut`-holding handles and `Chunks::drop`.
- The assembler's ordered and unordered modes.
- Keeping the T ledger small while the code churns: 17 commits on `streams/` and 14 on the assembler since
  2026-09-01.

**Extension.** quiche (row 7) as a second refinement inside the same case, counted once.

## 4. Phase 0: rumqttc (accepted candidate), and rumqttd's router

### 4.1 State at HEAD

**Activity.** HEAD is still `e886a788` (2026-05-01); there have been no commits for six months.
- Last releases: rumqttc 0.25.1 (2025-11-21), rumqttd 0.20.0 (2025-09-29).
- 2,185★, 187 open issues.
- No PR has been merged since #1048 (2026-05-01). About 15 open PRs from 2026-04 to 2026-10 are waiting, including
  [#1075](https://github.com/bytebeamio/rumqtt/pull/1075).

**Downloads.** rumqttc 9.65M / **2.38M recent**; rumqttd 0.78M / 0.14M.

**A maintained fork** exists: [`thehouseisonfire/rumqtt`](https://github.com/thehouseisonfire/rumqtt), published as
`rumqttc-next`.
- 33★, 244,921 / 162,023 recent downloads, 0.34.0 (2026-08-13), pushed 2026-11-03.
- It is a substantial restructuring (separate mqtt4/mqtt5 crates, native wrappers) by mainly one author.

**Production user.** [thin-edge.io](https://github.com/thin-edge/thin-edge.io/blob/HEAD/Cargo.toml) (289★; the IoT
edge framework connected to Cumulocity) depends on **both rumqttc and rumqttd**, through a branch
(`didier-wenzek/rumqtt`, `chore/upgrade-rustls-webpki`) that only bumps a TLS dependency. Other dependents on
crates.io: `opcua`, `aws-greengrass-nucleus`, `homie-device`; `iota-sdk` is blockchain and not counted.

### 4.2 Code and shape

| File | Code lines | Shape |
|---|---|---|
| `rumqttc/src/state.rs` (MQTT 3.1.1) | 361 | sans-IO; no `unsafe`, `async`, locks or atomics; 7 `Instant::now()` for ping timing (host clock) |
| `rumqttc/src/v5/state.rs` | 521 | same |
| `rumqttc/src/eventloop.rs` / `v5/eventloop.rs` | 375 / 307 | `async` (34 / 31). The reconnect and resume decisions (`clean()`, `pending`, `session_present`, the inflight gate at `eventloop.rs:188`) must be extracted as sequential logic |
| `rumqttd/src/router/` + `segments/` | 2,859 (`routing.rs` 1,298) | no `async` or `unsafe`; `Arc<parking_lot::Mutex<VecDeque<_>>>` packet buffers in `iobufs.rs` (now admissible as a mechanism with a FIFO, no-loss, no-duplication contract, selection.md §2); atomics only in commented-out test code |

### 4.3 The two earlier violations: both still present at HEAD (read, not run)

**(a) Packet-id reuse after PUBREC.** MQTT 3.1.1 §2.3.1 [MQTT-2.3.1-2]: a new packet must use a currently unused
identifier.

- **What the code does.**
  - `handle_incoming_pubrec` takes `outgoing_pub[pkid]` and records the id in `outgoing_rel` (v4 `state.rs:250–268`;
    v5 `:389–417`).
  - `outgoing_publish`'s collision check looks only at `outgoing_pub` (v4 `:318–331`).
  - The event loop's gate is `inflight >= max_inflight` (`eventloop.rs:188`). `inflight` counts a QoS 2 exchange until
    PUBCOMP, and `next_pkid` cycles through `1..=max_inflight`.
- **Path through the gate, with `max_inflight = 2`.**
  1. QoS 2 publish gets id 1, QoS 1 publish gets id 2.
  2. PUBREC 1, then PUBACK 2. `inflight` drops to 1 and the gate opens.
  3. The next publish gets id 1 while PUBREL 1 / PUBCOMP 1 is still open.

  This answers selection.md §4.8's open point: the path does go through the inflight gate.
- **Consequence after a reconnect** (reasoned, not run).
  1. `clean()` re-queues both `Publish(1)` and `PubRel(1)`.
  2. Suppose the broker still holds the old QoS 2 message 1 because PUBREL was lost.
  3. Under Method B it treats the new PUBLISH 1 as a duplicate, so the new message is lost.
- **Related.** SUBSCRIBE and UNSUBSCRIBE ids are never checked at all: [#1057](https://github.com/bytebeamio/rumqtt/issues/1057),
  open, reproduced earlier in `../../selection-evidence/mqtt-pkid-repro.rs`.

**(b) Duplicate delivery of a QoS 2 retransmission.** [MQTT-4.3.3-9] (v3.1.1): until PUBREL, a duplicate must not be
delivered again.

- **What the code does.**
  - `handle_incoming_packet` pushes `Event::Incoming` for every PUBLISH before any check (`state.rs:166`).
  - `incoming_pub` is never consulted for deduplication.
- **Path with a compliant broker.** Within one connection a compliant broker does not retransmit. Across a reconnect:
  1. The event loop calls `clean()` even when the session is resumed (`eventloop.rs:178`).
  2. `clean()` clears `incoming_pub` (`state.rs:121`).
  3. If the PUBREC was lost, the broker must resend the PUBLISH, and it is delivered to the application twice.

  So the violation is reachable with a compliant broker and a connection drop, with `clean_session = false`.

**Other open items at HEAD.**
- [#1060](https://github.com/bytebeamio/rumqtt/issues/1060): a failed v5 PUBREC leaks an inflight slot (`v5/state.rs:400–408`
  returns before the decrement). MQTT 5 §4.9 requires the send quota to be returned. #1075 (fix, unmerged) is the
  only change proposed.
- The v5 PUBACK failure path returns before `check_collision` (`v5/state.rs:364–372`; round-7 lead), so a stashed
  publish waits.
- New lead: incoming topic aliases are not checked against the client's Topic Alias Maximum, or against 0
  (`v5/state.rs:312–327`; outgoing aliases are checked at `:510`). MQTT 5 §3.3.2.3.4 makes both protocol errors.
- [#1056](https://github.com/bytebeamio/rumqtt/issues/1056) `clean()` keeps `collision`.
- [#1064](https://github.com/bytebeamio/rumqtt/issues/1064) a topic of 64 KiB or more encodes to a different packet.
- [#1069](https://github.com/bytebeamio/rumqtt/issues/1069) rumqttd loses retained messages on resume.

### 4.4 Spec, properties, performance

- **Spec.** MQTT 3.1.1 (OASIS) §2.3.1, §4.3, §4.4, and MQTT 5.0 §4.3, §4.4, §4.9. The client side only; MQTT's
  guarantees are protocol-level, not application exactly-once.
- **Properties. Proof cost: cheap**: finite maps over packet ids plus one session history across reconnects.
  - an id is not reused while any exchange using it (PUBLISH, PUBREL, SUBSCRIBE, UNSUBSCRIBE) is open;
  - an ack completes only its own open exchange;
  - `inflight` equals the number of open outgoing QoS ≥ 1 exchanges and stays ≤ Receive Maximum (#1060 breaks the
    equality);
  - a QoS 2 message is delivered at most once per (session, id) until PUBREL, across a resumed session.
- **Performance.** rumqtt's `benchmarks/clients/` (`rumqttasync.rs`, `rumqttsync.rs`, against paho) with Mosquitto,
  EMQX or rumqttd as broker. thin-edge.io can serve as the real deployment.

### 4.5 Phase-0 verdict: **conditional go**

**For it.** The technical fit is the best of the slice: two sans-IO state files of 361 and 521 lines. Two protocol
violations are reachable with a compliant broker, now traced through the gate, and an open reproduced id-reuse bug
(#1057) remains.

**Against it.** Upstream is stalled, with no commits and no merged PRs for six months. Impact is moderate: 2.4M recent
downloads, and one named production user (thin-edge.io).

**Conditions.**
1. Accept that upstream reports may go unanswered, or verify against `rumqttc-next` as well. That needs a second
   look at its restructured code.
2. Make the case large enough to matter. The natural extension is rumqttd's router (2.9K, lock-based buffers now
   admissible), which thin-edge.io also depends on. It brings a broker-side spec (retained messages and session
   resume, #1069) at moderate extra cost.

## 5. Examined and not promoted

- **s2n-quic** (Q): 7,830 lines plus 1,920 of buffer traits; 33 `unsafe` (intrusive RBTree, raw slot writes,
  `unsafe impl Send`); poll API under a connection `Mutex`. Kani covers only frame sizing and the stream-ID iterator.
  Too large.
- **neqo** (Q): 4,028 lines and the cleanest dispatch, but connection flow control and transport parameters are
  shared as `Rc<RefCell<…>>` with every stream (49 sites). Removing that breaks the port rule. Not on crates.io.
  Bug hunting is crowded: open PRs labelled "Discovered by Anthropic's OSS Scanner".
- **tquic** (Q): cheapest QUIC core (2,230), but no production user that can be verified, and one commit in 2026.
  Sub-report Q's reading suggests HEAD still has quiche's `a64d972` double charge (not witnessed).
- **noq** (iroh): 31K lines; it fixed the P3 class itself (`13b93f70`).
- **hickory-dns DNSSEC**: a proof checker rather than a log-producing state machine, with decisions interleaved with
  `async` fetches. 38 GHSAs were harvested on 2026-09-03 and none since. The round-7 L1 function was rewritten on
  2026-10-15 (`f879ca35`).
- **yamux** (M): 2,527 lines, coarse `parking_lot` locks plus two ID atomics; three 2024–2026 GHSAs and a credit
  overflow fix. Technically yes or stretch, but its named users (rust-libp2p in Lighthouse and Polkadot SDK, litep2p)
  are blockchain clients, and no non-blockchain production user was found.
- **russh** (M): 17.6K lines; `async` handler callbacks are awaited inside packet dispatch (387 `.await`). It has 31
  GHSAs, but only key exchange is separable.
- **zenoh** (M): transport 14.2K lines with 218 `async fn`, 109 locks and 44 atomics.
- **pingora**: `async` with inline I/O. Three new GHSAs on 2026-10-20 (H2 `:authority`/Host cache poisoning, an ACL
  bypass through Connection headers, H2 memory exhaustion), but the properties span proxy components. Its HTTP/2 is
  h2, so row 1 covers part of it.
- **linkerd2-proxy**: Tower middleware that delegates the protocols to h2, hyper and rustls. Rows 1 and 2 cover what
  is verifiable.
- **sctp-proto / str0m / webrtc-rs `rtc`**: sctp-proto has 11★ and str0m may move to dcSCTP (#977 still open).
  Round-7 L10 was fixed upstream on 2026-10-18 (`5314934e`). `rtc` has 167★ and is mid-rewrite.
- **Firecracker dumbo TCP** (T): see §0. MMDS has no named production user.
- **cloud-hypervisor vsock** (T): a fork of Firecracker's (66% identical code lines); not a separate refinement.
- **NepTUN** (W): atomics load-bearing since `776432b0` (2026-10-20, off-lock crypto); 17★.
- **firezone/boringtun** (W): archived 2026-10-20.
- **firezone/sanstun** (W): best Verus fit (explicit `now` and RNG, no locks), but two weeks old with a breaking change
  on 2026-11-03. Revisit later.
- **snow** (W): Noise handshakes only, no timers or replay window; Noise\* (S&P 2022) covers the space.
- **fastwebsockets** (M): `async` core. Only useful as a second refinement of a WebSocket spec.
- **rmqtt, ntex-mqtt, h3, hyper HTTP/1, openmls, libp2p-gossipsub**: unchanged from round 7 (`async`, size, or
  covered better elsewhere: ureq-proto for HTTP/1, kad for libp2p).

## 6. Round-7 leads: status on 2026-11-03

Leads have a short half-life. Four of round 7's network leads were closed by others within a month.

| Round-7 lead | Status |
|---|---|
| L1 hickory NSEC3 opt-out without a closest-encloser proof | `nsec3.rs` opt-out acceptance rewritten on 2026-10-15 (`f879ca35`, fixes #3985, "accept opt-out DS proofs for the next closer name"); needs re-reading |
| L2 rustls ECH rejection after `start_traffic()` | published as GHSA-vp88-798v-h67f (2026-10-14), fixed in 0.23.46 |
| L3 rustls alignment at other key changes | `9cff01a6` (2026-10-26) adds the EndOfEarlyData alignment check (server) |
| L4 QUIC credit class | quinn's second order fixed `6c69f9f4` (10-26); noq fixed `13b93f70` (10-19); quiche added `e4966ce` (MAX_STREAMS credit) |
| L6 noq ignores STOP_SENDING/MAX_STREAM_DATA above the limit | quinn HEAD has the same STOP_SENDING behaviour (§3.4, #2650 open) |
| L7 h2 `negative Window` assert | still present; capacity fixes continue (#930, #968) |
| L10 sctp-proto Rexmit off by one | fixed `5314934e` (2026-10-18) |
| L12 quinn #2885 | fixed `38b9f52f` (2026-10-08) |

**Consequence for selection.** A finding that rests on a lead must be confirmed in the week the case starts. The
better bet for new findings is cross-message invariants that outside reviewers handle one fix at a time, such as P3.
quinn landed two fixes for it in seven weeks, and its current release still has the second bug.

## 7. Limits

- Nothing was built or run. Leads are readings; the rumqttc consequences in §4.3 are reasoned through the code,
  not executed.
- Production use was accepted only with a link. Cloudflare WARP's current use of boringtun, netstack3 on Nest Hub and
  vsock inside Lambda are marked unverified.
- Sizes from sub-reports Q, T, W and M follow the same method but were not re-run here. quiche's Connection-resident
  slices are approximate.
- Recent download figures are 90-day crates.io counts and include CI.

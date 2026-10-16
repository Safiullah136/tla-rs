# Round 7, network slice: where would a refinement proof most likely find bugs?

Survey date: 2026-10-05. Scope: Rust network protocols, messaging, P2P, routing and cluster infrastructure.

**The question.** The systems are ranked by **bug-finding potential**, which combines four signals:

- **H**: historical bugs, especially protocol-correctness and security bugs in the state machine;
- **C**: recent large changes;
- **X**: churn in the core;
- **protocol complexity**, which is folded into H and C.

**Fit** with the method is judged separately, against the fixed criteria of `../../selection.md` §1–§2.

**What this document does not redo.** The following are cited, not re-derived:

- `../../selection.md` §4.2 (sctp-proto), §4.5 (ureq-proto), §4.7 (trust-quorum), §4.8 (rumqtt), §4.9 (rejections incl.
  Quinn, holo, iroh-gossip, rs-matter, dnp3, smoltcp, h2, lapin) and §4.10 (libp2p-kad);
- `../smoltcp.md`, `../libp2p-kad.md`, `../spdm-rs.md`, `../ldk.md`.

**How the numbers were made.**

- **Clones.** All repositories were cloned blobless in the session scratchpad (`r7-net/g*/`). The commit measured is
  given per system.
- **Sizes.** "code" means `cloc` code lines with `tests/`, `*test*.rs`, benches and examples excluded. Inline
  `#[cfg(test)]` modules are still counted, so sizes are upper bounds. "physical" means `wc -l`.
- **Fix counts.** These are commits on the core path whose subject matches
  `fix|bug|panic|overflow|race|duplicate|lost|reuse|violation`, over 12 months (since 2025-10-05) and 36 months (since
  2023-10-05). They are leads for where to look, not bug counts. Projects that title fixes "reject …" or "check …"
  (rustls, neqo, hickory) are undercounted. Projects that call lint fixes "fix" are overcounted.
- **Advisories** come from `gh api repos/<o>/<r>/security-advisories` and the RustSec advisory-db (cloned 2026-10-05).
- **Downloads** are crates.io all-time / last-90-days figures as of 2026-10-05. Per §2 they include CI and are not users.
- **Leads.** Everything labelled **lead** was read from the code, not reproduced. One exception is L13, which has a
  behaviour-level witness.
- **Prior work.** "No public code-level proof found" means only that.
- **Sources of the per-system figures.**
  - The core numbers (sizes, fix counts, advisories) were measured directly for this document.
  - Five research sub-reports (g1 QUIC, g2 HTTP/TLS, g3 WebRTC and messaging, g4 P2P, g5 DNS, routing and cluster) ran
    on the same clones. Where a figure or issue comes only from one of them, the text says so.
  - The leads taken from them (L10, L11, L13, h2's assertion, hickory lead A) were re-read in the code before they were
    included.
  - Sub-report sizes sometimes strip inline tests and therefore differ from the cloc figures here. Both are labelled.

## 0. Ranked table

The table is ordered by bug potential, mainly H, then C+X. Fit is the last score column and is not part of the
ordering. Scores run 1 (low) to 5 (high).

| # | System | Core path | Core size | H | C | X | Fit | Why |
|---|---|---|---|---|---|---|---|---|
| 1 | hickory-dns DNSSEC validator + recursor cache | `crates/net/src/dnssec`, `crates/proto/src/dnssec`, `crates/resolver/src/{recursor,cache.rs}` | 8.5K code (dnssec) + 1.7K (recursor) | 5 | 4 | 4 | 3 | 38 GHSAs published on one day (2026-09-03), about 20 of them "validator accepts what the RFC forbids", plus a cache-poisoning advisory (RUSTSEC-2026-0106). Let's Encrypt plans to use it as its validation resolver. Fit 3 for the pure NSEC/NSEC3 proof logic, 2 for the rest |
| 2 | quinn-proto | `quinn-proto/src` (`connection/` 11K; streams + assembler + send buffer about 2.0K without tests) | 19.8K code | 5 | 3 | 4 | 4 | 11 GHSAs in 2026, including one where MAX_STREAM_DATA opens streams beyond the limit (RFC 9000 §4.6), a panic from five STREAM frames, and a datagram accounting panic. Fix wave still landing (2026-09-30). Open #2885 (stale duplicate data) and #2650. Sans-IO |
| 3 | h2 (HTTP/2) | `src/proto/streams` | 5.1K code | 5 | 3 | 4 | 3 | About 20 stream-state and flow-control fixes in 2026 (END_STREAM lost across reset, frames on never-opened streams, capacity leaks, double counting), 4 RustSec DoS advisories, and a release-mode `assert!` that rests on a conservation invariant. The `Arc<Mutex<Inner>>` is one coarse monitor (§3) |
| 4 | rustls handshake | `rustls/src/{client,server,tls13,conn,msgs/deframer}`, `common_state.rs` | 14.9K code (TLS 1.3 client closure about 7.0K) | 4 | 5 | 5 | 4 | RUSTSEC-2026-0285 (messages accepted across a key change) plus about 25 RFC 8446/9846 conformance fixes from Jul to Oct 2026. An ECH ordering bug existed from 2024-06 until main fixed it on 2026-10-01; the released 0.23 branch still has the old order (lead). Sans-IO, `forbid(unsafe)`. Unreleased main differs from 0.23.45 by about 25K changed lines |
| 5 | noq (iroh's multipath QUIC fork of quinn) | `noq-proto/src` | 31.4K code | 4 | 5 | 5 | 3 | Implements the QUIC multipath draft: +32.9K/−9.3K against upstream since the 2024-06 fork, 470 noq-only commits (167 fixes) in 12 months. Path-abandon and packet-number-space fixes keep coming. Open panic #807 |
| 6 | neqo-transport (Firefox QUIC) | `neqo-transport/src` | 31.7K code | 4 | 4 | 5 | 2 | 8 GHSAs (2024–2026, panics and overflows). A June 2026 wave of about 12 "reject X that RFC 9000 forbids" fixes. Key-update fix `d8403dae`: a duplicated packet ratcheted the key phase. No unsafe, but `Rc<RefCell>` aliasing throughout the stream layer |
| 7 | pingora HTTP/1 + proxy | `pingora-core/src/protocols/http`, `pingora-proxy` | 29.1K code | 5 | 4 | 4 | 1 | 5 RustSec advisories in 2025–2026: request smuggling (two rated critical), cache poisoning, MadeYouReset. Follow-up framing fixes are still landing. Async with inline I/O |
| 8 | openmls | `openmls/src` (`group/` 16.3K) | 46.3K code | 4 | 4 | 4 | 3 | 4 GHSAs, including secret-tree persistence (forward secrecy) and an improper tag-length check. 2026 fixes: missing signature-key uniqueness check, own-sender leaf, GroupInfo signer. Large "virtual clients" feature in 2026. Sync, but large and crypto-heavy |
| 9 | quiche | `quiche/src` (20.6K without H3, FFI and tests) | 41.1K code | 5 | 3 | 4 | 2 | 9 GHSAs, including cwnd growth from ACKs of never-sent packets and a CID-retirement loop. Flow-control fixes in 2025-10 and 2026-09. Open 0-RTT conformance issues #2675/#2676 and a stranded FIN (#2800). Monolithic `Connection`, FFI `unsafe` |
| 10 | libp2p-gossipsub | `protocols/gossipsub/src` | 9.4K code | 4 | 4 | 3 | 4 | 3 GHSAs in 2026 (two PRUNE-backoff overflow panics, unbounded GRAFT), a fix for the mesh exceeding `mesh_n_high`, and the partial-messages extension (2026-03). Sequential `NetworkBehaviour`, the same shape as kad |
| 11 | webrtc-rs `rtc` (sans-IO rewrite: SCTP, DTLS, ICE) | `rtc-sctp/src`, `rtc-dtls/src`, `rtc-ice/src` | 8.6K + 9.7K + 3.6K code | 4 | 5 | 5 | 4 | The sans-IO rewrite now under webrtc 0.20+. 695 commits in 12 months. 2026 safety fixes: PR-SCTP Rexmit and timed abandonment, reset dropping reassembled data, DTLS old epoch. An 18.5K-line SCTP restructuring is landing in pieces. Lacks sctp-proto's #56 FORWARD-TSN bound (lead L5) |
| 12 | hyper HTTP/1 | `src/proto/h1` | 7.0K code | 4 | 2 | 4 | 2 | 5 smuggling-class RustSec advisories (2017–2021). 2026 framing fixes (#4124 CL before TE, #4147 a terminator missed when the head arrives split). Open #4176: a terminal (KeepAlive, Body) state. Poll-based I/O; ureq-proto covers this niche better |
| 13 | Firezone snownet (connlib) | `rust/libs/connlib/snownet/src` | 6.6K code | 3 | 3 | 4 | 4 | Sans-IO TURN client, ICE wiring and WireGuard sessions: no `async`, no `unsafe`, one `Arc`. 82–100 fix commits in 36 months (old and new paths), mostly "stale state survives a reconnect, roam or re-key", e.g. forgetting a peer's old session on a key change (2026-09-30). The spec must be assembled from TURN, ICE and WireGuard |
| 14 | maghemite (Oxide BGP/BFD/DDM) | `bgp/src`, `rdb/src`, `bfd/src` | 16.7K + 3.0K + 1.6K code | 4 | 3 | 3 | 2 | RIB path loss #649 at a customer site, an open BFD conformance cluster (#860–#865), 73 bug-labelled issues. Thread-per-FSM with shared `Mutex` state |
| 15 | str0m | `src` (SCTP via sctp-proto, ICE in `crates/is`) | 51.0K code | 3 | 3 | 4 | 3 | 56 fixes in 12 months, including SCTP stream reuse (#1010), panics on malformed RTCP and SDP, and a DTLS timeout loop. Sans-IO, but large |
| 16 | sctp-proto (new angle only) | `src` | 9.1K code (4.8K association + queues, §4.2) | 3 | 3 | 2 | 4 | New since §4.2: #56 (FORWARD-TSN unbounded advance, 2026-08-21) and #59 (INIT parsing, 2026-09-18). 9 fixes in 12 months, 12 in 36 months. **Still has the Rexmit abandonment bug that rtc fixed in #242** (lead L10, checked in code) |
| 17 | holo (BGP/OSPF/IS-IS/BFD/VRRP) | `holo-*/src` | BGP 10.2K, OSPF 25.8K, IS-IS 19.6K, BFD 2.3K code | 3 | 3 | 4 | 4 | Steady RFC-conformance fixes (best-path tiebreak, OSPF ExStart master, SPT cost overflow). Sequential per-instance event loop. No known production users (§4.9) |
| 18 | rmqtt | `rmqtt/src` | 13.0K code | 3 | 2 | 3 | 1 | A Sep 2026 wave of MQTT v5 conformance fixes (topic alias above the maximum, owed PUBREL, Will). Async throughout (956 `async`/`.await`) |
| 19 | s2n-quic | `quic/s2n-quic-transport/src` (+ core 62K) | 26.1K code | 3 | 2 | 2 | 2 | 6 DoS GHSAs. 2026-09: connection flow-control credit not released on STOP_SENDING (#3093). Kani/bolero harnesses on codec pieces (criterion 8, partial) |
| 20 | kube-runtime watcher/reflector | `kube-runtime/src` | 7.0K code (watcher about 1.05K) | 3 | 2 | 2 | 3 | Stale or missing cache bugs (#1525, #1830, #1844). Small state machine, but async with an informal spec |
| 21 | iroh socket + relay | `iroh/src/socket*`, `iroh-relay/src` | 8.7K + 9.0K code | 3 | 5 | 5 | 1 | Very high churn (340 commits in 12 months on `iroh/src`), but the protocol logic lives in async actors. The multipath logic is in noq (#5) |
| 22 | rustybgp | `daemon/src` | 28.7K code | 2 | 5 | 5 | 1 | Dormant 2023–2025, then 723 commits in 2026 (466 in June), almost all by one author. Async daemon |
| 23 | omicron reconfigurator | `nexus/reconfigurator/{planning,execution}/src` | 19.3K + 5.3K code | 2 | 4 | 4 | 2 | Pure-function planner, but no external spec. DNS stale-overwrite #10251 is in the executor |
| 24 | rumqtt (new angle only) | `rumqttc/src` | 10.8K code (state 361/521, §4.8) | 4 | 1 | 1 | 4 | New open issues: #1060 (v5 inflight counter leak on PUBREC failure), #1056 (`clean()` keeps `collision`), #1064 (a long topic encodes to a different packet), #1069 (rumqttd retained messages lost on resume). No commits since 2026-05-01 |
| 24a | webrtc/dcsctp (Rust dcSCTP; Firefox's SCTP) | `tx`, `rx`, `socket` | about 6.1K physical | 2 | 2 | 3 | 5 | Created 2025-01. Sans-IO, a port of a mature, heavily fuzzed C++ design. 11 fixes in 12 months (fast-retransmit references, SHUTDOWN, over/underflows). The best SCTP fit, the lowest bug odds |
| 24b | algesten/dimpl (sans-IO DTLS 1.2/1.3, used by str0m) | `dtls12`, `dtls13` | 8.5K + 8.8K physical | 3 | 4 | 5 | 3 | 28 fixes and 105 commits in 12 months (ClientHello retransmission, defragmentation, RFC 9147 conformance) |
| 25 | litep2p | `src/protocol` | 15.8K code | 2 | 3 | 2 | 1 | Kad provider-eviction panics (#666, 2026-09-30). Async core (§4.10) |
| 26 | async-nats JetStream | `async-nats/src/jetstream` | 9.2K code | 2 | 2 | 3 | 1 | Async (1,054 `async`/`.await`) |
| 27 | lapin | `src` | 9.9K code | 2 | 2 | 3 | 1 | Async, shared channel state (§4.9) |
| 28 | other libp2p behaviours (relay, autonat, identify, dcutr, request-response) | `protocols/*/src` | 0.8K–4.5K code each (relay + dcutr 5.3K) | 3 | 2 | 2 | 4 | Small, sequential, with handler-to-behaviour message passing. Relay panic #6472 and reservation-state fix #6461 (2026-07). A behaviour-level witness for an unreported relay-server panic (lead L13) |
| 29 | h3 | `h3/src` | 12.6K code | 2 | 3 | 2 | 2 | Version 0.0.8, few bugs, async; the QPACK dynamic table is unused in production |
| 30 | ntex-mqtt | `src` | 20.9K code | 2 | 2 | 3 | 1 | Async, 7 `unsafe` |
| 31 | discv5 | `src` | 10.8K code | 2 | 1 | 1 | 3 | Few fixes (WHOAREYOU resend #309) |
| 32 | libsignal protocol | `rust/protocol/src` | 12.2K code | 1 | 4 | 2 | 2 | SPQR triple ratchet (2025-06), but very few fixes. SPQR is verified with hax/F* and ProVerif (criterion 8) |
| 33 | boringtun upstream / Firezone fork | `boringtun/src/noise` | 2.0K / 2.3K code | 2 / 4 | 1 / 3 | 1 / 3 | 4 / 5 | Upstream: no noise fixes in 36 months; open #495 (0.7.1 sessions go one-way deaf). The fork is 196 commits ahead, fixes WireGuard timer and session rules (spurious rekeys, duplicate handshakes, sending on an expiring session), and removed the `Session` mutex and atomics |
| 34 | linkerd2-proxy | `linkerd/` | 62.5K code | 2 | 2 | 3 | 1 | Tower middleware; delegates the protocol to h2, hyper and rustls |
| — | smoltcp | `src/socket/tcp.rs` | 8.1K code | 3 | 2 | 3 | — | Excluded by criterion 8 (`../smoltcp.md`). Still a steady stream of TCP state fixes in 2025–2026 (§12) |

**Top 3 combining bug potential and fit:**

1. **rustls TLS 1.3 handshake, client side first.** Sans-IO, `#![forbid(unsafe_code)]`, a closure of about 7K lines. It
   has fresh bugs of exactly the class the method excludes: accepting what RFC 8446/9846 forbids, and releasing
   application data before authentication completes. It has the largest impact in the slice (969M downloads).
2. **quinn-proto streams and flow control.** Already the §4.9 alternative to SCTP. The 2026 advisories strengthen the
   bug story, and the same accounting bug class was fixed in three other QUIC stacks within weeks (§2, §5).
3. **h2 stream state machine.** The §4.9 rejection should be revisited (§3). The bug density in RFC 9113 §5.1 state
   and §6.9 flow control is the highest of any core in the slice.

hickory has the highest H, but it is ranked below these on fit. Its target is a proof checker rather than a
log-producing state machine, its decisions are interleaved with async fetches, and the September 2026 audit has just
harvested the area.

---

## 1. hickory-dns: DNSSEC validator, recursor, cache (measured at `1a58c603`, 2026-10-04)

**Core.**
- Validator:
  - `crates/net/src/dnssec/{mod.rs,nsec3.rs}`: 5,893 physical lines, inline tests included.
  - `crates/proto/src/dnssec` (crypto, rdata, `proof.rs`, `verifier.rs`): 8,533 physical lines.
  - Together they are 8,468 code lines.
- Recursor: `crates/resolver/src/recursor`, 1,658 code lines. It was folded into the resolver crate in Dec 2025
  (`94639d38`). `hickory-net` was split out in `a370d652` (+1734/−1653).
- Cache: `resolver/src/cache.rs`, 1,401 physical lines.
- A realistic proof target is the NSEC/NSEC3/DS proof logic plus the bailiwick filter, about 4–6K lines.

**Churn and fixes.** On the validator and resolver paths: 266 commits in 12 months (618 in 36). The keyword count is 30
fixes in 12 months (52 in 36). It undercounts, because most of the safety fixes are titled "reject …", "check …" or
"do … filtering".

**Advisories.** 42 GHSAs in total: 1 in 2025-02, 1 in 2026-04, 2 in 2026-05, and **38 published on 2026-09-03**.
About 29 of the 2026 ones credit one reporter, `qifan-sailboat`. In 2024–2025 there was also an OSTIF/X41 audit
funded by Prossimo, which found mostly DoS
([memorysafety.org](https://www.memorysafety.org/blog/hickory-update-2025/)).

Safety advisories, where the validator or cache accepts what the RFC forbids:
- NSEC/NSEC3 nonexistence:
  - GHSA-p2jv-r3m3-7wf4: NSEC3 nonexistence-proof forgery, insufficient owner-name checks.
  - GHSA-588m-chg6-8jqj: inverted NSEC3 comparison allows forgery.
  - GHSA-qw83-5pm2-ggp5: NSEC wraparound forgery.
  - GHSA-624w-vvww-xvpw, GHSA-3r6v-f3jh-vvqm: ancestor-delegation NSEC3/NSEC accepted below the zone cut.
  - GHSA-86vr-jm6c-7cpg: NXDOMAIN accepted for an empty non-terminal.
  - GHSA-3jvh-8vj5-65rq: NSEC3 apex NODATA accepted without a matching record.
- Signatures and chains:
  - GHSA-2vgh-3wfw-qj7c: RRSIG signer name not checked against the zone.
  - GHSA-37wc-h8xc-5hc4 / RUSTSEC-2025-0006 / CVE-2025-25188: a whole DNSKEY RRset trusted after one key was
    authenticated.
- Answers:
  - GHSA-929p-gjf6-5hqj: wrong RRset accepted as the positive answer.
  - GHSA-vrv5-968r-5ggm: bogus wildcard expansion accepted.
- Cache and bailiwick:
  - GHSA-rx82-4p2j-j5cv: validation-cache key collision leaks an Insecure verdict across names.
  - GHSA-vcjp-57rr-mpfw: no bailiwick filter on negative responses.
  - **GHSA-83hf-93m4-rgwq / RUSTSEC-2026-0106**: the record cache accepts authority-section NS from a sibling zone,
    which is cache poisoning.
  - GHSA-2hxp-x833-73f7: ghost-domain attack.
  - GHSA-6f2x-v7q7-m7m5: the resolver follows irrelevant CNAMEs.
- API: GHSA-5j98-2g5x-46v6, `lookup()` hides validation failures.

DoS and crash advisories: the NSEC3 loop (RUSTSEC-2026-0118/0120), O(n²) compression (RUSTSEC-2026-0119), referral
amplification (GHSA-cx5j-p54p-q756, GHSA-6h5c-jjg5-wj59), a TC-retry loop, and zone-file and TSIG panics.

**Fixes after the batch.**
- `e0d7759f` "Fix validation of insecure delegations" (2026-09-03).
- `5a74b0da` "fix ancestor delegation issues" (2026-09-09).
- `e4badc73` CNAME loops (2026-09-16).
- `f8beaf9b` "avoid DS lookup loop when DS response carries child zone SOA" (2026-09-28).

**Recent large changes.** The NSEC verification rewrite (Aug 2025), the validation cache (Nov 2025), reintroduced
bailiwick filtering (Oct 2025), the `ValidatingRecursor` extraction, the crate split and fold (Dec 2025), and RFC 9539
opportunistic encryption.

**External evidence.**
- Spec: RFC 4033–4035, 5155, 6840. Ferret/SCALE (NSDI 2022) found bugs in TrustDNS, but in the authoritative server,
  not the validator.
- Impact: 84M downloads (26M in the last 90 days). ISRG is preparing hickory as Let's Encrypt's recursive resolver for
  domain-control validation ([memorysafety.org](https://www.memorysafety.org/blog/hickory-update-2025/)).
- No public code-level proof found.

**Fit: 3 for the proof logic, 2 overall.**
- `nsec3.rs` and the NSEC proof functions are sync and pure: no `unsafe`, `Mutex` or `async`.
- `dnssec/mod.rs` interleaves the decisions with `async` DNSKEY/DS fetches (31 `async`/`.await`).
- The recursor uses `Arc<Mutex<LruCache>>` and atomics, and the cache is `moka::sync`.
- The property has two parts:
  - The validator returns Secure only when a valid chain exists under RFC 4035/5155. This is a checker's soundness,
    not a refinement of a log.
  - The cache never stores out-of-bailiwick data. This is a true state invariant across responses, and the more
    interesting target for us.
- §2's rule ("protocol decisions stay in verified code") would need the async control flow in `mod.rs` restructured,
  which port discipline forbids.

**Leads** (read at `1a58c603`, not reproduced):
- **A.** `crates/net/src/dnssec/nsec3.rs:197-224` (`verify_nsec3_insecure_delegation`), called from
  `mod.rs:837`.
  - When no NSEC3 matches the zone, the function accepts Insecure whenever *any* secure NSEC3 covers H(zone) with the
    opt-out bit set.
  - It does not establish the closest-encloser proof that RFC 5155 §8.6 requires for opt-out, i.e. a *matching* NSEC3
    for the closest provable encloser plus a covering NSEC3 for the next-closer name.
  - It also does not tie that NSEC3 to the immediate parent zone.
  - Possible effect: a signed child is downgraded to Insecure. This is a sibling of GHSA-624w and of `e0d7759f`.
- **B.** `mod.rs:850-864` (case 4) accepts Insecure if any record in any section whose name is at or above the zone
  carries `Proof::Insecure`. Its soundness depends on how that proof label was produced for records from other zones.
- **C.** `mod.rs:998` has a TODO about algorithm downgrade through stripped RRSIGs.

**Scores.**
- H=5: the densest safety-bug record in the slice.
- C=4.
- X=4.
- Fit=3 for the validator slice, 2 for the whole.

## 2. quinn-proto (measured at `455456ee`, 2026-10-02)

**Core.**
- `quinn-proto/src` is 19,774 code lines, of which `connection/` is 11,034.
- §4.9 already measured streams + assembler + send buffer at 2,938 physical lines, dispatched from the
  3.2K-line `Connection`.
- Shape:
  - `unsafe` appears 5 times, all `VarInt::from_u64_unchecked`.
  - The `Mutex` instances are the token cache, the bloom token log and the qlog sink. All three are mechanisms to list
    under §2.
  - No `async`.
- Impact: 344M downloads (119M in the last 90 days).

**Churn and fixes.** On core: 139 commits in 12 months (466 in 36); 17 fixes in 12 months (65 in 36).

**Advisories: 13 in total, 11 of them in 2026.**
- **GHSA-53rm-773f-4q8c** (2026-09-30, high; versions 0.11.0–0.11.18):
  - Effect: one 13-byte MAX_STREAM_DATA frame for a peer-initiated bidi stream above the advertised limit makes the
    endpoint open every stream up to that index (2^40 + 1 streams). The result is OOM or a spin.
  - RFC 9000 §4.6 requires STREAM_LIMIT_ERROR. This is **accepting what the spec forbids**, and a ghost "opened ≤
    limit" invariant excludes it.
  - Fix: `3eb7465d`, which adds `validate_receive_id` to `received_max_stream_data`.
- **GHSA-465w-v9q3-7j98** (2026-09-14): five small STREAM frames, two of them zero-length, panic the receiver in
  unordered-read mode. Crash in the assembler.
- **GHSA-ppcp-v39w-8jq2** (2026-09-14): `Datagrams::send` double-subtracts `payload_bytes` on the drop-oldest path, and
  the sender panics. An accounting bug that turns into a crash.
- **GHSA-3g6h-r5qx-f6hq** (2026-09-14): the peer's minimum ACK delay panics when ACK_FREQUENCY is enabled. Crash in
  the ACK-frequency extension.
- Others:
  - GHSA-wppq-2f6r-wfvm: long Retry token panics.
  - GHSA-hmxj-32vh-65vr: unbounded `retire_cids`.
  - GHSA-4w2j-m93h-cj5j / RUSTSEC-2026-0185, and the bypass GHSA-qfwj-vfxf-92j2: reassembly memory.
  - GHSA-2hv7-gw8g-gpq5: zero-length DATAGRAM.
  - GHSA-6xvm-j4wr-6v98 / RUSTSEC-2026-0037: transport-parameter varint panic.

**Recent fixes outside the advisories.**
- `10ba6970` "avoid duplicate flow-control credit for stopped streams" (2026-09-09). STOP_SENDING credited unread data,
  and a later RESET_STREAM credited it again. This breaks a **conservation invariant**; see the cross-implementation
  note in §5.
- `b11945cb` "release the send window when rejecting 0-RTT".
- `74b6a84e` reject a Retry whose SCID equals the original DCID.
- `621e38ab` reject transport parameters with a mismatched length.

**Recent large changes.** ACK frequency, the 2026-09-30 stream-slot refactor (`7f1c6b55`, `55ff7850`, `2307135c`:
lazily allocated remote stream slots, `insert` split into local and remote), and BBR and pacing work. Multipath went to
the n0 fork (§5).

**Open correctness issues.**
- #2885 (2026-09-23): after switching from ordered to unordered reads, the assembler returns a stale duplicate,
  `bytes_read` overshoots and `RecvState::stop` underflows. This is **data delivered twice**, in an assembler rewritten
  this summer (#2803, 2026-08-30).
- #2650 (2026-05-20): STOP_SENDING and MAX_STREAM_DATA above the limit should raise a transport error. Only the
  MAX_STREAM_DATA half has been fixed (GHSA-53rm).

**External evidence.**
- Spec: RFC 9000/9001/9002 plus extension drafts, and the Ivy QUIC model (McMillan and Zuck, SIGCOMM 2019) as a
  source.
- QUICtester ([arXiv 2505.12690](https://arxiv.org/abs/2505.12690)) reports quinn findings, including CRYPTO processed
  in 0-RTT. That comes from the g1 sub-report and was not re-read here.
- In-repo `fuzz/` targets (packet, params, streamid, streams). No OSS-Fuzz project.
- No public code-level proof found.

**Fit: 4.**
- Sans-IO, no atomics.
- The stream subsystem is a clean slice: `connection/streams/state.rs`, `recv.rs`, `send.rs`, `assembler.rs`, about
  2.0K code lines without tests.
- The stream-ID, flow-control and stream-limit invariants are exactly the kind of ghost state the method adds.
- The dispatch caveat of §4.9 stands: stream frames arrive through the 3.2K-line `Connection`.

**Scores.**
- H=5.
- C=3.
- X=4.
- Fit=4.

## 3. h2 (measured at `3c5f61c`, 2026-09-14)

**Core.**
- `src/proto/streams` is 5,143 code lines, about 5.0K without inline tests.
- Per-file physical lines: `streams.rs` 1,378 (lock wrapper and dispatch), `recv.rs` 927, `prioritize.rs` 603,
  `send.rs` 473, `state.rs` 385, `flow_control.rs` 171.
- Impact: 856M downloads (181M in the last 90 days); it is the HTTP/2 under hyper, reqwest, tonic and pingora.

**Churn and fixes.** On streams/: 26 commits in 12 months (51 in 36); 19 fixes in 12 months (33 in 36).

**Bugs since 2025-01.** All from the changelog and git log.
- Safety:
  - #922 (2026-07-28): a received END_STREAM was lost when RST_STREAM(NO_ERROR) followed a header-only response,
    causing proxy data loss (hyper#4130).
  - #899 (2026-05-12): frames were accepted on streams whose HEADERS were never sent, contrary to RFC 9113 §5.1.
  - #875 (2026-02-02): RST_STREAM was sent on an idle stream, which §5.1 forbids; the peer's GOAWAY then killed all
    streams.
  - #886 (2026-03-31): `recv_go_away` closed the wrong initiator's streams, contrary to §6.8.
  - #925: connection-specific headers in trailers, contrary to §8.2.2.
  - #833: MAX_CONCURRENT_STREAMS ignored on implicit reset.
- Accounting:
  - #936 (2026-08-17): pushed streams double-counted after 1xx. It was introduced by the 1xx feature #865
    (+661/−14, 2025-12).
- Flow-control capacity leaks, which violate the conservation invariant:
  - #914: `u8` overflow in `padded_len()`;
  - #894: padded frames;
  - #895: DATA after GOAWAY;
  - #930: `RecvStream` dropped;
  - #893: reserve then reset. That one also hit an assertion.

**Advisories.** RUSTSEC-2023-0034, 2024-0003, 2024-0332 and 2026-0258 (GHSA-q83h-524g-xf6h, unbounded empty DATA
frames). All are DoS.

**Open issues.**
- #878: a debug assertion in `try_assign_capacity` (2026-02-25).
- #964 (2026-10-03): the new 0.4.19 DATA-frame budget sends GOAWAY on legitimate interleaved empty frames. A
  regression from #935.

**Recent large changes.** 1xx informational responses (#865, +661), the lock split in `poll_complete` (#918,
2026-08-03, +597), the DATA-frame budget (#935, +331) and its configuration (#942–#946).

**Fit: 3 (revised from §4.9's "no").**
- Shared state:
  - `Streams.inner: Arc<Mutex<Inner>>` is real (`streams.rs:25`). A second lock guards `SendBuffer`.
  - Every entry point takes the lock and runs to completion, so `Inner` (counts, recv, send, prioritize, store) is a
    coarse monitor.
  - Each locked method is one atomic action of a sequential state machine. Inputs are frames and user calls; outputs
    are frames buffered for the codec.
  - `state.rs`, `flow_control.rs` and `counts.rs` contain no wakers, locks or atomics.
- This is §2's "mechanism" case: the lock is synchronisation, not a protocol decision. That holds provided the two
  lock sections of `poll_complete` (#918) are treated as two actions.
- Port costs: the slab/IndexMap `Store` with key-based intrusive queues, the `poll_*`/`Waker` signatures, and generic
  `B: Buf`.
- Spec: RFC 9113 §5.1 and §6.9. We write the model. h2spec runs in CI. h2 is not in OSS-Fuzz. No public code-level
  proof found.

**Leads.**
- `flow_control.rs:211` is a release-mode `assert!(self.0 >= 0, "negative Window")`, reached through
  `set_target_connection_window` (`recv.rs`). Whether it can fire depends on `available + in_flight == target`, which
  is the invariant the 2026 leak fixes kept repairing. It is the prime ghost invariant here.
- `send.rs:558`: "TODO: this decrement can underflow based on received frames!".
- `flow_control.rs:146`: "~~This should not be able to overflow …~~ wrong. it can."
- `prioritize.rs:618`: `panic!("wasn't expecting a frame to reclaim")`, now reached across the two lock sections
  introduced by #918.

**Scores.**
- H=5.
- C=3.
- X=4.
- Fit=3.

## 4. rustls (measured at `91aebe5d`, main 0.24.0-dev.1, 2026-10-04; release branch `rel-0.23` at 0.23.45)

**Core.**
- Handshake and record-layer state is 14,948 code lines: `client/`, `server/`, `tls13/`, `tls12.rs`,
  `common_state.rs`, `conn/`, `msgs/deframer`, `hash_hs.rs`.
- The TLS 1.3 client closure is 7,013 code lines: `client/{hs,tls13}.rs`, `tls13/`, `common_state.rs`, `conn/`, the
  deframer and `hash_hs.rs`.
- Impact: 969M downloads (219M in the last 90 days).

**Churn.** 679 commits on the core in 12 months (1,201 in 36). Main differs from 0.23.45 by about +14.6K/−10.8K lines
in 33 core files; this is unreleased.

**RUSTSEC-2026-0285 / GHSA-2mjx-qc3c-rqvc** (2026-09-14; affected 0.23.13–0.23.44).
- TLS 1.3 handshake messages were accepted at the wrong encryption level when they followed a key-changing message in
  the same record. For example, a plaintext EncryptedExtensions packed with the ServerHello was accepted.
- RFC 8446 §5.1 requires `unexpected_message`. Go had the same bug, CVE-2025-61730.
- It entered with the 0.23.13 deframer rewrite (2024-09-10), which also caused the network-reachable panic
  RUSTSEC-2024-0399.
- Fix: `f9d4ee92` on `rel-0.23`, `98456aea` on main: 'Handshake "alignment" check covers previously-received
  messages'.

**The same release (0.23.45) also fixed three HRR state-machine violations** (RFC 8446 §4.1.2/§4.1.4):
- `9fafe6dd`: a second ClientHello that drops pre_shared_key.
- `185a063b`: a second ClientHello that changes the cipher suite.
- `e553a7a7`: the server offered TLS 1.2 after an HRR.

**The wave of RFC-conformance fixes on main from Jul to Oct 2026.** Several contributors. Each one is "accepted what
the RFC forbids".
- Cipher suites:
  - `035b26f7`: the client accepted a ServerHello cipher suite it had not offered in the current ClientHello.
  - `7a8e2a11`: protocol check in suite selection, "effectively reverts 3c78e2c1".
- Misplaced extensions: `27b048a9` (TLS 1.3 ServerHello) and `86205ca1` (EncryptedExtensions).
- `c566ba12`: a ServerHello that does not echo legacy_session_id.
- `370b1336`: change_cipher_spec inside a protected record (RFC 9846 §5).
- `e2036f27`: non-empty certificate_request_context.
- `015713a3`: non-empty renegotiation_info in an initial handshake (RFC 5746; the TLS 1.2 code parsed it but never
  checked it).
- `7a71ad82`: ECH outer server name after rejection.
- Trailing data in sessions, `EchConfigList` and compressed certificates.
- `ec28c3c3`: HPKE sequence-number wraparound.
- `5836995a`: a reachable `Error::Unreachable`.

**ECH ordering (`7dcbe4c1`, 2026-10-01, main only).**
- After the Finished exchange, the client called `start_traffic()` *before* checking whether the server had rejected
  ECH.
- The server is then authenticated only for the ECH config's `public_name`, so the fix moves the check earlier.
- The old order dates from the initial ECH client support (`cadd9a8a`, 2024-06-12). It is still present on `rel-0.23`
  at 0.23.45 (`client/tls13.rs:1429-1437`); see lead L2.

**Recent large changes.**
- Unreleased 0.24 API rework: a new `StateMachine::handle(input, output)` and split-mode traffic halves.
- Kernel-TLS API (2025).
- ECH client (2024) with GREASE and HRR interactions (2026).
- X25519MLKEM768 (0.23.22) and ML-DSA (0.23.44).

**Testing and spec.**
- BoGo runs in CI, and rustls is in OSS-Fuzz.
- TLS 1.3 has rich protocol-level models: Tamarin, ProVerif, miTLS/F*. These are spec sources and supporting evidence
  under §1 criterion 3. We would still prove our spec's safety.
- No public code-level proof of the rustls handshake found.

**Fit: 4.**
- Sans-IO, with `#![forbid(unsafe_code)]` (`lib.rs`) and no `async`.
- `Mutex` appears only in the session caches (`client/handy.rs:72`, `server/handy.rs:39`) and in the new split-mode
  `conn/split.rs`. All are mechanisms or host.
- Costs:
  - handshake states are `Box<dyn State>` trait objects, which Verus handles poorly, so they become an enum in the
    port, recorded as a T-ledger change;
  - crypto must be abstracted behind the `CryptoProvider` traits;
  - main is a moving target, so 0.23.x is the stable choice and main the one with more bugs.
- Safety properties:
  - each handshake message is accepted only in a state and epoch where RFC 8446 Appendix A allows it;
  - negotiated parameters are among those offered;
  - application data is released only after the peer is authenticated for the intended name (ECH included);
  - key changes align with record boundaries.

**Scores.**
- H=4: the history is short, but the 2026 rate is high and all of it is our class.
- C=5.
- X=5.
- Fit=4.

## 5. noq: n0's QUIC fork with multipath (measured at `5af2505d`, 2026-10-02)

**Identity and core.**
- `n0-computer/noq` is a fork of quinn, also mirrored as `n0-computer/quinn`. It is published as `noq-proto` (2.3M
  downloads, 1.9M in the last 90 days) and used by iroh 1.x.
- It implements draft-ietf-quic-multipath: per-path packet-number spaces, PATH_ABANDON, PATH_CIDS_BLOCKED, and
  OBSERVED_ADDR.
- `noq-proto/src` is 31,406 code lines; quinn-proto is 19.8K.

**Fork and churn.**
- Forked 2024-06-21 and renamed to noq in #461 (2026-02-27). Merges from upstream continue; the latest merge base is
  2026-06-22.
- Diff against upstream `quinn-proto/src`: 63 files, +32,885/−9,270. That includes BBR3, NAT traversal and the
  multipath tests.
- noq-only, non-merge commits on the proto path: 470 in 12 months, 167 of them fixes; 652 and 191 since the fork. These
  figures come from the g1 sub-report.
- The whole repo, merges included, has 917 commits in 12 months.
- Multipath work started in 2025-01 (#30, #39, #45).

**Multipath-specific fixes.**
- `52a50004`: discard stale abandoned-path packets.
- `cc44e084`: ignore PATH_RESPONSE once the path is abandoned.
- `8ca5916d`: ignore PATH_CIDS_BLOCKED for abandoned paths.
- `b9b9fcf0`: move pending path responses into the packet-number space.
- `898cea7d`: coalesced datagram tail for an unknown path.
- `883ca63f`: a double-emitted `Draining` event underflowed `active_connections`.
- `64f85b1c`: an unordered-read panic.

**Earlier multipath safety fixes** (from the g1 sub-report): #520 (packets of previous paths not ignored), #519 (ACKs
for abandoned paths), #443 (path-response validity), #330 (frames sent on a non-validated path), #431 and #242 (CID
panics).

**Open issues.**
- #807 (2026-09-20): "poll_transmit panics with 'one path exists' when a connection outlives its last path". Crash.
- #367: no room reserved for PATH_ACKs and CONNECTION_CLOSE in close packets; only a `debug_assert` guards it.
- #799: PATH_ACKs are sent on whichever path transmits first.
- #512: PTO fires for an abandoned path.
- #591: "Space and four-tuple state are in the wrong location". Design.

**External evidence.** The spec is an IETF draft and a moving target. That costs spec stability but is the source of
the bugs. No GHSAs on the repo. No public code-level proof found.

**Fit: 3.** Same shape as quinn-proto (no `async`; 8 `unsafe` hits), but 1.6× the size, and its users are iroh's.

**Scores.**
- H=4.
- C=5.
- X=5.
- Fit=3.

## 6. neqo-transport (measured at `ea3f3d79`, 2026-10-02)

**Core.**
- `neqo-transport/src` is 31,702 code lines.
- No `unsafe`; single-threaded `Rc<RefCell>` (58 uses), which is not shared memory under §2.
- It ships in Firefox, so its impact is not a crates.io figure.

**Churn and fixes.** 204 commits in 12 months (535 in 36); 77 fixes in 12 months (185 in 36), the highest in the QUIC
group.

**Advisories.** 8 GHSAs, all panic, overflow or allocation:
- GHSA-56c6-rfrf-rh4r: an `unreachable!` reachable in `addr_valid.rs`.
- GHSA-mfv9-vpqc-fc57: STOP_SENDING combined with STREAM panics.
- GHSA-jfv6-x22w-grhf: MAX_DATA above the varint maximum.
- GHSA-hvhj-4r52-8568: Retry underflow.

**A June 2026 wave of RFC 9000 conformance fixes.** Each one accepted what the spec forbids:
- #3731: RETIRE_CONNECTION_ID for an unissued sequence number.
- #3732: duplicate transport parameters.
- #3743: STREAM frames for the wrong unidirectional half.
- #3745: DATAGRAM when `max_datagram_frame_size` is 0.
- #3749: reserved header bits.
- #3775: PATH_RESPONSE or HANDSHAKE_DONE in 0-RTT.
- #3727: STREAMS_BLOCKED above 2^60.
- #3730: max_ack_delay of 2^14 or more.
- #3814 (2026-08): a server Initial carrying a token.
- #3893 (`d8403dae`, 2026-08-19): a duplicated new-key-phase packet re-triggered a key update. It panicked with
  assertions on, and with them off it ratcheted the key phase ahead. This is a state-machine safety bug.

**Large changes.** SCONE, ECN and PMTUD, ACK-rate work, and the reorganisation of `RecoveryToken`/`AckToken` in
2026-08/09.

**External evidence.** No public code-level proof found.

**Fit: 2.**
- No `unsafe` and no `async`.
- But the core is 32K lines.
- The stream layer aliases state through `Rc<RefCell>`, with 37–58 sites depending on how they are counted. Removing
  it would break the minimal-change port rule.

**Scores.**
- H=4.
- C=4.
- X=5.
- Fit=2.

## 7. pingora (measured at `4487f7b`, 2026-09-11)

**Core.** `pingora-core/src/protocols/http` + `pingora-proxy/src` is 29,081 code lines; HTTP/1 is about 3.9K without
tests.

**Churn and fixes.** 149 commits in 12 months.

**Advisories.** Five, all safety except the DoS:
- RUSTSEC-2025-0037 / CVE-2025-4366: smuggling, the body not drained on a cache hit.
- RUSTSEC-2026-0033 / CVE-2026-2833: smuggling via a premature Upgrade.
- RUSTSEC-2026-0034 / CVE-2026-2835: HTTP/1.0 and Transfer-Encoding misparsing.
- RUSTSEC-2026-0035 / CVE-2026-2836: cache poisoning through the cache key.
- RUSTSEC-2025-0070: MadeYouReset (DoS).

**Follow-ups still landing.** `5bec405` reconcile Content-Length across H1 and H2 (RFC 9110 §8.6), `b90d420` reject
invalid H1 upgrade streams, `0c08149` reject CR/LF in `:path`, `ffab830` reject ambiguous authorities.

**Fit: 1.**
- 1,721 `async`/`.await`; I/O sits inside body parsing.
- The property that matters, framing agreement between the proxy and the upstream, spans components.

**Scores.**
- H=5.
- C=4.
- X=4.
- Fit=1.

## 8. openmls (measured at `4f407c45`, 2026-10-03)

**Core.** `openmls/src` is 46,308 code lines; `group/` is 16,302. Impact: 836K downloads (481K in the last 90 days).

**Churn and fixes.** On `group/`: 101 commits in 12 months (287 in 36); 24 fixes in 12 months (56 in 36).

**Advisories.**
- GHSA-qr9h-x63w-vqfm (2025-09-26): secret-tree key material was not updated in storage during message processing,
  weakening forward secrecy within an epoch. A **persistence-ordering** bug of the kind raft-rs's durable-certificate
  work targets.
- GHSA-8x3w-qj7j-gqhf (2026-02-04): membership and confirmation tags shorter than expected, or empty, were accepted.
- GHSA-rrmv-c79f-cf5r: deserialisation panic.
- GHSA-w62v-gv48-63rh: quadratic duplicate detection.

**2026 fixes** (RFC 9420 conformance):
- `94bf73a5`: missing signature-key uniqueness check.
- `00ef45ba`: own-sender decided by the secret tree's leaf.
- `58c6aeef`: GroupInfo signed with the old signer after a key rotation.
- `34222ef6`: `app_data_dictionary` immutability.
- `4db58832`: past-epoch retention kept the wrong epochs.
- `85452413`: `MAX_TREE_SIZE` off by one.

**Large change.** "Virtual clients" in Jul–Sep 2026, with an epoch-retention scheme that was reverted and redone
(`9142bfd7`, `5f1bc2af`).

**Fit: 3.**
- Sync: no `async` in `group/`.
- Spec: RFC 9420 plus published protocol-level analyses of MLS/TreeKEM, which are sources only.
- The group state machine is large and crypto-heavy, so the proof closure is the risk.
- No public code-level proof of openmls found.

**Scores.**
- H=4.
- C=4.
- X=4.
- Fit=3.

## 9. quiche (measured at `3fc9bc1`, 2026-10-02)

**Core and churn.** `quiche/src` is 41,115 code lines, H3 included. 139 commits in 12 months; 36 fixes in 12 months
(76 in 36).

**Advisories: 9 GHSAs.**
- GHSA-6m38-4r9r-5c4m and GHSA-2v9p-3p3h-w56j (2025-06): congestion-window growth from invalid or optimistic ACK
  ranges. An ACK-accounting bug: the endpoint accepted ACKs for packets never sent.
- GHSA-m3hh-f9gh-74c2: a CID-retirement infinite loop.
- GHSA-4q5x-gp38-rfp4 (2026-07): unbounded path-event queue.
- GHSA-mh64-ph39-mrc9: use-after-free in the FFI.

**Fixes outside the advisories.**
- `a64d972` (2026-09-17): connection flow-control double-counting from zero-length STREAM frames, which made two quiche
  peers raise a spurious FLOW_CONTROL_ERROR.
- `0a0d3bd` (2025-10-24): STOP_SENDING/RESET_STREAM credit.
- `8a1afd5` (2026-02): the bidi stream limit was inconsistent with the advertised value.
- `ce57b25` (2026-10-01): a duplicate RETIRE_CONNECTION_ID was treated as PROTOCOL_VIOLATION, open since 2024-08
  (#1833).
- `805e4a3`: lost MAX_DATA frames were not retransmitted.
- `65a85fb`: `tx_buffered` did not match the stream buffers.

**Open issues** from an Aug 2026 conformance sweep:
- #2675: ACKs accepted for rejected 0-RTT packets.
- #2676: stream state not reset after 0-RTT rejection.
- #2800 (2026-10-05): a pending FIN stranded after acknowledgement and retransmission.

**Prior work.**
- Prognosis (SIGCOMM 2021) learned models of quiche ([arXiv 2201.02577](https://arxiv.org/abs/2201.02577)).
- QUICtester (arXiv 2505.12690) and MerCuriuzz (NDSS 2026) report quiche findings, according to the g1 sub-report.
- All of this is testing, not code-level verification.

**Fit: 2.**
- Without H3, FFI and tests, the core is 20.6K code lines (g1 count).
- `lib.rs` is a 5K-code monolithic `Connection`.
- Most of the 107 `unsafe` sit in the BoringSSL FFI next to it.

**Scores.**
- H=5.
- C=3.
- X=4.
- Fit=2.

## 10. libp2p-gossipsub (measured at `4c083786`, 2026-10-03)

**Core.** `protocols/gossipsub/src` is 9,447 code lines. Impact: 8.7M downloads; used by Ethereum consensus clients
(Lighthouse) and Substrate.

**Churn and fixes.** 43 commits in 12 months (126 in 36); 16 fixes in 12 months (50 in 36).

**Advisories.**
- GHSA-xqmp-fxgv-xvq5 and GHSA-gc42-3jg7-rxr2 (2026-03): PRUNE backoff `Instant`/`Duration` overflow. Remote panics.
- GHSA-g3g5-x568-qvqx (2026-09-05): unbounded GRAFT topics.

**Safety-relevant fixes.**
- `e0e60375`: the mesh could exceed `mesh_n_high`. Invariant violation.
- `a753ab0a`: underflow when shuffling peers after a prune.
- `642755bf`: missing message-id truncation.
- `ba75f82a`: the `key` field was not rejected in anonymous validation mode.
- Partial-messages bugs (2026-04): full messages forwarded to peers that asked for partials (`fc429676`), and IHAVE
  handled for partial peers (`f4cf4bf7`).

**Large changes.** The partial-messages extension (`aa7a9ec2`, 2026-03-26, followed by a series) and IDONTWANT (v1.2).

**Fit: 4.**
- A sequential `NetworkBehaviour` with the handler as host, the same shape as `../libp2p-kad.md`, and no `async`
  outside tests.
- `queue.rs` shares a priority send queue with the handler (`Arc<Mutex<SharedInner>>`, `Arc<AtomicUsize>`). Under §2
  that is a mechanism, but the IDONTWANT path *removes* queued messages, which is a protocol decision inside the
  mechanism and must be checked.
- Spec: the libp2p gossipsub v1.0–v1.2 documents. They are more prescriptive than kad's. Peer scoring is heuristic and
  falls outside a safety spec.
- Safety properties:
  - mesh bounds;
  - no GRAFT accepted during backoff;
  - a message forwarded at most once per peer, with IDONTWANT respected;
  - seen-cache deduplication.
- It is the same family as kad (criterion 9). Pick one.

**Scores.**
- H=4.
- C=4.
- X=3.
- Fit=4.

## 11. webrtc-rs `rtc` (measured at `81bf8210`, 2026-10-04)

**Identity and core.**
- `webrtc-rs/rtc` is the sans-IO rewrite. `webrtc-rs/webrtc` now includes it as a submodule, and the webrtc crate
  (7.5M downloads) is a thin async layer over it.
- Code lines: `rtc-sctp` 8,552, `rtc-dtls` 9,662, `rtc-ice` 3,552; the whole repo is 79.7K.
- rtc-sctp descends from the same code as sctp-proto.

**Churn and fixes.** 695 commits in 12 months; on sctp + dtls + ice, 44 fixes in 12 months.

**Recent fixes.**
- `e321a71f`: DTLS old-epoch non-handshake records after the handshake (2026-10-03).
- `f0e13db7`: DTLS retransmission of the last flight (RFC 6347 §4.2.4).
- `784e4640`, `a562fafe`, `6f3e398f`: PR-SCTP abandonment and timing.
- `2cf8324c`: a permanent zero-window deadlock (liveness).
- `1ed396f3`: ICE crashes from stale candidate indices.
- `5f979158`: crash on a short MAC.
- `ca0d1539`: SCTP chunk slicing.

**More fixes, from the g3 sub-report.**
- webrtc#816 / rtc#200 (2026-08-26): a stream reset dropped data already in the reassembly queue, about 10% loss on
  send-then-close.
- rtc#242: Rexmit chunks were abandoned at their first send. FORWARD-TSN then overtook in-flight DATA, and
  `max_retransmits=N` allowed only N−1 retransmissions (webrtc#916).

**Large change.** rtc#238 is an 18,549-line SCTP restructuring by an outside contributor. It separates message
lifetime, acknowledgement, delivery ownership and reset state. It was closed unmerged on 2026-09-14 and is landing in
pieces (#242 +2,398/−536, #253, #259).

**Old crates.** The old async crates (`sctp`, `dtls`, `ice`) were removed from webrtc master on 2026-01-31 and live on
only in the `v0.17.x` branch.

**Fit: 4.** Sans-IO; rtc-sctp has no `unsafe`, locks or `async`, and its only `Arc` is immutable configuration. Spec:
RFC 9260, 3758, 6525 (SCTP) and RFC 6347/9147 (DTLS). It is younger, smaller in users, and in mid-rewrite.

**Scores.**
- H=4.
- C=5.
- X=5.
- Fit=4.

Lead L5 (§13) compares it with sctp-proto.

## 12. Brief notes on the rest

- **hyper HTTP/1** (`0d474402`).
  - Fixes: 26 in 12 months, 41 in 36.
  - 2026 framing fixes: #4124 (Content-Length kept when it came before Transfer-Encoding; smuggling class), #4147
    (`\n\r\n` missed only in the partial-read fast path, so splitting the input changes the result, like
    ureq-proto #9), #4152.
  - Open #4176: (KeepAlive, Body) is a terminal state.
  - Fit 2: poll-based `Buffered<I>` and `MaybeUninit` `unsafe` in `role.rs`. ureq-proto (§4.5) remains the better
    HTTP/1 target.
- **Firezone snownet** (`0e98bda2`).
  - 6,568 code lines; no `async`, no `unsafe`, `handle_timeout`/`poll_transmit`/`poll_event` style.
  - It composes a TURN client (RFC 8656 allocations, permissions, channel bindings), str0m's ICE agent and a boringtun
    fork.
  - Recent fixes: forget the old session on a key change (#15526), drop the ufrag mapping of failed connections
    (#15027), migrate ICE-less connections after roaming (#13963), reset the TURN keep-alive (#12506).
  - The cleanest code shape in the slice. The bug record is moderate and mostly about connection lifecycle (L14),
    partly liveness.
  - The spec has to be assembled from TURN (RFC 8656), ICE (RFC 8445) and the WireGuard whitepaper. Firezone already
    runs fuzzing and proptest state-machine suites on `tunnel`.
  - Firezone has 9.1K stars and ships commercial clients.
  - Safety candidates: a TURN channel number never bound to two peers within its lifetime; WireGuard session indices
    never confused across a peer's key change.
- **boringtun.**
  - Upstream (`6dcc889`) has had no noise-module fixes in 36 months. Open #495 (2026-08-29): 0.7.1 sessions go
    "one-way deaf" 15–30 s after the handshake. Not root-caused.
  - The Firezone fork (`firezone/boringtun`, 196 commits ahead) fixed WireGuard timer and session rules: spurious
    rekeys, duplicate handshakes, sending on an expiring session, passive keepalive. It also removed the `Session`
    mutex and atomics.
  - A 2.3K-line sans-IO `Tunn` with a whitepaper spec and protocol-level Tamarin and CryptoVerif models as sources.
    The best-fit small target in the P2P group; its bug record is the fork's own.
  - Upstream likely still has the deviations the fork fixed (lead, g4).
- **maghemite** (`a070c58c`).
  - RIB silent path loss #649, fixed by `0e2fea5` (2026-03).
  - Open BFD cluster #860–#865: discriminators, Poll, Demand mode, receive validation.
  - #405: all NLRI dropped on one bad prefix.
  - Fit 2: a per-session FSM thread with state in `Arc<Mutex<_>>` (bgp has 110 `Mutex`). Keep it for the multi-threaded
    follow-up (§4.9). BFD, at 1.6K lines, is the cleanest slice.
- **str0m** (`393a3d23`).
  - 51K code lines; 56 fixes in 12 months (150 in 36).
  - SCTP stream reset and reuse (#1010, which paired with sctp-proto #54), RTCP loss-fraction wraparound (#1065), a
    DTLS timeout loop (`98d3b401`), SDP and RTCP parser panics (#983, #988).
- **sctp-proto** (`4f36eb8`, the repo is now `algesten/sctp-proto`). New since §4.2:
  - #56 (2026-08-21) bounds the FORWARD-TSN cumulative advance;
  - #59 (2026-09-18) INIT/INIT-ACK trailing empty parameters;
  - Supported Address Types handling (2026-09-27).
  - 9 fixes in 12 months, 12 in 36.
  - rtc-sctp shares its lineage, so rtc's 2026 fixes are a map of where sctp-proto may still be wrong. Leads L10 and
    L11 follow this map.
  - str0m #977 (open since 2026-06-17) weighs a move to dcSCTP, because Firefox has moved. That is the maintenance
    risk §4.2 already names.
- **webrtc/dcsctp** (`bdd357e`, g3 sub-report).
  - A Rust dcSCTP by the Google WebRTC team, created 2025-01, now used by Firefox. 34 stars.
  - Its core (tx/rx/socket) is about 6.1K physical lines: sans-IO, no `unsafe`, locks or `async` outside `ffi.rs`.
  - 11 fixes in 12 months.
  - The cleanest SCTP target, but less likely to hold bugs than sctp-proto or rtc-sctp. If str0m moves to it, it
    becomes the natural replacement subject for §4.2.
- **algesten/dimpl** (g3 sub-report). Sans-IO DTLS 1.2/1.3 used by str0m, with 28 fixes in 12 months.
  Crypto-heavy, and the handshake core is about 17K physical lines.
- **holo** (`d29fe095`). BGP fixes: policy evaluation semantics (`c17720ff`), next-hop-self (`05366ec5`), the Partial
  flag (`52b04f3`), eBGP teardown on subnet loss (`96351c9d`). IS-IS TLV off-by-one (`edcc93f2`). Shape good, users
  unclear (§4.9).
- **rmqtt** (`57eb853`).
  - A Sep 2026 run of MQTT v5 conformance fixes: topic alias above the maximum (`f4715c3`), owed PUBREL re-sent after
    expiry (`6927638`), Will publication (`cd6f56e`), session takeover (`ad65cac`).
  - Async everywhere (956 hits) and a broker with shared state. Fit 1.
- **s2n-quic** (`b0a09202`).
  - 6 DoS GHSAs (latest GHSA-5rw2-6x5m-v22x, 2026-09-22, Retry).
  - `9df0c649` (2026-09-24): connection flow-control credits not released on STOP_SENDING (#3093).
  - `846183ca`: one extra failed decryption beyond the RFC limit.
  - Open Aug 2026 conformance issues: #3285 (CRYPTO in 0-RTT does not raise PROTOCOL_VIOLATION), #3267, #3260, #3263.
  - 24 `kani::proof` harnesses on varint, packet number, inet and frame code. Bounded component verification counts
    against criterion 8 for those pieces.
  - 542 duvet RFC annotations in the transport.
- **kube-runtime** (`1be7f0d9`).
  - Watcher pagination #1525 (missing objects), predicate filters dropping recreated objects (`f10b1c9`), the
    streaming-list vs list-watch inconsistency #1844.
  - Lead: `watcher.rs:636-641` drops a `Deleted` event during the initial watch with a "this is a bug" log, which would
    leave a stale object.
  - Spec: the informal list-watch contract. Anvil (OSDI 2024) models the Kubernetes API in Verus but trusts kube-rs.
- **iroh** socket and relay (`b4c8fc68`). The highest churn in P2P, but the decisions are in async actors. The
  protocol-heavy part is noq (§5).
- **rustybgp** (`783d6df`). Revived in 2026 by one author (632 of 723 commits; AI-assisted contribution rules were
  added). RFC 9494 LLGR and unnumbered BGP added in June. Async daemon, 54K lines. A churn signal, not a fit.
- **omicron reconfigurator** (`e1602fb0`).
  - The planner is a pure function `PlanningInput → Blueprint`.
  - Bugs are few: `090f7740`, don't reuse internal DNS subnets early; #10251, stale DNS overwrite in the executor.
  - No external spec.
- **rumqtt** (`e886a78`).
  - New open issues:
    - #1060: the v5 inflight counter leaks on a PUBREC failure. The g3 sub-report confirms it in code at
      `rumqttc/src/v5/state.rs:400-408`, which returns before decrementing `inflight`.
    - #1056: `clean()` keeps `collision`, a reconnect livelock. Fix PR #1058 is unmerged.
    - #1064: a topic of 65,536 bytes or more encodes to a different topic and payload.
    - #1069: rumqttd retained messages are lost on session resume.
  - No commits since 2026-05-01 (§4.8's maintenance concern stands).
  - Lead (g3): the v5 PUBACK failure-reason path (`v5/state.rs:364-372`) returns before `check_collision`, so a publish
    stashed on that packet id is never sent.
- **litep2p, async-nats, lapin, ntex-mqtt, linkerd2-proxy, h3.** Async cores, shared state, or few bugs; see the table.
- **libsignal** (`257105c5`).
  - SPQR / triple ratchet (2025-06) is a large change, but there are almost no fixes.
  - Cryspen reports ProVerif models of SPQR and translation of the Rust code to F* with hax on every change
    ([cryspen.com](https://cryspen.com/post/signal-spqr-verification/)). That fails criterion 8 for the SPQR part.
- **smoltcp** (`87b463f5`, counts only; excluded by criterion 8).
  - `tcp.rs`: 26 commits and 2 fixes in 12 months (63 and 12 in 36).
  - 2025–2026 TCP fixes: RST accepted on LISTEN (`c573e9b`), bytes outside the receive window (`f56ed8b`), challenge
    ACK in LAST-ACK (`816a4f9`), SACK sequence overflow (`25d4f7c`), out-of-window receive (`566128f`).

## 13. Concrete leads

None of these is reproduced. Each needs the four checks of §2 ("Bugs (7)") before it becomes evidence.

- **L1. hickory, NSEC3 opt-out insecure delegation without a closest-encloser proof.** See §1 lead A
  (`nsec3.rs:197-224`). If confirmed, a signed delegation could be marked Insecure from an ancestor's opt-out span.
  It is a sibling of GHSA-624w and `e0d7759f`. Cheapest check: a unit test with a hand-built NSEC3 set in the style of
  the existing `nsec3.rs` tests.
- **L2. rustls 0.23.x, ECH rejection checked after `start_traffic()`.**
  - Where: `rel-0.23:rustls/src/client/tls13.rs:1429-1437`; fixed on main by `7dcbe4c1` (2026-10-01), not backported
    as of 0.23.45.
  - What: `start_traffic(&mut cx.sendable_plaintext)` encrypts any application data the client buffered before the
    handshake completed. Only then does the code see `EchStatus::Rejected` and return the fatal alert.
  - To check: whether a caller that keeps flushing `write_tls` after the error, to deliver the alert, also sends the
    buffered data to a server authenticated only for `public_name`.
- **L3. rustls, other key-change boundaries.** RUSTSEC-2026-0285 was a proof token (`HandshakeAlignedProof`) guarded
  by the wrong predicate. The same token guards KeyUpdate, EndOfEarlyData and the HRR path, and the QUIC path
  (`quic.rs`) aligns separately. A ghost "epoch of each accepted message" makes these checks mechanical.
- **L4. One flow-control credit bug class in four QUIC stacks within a year.**
  - Fixes:
    - quiche `0a0d3bd` (2025-10-24, STOP_SENDING/RESET_STREAM credit) and `a64d972` (2026-09-17, zero-length STREAM
      double-counted);
    - quinn `10ba6970` (2026-09-09, credit counted twice for STOP_SENDING then RESET_STREAM);
    - s2n-quic `9df0c649` (2026-09-24, credit not released on STOP_SENDING);
    - neqo GHSA-mfv9-vpqc-fc57 (STOP_SENDING + STREAM panic).
  - noq forked from quinn before `10ba6970`. Whether it carries the fix was not checked.
  - The common invariant (connection credit = Σ max(final or highest offset) over streams, each credited once) is a
    natural ghost-log property, and a strong cross-implementation story.
- **L5. rtc-sctp lacks sctp-proto #56.**
  - Where: `rtc-sctp/src/association/mod.rs`, `handle_forward_tsn`.
  - What: a loop advances `peer_last_tsn` one TSN at a time up to the peer-supplied `new_cumulative_tsn`, which can be
    about 2^31 ahead. sctp-proto bounded this to the receive queue in #56.
  - Beyond the CPU cost: a FORWARD-TSN past any TSN the sender could have sent is accepted, contrary to RFC 3758 §3.6.
    Later legitimate DATA below the new cumulative TSN is then dropped as duplicate, which is data loss.
- **L6. noq ignores rather than rejects MAX_STREAM_DATA and STOP_SENDING above the stream limit.**
  - Where: `noq-proto/src/connection/streams/state.rs:851-864`. `ensure_remote` returns early when
    `id.index() >= max_remote`, with the comment "STOP_SENDING/MAX_STREAM_DATA do not [enforce this]".
  - This avoids quinn's GHSA-53rm DoS, but it silently accepts frames that RFC 9000 §4.6 says must close the
    connection with STREAM_LIMIT_ERROR. A conformance departure of low severity.
- **L7. h2, the `negative Window` assertion.** `flow_control.rs:211` is a release-mode `assert!`. Five leak fixes in
  2026 show the conservation invariant behind it is fragile. The open debug assertion #878 is in the same family.
  Proving `available + in_flight == target` either closes the question or yields a crash input.
- **L8. noq #807.** An open panic, "one path exists", when a connection outlives its last path. It is in the same area
  as the abandoned-path fixes listed in §5.
- **L9. kube-runtime.** A `Deleted` event during InitialWatch is dropped (`watcher.rs:636-641`), which would leave a
  stale cache.
- **L10. sctp-proto still has the PR-SCTP "Rexmit" abandonment bug that rtc fixed in #242 (2026-09-20).** Checked in
  the code at `4f36eb8`, the case-study commit of §4.2. Not reproduced.
  - On first transmission `c.nsent = 1` (`src/association/mod.rs:4096`), and `check_partial_reliability_status` runs
    immediately (`:4098`). It abandons when `nsent >= reliability_value` (`:3999-4001`).
  - So a data channel with `maxRetransmits = N` gets N−1 retransmissions, and with N ≤ 1 its chunks are marked
    abandoned while still in flight. FORWARD-TSN can then overtake DATA that was never retransmitted.
  - The fast-retransmit path increments `nsent` (`:3686`), runs the check (`:3692`), and still pushes the chunk just
    abandoned (`:3699`).
  - RFC 3758 and RFC 8831 count *retransmissions*. This is "code departs from the protocol" inside the scope §4.2
    already planned (partial reliability), and a message lost that the spec says must be retransmitted.
  - **The cheapest new-bug candidate in the whole slice**: a unit test with `maxRetransmits = 1` and one dropped packet
    decides it.
- **L11. SACK handling pops before validating, in sctp-proto and rtc-sctp** (g3 sub-report; lines checked).
  - sctp-proto `src/association/mod.rs:3019`, `:3076`, `:3207` and rtc-sctp `:1793`, `:1847`, `:1993` return
    `ErrInflightQueueTsnPop`/`ErrTsnRequestNotExist` after the cumulative-ack pops have already mutated the inflight
    queue.
  - The caller then closes the association.
  - A malformed or redundant gap block therefore aborts the association with half-applied state. This is the abort
    form of webrtc#914's stall.
  - Whether the closing path is a legal response (RFC 9260 permits ABORT on protocol violation) or a remote kill switch
    depends on which inputs reach it. That is decided by the spec, which is what the proof would settle.
- **L12. quinn #2885 (open).** Ordered-then-unordered reads return stale duplicate data, and `RecvState::stop`
  underflows. Reported upstream, not reproduced here. A delivery-once invariant over the assembler excludes it.
- **L13. libp2p-relay server panic: TimedOut then Accepted** (g4 sub-report; a behaviour-level witness ran; the
  end-to-end timing is not reproduced).
  - Where: `protocols/relay/src/behaviour/handler.rs:837-862` at `4c083786`.
  - Sequence:
    - `poll` checks the old `active_reservation` timer *before* polling a pending renewal's accept future.
    - A renewal that arrives just before expiry therefore yields `ReservationTimedOut` and then
      `ReservationReqAccepted`.
    - On TimedOut the behaviour removes the connection, and the whole peer entry if it was the peer's only one
      (`behaviour.rs:661-668`).
    - The following Accepted hits `.expect("valid connection")` (`behaviour.rs:625`).
  - Witness: a scratch unit test feeding ConnectionEstablished → Accepted → TimedOut → Accepted panics at that line
    (`repro/libp2p-relay/relay-repro_lead.rs`, `relay-repro.log`).
  - This is a handler-to-behaviour message-order invariant, which is the composition (N logs plus FIFO) that the
    method already handles for Timely.
  - The remote peer controls the renewal timing.
- **L14. Firezone's "stale state across re-key, roam or reconnect" family** (#15526, #15027, #9885 channel data from
  an old TURN allocation, #13963). A ghost epoch per connection and per allocation would state the missing invariant.
  No specific open instance has been identified.
- **L15. litep2p notification protocol.** About 20 `debug_assert!(false)` "invalid state" arms in
  `src/protocol/notification/mod.rs` (e.g. lines 371, 397, 536, 615, 839, 1278) turn into silent wrong transitions in
  release builds (g4). This is a reachability question a proof would answer, but the async shape makes the port poor.

## 14. What this slice adds to the selection

- **The 2026 advisory waves.** Several of these codebases were swept by outside auditors in 2026:
  - hickory: 38 GHSAs on 2026-09-03;
  - quinn: 11 GHSAs, eight of them between Aug and Sep;
  - rustls: about 25 conformance fixes from Jul to Oct;
  - neqo: about 12 in June;
  - rmqtt: about 10 in September.
  
  The single-message "accepts a malformed or forbidden input" bugs are being harvested fast. A new finding by us is
  therefore more likely in **cross-message invariants**: flow-control conservation (L4, L7), epoch alignment (L3),
  stream-limit accounting (L6), and persistence ordering (openmls GHSA-qr9h). Those are exactly what ghost logs make
  explicit.
- **h2 should be reconsidered.** §4.9 rejected it for shared state. The state is one coarse monitor, the core is 5K
  lines, and the bug density is the highest in the slice.
- **rustls is a stronger option than any QUIC stack for "a popular sans-IO protocol core".** It is smaller per
  property, has a spec with existing formal models as sources, has fresh bugs of our class, and has more users.
  Quinn's stream subsystem remains the alternative to SCTP (§4.9).
- **For the sctp-proto case study already chosen (§4.2), this slice yields two concrete pre-port targets.**
  - L10, the Rexmit off-by-one: checkable with one unit test, and inside the planned partial-reliability scope.
  - L11, SACK pop before validation.
  - Both are siblings of fixes the webrtc-rs `rtc` rewrite made in 2026. rtc-sctp in turn lacks sctp-proto's #56 (L5),
    so the two forks are each other's bug oracle.
- **Fit-first options with moderate bug records:** the Firezone boringtun fork with snownet, gossipsub,
  libp2p relay + dcutr (L13), and the webrtc-rs `rtc` SCTP/DTLS rewrite.

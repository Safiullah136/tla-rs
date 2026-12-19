# smoltcp-rs/smoltcp — case-study suitability (popular slot)

Clone: `scratchpad/repos/smoltcp`, HEAD
`efcba2efc87b6dcc8a2953de5768dbcc83b8fac6` (2026-08-18, merge of #1198). History
was un-shallowed (`git fetch --unshallow --filter=blob:none`) for the age
numbers in §9. All `cloc`/grep numbers were run in that checkout.

## 1. Identity

- https://github.com/smoltcp-rs/smoltcp — "a smol tcp/ip stack": a standalone,
  **event-driven, `no_std`, zero-allocation** TCP/IP stack (Ethernet/IP/6LoWPAN,
  IPv4+IPv6, TCP/UDP/ICMP/DHCP/DNS/RPL).
- `gh api repos/smoltcp-rs/smoltcp`: **4,592 stars**, 560 forks, 61 watchers,
  106 open issues, `archived: false`, created 2016-12-02, `pushed_at 2026-08-18`.
- crates.io: **7,895,957 all-time / 1,582,829 recent downloads**, latest
  **0.14.0** (2026-08-17), **105 reverse dependencies**. This is the **most
  downloaded** system in the whole survey (raft-rs `raft`: 152,509 recent;
  openraft: 717,869; LDK `lightning`: 312,793).
- **Production users** (verified): **Redox OS** — its entire userspace network
  stack (`redox-os/netstack` README: "This repository contains the networking
  stack for Redox OS. It makes use of smoltcp"; Redox keeps a fork at
  `gitlab.redox-os.org/redox-os/smoltcp`); **embassy-net**, the async embedded
  network stack, is a thin layer over smoltcp; **esp-wifi** (Espressif ESP32
  Rust); **stm32h7xx-hal** (547,693 downloads) and **stm32-hal2**;
  **ethercrab** (EtherCAT); **Wasmer**'s `virtual-net`; **shadowsocks-rs**;
  **RustyHermit/Hermit** unikernel.
  *Corrections to the brief*: **Tock does not use smoltcp** (own 15.4/Thread
  stack) and **Firecracker does not either** (in-tree `dumbo` micro-TCP for MMDS).
- Language: pure Rust. `cloc src` = **44,926 code lines / 95 files** (tests
  colocated); `tests/` adds 535, `fuzz/` 481.

## 2. Core protocol module(s)

**`src/socket/tcp.rs` — 9,875 raw lines, of which the inline `mod test` starts
at line 2,919.** So the **TCP state machine core is ~2,900 lines** and the
remaining **6,957 lines are tests (217 `fn`s)** — a **2.4 : 1 test : core
ratio inside a single file**.

Supporting files: `src/wire/tcp.rs` 1,467 (segment parse/emit),
`src/storage/ring_buffer.rs` 803 (send/recv byte buffers),
`src/storage/assembler.rs` 706 (out-of-order segment reassembly),
`src/socket/tcp/congestion.rs` 106 + `congestion/{reno,cubic}.rs`,
`src/iface/interface/tcp.rs` **58** (demux), `src/iface/interface/mod.rs` 1,439
(IP layer, host).

`cloc` on `socket/tcp.rs + wire/tcp.rs + iface/interface/{mod,tcp}.rs` =
**10,271 code lines**, but that includes the test module; the honest
**verification target is ≈ 2,900 (socket) + 706 (assembler) + 803 (ring buffer)
≈ 4,400 lines**, with `wire/tcp.rs` treated as trusted marshalling.

**Is it a `process(&mut self, ip_repr, tcp_repr) -> Option<reply>` state
machine? YES — literally.** `src/socket/tcp.rs:1585`:

```rust
pub(crate) fn process(
    &mut self, cx: &mut Context, ip_repr: &IpRepr, repr: &TcpRepr,
) -> Option<(IpRepr, TcpRepr<'static>)>
```

with a guard `accepts(&self, cx, ip_repr, repr) -> bool` (line 1555) and an
egress side `dispatch<F, E>(&mut self, cx, emit: F) -> Result<(), E>` (line
2433) where `F: FnOnce(&mut Context, PacketMeta, (IpRepr, TcpRepr)) -> Result<(), E>`,
plus `poll_at(&self, cx) -> PollAt` (line 2860). **This is exactly raft-rs's
`step`/`ready`/`tick` triple**, and it is cleaner: `process` returns *at most one*
reply as a value, not a queue.

The demux layer is 58 lines and trivially separable
(`src/iface/interface/tcp.rs`):

```rust
for tcp_socket in sockets.items_mut().filter_map(|i| Socket::downcast_mut(&mut i.socket)) {
    if tcp_socket.accepts(self, &ip_repr, &tcp_repr) {
        return tcp_socket.process(self, &ip_repr, &tcp_repr)
            .map(|(ip, tcp)| Packet::new(ip, IpPayload::Tcp(tcp)));
    }
}
```

`State` is the canonical RFC 793/9293 11-state enum (`Closed, Listen, SynSent,
SynReceived, Established, FinWait1, FinWait2, CloseWait, Closing, LastAck,
TimeWait`), and the body of `process` is one `match (self.state, control)` with
**~26 arms** — i.e. it is already written as a next-state relation.

## 3. Code-shape metrics

Measured on the **non-test** part of `src/socket/tcp.rs`
(`head -2918 src/socket/tcp.rs > /tmp/tcpcore.rs`; grep counts on that file):

| metric | count |
|---|---|
| `async fn` | **0** |
| `.await` | **0** |
| `tokio::` / `futures::` | **0 / 0** |
| `unsafe` | **0** |
| `Atomic*` | **0** |
| `Ordering::` | **0** |
| `Arc<` / `Mutex` / `RwLock` | **0 / 0 / 0** |
| `Vec<` | **0** (uses `managed::ManagedSlice`) |
| `HashMap` / `BTreeMap` | **0 / 0** — no iteration-order hazard anywhere |
| `dyn` | **0** |
| `unwrap()` | **5** |
| `.expect(` | **0** |
| `panic!` | 2 |
| `assert!` / `debug_assert*` | 5 / 5 |
| crypto (`sha`/`blake`/`ed25519`/`ring`) | **0** |
| serde | **0** |
| `Waker` | 10 (`async` feature; opt-in, host-side) |

Whole crate: **`src/lib.rs:2` is `#![deny(unsafe_code)]`**. The only files with
`unsafe` are `src/phy/sys/{bpf,raw_socket,tuntap_interface,mod}.rs` (Linux/BSD
device drivers, i.e. host I/O outside the verified region) and `src/rand.rs`
(one `#![allow(unsafe_code)]`). Crate-wide `Atomic*` = **0**; the 14
`Ordering::` hits are all `core::cmp::Ordering` in `iface/rpl/lollipop.rs`.

TODO/FIXME in the core: **three**, none protocol-relevant
(a doc-comment `todo!()`, "TODO: When flow control is implemented", and a
test-config TODO).

**This is the best code shape of any candidate in either survey round** — better
than raft-rs's, because it is additionally allocation-free and `HashMap`-free.

RFC citations in the file (`grep -oE 'RFC ?[0-9]{3,4}'`): RFC 9293 ×11,
RFC 6298 ×11 (RTO), RFC 1323 ×7 / 7323 ×1 (window scale + timestamps),
RFC 5961 ×6 (blind in-window attack mitigations), RFC 2018 ×6 (SACK),
RFC 793 ×5, RFC 1122 ×4, RFC 5681, 6691, 7414. So the code is written *against*
the RFCs, clause by clause — the ideal situation for writing an atomic spec.

## 4. Spec & proof availability

**Nobody has ever proven a TCP implementation correct.** That is the headline,
and it is well-documented:

- **Netsem / Bishop et al. (HOL4)** — https://github.com/rems-project/netsem,
  https://www.cl.cam.ac.uk/~pes20/Netsem/. **386 typeset pages, 25,800 lines of
  HOL** (~2/3 comments ⇒ ~9,000 lines of HOL). A **host labelled transition
  system of 194 rules** (148 for Sockets API calls, 46 for segment
  send/receive/internal), **plus** a service-level spec (bidirectional byte
  stream) **plus** a testable abstraction function between them. Validated
  against several thousand traces from FreeBSD 4.6, Linux 2.4.20, WinXP SP1;
  142 of 194 rules covered. **It is a test oracle, not a proof** — SIGCOMM'05
  §1.8 "Non-goals" says so verbatim: *"(1) Prove correctness of the TCP
  protocol… we conjecture that such a proof would be possible, but it would be a
  separate multi-person-year project… (2) Prove correctness of any particular
  implementation… though **it might be viable for clean-slate implementations in
  semantically simpler languages**."* The only machine-checked theorems are
  per-trace membership. JACM 2019: doi 10.1145/3243650.
  **Our project is literally their non-goal (2), and Rust is their "semantically
  simpler language".**
- **RFC 9293 (2022)**, 5,576 lines. §3.3.2 + Figure 5 give the 11-state diagram,
  but the RFC disclaims it: *"NOTA BENE: This diagram is only a summary and must
  not be taken as the total specification."* The normative content is the prose
  segment-processing rules in **§3.10.7.x**. No machine-readable artifact beyond
  the XML source.
- **TLA+**: `tlaplus/Examples/specifications/tcp/tcp.tla` — **330 lines**
  (~286 non-blank), by Markus Kuppe, April 2024, referencing RFC 9293. Covers
  all 11 states, active/passive open, OPEN/CLOSE/SEND, RST from any state.
  **Explicitly abstracts away sequence numbers**; no data transfer, no
  retransmission. Invariant: when no messages are in flight, if one peer is
  ESTABLISHED so is the other. Usable as a *connection-state skeleton only*.
- **Ivy: no TCP spec exists.** (The Ivy QUIC work — McMillan & Zuck, SIGCOMM'19,
  arXiv:2503.01374 — is real, but TCP appears in the Ivy docs only as a
  pedagogical analogy.)
- **Coq/Isabelle: none.** The Narcissus/Fiat work is encoding-only.
- **The one real proof-shaped precedent**: M. A. S. Smith, *Formal Verification
  of Communication Protocols*, FORTE/FDT IX 1996, and MIT PhD 1997 — TCP as a
  timed automaton, service spec as an untimed automaton, **invariants +
  simulation relation**, safety property = the **reliable ordered byte-stream
  service**. Hand proof, not machine-checked. This is the shape our spec should
  take.
- **Coloured Petri Nets**: Billington & Han, *Sci. Comput. Program.* 2015 — CPN
  model of TCP+window scaling, **state-space analysis** (found a deadlock in
  connection management). Model checking, not deductive.
- **The closest prior art, and the paper to beat**: **AdaCore/Oryx,
  "Layered Formal Verification of a TCP Stack"** (Cluzel, Georgiou, Moy, Zeller)
  on **CycloneTCP** (production C). **25 % of the TCP-implementing functions
  rewritten in SPARK** (`AdaCore/Http_Cyclone`); proved (a) absence of run-time
  errors and (b) that the code *"respects the transitions of the TCP state
  machine, specified in RFC 793"* — **not** functional correctness. Their method
  is startlingly close to ours: a **ghost projection function `Model(Sock)`**
  keeping only verification-relevant socket fields, with postconditions written
  as `Model(Sock) = Model(Sock)'Old with delta State => …`; concurrency replaced
  by a **sequential ghost function unrolled exactly 3 times** ("the maximum path
  between two states of the TCP automaton not requiring user interaction has
  size three"); KLEE symbolic execution to extract contracts for the unverified
  C below. GNATprove runs in **10 minutes**. **Bugs found: 2** — a memory leak,
  and a **protocol violation**: illegal transitions `CLOSE-WAIT → FIN-WAIT-1`
  and `CLOSED → FIN-WAIT-1` in the shutdown path. They state: *"To the best of
  our knowledge, no prior work attempted to formally verify an implementation of
  TCP."*
- Our repo: nothing reusable (Raft only). **We would write the spec.** The
  realistic construction: the 11-state skeleton from `tcp.tla` (330 lines),
  the segment-level rule structure and the two-level (protocol / service)
  architecture with an abstraction function from Netsem's host LTS, the
  normative content from RFC 9293 §3.10.7.x, and the ghost-projection idiom from
  the AdaCore paper.

**Safety property.** Two levels, both crisp:
- *Protocol level* (what AdaCore proved, and the minimum): **only RFC-legal
  state transitions occur**, and every emitted segment is one the RFC permits
  in the current state.
- *Service level* (what Smith proved by hand, and what would be the real
  contribution): **the byte stream delivered to the application is a prefix of
  the byte stream the peer sent** — reliable, ordered, no duplication, no
  gaps — under a lossy/reordering/duplicating channel. This is a genuine
  refinement statement and is exactly what our ghost-log machinery expresses.

**Composition note.** TCP is 2-party, not N-node quorum. Our composition theorem
still applies, with the "cluster" being {smoltcp endpoint, spec-conforming peer,
lossy channel}: model *both* endpoints with the same atomic spec and prove the
service-level property of the pair. This is a legitimate and even cleaner use of
the machinery than Raft's quorum argument — but it does mean the peer is an
assumption, not a verified artifact.

## 5. Bug list (smoltcp is not in Specula's Table 1; this is the upstream record)

**No Specula entry.** Upstream bug supply, from GitHub issues:

**Open, and squarely state-machine / RFC-conformance:**

| # | bug | class | our method? |
|---|---|---|---|
| **#815** | *"Potential RFC non-conformance: RFC 9293 §3.10.7.4"* (open since 2023-07-17, filed by tiferrei of the Galois/UCL group). smoltcp **silently drops a SYN received in a synchronized state**; RFC 9293 §3.10.7.4 requires a challenge ACK or RST. **I confirmed this is still live at HEAD**: `src/socket/tcp.rs` has arms for `(Listen, Syn)` (1903) and `(SynSent, Syn)` (1952) but **no `(Established, Syn)` arm**, so it falls into the catch-all at ~2055: `_ => { net_debug!("unexpected packet {}", repr); return None; }` | **safety / conformance** | **Yes** — a spec action `RecvSynInSynchronized` requires an emitted challenge ACK; the code's segment emits nothing, so the ghost segment cannot close |
| **#851** | *"Listening TCP socket may accept RST destined for other socket"* (open since 2023-10-15). Two listeners each get a SYN; the client RSTs both; after the first RST one socket falls back to LISTEN and then **wrongly accepts the second RST**, wedging the other socket in SYN-RECEIVED retransmitting SYN+ACKs forever. Root cause is in `Socket::accepts` (`tcp.rs:1555`) | **safety** (segment acceptance predicate) | **Yes** — `accepts` is precisely the guard we must prove equals the spec's `SegmentBelongsTo` predicate |
| #1202 | `set_timeout` incorrectly aborts idle connections (2026-08-29), contradicting documented behaviour and RFC 5482 | safety-adjacent | partly (needs timeouts in the spec) |
| #836, #594, #1097, #1120 | stuck retransmission; unaddressable packet clogs TX; poll after abort; SYN-retransmission relied on when connections exceed sockets | liveness / DoS | mostly no |

**Closed, showing the recurring hazard class:**
#279 (*"tcp: mitigate illegal state transitions on simultaneous close"* — jumps
`FIN-WAIT-1 → CLOSING` **without ever sending a FIN**; maintainer comment:
*"The ideal fix is to follow RFC more closely… Instead, add another illegal
transition to fix the failures of a previous violation, in the spirit of all
good TCP stacks."*), **#1136** (SACK overflow panic from `SeqNumber` i32→usize
sign extension), **#1163** (sequence-number underflow), **#65** (retransmission
and send-offset overflow), **#1051** (crash in `window_to_update`), **#1079**
(bytes outside the receive window accepted), **#1058** (RST not accepted on
listening sockets), **#1069** (no RST when packet handled by raw socket),
**#953** / **#1023** (retransmit timer / RFC 6298 backoff), **#518** / **#500**
(window scaling), **#995** (SACK flag not set for client sockets).
Issue-search totals: `RST` 35 matches, `window bug` 20, `retransmission bug` 11.

**Prior verification / fuzzing effort — thin, and this matters:**
- In-repo `fuzz/fuzz_targets/` has exactly **5 targets**:
  `dhcp_header.rs`, `ieee802154_header.rs`, `iface.rs`, `packet_parser.rs`,
  `sixlowpan_packet.rs`. **There is NO TCP socket / state-machine fuzz target.**
  `cloc fuzz` = 481 code lines.
- **Not in OSS-Fuzz** (`api.github.com/repos/google/oss-fuzz/contents/projects/smoltcp`
  → 404).
- **Kani was attempted and stalled**: **PR #846** "Enrich unit tests with
  symbolic proofs", opened 2023-09-29 by Tiago Ferreira from branch
  `GaloisInc:feat/verification`, **+1,023 / −12 across 9 files, 39 commits**
  (`src/socket/tcp.rs` +705, `src/wire/tcp.rs` +268, a `verify.yaml` CI job).
  **Still open, `mergeable_state: dirty`, unmerged after ~3 years.** Its scope:
  wire-layer round-tripping plus TCP socket theorems for **only Closed, Listen
  and SYN-Received — 3 of 11 states**. No ESTABLISHED, no data transfer, no
  close sequence, no retransmission. Fork: `GaloisInc/smoltcp` (1 star, last
  pushed 2025-02-18).
- **No Prusti / Creusot / Verus work.** No academic paper verifies smoltcp; it
  appears only as a comparison target. (A search-engine summary claiming Kani
  verified smoltcp is wrong — the Kani paper's case studies are Firecracker,
  s2n-quic, Hifitime, Cedar, Rust stdlib, zerocopy, lading, x86_64, rust-sel4.)
- `tests/netsim.rs` (535 lines) is a **deterministic network simulator** with
  seeded loss (0–30 %), RTT and buffer sweeps, asserting *throughput snapshots*
  via `insta` — a performance regression harness, **not a safety oracle**.

## 6. Effort estimate for our pipeline

| stage | estimate | notes |
|---|---|---|
| **spec writing** | **4-7 wk** | the expensive stage. The 11-state skeleton is free (`tcp.tla`, 330 lines), but sequence-number arithmetic (mod-2³², window bounds, `SND.UNA/NXT/WND`, `RCV.NXT/WND`), the acceptance predicate, retransmission and the two-level (protocol + service) split with an abstraction function all have to be written. Netsem's 46 segment-level rules are the checklist. Realistic target: an atomic spec of ~25-35 actions covering §3.10.7.x, deliberately **excluding** congestion control (throughput, not safety) and TIME-WAIT timing |
| **safety proof** | **4-8 wk** | the service-level refinement ("delivered stream is a prefix of sent stream") over a lossy/reordering channel. The inductive invariant is the classic sliding-window one (`SND.UNA ≤ SND.NXT ≤ SND.UNA + SND.WND`, receive buffer ∪ assembler holes tile `[RCV.NXT, RCV.NXT+RCV.WND)`). No prior machine-checked instance exists, so no reuse — but also no competitor |
| **Verus port** | **2-3 wk** | ~4,400 LOC (socket 2,900 + assembler 706 + ring buffer 803). **0 async, 0 unsafe, 0 atomics, 0 alloc, 0 HashMap, 0 dyn, 5 `unwrap`, 0 `expect`.** The only real friction: `TcpSeqNumber` is `i32` with wrapping arithmetic (Verus needs explicit mod-2³² lemmas — and #1136/#1163 say this is where the bugs are), `ManagedSlice`/`RingBuffer` index reasoning, and `wire::TcpRepr` parse/emit as trusted `external_body` |
| **ghost-log instrumentation** | **1 wk** | one `process` + one `dispatch` + `poll_at`; the closed segment is exactly one `process` call returning `Option<reply>`. Simpler than raft-rs |
| **composition** | **1-2 wk** | 2-endpoint instead of N-node; reuse the schedule/routing machinery, restate the theorem for a pair |
| **total** | **≈ 3-5 months** | vs raft-rs's ~1 wk *given* a pre-existing spec+proof; the delta is entirely the spec+proof, which is a first-of-its-kind artifact |

## 7. Story value

- **Family: completely different from Raft.** Transport-layer, 2-party, sliding
  window, sequence numbers, timers. Maximum distance from consensus.
- **Notability: the largest measured user base in the survey** (7.9M downloads,
  1.58M recent, 105 reverse deps, Redox OS + embassy + Espressif + STM32 HALs).
  "The TCP stack Redox OS and embassy run on" is a sentence a reviewer
  immediately understands.
- **Specula overlap: none.** No direct comparison — but also no risk of being
  scooped by their numbers.
- **The prior-art gap is the strongest of any candidate**: Netsem explicitly
  declined the implementation proof as a multi-person-year project *and named
  our exact setting as the viable path*; AdaCore did 25 % of a C stack in SPARK
  and proved only state-transition legality; Kani on smoltcp stalled at 3 of 11
  states. **"First machine-checked safety proof of a production TCP
  implementation"** is a claim we could actually make.
- Bugs are safety-typed and **two are open, protocol-level, and still present at
  HEAD** (#815 confirmed by me in the source; #851).

## 9. Bug-likelihood assessment — **3 / 5**

### Maturity signals
- **Age**: `src/socket/tcp.rs` first appeared **2016-12-18/20** (`git log
  --follow`), **369 commits** over ~10 years. The core connection state machine
  is old and settled.
- **Release status**: **0.14.0 — still 0.x after 10 years** (published
  2026-08-17). The maintainers do not claim stability.
- **Recent churn is in the wrong place for us**: the last 15 commits to
  `tcp.rs` are dominated by **congestion control** (`actually apply congestion
  control`, `fast re-transmit only send 1 segment`, `exempt fast retransmit from
  the cwnd checks`, `RTTEstimator differentiates between retransmits and RTO`,
  zero-window probe vs cwnd, degenerate remote MSS, segmentation offload). New
  code ⇒ higher bug density, but congestion control is a **throughput/liveness**
  concern our method cannot see. The safety-relevant sequence/state logic is not
  where the churn is.
- **Test suite vs core**: **6,957 test lines / 217 test `fn`s against ~2,900
  core lines (2.4 : 1)**, all deterministic in-process socket tests that drive
  `process`/`dispatch` directly. Very strong. Plus `tests/netsim.rs` (535 lines,
  seeded loss/RTT sweeps) — but that asserts *throughput snapshots*, not safety.
- **Fuzzing/model checking in CI**: **essentially none for TCP.** 5 fuzz targets,
  none touching the socket state machine; not in OSS-Fuzz; Kani PR #846 unmerged
  for 3 years at 3/11 states. **This is the single best signal in smoltcp's
  favour**: a 10-year-old, heavily-*unit*-tested state machine that has never
  been subjected to any exhaustive or symbolic exploration.
- **Prior formal-methods study**: only the stalled Galois PR. Related: the same
  author's **Prognosis** (SIGCOMM 2021) applied automata learning to TCP/QUIC
  implementations — i.e. the people best placed to find these bugs found #815
  and #851 **by testing**, and their proofs never got far enough to catch them.

### Structural signals
- **Own invention vs reference implementation**: smoltcp is a **from-scratch
  reimplementation of RFC 793/9293 by a small team**, not a translation of BSD
  or lwIP. By the raft-rs heuristic (etcd-translated trunk = zero bugs; own
  additions = every finding) this is the **high-risk, high-yield** category — the
  whole file is "own additions". Offsetting that: it is written clause-by-clause
  against the RFCs (57 RFC citations in one file) and has a 2.4:1 test ratio.
- **Maintainer-acknowledged deliberate divergence** — the #279 comment (*"add
  another illegal transition to fix the failures of a previous violation, in the
  spirit of all good TCP stacks"*) is an explicit statement that the state
  machine knowingly departs from the RFC. A refinement proof against an
  RFC-derived spec will hit these, and each hit is a paper sentence.
- **TODO/FIXME in the core: 3, none protocol-relevant** — clean.
- **Rarely-exercised paths**: simultaneous open/close, TIME-WAIT reuse, SACK
  (RFC 2018), window scaling (RFC 7323), RFC 5961 challenge-ACK mitigations,
  zero-window probing, the `assembler.rs` hole list at
  `ASSEMBLER_MAX_SEGMENT_COUNT` overflow, and **sequence-number wraparound**
  (`TcpSeqNumber` is `i32`; #1136 and #1163 are both wraparound/sign bugs).

### Property signals
Crisp at two levels (§4): RFC-legal transitions (weak, provable, AdaCore-level)
and reliable ordered byte-stream delivery (strong, the real property, only ever
hand-proved). Both are safety. No liveness needed.

### Score
**3 / 5.** Old, well-unit-tested code, so the trunk is probably sound — but it is
a from-scratch RFC implementation that has **never been fuzzed or model-checked
at the state-machine level**, has **two open, confirmed, protocol-level
divergences right now**, has a documented history of deliberately illegal
transitions, and does all its arithmetic in wrapping `i32` sequence space where
two overflow bugs have already been found. Higher expected yield than openraft
(2/5), lower than a genuinely young system — but for the **popular** slot the
rubric says the bug story may be thin, and this one is not thin.

### Three prove-or-find targets
1. **`src/socket/tcp.rs:1585 process` — the `match (self.state, control)`
   catch-all at ~2055.** `_ => { net_debug!("unexpected packet"); return None; }`
   swallows every (state, control) pair the authors did not enumerate, including
   `(Established, Syn)` (issue #815, RFC 9293 §3.10.7.4 requires a challenge
   ACK). **Prove-or-find**: the spec must be total over (state, control); the
   catch-all arm's segment closes only if the spec also permits "drop silently"
   there. It does not. This one is close to a guaranteed finding.
2. **`src/socket/tcp.rs:1555 accepts`** — the 4-tuple / listen-endpoint
   acceptance predicate. Issue #851 (listening socket accepts an RST destined for
   another socket) is a bug *in this predicate*. **Prove-or-find**: prove
   `accepts` ⟺ the spec's segment-ownership predicate, given the socket set.
   This also discharges the demux layer in `iface/interface/tcp.rs`.
3. **`src/storage/assembler.rs` (706 lines) + `TcpSeqNumber` wrapping
   arithmetic.** The out-of-order hole list plus `i32` sequence space is where
   #1136 (SACK overflow panic via i32→usize sign extension) and #1163
   (sequence underflow) came from, and where the receive-side data-integrity
   invariant lives ("the assembler's contiguous prefix, appended to the receive
   ring buffer, is exactly the peer's byte stream at offset `RCV.NXT`").
   **Prove-or-find**: panic-freedom plus that invariant, under wraparound.

## 10. What would our result look like?

**(a) Everything closes.** *"We give the first machine-checked safety proof of a
production TCP implementation: smoltcp's 2,900-line TCP socket — the stack used
by Redox OS, embassy and Espressif's ESP32 Rust support, with 1.6 M downloads a
quarter — is proved in Verus to refine an RFC 9293 segment-level atomic
specification, and the byte stream it delivers to the application is proved to be
a prefix of the stream its peer sent. Bishop et al. named this proof as a
non-goal requiring a multi-person-year effort, and specifically identified
clean-slate implementations in semantically simpler languages as the viable
path; AdaCore's SPARK work on CycloneTCP covered 25 % of the functions and proved
only that transitions are RFC-legal."*

**(b) Something does not close.** *"Three segments of smoltcp's `process`
handler do not refine any action of the RFC 9293 specification: the catch-all
arm silently drops a SYN received in a synchronized state where §3.10.7.4
mandates a challenge ACK (upstream #815, open since 2023 and still present at
HEAD), the `accepts` predicate admits an RST addressed to a different socket
(#851), and the simultaneous-close path performs a `FIN-WAIT-1 → CLOSING`
transition without having sent a FIN (a divergence the maintainers documented as
deliberate in #279)."*

**Neither branch reads as "nothing to report".** (a) is a first-of-its-kind
result with a named, citable prior non-goal; (b) is three concrete conformance
findings, two of which are open upstream issues we can point at *today* and one
of which I confirmed in the source myself. That is a rare position: the case
study is a win whether or not the proof closes.

## 8. Verdict: **Recommended** — the best fit for the popular slot

Code shape is the best in the entire survey (0 async, 0 `unsafe` — the crate is
`#![deny(unsafe_code)]` — 0 atomics, 0 allocation, 0 `HashMap`, 0 `dyn`, 5
`unwrap`, in ~2,900 non-test lines), the entry point is *literally*
`process(&mut self, ip_repr, tcp_repr) -> Option<reply>` with `accepts` as its
guard and `dispatch`/`poll_at` alongside, the user base is the largest measured
here (7.9 M downloads, Redox OS, embassy, ESP32, STM32), the protocol family is
maximally distant from Raft, the safety property is crisp at two levels, and the
prior-art gap is documented by the people who built the reference model. The
price is honest: **the spec and proof are ours to write, 8-15 weeks of it**,
because no machine-checked TCP spec exists — which is precisely why the result
would be first-of-its-kind.

**Biggest risk: spec scope creep.** TCP's real specification is RFC 9293
§3.10.7.x plus RFC 1122 plus RFC 7323 (window scale, timestamps) plus RFC 2018
(SACK) plus RFC 5961 (challenge ACKs) plus RFC 6298 (RTO) — and smoltcp
implements all of them (57 RFC citations in one file). The discipline needed is
to fix the spec at **connection state machine + sequence/window/acceptance +
reliable-ordered-delivery**, and to declare congestion control (Reno/Cubic,
feature-gated, and where all the 2026 churn is), TIME-WAIT timing and the
`async` `Waker` paths **out of scope as liveness/performance**. If that line
holds, the port is 2-3 weeks and the project is 3-5 months; if it does not, TCP
is unbounded.

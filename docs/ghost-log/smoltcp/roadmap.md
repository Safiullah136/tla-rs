# The smoltcp line: claims, spec, scope, schedule

> Rewritten on 2026-10-08 after the review of the first cut (`review-2026-10-08.md`). The N line lives
> on branch **`smoltcp`** (worktree `.claude/worktrees/smoltcp-redo`), cut from `work/smoltcp` at this
> roadmap's first commit; Shuai's branch `work/smoltcp` keeps the first cut and is only read from. The first cut (2026-10-06/08, phases T0–T5 of the previous version of this
> file) is described in §2; `first-cut/` (`model-plan.md`, `boundary-study.md`, `port-audit.md`) holds its records, which
> are not updated further. Phases are now the **N line** (N0–N8). Boundary rows are **NG1–NGn**, findings
> **TCP-01…**, and port transformations specific to this line **NT1…** (the shared T1–T33 categories of
> raft-rs and Timely are reused where they fit), so that nothing clashes with the raft-rs (A, B, T),
> Timely (D, G), libp2p-kad (K, KG) or openraft (O, S) numbering. The status table in §1 is the only
> record of progress.

## 0. Claims and the structure of the artifacts

**What the case study is for.** raft-rs and openraft are consensus libraries, Timely a dataflow progress
protocol, libp2p-kad an overlay. smoltcp adds a **transport protocol**: a TCP socket whose correctness
is a byte-stream property between two endpoints, whose peer is untrusted by design, and whose code is
dense with the optimizations the method claims to absorb (Nagle, delayed ACK, congestion control,
retransmission with a rewinding send cursor, window scaling, a segment reassembler). It is also the
standard embedded TCP/IP stack in Rust (`no_std`, no allocation). The target claim has three parts, as
for libp2p-kad:

```
③c:        [the port of the unmodified smoltcp TCP socket] refines an abstract TCP endpoint spec;
           (a) against any peer, each endpoint satisfies the robustness theorems R1–R4, and
           (b) two endpoints over a lossy, duplicating, reordering network with bounded segment
               lifetime satisfy the byte-stream theorems S1–S4                ← full-strength proof
detection: every code/spec mismatch appears as a failed obligation of the unmodified code against a
           spec committed before the port (§6)
bridge:    port fidelity: the diff-1 ledger, smoltcp's own test suite on the fork, differential
           traces against the original crate (§8)
```

**What is ours and what is not.** The spec and its proofs are ours (route A), written from RFC 9293 and
the RFCs it relies on, not from smoltcp's code. Prior formal work on TCP (the Netsem HOL4 specification
of Bishop et al., model learning of TCP implementations, the TLA+ example specifications) is
specification and testing work, not code-level refinement proofs. N0 checks this against the
literature before the paper claims it. The four counterexamples of the first cut (§2) are known; §6 is
the protocol that makes their rediscovery evidence rather than hindsight.

**Sources, pinned.**

| Source | Version | Where |
|---|---|---|
| smoltcp | `87b463f5` (2026-10-03, merge of #1211), current master at the time of the review | `third_party/smoltcp.lock`, `scripts/fetch_smoltcp.sh` |
| RFC 9293 (TCP) | 2022 | §3.3 state, §3.4 sequence numbers and quiet time, §3.8 data communication, §3.10 event processing |
| RFC 7323 (window scaling, timestamps) | 2014 | §2 window scale, §5 PAWS (only if timestamps enter the spec, see §12) |
| RFC 5961 | 2010 | optional mitigations; cited only for the ACK range check of §5, which RFC 9293 §3.10.7.4 also states |
| RFC 6298, RFC 5681 | | RTO and congestion control: scheduling only, absorbed by the wide `Emit` action (§3.2) |
| The first cut | `65658029` … `82ed0c97` | §2 |

**Size of the target.** At the pin:
- `socket/tcp.rs` has 1,898 non-test, non-blank, non-comment lines before the test module, and 200 unit
  tests after it;
- `storage/assembler.rs` has 246 such lines and `storage/ring_buffer.rs` 267;
- the congestion modules have about 800 lines (Reno 325, Cubic 423 with `f64`);
- `wire/tcp.rs` contributes `TcpSeqNumber`, `TcpControl` and `TcpRepr` as data.

The code has no `unsafe`, no atomics and no `dyn`. `async` appears only as optional wakers behind a
feature.

## 1. Progress

| Phase | Content | Status |
|---|---|---|
| First cut | Shuai's study: a decoded model of `process`, a re-implementation, `send`/`recv` coupled, six fixed-input cells, four counterexamples, a native differential harness | **Done 2026-10-08**, reviewed in `review-2026-10-08.md`; what is kept and what is retired is in §2 |
| N0 | Abstract TCP endpoint spec, the two-endpoint model, the theorems of §3.4; model-checkability review by inspection; blind review; committed before any N1 port commit | **N0a done, N0b proofs done** (2026-10-08): `src/protocol/Tcp/` (`types.rs`, `endpoint.rs`, `robust.rs`, `dist.rs`, `stream.rs`): the endpoint spec (15 actions), R1–R4, the one-connection two-endpoint model and S1–S3; 25 items, 0 errors, no `assume`/`admit`/`external_body`, no auto-chosen triggers (Verus 0.2026.10.04; 0.2026.10.08 stops on an internal error in `ports/raftrs/storage.rs`, unrelated). `spec.md` written (sources, widenings and narrowings, model-checkability by inspection); **blind review done** by a separate agent session with RFC 9293 only: 2 medium findings on TIME-WAIT fixed in the spec (who waits; the timer restarts), the rest declared (`spec.md` §6). N0a and N0b done. S4 moved to N0c (§3.4) |
| N1 | Spike (Verus on `tcp.rs` as is), then the port of the unmodified socket, assembler and ring buffer, in the crate, with a diff-1 ledger | **spike done 2026-10-08** (§7.1): every rejection is a syntactic rewrite or a missing std specification; none touches protocol logic and `tcp.rs` needs only five local rewrites. **N1 done 2026-10-08** (`port-audit.md`): `src/ports/smoltcp/` seeded by `scripts/port_seed_smoltcp.py` from the pin (socket, congestion, storage, `time`, `rand`, the non-codec part of `wire/tcp.rs`), own `mod.rs`/`shims.rs`/`socket/mod.rs`/`wire/mod.rs`; compiles in the crate (rustc, outside `verus!`); **98.7% verbatim** of 4,962 carried lines (65 changed: import re-anchoring, feature resolution, five let chains); the first cut's code removed from the build, its documents moved to `first-cut/` |
| N2 | Exec obligations and panic-freedom (every abort `requires false`); the serial-number arithmetic | **done on verus-1004** (2026-10-09): **381 items, 0 errors**, no auto-chosen trigger. Every compiled body is verified: `socket/tcp.rs` (with `process` and `dispatch` split by NT7, user-approved), the assembler (`add` proved by three lemmas; `port-audit.md` §5.14), the ring buffer, `time`, `wire/tcp` and the congestion controllers (Cubic's float code trusted, NG-cubic). Failure log #5–#8 found, with premises `ng_syn_window`, `ng_fin_edge` and `ng_synack_window`. Open against the exit criterion: two functions above the default rlimit (`Assembler::add` 100, `process_update_remote` 30); the rolling-Verus run is blocked by a repo-wide front-end error on verus-1008 (`ports/raftrs/storage.rs:72`) |
| N3 | Instrumentation and coupling; the failure log | **done** (2026-10-09, N3-1 to N3-7). `coupling.md` was written before any instrumentation: the ghost log (one whole-endpoint `Set` per segment), views, the path inventory, predictions P1–P6 (including the new candidate TCP-09) and the work order. Every entry point in the gate keeps `coupled()`: the application calls, `dispatch` and `process`. Failure-log #9 to #15 (TCP-10 to TCP-14 new; P1 to P3 confirmed; P5 goes through). The premises as built are in §5, and the audit is in `coupling.md` §7.6. 465 items, 0 errors, no trigger notes |
| N4 | Composition: two endpoints, the network contract, a causal schedule ⇒ S1–S4 | **done for S1–S3** (2026-10-09, `coupling.md` §8): `compose.rs` (`theorem_compose`: a causal schedule of two logs is a behavior of the two-endpoint model; S1–S3 at every point); `theorem_port_compose` (two coupled sockets under `net_contract` satisfy S1–S3 both ways); `lemma_view_agree` (when the two ends read a segment alike: ISNs, 2^31, window scale). 481 items, 0 errors. S4 waits for N0c |
| N5 | Bug confirmation: witnesses on unmodified upstream, classification, the detection record, historical re-injection | **witnesses done** (2026-10-09, `findings.md`). 14 witness tests on the unmodified pin, which is also the newest master, in debug and release builds (`scripts/bench/smoltcp/witness/`). Confirmed: TCP-05 and TCP-06 (panics), TCP-09 (silent truncation), TCP-10 (handshake or close never completes), TCP-11, TCP-12 (silent corruption), TCP-13 and TCP-14 (first cut #3 and #4), TCP-08, P4, TCP-02. TCP-07 reclassified: no consequence found. Historical re-injection not started |
| N6 | Fidelity and performance: the fork, smoltcp's tests, differential traces, benchmarks, code size | **done** (2026-10-09). **Performance** (2026-10-09, `port-audit.md` §6.1). Port against original on two sockets driven directly: throughput equal within 2% (MTU 1500 and 9000); the port is up to about 10% faster per call, mostly from NT2 (`match` instead of `dyn Controller`, measured with an original+NT2 build); `process` at MTU 9000 is 3–8% slower but executes the same instructions (callgrind), so it is code layout. `size_of::<Socket>()` is equal (552 B). **Fidelity done** (`port-audit.md` §6.2): the fork (the port in place of smoltcp's TCP socket and storage, ghost erased by `verus!`, no exec statement edited) passes smoltcp's own tests (435/435 under the port's feature set, the 200 TCP tests verbatim; 698 + 7 doc tests under the default features); `loopback` gives identical output; `loopback_benchmark` is +2% with the same congestion control; 100,000 randomized differential scenarios give identical traces, frame for frame. The NT3 feature resolution makes Cubic the fork's default congestion control under every feature set. Not done: the Cortex-M size, and `server`/`client` (tap) |
| N7 | Widening the gate | not started |
| N8 | Evaluation: the fork against real peers and a real user | not started |
| N9 | `main` merged in; the rolling Verus | **done** (2026-10-29). The branch, until then local only, pushed to `origin/smoltcp`; `main` (917590c1: the shared ghost-log library, openraft, kad and the later lines) merged in, three conflicts in module lists and `.gitignore`. Verus 0.2026.10.18 (the release `main` gates on): `Option::copied` is vstd's now, `cmp::min` / `cmp::max` are the crate-wide specifications of `ports/openraft/shims/verus_glue.rs`, `Duration` gains a `PartialOrdSpecImpl` (vstd's `Ord::min` needs both order specifications); port and spec 481 items, 0 errors, as on verus-1004. The TiKV 2PC files this branch carried from `work/tikv-2pc` removed (user's decision; three of their proofs exceed the default rlimit on 1018; the line lives on its own branch). Whole-crate gate at 69e4f2b8: format, lint, test, rolling (7,120 verified, 0 errors, 0 trigger notes) and drift pass. This closes N2's open item on the rolling Verus |
| N11 | The fixes, proved; reported upstream | **done** (2026-10-31, `fixes.md`). The witnesses re-run on upstream's new `main` (`24bda3b4`, `findings.md` §4): TCP-06 and TCP-12 are fixed there, TCP-05 and TCP-09 reported by others (#1227, #1228). The five still open (TCP-02, TCP-10, TCP-11, TCP-13, TCP-14) are fixed in the port with their premises removed: socket module 228 items, 0 errors, no trigger notes. Each fix, written against upstream `main`, passes upstream's 681 library tests and removes its witness's behaviour. Reported as smoltcp-rs/smoltcp #1231–#1235, issues only (no PRs). **Second batch** (2026-10-31, branch `smoltcp-contracts`, `fixes.md` §4): TCP-05 to TCP-09 and TCP-12 fixed and proved as well, their premises removed; of the code premises only NG-tw (P4) is left, kept as a deliberate deviation from RFC 9293 (decided 2026-11-01). Five more patches against upstream `main`, each and together passing the 681 library tests |
| N10 | The shared library, and IOMatch in the contracts | **done** (2026-10-29, `coupling.md` §9). The endpoint log is the shared core's (`TcpP: LogProtocol + LocalInv`, a segment = `Tick` / whole-endpoint `Set` / `Send`? / `Close`); the composition is the library's (`TcpP: ComposeProtocol`, `theorem_compose` over its fold; the line's own fold retired). Every entry point in the gate states its records as I/O: `process` consumes `in_seg(repr)` (one record does) and sends exactly its reply; `dispatch` puts on the wire exactly its `Send` (through `emit`'s contract on `Context::wire`, NG-host made formal); the application calls receive and send nothing, `send_slice` / `recv_slice` record the application's bytes; the setters record nothing. 515 items, 0 errors, no `assume` |

**Merged into `main`** on 2026-10-29 by fast-forward from `917590c1` (user's decision), at the state of
N10 plus `findings.md` §4. The whole-crate gate at `59868172` passed (7,154 verified, 0 errors, 0 trigger
notes); the commits after it change only documents. The history brings in the first cut's commits from
`work/smoltcp`; their code left the build in N1, and only their documents remain, under `first-cut/`. The
branch `smoltcp` is kept. Still open:
- N0c (S4);
- N7 and N8;
- N5's historical re-injection;
- an audit surface like the other cases'.

The witness re-run on upstream's new `main` was done in N11.

**`smoltcp-contracts` merged into `main`** on 2026-11-02 (user's decision, before the performance study, which
measures the port with every fix): the contract audit (`findings.md` §5, `coupling.md` §11), N11's second batch
(TCP-05 to TCP-09 and TCP-12, `fixes.md` §4), P4 kept as a deliberate deviation, and the 2026-11-01 records of
TCP-01, TCP-03, TCP-15 and TCP-16 as bugs of the socket's own code. No conflicts. Gate at the merge `7711b6da`
(reported as its GitHub statuses): format, lint, rolling (8,663 verified, 0 errors, 0 trigger notes), drift and
Mako pass; test passes once the transpiler's release build is made first (the integration tests' parallel builds
had lost two runs to rustc SIGBUS). `main` fast-forwarded to it; `smoltcp-contracts` deleted. Verifying the
assembler module alone (`--verify-module`) runs `Assembler::add_at` past its rlimit, on `main` `743bf7ca` too;
the whole crate, which the gate verifies, passes.

**A18-2 (2026-10-30, branch `run-theorem`).** The composition's schedule-level premise (`net_contract`)
is derived from per-call and per-packet contracts by the library's run theorem; the two-endpoint model
has no global clock any more (`coupling.md` §10, `spec.md` §4).

## 2. What the first cut established, and what is kept

**Established.**
- Three real defects at the pin, all still on master:
  - #3: an ACK of queued but unsent data dequeues bytes that were never transmitted.
  - #4: text after FIN is delivered after EOF.
  - #1: a SYN in a synchronized state is silently dropped (upstream #815).
- #2 (closing on a non-exact in-window RST) is permitted by RFC 9293.
- A native differential harness with witnesses for all four.
- The two-endpoint prefix theorem idea: delivered bytes are a prefix of the peer's sent stream.

**Why it is redone** (review §2–§5):
1. The spec re-decodes `process`: arms in source order, smoltcp field names, the assembler's outputs as
   action parameters. A spec copied from the code cannot expose the code.
2. `process`, `dispatch`, `accepts` and the lifecycle calls are not coupled, so no refinement chains
   across a network step.
3. The code is a re-implementation (0.7% verbatim, a different assembler algorithm), so nothing proved
   carries over to smoltcp except through tests.
4. The counterexamples were found by hand and confirmed on one input each, not flagged by an
   obligation.
5. Window scaling, which every mainstream peer uses, is outside the gate.
6. The proofs sit at the rlimit and do not reproduce across Verus versions.

**Kept:**
- the pin and `fetch_smoltcp.sh`;
- the native harness (`scripts/bench/smoltcp/native.rs`, `conformance.py`, `controls.py`), adapted in
  N5/N6;
- the witness traces and `first-cut/native-evidence.json`;
- the RFC citations of `first-cut/boundary-study.md`.

**Reused from the first-cut spec, adapted, each site marked `[first cut: <file>::<item>]`.** Only
lemmas and proof skeletons that carry no guard content are taken over. No guard, action or state field
is copied (§6 step 1).
- **For S1.** `history.rs`: the two-endpoint event model is the skeleton for S1. Packets carry offsets,
  and loss, duplication and reordering are modelled as the arrival of any earlier emission. The pair
  invariant (`pair_ok`: a reader's output equals the peer's sent prefix) carries over. To adapt:
  - re-base it on the new endpoint state;
  - drop the assembler parameters of `Arrive`;
  - add ACKs, RST, the handshake and incarnations.
- **For R3 and S1.** `safety.rs`: the byte-map lemmas `put_seq`, `put_seq_useful` and
  `delivered_prefix`, with the `Socket` fields replaced by the new `rcvd`/`consumed`.
- **For N2–N3.** `types.rs` and `finish.rs`: the serial-number lemmas (`seq_diff`, `seq_lt`,
  `signed_repr`, `signed_neg_pair`). These are for the coupling of 32-bit sequence numbers to absolute
  offsets, not for the spec. To adapt:
  - from the first cut's `u64` mod 2^32 to smoltcp's `i32` `TcpSeqNumber` with wrapping arithmetic;
  - split `acknowledge_phase_ok`'s rlimit-sensitive proof first.

**Retired.** `trans.rs` (the decoded `process`) and the code-shaped `Socket` state of `socket.rs`. On
branch `smoltcp`, `src/protocol/Smoltcp/` and `src/ports/smoltcp/` leave the build when the N1 port
lands. They stay unchanged on `work/smoltcp`.

## 3. The spec (N0)

### 3.1 Shape

The spec describes what TCP allows an endpoint to do, not how smoltcp schedules it.
- **Sequence numbers.** The spec uses absolute byte offsets (unbounded integers); the 32-bit wire
  sequence number is a view, `(iss + offset) mod 2^32`, in the coupling.
- **No smoltcp mechanisms.** No timers, no Nagle, no RTT estimator, no congestion window, no
  ring-buffer or assembler representation.

| State (per endpoint), as built in N0a (`endpoint.rs`) | Meaning |
|---|---|
| `open` | Closed / Listen / Active; `peer_syn` once the peer's SYN fixed its sequence space |
| `out: Seq<u8>`, `fin_queued` | the bytes the application has written; a FIN follows once it has closed |
| `una`, `max_sent` | offsets: everything below `una` is acknowledged; `max_sent` is one past the highest offset ever emitted (monotone, unlike the code's rewinding cursor) |
| `snd_edge` | the right edge of the peer's window (SND.UNA + SND.WND) as far as the peer ever advertised it, in bytes; scaling is a view |
| `rcvd: Map<nat, u8>`, `rcv_nxt` | bytes received, by stream index; every index below `rcv_nxt` is present |
| `consumed`, `peer_fin` | how much the application has read; the stream index of the peer's FIN once received |
| `passive`, `both_done_at`, `reset` | closing: the peer closed first (no TIME-WAIT), when both FINs were done, whether the connection was reset; the RFC's eleven states are a function of these, `open`, `peer_syn` and `una` (§3.5) |
| ghost: `incarnation`, `app_in` | which connection incarnation the endpoint is in; everything the application has read in it |

The distributed model holds two endpoints per connection (N in general), a global clock and a grow-only
set of segments in flight, as for Raft. A segment carries a ghost incarnation, its absolute offsets and
`sent_at`.

### 3.2 Actions and their sources

| Group | Action | Guard and effect | Source |
|---|---|---|---|
| Application | `Listen`, `Connect` | from Closed, a fresh incarnation, passive or active; the ISN is the coupling's business | RFC 9293 §3.10.1, §3.4.1 |
| | `Write(bytes)` | append to `out` while not `fin_queued`; any amount, including zero | §3.10.2 |
| | `Read(n, bytes)` | consume `n ≤ rcv_nxt − consumed` bytes in order; `bytes` are what the application gets | §3.10.3, §3.8 |
| | `Close`, `Abort` | `Close` sets `fin_queued`; `Abort` closes with `reset` | §3.10.4, §3.10.5 |
| Emission | `Emit(seg)` | **any** segment the state allows: text is `out` at its offsets (retransmission allowed), new text ends within `max(snd_edge, una) + 1` (one probe octet), FIN only after the last byte once queued, SYN only at offset 0, ACK at most RCV.NXT, any advertised window of its own; a keep-alive (wholly below `una`) may carry garbage; an RST any time. `max_sent` rises to the segment's end | §3.8, §3.8.4, §3.8.6; this one action absorbs Nagle, delayed ACK, congestion control, retransmission, probing and keep-alive |
| Reception | `ResetIn(seg)` | an RST, or a SYN in a synchronized state, resets; the in-window check is widened away | §3.10.7.4 second and fourth checks; RFC 5961 is optional |
| | `SynIn(seg)` | the peer's SYN (offset 0) fixes its sequence space; LISTEN becomes active; simultaneous open allowed | §3.10.7.2–3 |
| | `AckIn(seg)` | **`una < ack ≤ max_sent`** ⇒ `una' = ack`; an ACK above `max_sent` changes nothing | §3.10.7.4 fifth check |
| | `WndIn(seg)` | `una ≤ ack ≤ max_sent` ⇒ `snd_edge' = max(snd_edge, ack + wnd)` | §3.10.7.4 fifth check, §3.8.6 |
| | `DataIn(seg, lo, hi, nxt)` | stores any part `[lo, hi)` of the text at indices ≥ `rcv_nxt`, **never after the peer's FIN**; `rcv_nxt` advances over what is contiguous | §3.10.7.4 first and seventh checks |
| | `FinIn(seg)` | the peer's FIN, once everything before it has arrived | §3.10.7.4 eighth check |
| | `Ignore(seg)` | any segment may be dropped with no effect | the network may lose it anyway |
| Closing | `Finish` | both FINs done; **the endpoint that closed first waits until `now ≥ both_done_at + 2·MSL`** | §3.4.2 (quiet time), §3.10.7.4 TIME-WAIT |

Declared widenings, each to be confirmed in the blind review:
- **Emission.** Any emission policy within the window (no congestion or Nagle constraint); any advertised
  window of its own, including a shrinking one; the peer's window edge is the largest it ever advertised,
  so a reordered window update never makes the spec stricter (the SND.WL1/WL2 rule is widened away).
- **Reception.** Dropping any segment (so a missing challenge ACK is not a safety question); closing on
  any in-window RST.
- **Application.** Rejecting any write (buffer full); aborting at any time.

### 3.3 What each known finding is expected to violate

| Finding (first cut) | Spec clause | Where the unmodified code should fail | Expected |
|---|---|---|---|
| #3 ACK of unsent data | `AckIn`: `ack ≤ max_sent`; theorem R1 needs it | the close of the receive segment that advances `una` (code: `tcp.rs:1746-1750`, bound = queued extent) | caught; NG row "the peer never acknowledges beyond `max_sent`" for S1–S4 |
| #4 text after FIN | `DataIn`: text at or past the FIN offset is ignored; theorem R2 needs it | the store into the reassembler in CLOSE-WAIT (`:2110`, `:2305`) | caught; NG row "no text after FIN" |
| #1 SYN in a synchronized state dropped | `Ignore` allows the drop | — | not caught: a liveness/conformance defect; reported from the first cut's witness, labelled as such |
| #2 non-exact in-window RST closes | `ResetIn` allows it | — | not a defect |

### 3.4 Theorems

Proved on the spec before any code.

**Robustness: one endpoint, against any input sequence.** These hold for arbitrary incoming segments,
so they need no network premise. This is the TCP threat model: a peer or a middlebox may send anything.
- **R1, no phantom acknowledgment.** Every byte removed from the send side (`una` passing it) was emitted
  at least once: `una ≤ max_sent`.
- **R2, EOF is final.** After the application has seen end-of-stream, it reads no further byte. Every
  byte it reads lies below the peer's FIN offset.
- **R3, in-order delivery.** The application's reads, concatenated, equal the received bytes at offsets
  `0..consumed`, each byte read once.
- **R4, window respect.** Text never sent before ends within the right window edge the peer has
  advertised, plus one octet for a zero-window probe (RFC 9293 §3.8.6, §3.8.6.1); old text may be
  retransmitted beyond it (MAY-7). The edge only grows within a connection.

**Byte-stream safety: two endpoints over the network contract.** The network loses, duplicates and
reorders, and delivers only segments that some endpoint emitted. Every segment lives at most MSL, and an
incarnation sends fewer than 2^31 bytes per MSL, so offsets are recoverable from 32-bit sequence numbers.
- **S1, prefix.** What an application has read from an incarnation is a prefix of what the peer
  application wrote in that incarnation.
- **S2, acknowledged means received.** When `una` passes offset `k`, the peer has received every byte
  below `k`.
- **S3, clean close.** If both endpoints close without reset, each has read the other's whole stream.
- **S4, no cross-incarnation delivery.** A byte read in one incarnation of a 4-tuple was written in that
  incarnation. Its premise is the TIME-WAIT quiet time; §5 row NG-tw and §7 N5 check smoltcp's 10 s
  `CLOSE_DELAY` against it. This is the one candidate for an honest-network defect (review §7).

  *Moved to N0c (2026-10-08).* S1–S3 are proved for one connection (`dist.rs`: each endpoint opens
  once). S4 cannot follow from the quiet time alone on a lossy network. The passive closer retransmits
  its FIN until it hears the last ACK; if every such ACK is lost, the TIME-WAIT side may finish, wait
  2·MSL and reopen while the passive side is still retransmitting. RFC 9293 closes this gap with the
  choice of the initial sequence number (§3.4.1, RFC 6528), so the old segments fall outside the new
  connection's window. N0c therefore models incarnations with 32-bit ISNs and states S4 under an
  explicit ISN premise. The TIME-WAIT guard itself is already in the spec (`Finish`), so smoltcp's
  10 s shows up in N3 as a failed `Finish` obligation whether or not S4 is proved.

### 3.5 Model-checkability (by inspection)

These are the criteria the Timely spec review applied (`spec/timely-spec.md`, on branch `timely-1`):
- **Finite instances.** The state space is finite once the instance is bounded: bytes from a two-letter
  alphabet, streams of at most a few bytes, bounded offsets and window, a time horizon.
- **Local guards.** Every guard is a local predicate on one endpoint and one segment.
- **Ghost fields.** `emitted` and `incarnation` are dropped for model checking.

The RFC's state names are a function of the handshake and the closing flags. The spec does not carry the
`State` enum, so FIN-WAIT-1 → CLOSING and the other simultaneous-close paths (upstream #279) need no
separate actions.

## 4. The correspondence: spec ↔ code (sketch, to be replaced by `coupling.md` in N3)

| Spec | Code |
|---|---|
| `ResetIn`, `SynIn`, `AckIn`, `WndIn`, `DataIn`, `FinIn`, `Ignore` | `Socket::accepts` then `Socket::process`: one `Recv` segment per incoming segment, closing several actions (`SynIn`, `AckIn`, `WndIn`, `DataIn`, `FinIn`) in that order, or `Ignore`; the reply `process` returns is an `Emit` |
| `Emit` | `Socket::dispatch` through its `emit` closure: one `Send` per emitted segment. Retransmission, probes and keep-alives are `Emit` segments opened by a `Tick` |
| `TimeWaitDone`, the timer-driven closes | `dispatch`'s timer arms (`timed_out`, `Timer::should_close`) |
| `Write`, `Read`, `Close`, `Abort`, `Listen`, `Connect` | `send_impl`/`send_slice`, `recv_impl`/`recv_slice` (`peek` is a stutter), `close`, `abort`, `listen`, `connect` |

**Views:**
- **Offsets.** A ghost `iss`/`irs` and an epoch turn `local_seq_no`, `remote_seq_no` and
  `remote_last_seq` into absolute offsets.
- **Send side.** The TX ring buffer is `out[una..]`.
- **Receive side.** The RX ring buffer plus the assembler's contigs are `rcvd`.
- **`max_sent`.** A ghost shadow, raised at every emission, because the code's `remote_last_seq`
  rewinds on RTO.
- **Window.** A received segment's abstract `wnd` is its window field shifted by the negotiated scale (RFC 7323 §2), so window scaling is a coupling obligation of R4.

The same ghost-log idioms as raft-rs apply: an emitted segment with k bytes is one `Emit` (no
decomposition needed, unlike BR1); a received segment that fills a hole and releases buffered bytes is
one `DataIn` (the view absorbs the assembler); the RTO rewind is a view-only change.

**The host boundary.** `Interface`, `SocketSet`, the device and the wire codec stay outside, as raft-rs
keeps its host outside.
- The contract (NG-host): every segment the interface hands `process` passed `accepts`, and every segment
  `dispatch` emits reaches the network unchanged.
- `Context` supplies the clock, the random number generator and the MTU as environment inputs.

## 5. Scope: the gate and the boundary rows

**Inside the gate at N3.** One `Socket` per connection, with:
- IPv4 and IPv6 (the IP representation is opaque data to the socket);
- owned buffers;
- MSS, **window scaling**, timestamps (RTT only), SACK options as opaque data;
- Nagle and delayed ACK on and off;
- keep-alive, timeout and `pause_synack`;
- congestion control `None` (Reno in N7);
- the listening socket and simultaneous open and close.

**Boundary rows (NG1–NGn, provisional).** Rows for code that violates the spec are added in N3 as they
appear, one per failed obligation, so that the rest of the proof can proceed without fixing the code.

| # | Type | Issue | Resolution |
|---|---|---|---|
| NG-host | trusted boundary | the interface, socket set, device and IP layer | the contract of §4 |
| NG-codec | trusted | `TcpRepr::parse`/`emit`, checksums | a mechanism; `TcpRepr` enters as data |
| NG-net | premise | segment lifetime ≤ MSL; fewer than 2^31 bytes per incarnation per MSL; no forged segments | on S1–S4 only; R1–R4 have no network premise |
| NG-clock | trusted | `Instant` from `Context` is monotonic | as KG3 |
| NG-rand | environment | ISN from `Context`'s RNG | `Connect(iss)` takes any `iss` |
| NG-tw | to be decided in N3 | TIME-WAIT lasts `CLOSE_DELAY` = 10 s, RFC 9293 asks for 2·MSL | either a premise MSL ≤ 5 s on S4 or a finding (§3.4, §7 N5) |
| NG-cubic | trusted | Cubic uses `f64` and `usize as f64`, which Verus rejects; `#[cfg]` on an enum variant inside `verus!` is not honoured, so the feature cannot be switched off without editing `congestion.rs` | Cubic's functions are `external_body` (trusted); they only decide how much to send, which `Emit` allows anyway (N1 spike) |
| ~~NG-borrowed~~ | not needed | `ManagedSlice::Borrowed` buffers | the spike showed that Verus accepts `&'a mut [T]` inside an enum and functions returning `&mut [T]` |
| NG-async | gate | wakers (`feature = "async"`) | off; they do not change protocol state |

**As built (N3, 2026-10-09).** The premises the verified entry points carry. Each premise on a code
violation names its failure-log row. Each was confirmed by an obligation that fails without it.

| Row | Where | Premise | Failure log | Kind |
|---|---|---|---|---|
| NG-clock | `dispatch`, `process`; `axiom_rtt_sample_bounded` | the clock is in range and does not go back (`log_now() <= cx.now`); RTT samples below 2^29 ms | #1 | environment. **Audit 2026-10-31:** both halves broken by the outside: `Instant::now()` is the wall clock (TCP-17), and the RTT sample is unbounded (TCP-01); the range's lower bound, 0, holds with `std` but is narrower than upstream's documented domain; its elimination is deferred (`coupling.md` §11) |
| NG-config | `Socket::new`; `set_timeout`, `set_keep_alive`, `set_ack_delay` | buffers at most 1 GiB; durations at most 2^60 µs | #2, #3 | application. **Audit 2026-10-31:** the transmit-buffer bound is not checked upstream (TCP-03), and a receive buffer of exactly 1 GiB advertises a shift of 15 (TCP-15); the durations were removed by the TCP-02 fix |
| NG-app | `Socket::new`; `send(f)`, `recv(f)` | the receive buffer starts empty; a closure returns at most its slice's length | — | application. **Audit 2026-10-31:** the first is not checked upstream and a pre-filled buffer is readable while CLOSED (TCP-16); the second is enforced by upstream's `assert!` |
| NG-window | `process` (`ng_syn_window`), `dispatch` (`ng_synack_window`) | the receive-window relation after a SYN (TCP-05 to TCP-07) | #5 to #7 | code. **Gone** with the fixes TCP-05 to TCP-07 (`fixes.md` §4) |
| NG-fin-edge | `process` (`ng_fin_edge`) | no segment 2^31 past RCV.NXT after a FIN past the right edge (TCP-08) | #8 | code. **Gone** with the fix TCP-08 |
| NG-tw | `dispatch` (`ng_tw`) | TIME-WAIT's end is 2·MSL after both FINs and the last emission (P4) | #9 | a deliberate constant upstream: **kept** as a premise, a documented deviation from RFC 9293 MUST-13 (decided 2026-11-01, `fixes.md` §4.4) |
| NG-send | `dispatch` (`ng_send`) | no FIN on the ISN (TCP-10); no fast retransmission past the window (TCP-11); no keep-alive with text in flight (TCP-12) | #10 to #12 | code. **Gone**: #10 and #11 with the first batch, #12 with the fix TCP-12 |
| NG-peer | `process` (`ng_fw1_syn`, `ng_ack`, `ng_after_fin`, `ng_fin_text`) | not FIN-WAIT-1 with the SYN unacknowledged (TCP-10); no ACK of unsent data (TCP-13); no text after the FIN (TCP-14); an in-order FIN with all its text (TCP-09) | #10, #13 to #15 | code (the peer's behaviour triggers it, except TCP-09 and TCP-10). **Gone**: TCP-10, TCP-13, TCP-14 with the first batch, TCP-09 with the second |
| NG-host | `dispatch`'s `emit`; `Context::has_ip_addr`, `get_source_address` | the interface emits what it is given and keeps its context in range; since N10 `emit` also records the packet it sends on `Context::wire`, and only it (the IOMatch contract at the interface); the address queries are trusted | — | trusted boundary |
| NG-cubic | `congestion/cubic.rs` | Cubic is `external_body`; it decides only how much to send, which `Emit` allows | — | trusted. **Audit 2026-10-31:** its arithmetic overflows on a 32-bit target (TCP-18) |

**Contract audit (2026-10-31).** Every row above that is a contract on the outside was checked against the
code that has to meet it, on the pin and on upstream `master` (`coupling.md` §11). Six are broken by the
outside, each witnessed: TCP-01, TCP-03, TCP-15, TCP-16, TCP-17, TCP-18 (`findings.md` §5). TCP-01, TCP-03,
TCP-15 and TCP-16 are bugs of the socket's own code, confirmed by the verifier (failure-log #1, #3, #17, #16);
TCP-17 is code outside the region; TCP-18 is in the trusted Cubic. One was narrower than needed and is eliminated: `peek_slice`'s slice bound. The clock's lower bound
of 0 is also narrower than upstream's documented domain, but its elimination pushes `dispatch_send` past its
rlimit and is deferred (`port-audit.md` §5.21).

## 6. The evidence protocol for detection and for bug confirmation

The first cut's four results are known, so the order of the work is the evidence, as for libp2p-kad
(`libp2p/roadmap.md` §6 on branch `libp2p-kad-spec`):

1. The N0 spec is committed with its source table before the first N1 port commit. It is written from
   the RFCs, not from `first-cut/boundary-study.md` or the first-cut model.
2. Someone who has not read the first cut's findings reviews the spec. Clause by clause, they record that
   each guard traces to an RFC section in §3.2.
3. N1 ports the unmodified upstream code. N6's differential test runs against the original crate.
4. In N3 every failed obligation is logged as it happens in `failure-log.md`: file, function, clause,
   spec action, Verus output, commit. It is then classified by the rules already in force:
   - **The spec was too strict.** If no theorem of §3.4 needs the guard, it is widened and the reason
     recorded.
   - **The code violates the spec.** If a theorem needs the guard, the failure gets an NG row and a
     candidate TCP-nn.
5. Only then is a witness attached. Bug confirmation (N5) requires all four of these:
   - a test on **unmodified upstream** (the pin and the newest master) that reaches the flagged state;
   - a stated consequence (data loss, wedge, read after EOF, panic);
   - a trigger class: honest peer and network, misbehaving peer, or local caller;
   - the RFC clause violated, with its BCP 14 keyword if any.
6. N5 writes `findings.md` from that log: finding → failed obligation → commit → witness. Anything
   beyond #3 and #4 is a discovery in the strict sense. Upstream reports are made only when the user
   decides.

## 7. Schedule

The spec comes first; the port starts only after the spec commit (§6). The N1 spike is a throwaway
feasibility test and may run in parallel with N0.

| Phase | Estimate | Content | Acceptance |
|---|---|---|---|
| N0a | 2 weeks | §3.1–§3.2 single-endpoint spec; R1–R4 | verified on rolling Verus with default rlimit, no `assume`/`admit`, no automatically chosen triggers; the source table complete |
| N0b | 1–2 weeks | the two-endpoint model, the network contract, S1–S3; §3.5 review; blind review | S1–S3 verified; the blind review recorded in `spec.md` |
| N0c | 1 week | incarnations of a 4-tuple, 32-bit ISNs, S4 under the quiet time and an explicit ISN premise | S4 verified, or the premise it needs stated and justified |
| N1-spike | 1–2 days | compile `tcp.rs`, the assembler and the ring buffer inside `verus!` unchanged; list every rejection | a table of rejected constructs with a T/NT category for each; decides NG-borrowed and NG-cubic |
| N1 | 1–2 weeks | port into `src/ports/smoltcp/` (the first cut's files removed); slog-like `net_trace!`/`net_debug!` as no-op shims (T1); `Display` impls outside `verus!` (T8); the closure APIs of `send`/`recv`, `TcpSeqNumber`'s operator impls and the generic `RingBuffer<T>` as the spike decides | the gated files compile in the crate; diff-1 ledger complete, each site marked `[port, T<n>]`; verbatim share measured (raft-rs 98%, Timely 97.8%, libp2p-kad 98.1%) |
| N2 | 1–2 weeks | every module inside `verus!`; overflow, indexing and `unwrap` obligations; `shims::abort` with `requires false`; `TcpSeqNumber` arithmetic (`i32` wrapping, where #1136 and #1163 were) | every abort proved unreachable or flagged; flagged sites go to the failure log; verified on rolling Verus, every function under the default rlimit |
| N3 | 4–5 weeks | `coupling.md` first (ghost log, views, sites, expected failures, work order); then `accepts`/`process` by arm group (RST, handshake, ACK, text, FIN, TIME-WAIT), `dispatch` by emission kind, the application calls, the timers | every path in the gate closes its segments or has an NG row; failure log complete; zero trigger notes |
| N4 | 1–2 weeks | `theorem_compose` for two endpoints (N connections as independent pairs); the port's `theorem_port_compose`; output coupling for `recv` (what the application reads) | S1–S4 hold for the port under NG-net and NG-host |
| N5 | 1 week, alongside N3 | witnesses (§6 step 5) on the pin and the newest master; classification; `findings.md`; re-injection of historical bugs as a detection experiment: #851 (listener accepts a foreign RST, fixed at the pin), #1079 (bytes outside the window accepted), #1136/#1163 (sequence arithmetic), #279 (simultaneous close); the TIME-WAIT question of S4 | each flagged site is witnessed or reclassified; each re-injection reported as caught (which obligation) or not caught (why) |
| N6 | 1–2 weeks | §8 | §8's acceptance |
| N7 | 2–3 weeks | Reno, then Cubic if the spike allows; borrowed buffers; the remaining options | each widening deletes a gate row |
| N8 | 1–2 weeks | the fork against Linux, macOS and Windows peers over a tap device (window scaling and MSS from real peers); the fork inside a real user (embassy-net, or an existing smoltcp application's tests); how often the flagged conditions occur in real traffic | interop runs as the original; the bug link measured |
| N10 | 1–2 weeks | The audit of 2026-10-29 found the per-step clauses of `verification-guide.md` §5–§7 met for Couple (`rel`) and for the closed segments (`log_inv`), but not for the I/O: `process`, `dispatch` and the application calls ensure only `coupled()`, not that the log grew by the records of *this* call's input and output; the composition takes the wire-to-log correspondence as `net_contract`. N10 moves the line onto the shared library and states that binding. (1) `protocol/Tcp`: `TcpP: LogProtocol + LocalInv` (`action_holds` = `endpoint_step`; the label carries the step, the time and the segment received, as kad's; one segment per record of today's log: `Tick`, the whole-endpoint `Set`, at most one `Send`, `Close`). (2) The socket's log becomes `Seq<Entry<TcpP>>`; `log_step`/`log_steps`/`log_push` append through `ghost_log_local`'s group operations. (3) IOMatch in the contracts: every entry point ensures the log grows by its segments; `process` ensures the segments it closes consume `in_seg(repr)` and that a returned reply is their `Send`; `dispatch` ensures the segment it hands to `emit` is its `Send`, through a contract on `emit` that records the packet on the context's ghost wire (NG-host made formal); `send_slice` / `recv_slice` ensure the `Write` / `Read` they record. (4) `TcpP: ComposeProtocol` (two endpoints, the network of `dist.rs`; one `dnext` = a clock tick to the segment's time, then the endpoint's step); `theorem_port_compose` through the library's `theorem_compose`; `compose.rs`'s own fold retired. (5) Docs, whole-crate gate | every entry point in the gate ensures its records; no wire-to-log premise left in `net_contract` beyond the network's delivery; the library's composition theorem gives S1–S3 |

### 7.1 The N1 spike (2026-10-08)

**Method.** In a scratch crate, `socket/tcp.rs`, `socket/tcp/congestion{,/*}.rs`,
`storage/{assembler,ring_buffer}.rs` and `time.rs` at the pin were wrapped in `verus!` unchanged. The
IP layer, `Context`, `PacketMeta` and `managed::ManagedSlice` were minimal shims. Verus 0.2026.10.04
then ran with `--no-verify`, edition 2024, and features `proto-ipv4`, `medium-ip`, `socket-tcp`,
`socket-tcp-reno`, `socket-tcp-cubic` and `alloc` (not `std`: its `Instant` conversions are host
clock code). Each class of rejection was rewritten as listed, until the remaining errors were missing
specifications. None of this code is committed. `std` is off.

| Rejected construct | Sites | Rewrite | Category |
|---|---|---|---|
| let chains (`if a && let P = e`) | 4 in `tcp.rs`, 1 in Cubic | nested `if` (none has an `else`) | T3 |
| a tuple-struct constructor as a function value (`enqueue_one_with(Ok)`) | 2 in `ring_buffer.rs` | `\|x\| Ok(x)` | T3 |
| `&mut dyn Controller` / `&dyn Controller` (unsizing to a trait object) | `congestion.rs` `inner_mut` / `inner` | NT2: they return `&mut Self` / `&Self`, and `AnyController` gets inherent methods of the same names that dispatch by `match`; the ten call sites in `tcp.rs` are unchanged | NT2 |
| function pointer type `TcpTimestampGenerator = fn() -> u32` | `wire/tcp.rs` | NT1: an opaque type declared outside `verus!` with an `external_type_specification` and a trusted `call`; one call site in `wire` changes, `tcp.rs` none | NT1 |
| `f64`, `usize as f64` | Cubic | Cubic trusted (NG-cubic) | — |
| trait default method bodies in a `pub(super)` trait (Verus internal error: "body more public than the function") | 8 in `congestion.rs` | move the defaults into the implementing types, or make the trait's visibility match | T9 |
| a closure capturing a mutable variable (`filter_map(move \|c\| { offset += … })`) | 1 in `assembler.rs` (`iter_contigs`, used by SACK ranges) | an explicit loop collecting into a fixed array | T3 |
| a match arm with both `\|` and a guard | 1 in `dispatch` | two arms | T3 |
| std functions without a Verus specification: `cmp::min`, `slice::fill`, `Result::unwrap_or`, `Option::copied`, `div_ceil`, `unsigned_abs`, `leading_zeros`, `mem::size_of`, iterator `sum` / `filter_map` / `min`, `copy_from_slice` | about 16 | `assume_specification` in the port's shims, as raft-rs and Timely do | T7 |
| `fmt::Display` / `Debug` impls inside `verus!` | `assembler.rs`, `tcp.rs`, `wire` | outside `verus!` | T8 |

**Accepted as is.** Structs with `&'a [u8]` fields (`TcpRepr`) and `ManagedSlice<'a, T>` holding a
`&'a mut [T]`. Methods returning `&mut [T]` (`enqueue_many`, `get_unallocated`). The closure APIs of
`send`/`recv` and `dispatch` with their lifetimes, which need `requires` specifications only. User
`ops::Add` and `PartialOrd` impls on `TcpSeqNumber`. Tuple matches with guards, `?`, `Option::map`,
fixed arrays.

**Consequence for N1.** The verbatim share should be close to raft-rs's 98%:
- five rewrites in `tcp.rs` (four let chains, one split arm);
- a handful in the storage files;
- the controller dispatch in `congestion.rs`.

The `--no-verify` pass stops at the first phase that reports errors, so N1 may still meet errors from
later phases; they will be added here.

## 8. Fidelity and performance (N6)

**Fidelity.**
1. **Ledger.** The diff-1 ledger and the verbatim share (N1).
2. **smoltcp's own tests.** A fork of smoltcp at the pin whose `socket/tcp.rs`, `storage/assembler.rs`
   and `storage/ring_buffer.rs` are the port with the ghost code erased. smoltcp's 200 TCP unit tests
   (copied back verbatim into the fork), the assembler and ring-buffer tests, and the crate's
   integration tests must pass as they do on the original.
3. **Differential traces.** The first cut's harness (51 scenarios / 1,337 commands), extended to what it
   never exercised:
   - options (MSS, window scaling, timestamps, SACK);
   - Nagle and delayed ACK on;
   - timeouts and keep-alive;
   - buffers larger than 64 bytes;
   - failed emission;
   - randomized segment sequences (loss, duplication, reordering, overlap, and adversarial ACK and RST
     values) between two sockets.

   The comparison is of observable state and emitted segments after each command.
4. **Examples.** `loopback.rs`, `server.rs` and `client.rs` run unchanged on the fork.

**Performance**, port (ghost erased) against the original:
- throughput and latency with `examples/loopback_benchmark.rs`, and `benches/bench.rs`;
- per-call micro-benchmarks of `process` and `dispatch` on fixed segment workloads;
- for an embedded stack: code size of a `no_std` build for a Cortex-M target and `size_of::<Socket>()`.

Every difference is attributed to a T/NT category, as Timely's P-1/P-2 were. A slowdown caused by a
transformation is either fixed with verified code or recorded.

**Performance study (2026-11-02, branch `smoltcp-perf`, [perf.md](perf.md)).** The port with every fix against the
original at the pin, on a dedicated machine with repetitions and intervals: S1 the socket alone, S2 upstream's
`loopback_benchmark`, S3 upstream's `benchmark` against the Linux stack over TAP (user's choice; the Cortex-M build
and a many-connection latency study are not done).
Measured 2026-11-02 on an AWS c7i.8xlarge (1,140 runs). No end-to-end figure is worse in the fork: S2 is within
1.5%, S3 within its 2-5% resolution. The socket alone is 0-0.7% faster in throughput and 1-3% in round trips.
`process` with 4 KiB buffers is 2-4% slower per call, which is code layout; it is recorded, not fixed (perf.md §5).

## 9. End state

A fork of smoltcp at the pin whose TCP socket is the verified port, usable without source changes by
smoltcp's users. It comes with:
- the abstract spec and its proofs (N0);
- the refinement, panic-freedom and composition proofs (N1–N4);
- the findings with witnesses on the newest upstream, and the detection record (N5);
- fidelity and performance evidence (N6).

## 10. Non-goals

- **Liveness.** The connection completes, retransmission eventually succeeds, no wedge. This includes #1
  and the review's "stuck retransmission" issues; they are reported from witnesses, not from the proof.
- **Congestion-control quality** and RFC 5681/6298 conformance of timing. These are scheduling, and the
  spec allows any.
- **Excluded layers.** The IP layer, routing, neighbour discovery, the device, the wire codec and
  checksums. The other socket types (UDP, ICMP, DNS, DHCP, raw).
- **Attacks the network contract excludes.** Blind injection with guessed sequence numbers, beyond what
  R1–R4 cover.

## 11. Risks

| Risk | Where it bites | Mitigation |
|---|---|---|
| Verus rejects much of `tcp.rs` (closures in `send`/`recv`, lifetimes in `ManagedSlice`, operator traits on `TcpSeqNumber`, `f64`) | N1 | the spike first; a new NT category with a performance argument for each rejection; gate rows rather than rewrites |
| `process` is about 700 lines with nested matches | N2, N3 | lemmas per arm group (the raft-rs `step` lesson); opaque invariant bundles; no proof function near the rlimit, checked on rolling Verus. **Met in N2**: neither measure alone converged; split by NT7 (`port-audit.md` §5.12) |
| The assembler view is hard (relative contig encoding to an absolute map) | N3 | prove the assembler against an abstract interval set first, as a module of its own, as raft-rs proved `read_only.rs` |
| The spec turns out too strict for correct behaviour | N3 | widen the general action with the reason recorded (§6 step 4) |
| S4 needs a premise smoltcp cannot meet | N0b, N5 | the premise is stated on the theorem; if smoltcp's 10 s violates it, that is the finding, not a reason to weaken S4 |
| The result is read as "smoltcp's TCP is verified" | the paper | state the gate, NG rows and network contract next to every claim |
| Shuai's parallel work | all | the N line lives on its own branch `smoltcp`; `work/smoltcp` is only read from, merges are coordinated |

## 12. Open questions (to settle before or in N0)

- ~~The first cut's code.~~ **Decided 2026-10-08 (user): a new branch `smoltcp`.** The first cut stays
  on `work/smoltcp` and serves as reference (§2).
- **The value of MSL** for S4: RFC 9293's 2 minutes, or a parameter, with smoltcp's 10 s read as
  "MSL ≤ 5 s"?
- **Timestamps.** Should they enter the spec (PAWS, RFC 7323 §5) or stay RTT-only and invisible? PAWS is
  a protection against wrapped sequence numbers, which bears on NG-net.
- **The challenge ACK.** Should the spec state a fidelity obligation for RFC 9293's challenge ACK
  ("an action the spec requires as a response is not refused")? That would catch #1, but it is outside
  safety refinement. It is optional, and its cost is decided after N3.
- **Who does the blind review** of N0? Proposed: a fresh agent session that is given only RFC 9293 and
  the spec, and is not shown the first cut or `review-2026-10-08.md`.
- ~~Flow control.~~ **Decided 2026-10-08 (user): R4 is added.** New text stays within the peer's
  advertised window plus one probe octet; window scaling becomes a coupling obligation.

# The abstract TCP endpoint spec (N0)

> Written 2026-10-08 on branch `smoltcp`, before any port of an implementation. Code:
> `src/protocol/Tcp/`. This document is self-contained so that it can be reviewed against RFC 9293
> alone (§6); it does not discuss any implementation or any known defect.

## 1. What the spec is

An abstract state machine for one TCP endpoint, and a model of two endpoints over a network, written
from RFC 9293. It says what TCP allows an endpoint to do, not how an implementation schedules it.
- **No implementation mechanisms.** There are no timers, no congestion window, no Nagle rule, no RTT
  estimator and no buffer layout.
- **Sequence numbers** are absolute offsets in the sender's sequence space, counted from its initial
  sequence number (ISN). The SYN is offset 0, data byte `k` is offset `k + 1`, and the FIN follows the
  last data byte (RFC 9293 §3.4). The 32-bit wire value, `(ISN + offset) mod 2^32`, belongs to an
  implementation's coupling.
- **One received segment is several actions** (its SYN, ACK, window, text and FIN), taken in the order
  of the checks of §3.10.7.4.
- **What a segment carries** (`types.rs`):
  - the flags SYN, FIN, RST;
  - `seq` in the sender's space and `ack` in the receiver's space;
  - `wnd`, the advertised window in bytes (a window scale is encoding);
  - the text.

  Other options and urgent data are not modelled.

| File | Contents |
|---|---|
| `types.rs` | segments, sequence-space arithmetic, `Config { msl }` |
| `endpoint.rs` | the endpoint state, the 15 actions, `endpoint_step` |
| `robust.rs` | R1–R4: one endpoint against any input |
| `dist.rs` | two endpoints, a clock, a grow-only set of packets: one connection |
| `stream.rs` | S1–S3: the byte-stream theorems on `dist.rs` |

## 2. State (`endpoint.rs`, `Endpoint`)

| Field | Meaning | RFC 9293 |
|---|---|---|
| `open` | Closed / Listen / Active | §3.3.2 |
| `peer_syn` | the peer's SYN has been received (IRS known) | §3.10.7.3 |
| `out`, `fin_queued` | the bytes the application wrote; whether it closed | §3.10.2, §3.10.4 |
| `una` | SND.UNA as an offset | §3.3.1 |
| `max_sent` | one past the highest offset ever emitted (SND.NXT never rewound) | §3.3.1 |
| `snd_edge` | SND.UNA + SND.WND, the largest the peer ever advertised | §3.8.6 |
| `rcvd`, `rcv_nxt` | received bytes by stream index; all indices below `rcv_nxt` present | §3.3.1 RCV.NXT |
| `consumed`, `peer_fin` | bytes the application read; the index of the peer's FIN | §3.10.3, §3.10.7.4 |
| `passive`, `both_done_at`, `reset` | the peer's FIN came before the application closed; the start of the quiet time (both FINs done, moved to every later emission); reset | §3.6.1, §3.10.4, §3.10.7.4 |
| ghost `incarnation`, `app_in` | the connection count; everything the application read | — |

The eleven state names of §3.3.2 are functions of `open`, `peer_syn`, `una`, `fin_queued`, `max_sent`,
`peer_fin`, `both_done_at` and `reset`. For example, ESTABLISHED is
`open == Active ∧ peer_syn ∧ una ≥ 1 ∧ ¬fin_queued ∧ peer_fin == None`, and TIME-WAIT is
`¬passive ∧ both_done_at ≠ None ∧ open ≠ Closed`. So simultaneous open and simultaneous close need no
separate actions.

## 3. Actions and their sources

| Action | Guard and effect | Source in RFC 9293 |
|---|---|---|
| `Listen`, `Connect` | from Closed: a fresh connection, passive or active | §3.10.1 |
| `Write(bytes)` | not after Close: `out += bytes` (any amount, including none) | §3.10.2 |
| `Read(n, bytes)` | `consumed + n ≤ rcv_nxt`; `bytes` are `rcvd[consumed .. consumed + n]` | §3.10.3 |
| `Close` | `fin_queued := true` | §3.10.4 |
| `Abort` | reset and Closed | §3.10.5 |
| `Emit(seg)` | see below | §3.8, §3.10 |
| `ResetIn(seg)` | an RST, or a SYN once synchronized: reset and Closed | §3.10.7.4 second and fourth checks |
| `SynIn(seg)` | the peer's SYN (offset 0) fixes its space; LISTEN becomes Active | §3.10.7.2, §3.10.7.3 |
| `AckIn(seg)` | `una < ack ≤ max_sent` ⇒ `una := ack` | §3.10.7.4 fifth check |
| `WndIn(seg)` | `una ≤ ack ≤ max_sent` ⇒ `snd_edge := max(snd_edge, ack + wnd)` | §3.10.7.4 fifth check, §3.8.6 |
| `DataIn(seg, lo, hi, nxt)` | stores any part `[lo, hi)` of the text at indices `≥ rcv_nxt`, none once the peer's FIN is in; `rcv_nxt := nxt` over what is contiguous | §3.10.7.4 first and seventh checks |
| `FinIn(seg)` | the peer's FIN at `rcv_nxt`: `peer_fin := rcv_nxt`; `passive := ¬fin_queued` | §3.10.7.4 eighth check, §3.10.4 |
| `Ignore(seg)` | nothing | segments may be lost |
| `Finish` | both FINs done; if this endpoint closed first, `now ≥ both_done_at + 2·MSL`, where `both_done_at` moves to each later emission (acknowledging a retransmitted FIN restarts the wait): Closed | §3.6.1 MUST-13, §3.4.2, §3.10.7.4 TIME-WAIT |

**`Emit(seg)`.** The guard is `emit_ok`.
- **RST.** May be emitted at any time (§3.10.7.1, §3.10.5).
- **Any other segment** needs an Active endpoint. Then:
  - a SYN is at offset 0;
  - an ACK is at most RCV.NXT (`rcv_point`), and only once the peer's SYN is in;
  - text is the application's bytes at their offsets (retransmission allowed);
  - new text ends within `max(snd_edge, una) + 1`: the window plus one probe octet (§3.8.6, §3.8.6.1);
    old text may be retransmitted beyond the window (§3.8.6, MAY-7);
  - a FIN follows the last byte after a Close;
  - a segment wholly below SND.UNA may carry anything, as a keep-alive does (SND.NXT−1 with one
    garbage octet, §3.8.4);
  - a segment without SYN, FIN or text may carry any sequence number.

**Declared widenings**, each because no theorem of §4 needs the narrower guard:
- **Emission policy.** Any policy within the window. Congestion control (RFC 5681), Nagle,
  delayed ACK and retransmission timing (RFC 6298) only decide when and how much.
- **Window.** The endpoint may advertise any window of its own, and the peer's window edge is the
  largest it ever advertised. The SND.WL1/WL2 rule of §3.10.7.4 is dropped: a reordered update never
  makes the spec stricter.
- **Reset.** Any RST resets; the in-window sequence check of §3.10.7.4 and RFC 5961's exact match are
  dropped, since a reset is always safe. A SYN in a synchronized state may reset (one of the two
  responses §3.10.7.4 allows) or be ignored.
- **Dropping.** Any segment may be ignored, and any part of a segment's text dropped (window, buffer
  space).
- **Application calls.** `Write` before `Connect`, `Write` and `Read` after a reset, and `Close` in
  LISTEN or SYN-SENT without deleting the connection are allowed.
- **Sequence and ACK-bit checks.** The first check of §3.10.7.4 (an unacceptable segment is dropped)
  and "if the ACK bit is off drop the segment" are not applied. `AckIn` and `WndIn` read SND.NXT as
  `max_sent`. An ACK-only segment may advance `una` in SYN-SENT. Text may be stored beyond RCV.WND.
  R1–R4 and S1–S3 need only the ACK range check.
- **Window rule.** The one-octet probe allowance applies with an open window too, and a FIN is not
  counted against the window.
- **RST emission.** An RST may be emitted at any time, with any sequence number, acknowledgment and text
  (§3.5.2 restricts both when and how). Receivers widen RST handling anyway.
- **Before ESTABLISHED.** Text and FIN may be emitted before the connection is established (§3.10.2
  queues them).

**Declared narrowings** (behaviour RFC 9293 allows that no action expresses; none is needed by a
correct endpoint for the theorems, each is scoped):
- reopening a connection from TIME-WAIT (§3.6.1, MAY-2): S4's model (N0c);
- LISTEN becoming SYN-SENT on a SEND with a remote socket (§3.10.2): out of scope;
- data on a SYN (RFC 7413, TCP Fast Open): out of scope;
- CLOSE in LISTEN or SYN-SENT deleting the connection: modelled as `Abort`, which sets `reset`.

## 4. Theorems

| Name | Statement | Verus |
|---|---|---|
| R1 | `una ≤ max_sent`; within a connection neither decreases | `robust.rs::theorem_r1_no_phantom_ack` |
| R2 | once the peer's FIN is at `f` it stays at `f`, and `consumed ≤ f` | `theorem_r2_eof_final` |
| R3 | `app_in == rcvd[0 .. consumed]`; within a connection a step only extends `app_in` | `theorem_r3_in_order` |
| R4 | new text ends within the largest edge the peer ever advertised (or `una`) plus one octet; `snd_edge` only grows. It restates `window_ok`'s guard as a property of every emission | `theorem_r4_window` |
| S1 | each application's reads are a prefix of the peer's writes | `stream.rs::theorem_s1_prefix` |
| S2 | a byte below the sender's SND.UNA is in the receiver's contiguous prefix, with the sender's value | `theorem_s2_acked_received` |
| S3 | once the peer's FIN is received at `f`, the peer closed, `f` is the length of its stream, and the received prefix is that stream | `theorem_s3_clean_close` |
| S4 | (planned, N0c) no byte crosses incarnations of a 4-tuple, under the quiet time and an ISN premise | — |

**Scope of the theorems.**
- **R1–R4** hold for any sequence of incoming segments, with no network premise.
- **S1–S3** hold on `dist.rs`: two endpoints, each opening once, over a network that loses, duplicates
  and reorders but delivers only emitted segments. Since A18-2 (2026-10-30) the model has no global
  clock: an endpoint's step carries its own reading, which its actions compare only with its own earlier
  readings (TIME-WAIT), so S1–S3 need no relation between the two endpoints' clocks. S4 (N0c) will
  relate the readings to real time.

The proof carries one invariant, `stream.rs::dinv`, with three parts:
- every segment in flight is either a keep-alive inside acknowledged space or carries its sender's own
  bytes;
- what a receiver stores agrees with the sender's stream;
- the sender's SND.UNA is at most the receiver's RCV.NXT.

The last part is what makes a keep-alive's garbage octet harmless.

**Verification.** 25 items, 0 errors, no `assume`, `admit` or `external_body`, and no
automatically chosen triggers. Verus 0.2026.10.04:

```bash
verus --crate-type=dylib src/lib.rs --verify-module protocol::Tcp::types \
  --verify-module protocol::Tcp::endpoint --verify-module protocol::Tcp::robust \
  --verify-module protocol::Tcp::dist --verify-module protocol::Tcp::stream
```

## 5. Model-checkability (by inspection)

These are the criteria of the Timely spec review.

| Criterion | Assessment |
|---|---|
| Finite instance | Bound the byte alphabet (two values), `out` (a few bytes), the offsets and acknowledgments (to `0 .. |out| + 2`), segment text (to `|out|`), the advertised window `wnd` (and with it `snd_edge`), `msl` and the clock horizon. `rcvd` then has at most `|out|` keys, and the network is a finite set of finite segments. `app_in` is dropped (it is a function of `rcvd` and `consumed`); `incarnation` becomes one bit, "opened", which is all `dist.rs` uses |
| Local guards | Every guard reads one endpoint and at most one segment. The parameters of `DataIn` range over the segment's own text |
| Nondeterminism | Every choice is over a finite set in a bounded instance: what to emit, which part of the text to store, which packet to deliver |
| One closure | `DataIn`'s `nxt` asks that all indices in `[rcv_nxt, nxt)` be present: a bounded scan |
| Nothing implementation-specific | No timer, buffer layout, congestion state or option encoding |

Verdict: model-checkable in the sense used for the Raft, Timely and Kademlia specs. No model checker has
been run, by project decision.

## 6. Blind review

**Done 2026-10-08.** The reviewer was a separate agent session. It read only this document,
`src/protocol/Tcp/` and RFC 9293 (rfc-editor.org), and opened no implementation, no other document of
the case study and no git history. Its findings, and what was done:

| # | Severity | Finding | Resolution |
|---|---|---|---|
| 1 | Medium | `passive := ¬fin_emitted` lets an endpoint that closed but has not yet sent its FIN skip TIME-WAIT; §3.10.4 puts it in FIN-WAIT-1 and §3.6.1 MUST-13 makes it wait | Fixed: `passive := ¬fin_queued` |
| 2 | Medium | The TIME-WAIT timeout is never restarted on a retransmitted FIN (§3.10.7.4, TIME-WAIT) | Fixed: the quiet time restarts at every emission once both FINs are done, so acknowledging a retransmitted FIN restarts it |
| 3 | Medium | The first-check sequence test and the ACK-bit check are skipped without being declared; SND.NXT is read as `max_sent` | Declared (§3) |
| 4 | Low–Medium | The probe octet is allowed with an open window, and FIN is not counted; R4's name overstates it | Declared (§3); R4 re-described (§4) |
| 5 | Low | Undeclared harmless widenings (RST emission, ACK-only in SYN-SENT, data before ESTABLISHED, CLOSE in LISTEN, Write after reset, storage beyond RCV.WND) | Declared (§3) |
| 6 | Low | Narrowings: MAY-2, LISTEN→SYN-SENT on SEND, data on SYN, CLOSE in LISTEN as Abort | Declared (§3), scoped |
| 7 | Low | Model-checking bounds incomplete (`wnd`, negative `ack`, `incarnation`) | §5 completed |

**Confirmed correct by the reviewer:**
- the sequence-space conventions (no off-by-one in SYN, data, FIN, `rcv_point`, `text_end`,
  `fin_acked` or S2's premise);
- the acceptable-ACK range;
- the keep-alive clause (the garbage octet sits below the receiver's RCV.NXT);
- that no text is stored after a FIN;
- simultaneous open and simultaneous close;
- that S1–S3 match their statements and none is vacuous.

The reviewer's notes on clauses that trace directly to the RFC are kept in the agent transcript and are
not repeated here.

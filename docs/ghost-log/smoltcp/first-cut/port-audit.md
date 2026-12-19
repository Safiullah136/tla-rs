# Decoded port fidelity audit

Source pin: `87b463f50c15f30e4cd2e2725a3bcd5cb883e4d9`.
The executable core is in `src/ports/smoltcp/`; it does not use the RFC model
or delegate execution to the native crate. No generated files are edited.
The native comparison and feature/proof boundaries are in
[boundary-study.md](boundary-study.md).

## Source-to-port map

Line ranges below refer to the pinned original, not the changing port layout.

| Pinned source | Port | Preserved decisions / explicit transformation |
|---|---|---|
| `wire/tcp.rs:39-83` | `types.rs` | `TcpSeqNumber` becomes a 32-bit modular `u64` identity; signed difference reproduces source comparisons. At the antipode `<` holds in both directions; `>` is not reversed `<`. Honest-order antisymmetry excludes the tie. |
| `storage/ring_buffer.rs`; `tcp.rs:1311-1437` | `ring.rs`, socket `send`/`recv` | Fixed slots, wrap-aware head, readable allocated view, free-region writes, contiguous enqueue, suffix dequeue. Actual copied/accepted lengths drive bookkeeping. Pending-byte preservation is part of the dequeue contract. |
| `storage/assembler.rs:129-314`; `build.rs:16` | `assembler.rs` | Four ordered half-open intervals represent native hole/data contigs. Touching ranges coalesce; full rejection leaves state unchanged; offset-zero front insertion remains permitted when full. Gap-fill output includes older buffered ranges, not only the current payload. |
| `tcp.rs:977-1045,1086-1140,1157-1189` | socket lifecycle | Reset/listen/connect/close/abort keep source phase and field-retention decisions. Explicit IPv4 source-address connect; zero listen address represents wildcard. TIME-WAIT is not open for listen/connect. |
| `tcp.rs:1628-1655` | `accepts` | Closed rejection; LISTEN excludes ACK and RST (#851 fixed); connected tuple or listen ownership. Native harness calls `process` only after ownership selection. |
| `tcp.rs:1679-1777` | process ACK gate | SYN-SENT exact ACK cases, simultaneous open, stray ACK handling, missing ACK drop, SYN-RECEIVED exact ACK. General ACK upper bound remains the **queued TX extent**, not an RFC transmitted watermark. |
| `tcp.rs:1779-1906` | receive window gate, `window.rs` | Receive front is physical base plus unread RX; right edge is last advertised ACK plus window. Native payload-only length and endpoint-in-window tests remain. Slice skip and free-front assembly offset are distinct. Out-of-window RST is dropped; TIME-WAIT refresh precedes replies. |
| `tcp.rs:1910-1949` | ACK length/control normalization | SYN/FIN slots are excluded from application-byte dequeue; PSH is normalized; source FIN suppression for a later segment start is retained. |
| `tcp.rs:1952-2130` | exhaustive state/control handler | LISTEN SYN, active/simultaneous open, reset/listen return, closing transitions, LAST-ACK behavior, and catch-all silent drop. Non-exact in-window RST still closes. Synchronized SYN still hits the catch-all. FIN's physical base increment still precedes payload assembly. |
| `tcp.rs:2132-2277` | ACK/bookkeeping tail, `timer.rs` | Remote-window update, exact TX dequeue, duplicate-ACK counter and third-duplicate fast retransmit, UNA advance/cursor catch-up, idle/RTO/probe timers. No congestion-controller notifications under the configured none controller. |
| `tcp.rs:2284-2362` | assembly/write/enqueue | Assembly failure retains earlier ACK/state/timer changes without writing payload. Success writes trimmed bytes and allocates the complete contiguous run. Source immediate/delayed ACK decisions are retained, including receiving text in CLOSE-WAIT. |
| `tcp.rs:1532-1625` | reply helpers | RST shapes, ACK/advertised-window updates, SACK range choice, one-second challenge throttle. Replies are descriptors over current TX storage, not allocated payload clones. |
| `tcp.rs:2372-2504,2506-2930` | `dispatch` | Source-address removal, timeout/RTO/fast-retransmit pre-emission changes; source scheduling order; Nagle, MTU/MSS/remote limits; first contiguous TX slice; FIN/PSH; keepalive/persist probe; failed-emit frontier behavior; successful cursor/ACK/window updates; one abort RST. |
| `tcp.rs:203-299,302-449` | `timer.rs` | Integer weighted-ceiling RTT averages, first sample, RTO clamp 1000..60000, backoff, fourth-backoff sample invalidation, and timer phases. |

The four-descriptor assembler searches/shifts are bounded-unrolled for proof
tractability. This changes loop structure, not interval decisions. Receive and
ACK gates may be allocation-free private helpers rather than one monolithic
handler; predicate order and source mutations remain the fidelity obligation.

## Physical ownership and replies

RX/TX are owned fixed-capacity byte buffers. The assembler stores four fixed
descriptors. Construction initializes storage; processing does not resize
buffers or clone incoming payloads. Required buffer allocation is performed
before byte initialization rather than growing a vector during initialization.

`Reply` records endpoints, sequence/ACK/control/window, options, and a payload
slice descriptor. `reply_byte` reads that descriptor from the real TX buffer
(or the source's keepalive zero byte). Consumers must serialize/capture it
before a subsequent TX mutation; retaining only the descriptor does not retain
an immutable packet. A failed emission may still return an attempted reply,
but it does not advance the successful-emission frontier. Source pre-emission
timer changes remain.

`SocketView` is ghost-only. It exposes ordered allocated bytes, pending bytes
covered by the assembler, and the separate physical/application receive bases.
The physical base includes the FIN slot. **`remote_last_seq` can rewind on RTO**:
it is the source's current transmit cursor, not an immutable historical maximum
of successfully emitted data. An end-to-end history must retain that maximum
separately; the model history does so through emitted-prefix records.

## Verified contracts versus original fidelity

Core contracts cover source serial/clipping/ACK arithmetic, buffer
prefix/suffix/frame behavior, assembler union/full rejection/contiguous-front
semantics, timer bounds, ordered send/receive effects, source processing frames,
and dispatch validity/reply bounds within the written domain. These are not
universal RFC-refinement contracts.

The processing contracts intentionally expose source behavior for synchronized
SYN, accepted RST, queued-data ACK, and in-order data in ESTABLISHED/CLOSE-WAIT.
The separate coupling cells compare those actual effects with the independent
model; four fail the RFC-based refinement predicate by construction of real
handler calls, not by inventing post-states.

The source comparison checks decoded payload and state, not Rust instruction
identity or encoded option/header bytes. Ring/assembler representations are
semantic translations; native and port test snapshots compare ordered bytes,
active intervals, and covered pending bytes. Unused descriptor slots are not a
wire or application observation.

No global proof result is inferred from a compile-only run. The complete proof
entry is `scripts/verify_smoltcp.sh --no-cheating`; the comparison runner's normal
mode compiles with verification. Trusted host parsing/formatting is isolated in
`driver.rs` and `scripts/bench/smoltcp/native.rs`.

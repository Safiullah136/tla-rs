# smoltcp: findings (N5)

> Roadmap §6, step 6. Each finding links a failed obligation (`failure-log.md`), the commit that
> recorded it, and a witness on **unmodified upstream** smoltcp. The witnesses are
> `scripts/bench/smoltcp/witness/witness.rs`, run by `run.sh`. Each one drives the socket only
> through its public calls and the interface's entry points (`process`, `dispatch`, `poll_at`), with
> segments a peer could send, and writes no internal field.
>
> **Upstream.** The pin `87b463f5` is also the newest `master` (2026-10-09; `git ls-remote origin HEAD`),
> so one run covers both. Every witness passes in a debug build and in a release build (`--release`);
> where the two differ, the row says so.
>
> No upstream report is made until the user decides (roadmap §6).

## 1. Summary

| Finding | Failure log | Consequence | Trigger | RFC | Witness |
|---|---|---|---|---|---|
| TCP-05 | #5 | **remote panic**: a smoltcp client accepts text up to twice its buffer before its first ACK. A debug build panics at once; a release build panics when the hole before the text is filled | misbehaving peer (server) | RFC 7323 §2.2: a SYN's window is never scaled | `witness_tcp05_synack_window_doubled`, `witness_tcp05_release_fill_panics` |
| TCP-06 | #6 | **panic** in `poll_at` (debug and release): sequence-number underflow in `last_scaled_window` | honest peer: a simultaneous open, the peer's SYN arriving before smoltcp's first egress | RFC 9293 §3.5, MUST-10 (simultaneous open must work) | `witness_tcp06_simultaneous_open_poll_at_panics` |
| TCP-07 | #7 | none found. The broken window relation is reachable (RST in SYN-RECEIVED, then a new SYN), but `poll_at` and `dispatch` return before `window_to_update` while the new SYN|ACK is unsent | — | — | `witness_tcp07_relisten_stale_window` (no panic) |
| TCP-08 | #8 | none by itself: a FIN on a zero window is taken | honest or misbehaving peer | RFC 9293 §3.10.7.4, first check (SEG.LEN counts the FIN) | `witness_tcp08_fin_on_zero_window` |
| **TCP-09** | #15 | **silent truncation**: a FIN whose text the window cut is taken. The application reads 64 of 100 octets and then EOF, and the ACK covers one octet that was never delivered | misbehaving peer witnessed; an honest peer can trigger it when window scaling moves the right edge back (not witnessed) | RFC 9293 §3.10.7.4 (text past the window is trimmed, and a FIN past it is not processed) | `witness_tcp09_fin_with_cut_text_truncates` |
| **TCP-10** | #10 | **the handshake or the close never completes**. (a) `close()` in SYN-RECEIVED before the SYN|ACK goes out: the FIN is sent on the ISN, and the SYN|ACK is never sent. (b) `close()` after the SYN|ACK: the ACK of the SYN is read as the ACK of the FIN, the socket moves to FIN-WAIT-2 and never sends its FIN | local caller (an application that closes during the handshake) with an honest peer | RFC 9293 §3.4 (the SYN occupies the ISS), §3.10.4 (CLOSE in SYN-RECEIVED) | `witness_tcp10a_fin_on_isn`, `witness_tcp10b_syn_ack_read_as_fin_ack` |
| TCP-11 | #11 | text sent past the peer's window: a fast retransmission sends an MSS (536 octets) into a 100-octet window | honest peer and network (three duplicate ACKs, a small window) | RFC 9293 §3.8.6 (the sender should not send beyond the window) | `witness_tcp11_fast_retransmit_past_window` |
| **TCP-12** | #12 | **silent corruption**: a keep-alive puts a zero octet on the sequence number of an unacknowledged byte, so a peer that missed that byte takes 0x00 as data. The retransmission timer also stays idle with text in flight | honest network, keep-alive on, the device refusing one fast retransmission | RFC 9293 §3.8.4; RFC 1122 §4.2.3.6 (keep-alive on an idle connection, SND.NXT − 1 already acknowledged) | `witness_tcp12_keepalive_over_unacked_byte` |
| TCP-13 = first cut #3 | #13 | **data loss**: an ACK of queued but unsent text dequeues it as delivered | misbehaving peer | RFC 9293 §3.10.7.4, fifth check (an ACK of something not yet sent: drop it) | `witness_tcp13_ack_of_unsent_data` |
| TCP-14 = first cut #4 | #14 | **read after EOF**: text after the peer's FIN is stored and read | misbehaving peer | RFC 9293 §3.10.7.4, seventh check (in CLOSE-WAIT and later, ignore the text) | `witness_tcp14_text_after_fin` |
| P4 / NG-tw | #9 | TIME-WAIT ends 10 s after the peer's FIN arrived, however late its ACK went out. In the witness the ACK leaves at 9.5 s and the socket closes 0.5 s later | honest network; a deliberate constant (`CLOSE_DELAY`) | RFC 9293 §3.10.7.4 TIME-WAIT, MUST-13 (2·MSL) | `witness_p4_timewait_from_fin_not_last_ack` |
| TCP-02 | #2 | a keep-alive interval near `i64::MAX` µs overflows `Instant + Duration`: a panic in a debug build, a wrapped instant in a release build | local caller (configuration) | — | `witness_tcp02_huge_keepalive_overflows` |

Not witnessed:
- TCP-01 (#1): an RTT sample above 2^29 ms needs a host that stalls for days.
- TCP-03 (#3): needs a transmit buffer above 2 GiB, filled.
- #4 is an observation, not a candidate.

## 2. How each was found

The evidence protocol (roadmap §6) separates what the method found from what was known before it.

| Finding | Known before | How it came up |
|---|---|---|
| TCP-13, TCP-14 | yes: first cut #3 and #4 | predicted as P1 and P2 in `coupling.md` §5 before instrumentation; the verifier confirmed each by a failed obligation (#13, #14) |
| TCP-09 | no | predicted as P3 in `coupling.md` §5 (written before instrumentation) from reading `process` against the spec's `FinIn`; the verifier confirmed it (#15) |
| TCP-10 | no | not predicted; the verifier flagged the FIN on the ISN in `dispatch` (N3-5, `!seg.syn ==> seg.seq >= 1`) and the FIN-WAIT-2 shortcut in `process` (N3-6, `e0.una >= 1`) |
| TCP-11, TCP-12 | no | not predicted; flagged in `dispatch` (N3-5): `window_ok` and the keep-alive's position. §5 had expected the keep-alive to be fine |
| TCP-05 to TCP-08 | no | flagged in N2 by the window relation in `wf` (panic-freedom), before any refinement |
| P4 | known as a design choice | predicted in `coupling.md` §5; the verifier confirmed it on `Finish`'s time guard (#9) |
| TCP-02 | no | flagged in N2 by an overflow obligation |

Every finding in the table entered `failure-log.md` before its witness was written.

## 3. Notes on the witnesses

- **TCP-05.** The client's SYN advertises 65535 (unscaled, buffer 100000, shift 1). The server's
  SYN|ACK enables scaling; before the client's first ACK, the server sends 2000 octets at offset
  99000. That is inside `65535 << 1` and past the buffer. A debug build stops at
  `debug_assert!(len_written == payload_len)`. A release build records the octets in the reassembler
  without writing them, and panics in `RingBuffer::enqueue_unallocated` (`assert!`) once the hole
  before them is filled.
- **TCP-06.** `connect`, then the peer's SYN (no ACK) before the first `dispatch`. SYN-SENT moves to
  SYN-RECEIVED with `remote_last_ack` = the peer's ISN and `remote_last_win` = 0. `poll_at` reaches
  `window_to_update` and panics ("attempt to subtract sequence numbers with underflow"). In an
  interface, ingress before egress in one poll cycle is enough.
- **TCP-07.** Reclassified: the obligation of #7 protects `wf`'s window relation, which the scenario
  does break, but no reachable call reads the relation before the next SYN|ACK repairs it. The
  premise stays (the proof needs it), and the row records "no consequence found".
- **TCP-09.** Combined with TCP-14, the peer's retransmission of the cut text after the FIN would be
  stored as text after EOF.
- **TCP-10 (a).** Three polls emit the FIN at seq 10000, the ISN (the test build's ISN), ACK 5001,
  never a SYN|ACK. A peer in SYN-SENT drops a segment without SYN (RFC 9293 §3.10.7.3), so the
  handshake cannot complete.
- **TCP-10 (b).** After the SYN|ACK, `close()`, then the peer's plain ACK of the SYN: FIN-WAIT-2, and
  no FIN in 19 later polls. The peer never learns that the application closed.
- **TCP-12.** Keep-alive at 1 s. 50 octets sent; four ACKs of SND.UNA start a fast retransmission,
  which `dispatch_decide` books by setting the timer idle; the device refuses it. At 1020 ms the
  socket sends `seq = SND.UNA + 49` with payload `[0]`: byte 49, which the peer has not acknowledged.
- **P4.** This is a configuration finding rather than a defect: smoltcp documents `CLOSE_DELAY` = 10 s.
  The witness adds the egress lag. The quiet time after the last emission can be shorter than 10 s.
  How it bears on S4 (old duplicates in a new incarnation) is N0c's.

# smoltcp: findings (N5)

> Roadmap §6, step 6. Each finding links a failed obligation (`failure-log.md`), the commit that
> recorded it, and a witness on **unmodified upstream** smoltcp. The witnesses are
> `scripts/bench/smoltcp/witness/witness.rs`, run by `run.sh`. Each one drives the socket only
> through its public calls and the interface's entry points (`process`, `dispatch`, `poll_at`), with
> segments a peer could send, and writes no internal field.
>
> **Upstream.** The pin `87b463f5` is also the newest `master` (2026-10-09; `git ls-remote origin HEAD`),
> so one run covers both. Every witness passes in a debug build and in a release build (`--release`);
> where the two differ, the row says so. `master` has moved since (`24bda3b4` on 2026-10-29); §4
> compares its TCP fixes with these findings.
>
> **Reported upstream on 2026-10-31** (user's decision), issues only, each with its fix proved in the port
> (`fixes.md`): TCP-13 #1231, TCP-14 #1232, TCP-10 #1233, TCP-11 #1234, TCP-02 #1235 (smoltcp-rs/smoltcp).
> The issue texts are in `reports/upstream-drafts/smoltcp/`. TCP-05 and TCP-09 were reported by others
> (#1227, #1228); TCP-06 and TCP-12 are fixed on upstream `main`.
>
> **Fixed in the port, second batch (2026-10-31, `fixes.md` §4):** TCP-05 to TCP-09 and TCP-12, with their
> premises removed and a patch against upstream `main` for each. Not reported. Of the code premises only P4's
> (NG-tw) is left, kept as a deliberate deviation (`fixes.md` §4.4).
>
> **Contract audit (2026-10-31, §5).** Six findings, each witnessed on the pin and on `master`: TCP-01 and
> TCP-03 (earlier candidates, now witnessed), TCP-15 (failure-log #4, reclassified), and the new TCP-16,
> TCP-17 and TCP-18. Not reported upstream. The audit is how they were found; what they are differs
> (2026-11-01): TCP-01, TCP-03, TCP-15 and TCP-16 are bugs of the socket's own, verified code, each with a
> failing obligation (failure-log #1, #3, #17, #16); TCP-17 is code outside the region breaking a contract;
> TCP-18 is in the trusted Cubic and on 32-bit targets only.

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

Not witnessed at N5:
- TCP-01 (#1): judged then to need a host that stalls for days. Witnessed on 2026-10-31 (§5): a clock step
  is enough, since `Instant::now()` is the wall clock.
- TCP-03 (#3): needs a transmit buffer above 2 GiB, filled. Witnessed on 2026-10-31 (§5).
- #4 was an observation. On 2026-10-31 it became TCP-15 (§5): the shift of 15 breaks RFC 7323 and the
  composition's view agreement. On 2026-11-01 the verifier confirmed it (failure-log #17).

The contract audit of 2026-10-31 adds TCP-16 to TCP-18 (§5), found by checking the external contracts of the
proof against the code that has to meet them.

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

## 4. Upstream after the pin

Checked on 2026-10-29: `master` is `24bda3b4`. Four commits since the pin change the TCP socket. One of
them, `5fe57a1`, only fixes Cubic's `no_std` build. The other three fix bugs. They are other
authors' work, and each commit message says AI tools helped find the bug. None of them came from this
line, because no finding has been reported upstream (roadmap §6).

The comparison below comes from reading the code. The witnesses have not been re-run on the new
`master`; running the freshly cloned upstream code was blocked in the session that wrote this section.

| Upstream commit | What it fixes | Our earlier record (2026-10-09) | Found by this line? |
|---|---|---|---|
| `bd424c8` (2026-10-15, PR #1216) | A fast retransmission whose `emit` fails is never retried, so the connection can hang. `pending_fast_retransmit` is now cleared only after a successful `emit` | failure-log #12 names this cause: `dispatch_decide` clears the flag and sets the timer `Idle` before the segment is built, and a failing `emit` leaves both so | **The cause, yes; the consequence differs.** We report the safety consequence: the keep-alive's zero octet lands on an unacknowledged byte (TCP-12). The hang is liveness, which the spec does not state (roadmap §10). §1 mentions it in one clause ("the retransmission timer also stays idle with text in flight") |
| `bfe5f95` (2026-10-17, PR #1219) | Two stalls between the RTO timer and the zero-window-probe timer. (a) An ACK of part of the data that also closes the window replaces the RTO timer with the probe timer. When the window reopens, the timer goes `Idle`, and the data in flight is never retransmitted. (b) An RTO that fires on a closed window leaves no probe timer | none | **No.** Both are liveness. Stall (a), however, is a second way into TCP-12's state (below) |
| `336a1dd` (2026-10-22, PR #1223) | `last_scaled_window` underflows when a FIN arrives at a zero-window edge, which leaves RCV.NXT one past the right edge. The subtraction now saturates at 0 | failure-log #8 = TCP-08: the same state | **Yes.** Our record says that no panic follows from this state alone, and that still holds on `master`. The only caller, `window_to_update`, reads the window only in SYN-SENT to FIN-WAIT-2, and a FIN leaves those states. Upstream's test calls the private function directly |

Effect on the findings of §1 (by reading; not yet witnessed on `master`):
- **TCP-06** is fixed as a side effect of `336a1dd`. Its panic is the same subtraction, with RCV.NXT =
  ISN + 1 one past an edge whose window is 0, and that subtraction now gives 0. The commit does not
  mention the simultaneous open.
- **TCP-12.** `bd424c8` closes the witnessed path, a refused fast retransmission. The pending flag
  survives the failed `emit`, `seq_to_transmit` then sends the retransmission, and a keep-alive is
  attached only to an empty segment. `bfe5f95` closes the second path, stall (a), by keeping the RTO
  timer armed while data is in flight. The premise `ng_send` #12 excludes both paths: the verifier
  flagged the keep-alive site, not a path, and the premise says that a keep-alive is due only when
  nothing is in flight. §1, failure-log #12 and the witness, however, describe only the
  fast-retransmission path. On the pin, the second path is reachable with an honest peer that
  acknowledges part of the data and closes its window. It has not been witnessed whether that path,
  with keep-alive on, puts the zero octet on an unacknowledged byte.
- **TCP-08** is unchanged in substance: the state has no consequence by itself. It is now harmless in
  `last_scaled_window` too.
- **The other findings** (TCP-02, TCP-05, TCP-07, TCP-09 to TCP-11, TCP-13, TCP-14, P4): the three
  commits leave their code unchanged. For example, the fast retransmission still takes
  `min(effective_mss, tx_len)` octets from SND.UNA without the window limit (TCP-11).

**Witnesses re-run on `master` `24bda3b4` (2026-10-31).** Both builds, debug and release, were run with
cargo 1.98.0. The system cargo, 1.75, cannot parse upstream's edition-2024 manifest. Each build gives
12 passed and 2 failed, as the reading above predicts.

- **The two failures are TCP-06 and TCP-12, both now fixed upstream:**
  - TCP-06: `poll_at` no longer panics after the simultaneous open.
  - TCP-12: the socket retransmits the unacknowledged text instead of sending a keep-alive octet on it.
- **Every other witness behaves as on the pin:**
  - TCP-02: a panic in the debug build, a wrapped instant in the release build.
  - TCP-05: the debug assertion fires; the release build panics once the hole is filled.
  - TCP-09: the reader gets 64 octets, then EOF.
  - TCP-10a: the FIN goes out on the ISN, and no SYN|ACK follows.
  - TCP-10b: the socket moves to FIN-WAIT-2 and sends no FIN afterwards.
  - TCP-11: 536 octets are sent into a window of 100.
  - TCP-13: the send queue is emptied, and nothing is sent.
  - TCP-14: 5 octets after the FIN are read.
  - P4, TCP-07 and TCP-08 are unchanged.

## 5. Contract audit (2026-10-31): bugs found by checking the external contracts

**How these were found.** The proof of the verified region rests on contracts about the code
outside it: trusted rows (NG-host, NG-clock, NG-cubic, the axiom `axiom_rtt_sample_bounded`) and premises on
the caller (`Socket::new`'s buffers, NG-app). On 2026-10-31 every such contract was checked against the code
outside the region, on the pin and on `master` `24bda3b4`: the interface, the device documentation, the
`Instant` helpers, the ring buffer, Cubic, and what the public API lets an application do
(`coupling.md` §11 has the full table). The findings below are the contracts that a legitimate outside does
**not** meet. TCP-01, TCP-03 and TCP-15 had failure-log rows (#1, #3, #4) from N2, where an overflow or window
obligation led to the contract; each was then judged environmental or an observation and left unwitnessed. The
audit established that the contract does not hold, and the witnesses below show the consequence.

**What they are** (2026-11-01). The audit is how they were found, not what they are. Where the faulty code
is decides:
- TCP-01, TCP-03, TCP-15 and TCP-16 are bugs of the socket's own code, inside the verified region:
  `RttEstimator::sample`'s arithmetic, the sequence arithmetic with `Socket::new`'s unchecked transmit buffer,
  the shift computed in `Socket::new` and `reset`, and `Socket::new` taking any receive buffer. The premise
  that gated each (a 3b row: a legitimate use breaks it, and the socket then fails) hid an obligation that
  fails without it: failure-log #1 and #3 (N2), #16 and #17 (2026-11-01).
- TCP-17 is code outside the region breaking a contract the proof hands it: `Instant::now()` (feature `std`,
  not in the verified build) is the wall clock, while the clock the application passes must not go back.
- TCP-18 is in Cubic, which is trusted (`external_body`), and happens on 32-bit targets only, outside the
  proof's scope.

The witnesses are in `scripts/bench/smoltcp/witness/witness.rs` (section "Contract audit"), run by
`run.sh`; TCP-18 needs a 32-bit target and is run by `run_32bit.sh` (i686-unknown-linux-musl, the official
`rust-std` package in a private sysroot, linked with `rust-lld`). All were run on the pin `87b463f5` and on
`master` `24bda3b4`, in debug and release builds, with cargo 1.98.1; the results are the same on both.

| Finding | Contract (row) | Who breaks it | Consequence | Trigger | Witness |
|---|---|---|---|---|---|
| **TCP-01** (#1) | `axiom_rtt_sample_bounded`, NG-clock: an RTT sample is at most 2^29 ms | the sample is a difference of two clock readings, in ms, truncated to `u32`; nothing bounds it | debug build: `RttEstimator::sample` panics ("attempt to add with overflow" / "attempt to multiply with overflow"). Release build: `srtt` is left at the bogus sample (1.7e9 and 2.4e9 ms here) and the RTO is held at its 60 s maximum until enough samples dilute it | the first RTT sample of a connection (the SYN's or the SYN|ACK's) is above about 1.43e9 ms (16.6 days), or later samples about 2^31 ms. Two ways: a host suspended in the handshake; a clock step, since `Instant::now()` is the wall clock, the truncation makes the sample the step modulo 2^32 ms (49.7 days), and about two thirds of all step sizes overflow | `witness_tcp01_late_handshake_ack_overflows_rtte` (ACK 20 days late), `witness_tcp01_wall_clock_step_overflows_rtte` (SYN|ACK 10 s after a boot at the epoch, clock then set by SNTP to 2026-10-31) |
| **TCP-03** (#3) | NG-config, `Socket::new`: the transmit buffer is at most 1 GiB (what the proof needs: at most 2^31 − 1 octets queued) | `Socket::new` bounds only the receive buffer | once more than `i32::MAX` octets are queued, the next ACK panics in `SeqNumber + usize` ("attempt to add to sequence number with unsigned overflow"), **in release builds too** (an explicit `panic!`) | an application with a transmit buffer above 2 GiB that fills it | `witness_tcp03_tx_over_2gib_panics_on_ack` |
| **TCP-15** (#4) | the composition's view agreement (`lemma_view_agree`): the receiver scales a window by the shift the sender advertised; RFC 7323 §2.3: a shift is at most 14 | `Socket::new` rejects only `rx_capacity > 1 << 30`; at exactly 2^30 octets `rx_cap_log2` is 31 and the shift 15 | smoltcp advertises window scale 15. A peer, smoltcp's own parser included, uses 14 and reads every window smoltcp advertises at half. No safety consequence (the peer under-sends); throughput halved; the two ends' readings of the window differ, so the composition's premise fails between two smoltcp sockets | a receive buffer of exactly 1 GiB | `witness_tcp15_rx_1gib_advertises_wscale_15` |
| **TCP-16** | NG-app, `Socket::new`: the receive buffer starts empty | `Socket::new` takes any `SocketBuffer` (a public `RingBuffer`), and `may_recv` is true in **any** state while the receive buffer holds octets | a socket built with octets already in its receive buffer returns them from `recv_slice` while CLOSED, as received data that no peer sent. `listen` and `connect` discard them (`reset`) | an application that hands `Socket::new` a buffer it has written to | `witness_tcp16_prefilled_rx_read_while_closed` |
| **TCP-17** | NG-clock: the clock does not go back (`log_now() <= cx.now`); upstream's `Instant` is documented as "monotonically increasing" | `Instant::now()` (feature `std`), which every example uses, is `SystemTime::now()`, the wall clock, which a clock correction moves back | every timer is postponed by the size of the step: here the retransmission due 1 s after the send goes out 1001 s later, and `poll_at` asks the interface to sleep until the clock is back at 1001 s. Retransmission, keep-alive, the user timeout, the delayed ACK and TIME-WAIT all stall the same way. RTT samples become the absolute difference | a backward correction of the system clock while a connection is open | `witness_tcp17_clock_set_back_stalls_retransmission` (text sent at 1000 s, clock set back by 1000 s) |
| **TCP-18** | NG-cubic: Cubic is trusted on the ground that it only decides how much to send | Cubic's congestion-avoidance step computes `(w_cubic_target − cwnd) * segment` in `usize` (`cubic.rs:172` at the pin) | on a 32-bit target, a debug build panics ("attempt to multiply with overflow"); a release build wraps, and the window grows by 116 octets instead of 730 per ACK | a 32-bit target with Cubic, cwnd near 7 MB, MSS 1460 (`(cwnd / 2) * segment > 2^32`); the whole proof assumes 64-bit `usize` (`global size_of usize == 8`), so the region never covered this | `witness_tcp18_cubic_32bit_overflow` (a loss with 10 MB in flight, the ACK that ends fast recovery, an ACK 60 s into congestion avoidance) |

**Reported upstream?** No (checked 2026-10-31). The closest is #468 (2021, "tcp rtte: attempt to multiply
with overflow"), fixed by casting the RTO doubling to `u32`; TCP-01 is a different expression (the sample's
arithmetic) and is still on `master`. #1227 (TCP-05) concerns window scaling but not the shift of 15.

**Fixes, if wanted** (not made; each would remove the contract or the premise it breaks):
- TCP-01: bound the sample before the `u32` cast (for instance at the RTO's maximum, 60 s), then
  `axiom_rtt_sample_bounded` goes.
- TCP-03: bound the transmit buffer in `Socket::new` as the receive buffer is, or at `i32::MAX`.
- TCP-15: reject `rx_capacity >= 1 << 30`, or cap the shift at 14.
- TCP-16: clear the receive buffer in `Socket::new`, or make `may_recv` false in CLOSED and LISTEN.
- TCP-17: make `Instant::now()` monotonic (`std::time::Instant` against a process-wide origin), or say in
  its documentation that it is the wall clock and must not be used where `Instant` is required to be
  monotonic.
- TCP-18: compute the increment in `u64` (or saturating).

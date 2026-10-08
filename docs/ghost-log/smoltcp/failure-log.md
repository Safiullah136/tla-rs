# The smoltcp failure log

> Roadmap §6, step 4. Every obligation of the unmodified code that does not go through is entered
> here as it happens, before any fix or witness. Each entry records the file, function, clause,
> spec action or exec obligation, the Verus output and the commit. It is then classified:
> - **spec too strict**: the spec is widened, with the reason recorded;
> - **code violates**: an NG row and a candidate TCP-nn;
> - **environment**: a premise about the host, the clock or the application, stated as an
>   NG row or an `axiom_*`.
>
> Witnesses are attached only afterwards (N5).

| # | Phase | Site | Obligation | Verus | Classification | Resolution | Commit |
|---|---|---|---|---|---|---|---|
| 1 | N2 | `socket/tcp.rs` `RttEstimator::sample`, reached from `RttEstimator::on_ack` | `self.rttvar * 3 + diff`, `self.srtt * 7 + new_rtt` and `self.rttvar * RTTE_K` fit `u32` (overflow) | arithmetic overflow without a bound on the sample | environment; candidate TCP-01 | The sample is `(now - sent_timestamp).total_millis() as u32`. An unretransmitted segment is acknowledged within an RTO (≤ 60 s) unless the host stops polling, so samples beyond 2^29 ms (6.2 days) need a multi-day stall; then smoltcp overflows (a panic in debug builds, a wrapped RTO in release builds). Premise `axiom_rtt_sample_bounded` (NG-clock); the witness is N5's | (this commit) |
| 2 | N2 | `socket/tcp.rs` `Timer::set_for_idle`, `Timer::rewind_keep_alive` (and, to come, the socket's `timed_out` and `ack_delay` arithmetic) | `timestamp + interval` fits `Instant`'s `i64` | the `AddSpecImpl` requirement of `Instant + Duration` | environment / code (to classify once the setters are reached); candidate TCP-02 | `Socket::set_keep_alive`, `set_timeout` and `set_ack_delay` accept any `Duration`; one near `Duration::MAX` overflows the instant arithmetic. The setters will carry `duration_ok` as an application contract (NG-config), the analogue of libp2p's KAD-11 to KAD-13 | (this commit) |
| 3 | N2 | `socket/tcp.rs` `Socket::new` (and every `local_seq_no + self.tx_buffer.len()` in `process` / `dispatch`) | `TcpSeqNumber + usize` requires the operand to be at most `i32::MAX` (the original panics otherwise) | the `AddSpecImpl` requirement | code violates (robustness); candidate TCP-03 | smoltcp rejects a receive buffer above 1 GiB (`panic!`) but accepts any transmit buffer. Once more than 2^31 − 1 octets are queued, the sequence arithmetic panics ("attempt to add to sequence number with unsigned overflow"). `Socket::new` requires both buffers at most 1 GiB (NG-config). Witness: N5 (a 2 GiB transmit buffer, filled) | (this commit) |
| 4 | N2 | `socket/tcp.rs` `Socket::new`, `reset` | none fails; noted while writing the contract | — | observation, for N3 | For a receive buffer of exactly 2^30 octets, `rx_cap_log2 = 31` and the advertised window shift is 15. RFC 7323 §2.3 caps it at 14, and a peer then uses 14, reading every window as half of what smoltcp means, which is conservative. Whether N3's window coupling (R4 and the advertised window) is affected is decided there. Not a verifier finding |


# The smoltcp line: RFC 9293 TCP, refined through a ghost log

> Started 2026-10-06 on branch `work/smoltcp`. Survey and selection: [smoltcp.md](../../case-studies/survey/smoltcp.md)
> (largest user base in the survey: 4,592★, 7.9M downloads, Redox OS / embassy / esp-wifi;
> bug-likelihood 3/5 with two open confirmed protocol-level divergences at HEAD: #815, #851).
> The target claim, in the two-part shape the other lines use:

```
Ⓣs:     [the port of smoltcp's TCP socket] refines the Verus RFC 9293 spec; the processed
        segments, under the single-owner/waker/timer contracts, satisfy the spec's safety
        (RFC-legal transitions; the delivered byte stream is a prefix of the sent stream)
bridge: port fidelity (diff-1 ledger + differential testing against the pinned original)
```

**The spec is ours, in Verus (route A).** RFC 9293 is a **source**: the segment-acceptability
tests, the `(state, control)` transition table, the RST/challenge-ACK rules and the sliding-window
invariants come from the RFC text. The model is an independent Verus spec with a verified
parameterised safety proof. A refinement proof must be *total over (state, control)*: every pair
the implementation handles must have a spec action, and every spec action must be justified.

**The code link is a ghost log.** The ghost log records the application-visible ordered byte
stream (per direction) plus each reply segment emitted. The verified unit is one `process` call
or one `send`/`dispatch` call — a single-threaded state machine with the waker, timer, packet
queue and interfaces as mechanisms under written contracts.

## 1. The gate: what must be switched off, and the caveat

The whole execution must use the synchronous, non-async socket with `medium-ip`-style endpoints
and no congestion-control effects on safety-relevant paths:

- no `async` wakers in the verified path (mechanism, under a no-protocol-effect contract);
- no congestion control (cwnd affects *how much* is sent per step, not which bytes are
  acceptable — must be argued, not assumed);
- no timestamp/window-scale option negotiation beyond what the decoded port carries;
- one socket per endpoint pair for the composition theorem (the #851 demux question is the
  multi-socket boundary case, owned by `accepts`).

**T0 result:** smoltcp's socket layer is already a synchronous, unsafe-free, `&mut self` state
machine (survey §3: 0 async / 0 unsafe / 0 atomics / 0 alloc in the ported core), so the
literal no-shared-state condition is met by construction at the socket boundary. The contracts
that remain external: packet scheduling between the two peers (loss/reorder/duplication are
*adversarial inputs*, not modeled transitions), and the interface layer below `process`.

## 2. Progress

| Phase | Content | Status |
|---|---|---|
| T0 | Reachable boundary and mechanism contracts | pinned source; timer/waker/interface/scheduling contracts named in boundary-study.md |
| T1a | Independent Verus core: RFC 9293 states, segment acceptability, transition table, sliding-window invariant, byte-stream history theorem | **in progress (2026-10-06)**: types (`SEQ_SPACE` serial order, `recv_step_ok` variant) / socket state (`Socket`, `accepts_spec`, `acceptable_spec`, `window_start_seg` with the `remote_last_ack` + `remote_last_win` anchoring decode) / ACK gate (`gate_spec`) / control quash (`quashed_control`) / `(state, control)` table (`table_common` incl. the catch-all; every pair falls to `Drop` unless enumerated; #815's `(Established, Syn)` therefore lands in the catch-all as expected) / reply constructors (`ack_reply_spec`, `challenge_reply_spec`, `rst_reply_spec`) / snd-side ACK post-processing + data-path params (`process_spec` with `drop`/`contig_len`/`holes_after`/`new_iss` decision parameters, `finish`) — all compile; invariants stated in `safety.rs` (`allocated_contiguous`, `owned_octets`, `fin_shape`, `phase_locked`, `coherent`); `initial`/`initial_ok` proving; `recv_spec` model action set to the smoltcp ring *dequeue* semantics with a `dropTo`-style guard (`drop_to`). Remaining work: the process step-lemma sweep across `table_common`'s arms; sliding-window byte-stream prefix theorem. Verification state: **45 verified, 0 errors** (module pieces: `safety.rs` arm sweep + `finish.rs` snd-side ack model) (sweep progress: trivial gate arms, both RST arms, the connection-setup arms `(Listen, Syn)` (fresh-LISTEN aliasing contract) and `(SynSent, Syn)` (simultaneous open, `snd_una == snd_iss` at SYN-SENT entry), all the identity arms, and the FIN arms — `step_fin_arm_ok` covers Established/FinWait1/FinWait2 targets; `fin_shape` reserves the FIN octet slot at `rcv_end - 1` and `allocated_contiguous` bounds at `rcv_nxt - 1` post-FIN. Remaining sweep: the data-path half of `finish` (`trimmed_len > 0`: drop/board conversion under window arithmetic) and the sliding-window byte-stream prefix theorem — the arm sweep itself is closed: every `(state, control)` gate arm now has a step lemma, the ack branches riding the snd-side ack model in `finish.rs` (`snd_in_window`/`acknowledge`/`acknowledge_ok`, isolated per the TiKV-line rlimit lesson) and the gate discharge `gate_ack_window_ok` (gate-Proceed ⇒ window + bookkeeping, tie corners killed by real arithmetic: a tied dial reads +HALF in both directions, which the raw window facts forbid).) (the ghost octet map no longer truncates on read — the ring pointer bookkeeping lives in `rcv_read + rx_len`; `owned_octets`' quantifier carries its window bound in the hypothesis, which made the field-for-field transfer close) |
| T1b | Model hardening: RST/challenge-ACK rules, simultaneous open/close, zero-window, keep-alive probes | pending |
| T2 | Decoded smoltcp port with fidelity ledger | pending |
| T3 | Ghost instrumentation, physical representation, source-derived guard proofs | pending |
| T4 | 2-endpoint composition and original/port fidelity | pending |
| T5 | Negative controls and the guaranteed findings | pending |

## 3. Sources and pins

| Source | Version | Where |
|---|---|---|
| smoltcp-rs/smoltcp | `87b463f50c15f30e4cd2e2725a3bcd5cb883e4d9` (master, 2026-10-03) | `third_party/smoltcp.lock`, `scripts/fetch_smoltcp.sh` |
| RFC 9293 | current | source of the spec; every spec action cites its section |
| RFC 5961 | current | challenge-ACK/throttle rules |
| RFC 2018 / 7323 / 5681 / 6298 | current | SACK, window scale, congestion, RTO (outside the safety core) |

Core files of the pin: `src/socket/tcp.rs` (2,991 core lines; 7,045 test lines in one
`#[cfg(all(test, feature = "medium-ip"))] mod test` at :2991), `src/storage/assembler.rs` (706),
`src/storage/ring_buffer.rs` (803), `src/storage/packet_buffer.rs` (436).

## 4. Trusted base and claim boundary

The port boundary: decoded `u64` identities for IPv4 addresses and ports; `TcpSeqNumber`
as `u64` with an explicit mod-2³² order relation (never a bare `i32`); wire codec parse/emit
trusted `external_body`. Congestion control, timers and wakers are mechanisms under contracts.
No claim about the IP/ARP/Ethernet layers, about `SocketSet` scheduling fairness, or about
crash/restart durability.

## 5. Prove-or-find targets (from the survey, to be discharged here)

1. `tcp.rs:1952` `(state, control)` dispatch — the `_ =>` catch-all at :2123 swallows
   unenumerated pairs; #815 is `(Established, Syn)` silently dropped where RFC 9293
   §3.10.7.4 mandates a challenge ACK. Spec must be total; the catch-all arm closes only
   if the spec permits "drop silently" for that pair. It does not ⇒ expected finding.
2. `tcp.rs:1628 accepts` — segment-ownership predicate; #851 (listening socket accepts an
   RST destined for another socket) is a bug in this predicate. Prove
   `accepts` ⟺ spec ownership, or record a documented divergence.
3. `assembler.rs` + `TcpSeqNumber` wraparound arithmetic — #1136 (SACK overflow panic via
   i32→usize sign extension), #1163 (sequence underflow). The port's decoded sequences are
   `u64` with verified mod-2³² order; every old bug must be unreachable here.

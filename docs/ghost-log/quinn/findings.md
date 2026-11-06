# quinn-proto: findings

Bugs and leads of the quinn-proto case (`roadmap.md` §4), with their witnesses. A witness is a test appended to
`connection/streams/state.rs`'s test module of an unmodified revision (`scripts/bench/quinn/witness/run.sh`); the
output of each run is in `evidence/phase1-witnesses.txt` (W1–W3), `evidence/q2-witnesses.txt` (W4–W6) and
`evidence/q5-witnesses.txt` (W7–W9).

| Id | Property | Affected | Status | Kind |
|---|---|---|---|---|
| Q1 | P3, credit returned once | release 0.11.19 (latest) | fixed on main by `6c69f9f4` (2026-10-20), not released | known |
| Q2 | P1, stream limit | 0.11.0–0.11.18 (GHSA-53rm-773f-4q8c) | fixed in 0.11.19 (`73114d82`) and on main (`3eb7465d`) | known |
| Q3 | P1, stream limit | the pin (#2650, open) | open: STOP_SENDING above the limit is ignored, not rejected | known, open |
| Q4 | P5, final size; no panic; P3 | the pin and release 0.11.19 | open upstream (no report found, 2026-11-04 searches); fixed in the port (F-Q4) and verified | new (witnessed, found by verification, not reported) |
| Q6 | no panic (`send_streams`) | the pin and release 0.11.19 | open upstream (no report searched yet) | contract-exposed (witnessed, not reported) |
| Q5 | no panic (connection credit) | the pin and release 0.11.19 | open upstream (no report found, 2026-11-04 searches); fixed in the port (F-Q5) and verified | new (witnessed, found by verification, not reported) |
| Q7 | P1, P2 (RFC 9000 §4.1, §4.6 MUST) | the pin and release 0.11.19 | open upstream (no report found, 2026-11-06 searches) | new, conformance (found by verification in Q3, witnessed W7, not reported) |
| Q8 | P2/P3 (credit counted once); availability | the pin and release 0.11.19 | open upstream (no report found, 2026-11-06 searches; open PR #2954 keeps the order); fixed in the port (F-Q8) and verified | new (found by verification in Q3, witnessed W8, not reported) |
| Q9 | P3 (credit within the largest window configured) | the pin and release 0.11.19 | open upstream (no report found, 2026-11-06 searches); fixed in the port (F-Q9) and verified | new (found by verification in Q3, witnessed W9, not reported) |

**Upstream drafts (2026-11-06, not posted).** Three findings are drafted as issues for quinn-rs/quinn in
`reports/upstream-drafts/quinn/`: Q4 with Q5 as a note (01), Q8 (02) and Q9 (03). They were re-checked on upstream
`main` 765abecf, whose stream code is unchanged since the pin. Each test fails there and passes with its patch, and
each patch passes quinn-proto's 351 unit tests and 3 doc tests (`evidence/q7-upstream-drafts.txt`). Q6 and Q7 are
not drafted.

## Q1: a reset stream's unread data is credited twice on `stop()` (0.11.19)

**The input is legal.** The peer sends 32 bytes on a unidirectional stream and resets it with final size 48
(RESET_STREAM). The application has not read the stream; it calls `RecvStream::stop`.

**What happens.** `received_reset` credits the connection window up to the final size: 48 bytes, all the peer used.
`Recv::stop` then credits `end − bytes_read` = 32 again, because 0.11.19 does not check whether a reset already did
(`recv.rs`, `stop`). The local MAX_DATA grows by 80 for 48 bytes used.

**Witness W1** (`w1_reset_then_stop.rs`, upstream's regression test of `6c69f9f4` with a loop over 100 streams):
- 0.11.19: 80 credited for stream 0 (48 expected); over 100 streams `local_max_data` grows 8,000 for 4,800 bytes
  used, so the window the peer may fill is the configured 1,048,576 bytes plus 3,200.
- the pin `aea1e538`: 48 and 4,800; the open window equals the configured one.

**Effect.** The connection-level receive window, the bound on how much the peer may make us buffer, grows by every
reset stream's unread bytes that the application then stops. It violates P3 (advertised credit ≤ initial window +
bytes consumed, each once).

**As a refinement failure (Q5, prediction recorded 2026-11-06 before the run).** The pin carries the fix (`6c69f9f4`),
and so does the port. The diagnostic runs on a tree copy, never committed. It reverts `Recv::stop` to 0.11.19's body
(`read_credits = end - bytes_read` in every state), and its contract states honestly what that body returns.
Prediction:
- `Recv::stop` verifies;
- `RecvStream::stop` fails its coupling clause (`coupled_live` after `add_read_credits`), and nothing else fails: on a
  stream in "Reset Recvd" the spec's `Stop` consumes nothing more, while the code credits `end - bytes_read`;
- with `assume(!(state is ResetRecvd))` at the stream's lookup, `RecvStream::stop` verifies.

**Result (2026-11-06): as predicted** (`evidence/q5-verus-q1.txt`).
- Without the assumption there is exactly one error, in `RecvStream::stop`: the precondition of
  `lemma_rel_rx_update` that bounds the internal limit, `local_max_data <= receive_window + consumed_total + shrink
  debt`, which is P3's bound in the coupling.
- `Recv::stop` itself verifies.
- With the assumption, everything verifies (191 verified, 0 errors).

So the verifier finds Q1's class at the coupling, on the 0.11.19 code: credit returned twice breaks the refinement of
`Stop`.

## Q2: one MAX_STREAM_DATA frame opens 2^40 + 1 streams (GHSA-53rm, 0.11.18)

**Input.** A MAX_STREAM_DATA frame naming client-initiated bidirectional stream 2^40 while our advertised limit
is 128.

**What happens.** 0.11.18's `received_max_stream_data` checks only that the stream is not receive-only, then calls
`on_stream_frame`, which sets the count of peer-opened streams to the index plus one without looking at the limit.

**Witness W2** (`w2_max_stream_data_over_limit.rs`, after upstream's test of `3eb7465d`):
- 0.11.18: `Ok(())`; peer-opened bidirectional streams 1,099,511,627,777 against a limit of 128; the application
  accepts streams past the limit (3 of 3 tried).
- 0.11.19: `STREAM_LIMIT_ERROR`; nothing opened.

## Q3: STOP_SENDING above the stream limit (#2650, open at the pin)

`insert_remote` returns early when the stream index is at or above `max_remote`, with the comment that
STOP_SENDING does not enforce the limit (`state.rs`, `insert_remote`). RFC 9000 §4.6 makes such a frame a
STREAM_LIMIT_ERROR; quinn ignores it. Nothing is opened, so it is a conformance departure without a resource
effect. P1 as stated cannot be proved on the pin; the port either states it with this exception (a known-bug row)
or carries the fix.

**Treatment (Q3, 2026-11-05).** The coupling of `received_stop_sending` assumes the premise `peer_id_ok`: a peer
stream a frame names lies below the MAX_STREAMS we advertised (`coupling.md` §8.2). One premise covers two departures.
Between the advertised and the internal limit the code opens the stream (D10, finding Q7). At or above the internal
limit it ignores the frame (#2650). This is the known-bug row; it is not fixed in the port. Upstream has open PRs for
it (#2652, #2918).

## Q4: a STREAM frame whose FIN lies below data already received (pin and 0.11.19)

Found while writing the final-size rules of the spec from RFC 9000 §4.5 (read, not run). `Recv::ingest` checks a new
frame against the final size only when one is already known. When none is, a frame with FIN sets the final size to
its own end even if more data was received before (`recv.rs`, `ingest`: `*size = Some(end)` with `self.end` larger).
RFC 9000 §4.5: the final size "cannot change", and a receiver SHOULD treat data at or beyond it as a
FINAL_SIZE_ERROR. After such a frame the stream's final size lies below its largest offset (P5); a read can then
never reach the final size, so the stream would never finish. Only the peer that sent the frame is affected.

**Witness W3** (`w3_fin_below_received.rs`), on the pin and on 0.11.19 alike: 32 bytes arrive, then a STREAM frame
with FIN ending at 16. The frame is accepted (`Ok`); the stream's final size is known while its largest offset is
32; the application reads all 32 bytes and every later read returns `Blocked` instead of finishing. The stream's
receive state is never freed, so it keeps its place in the peer's stream budget for the life of the connection.

**Second consequence: a RESET_STREAM after such a FIN.** Found in Q2 while stating the absence of arithmetic
overflow for `StreamsState::received_reset` (`state.rs`): it adds `final_offset - end` to the connection's
received-bytes counter, under the comment "credited is always <= end, so this won't underflow". That comment is about
`final_offset - credited`; the other difference needs `end <= final_offset`. `Recv::reset` checks that only when the
final size is not yet known. Once a low FIN has set it below `end`, a RESET_STREAM repeating that final size passes
`reset` (it agrees with the known size) and the subtraction underflows.

**Witness W4** (`w4_fin_below_then_reset.rs`), on the pin and on 0.11.19 alike: 32 bytes, a FIN at 16 (accepted, as
in W3), then RESET_STREAM with final size 16.

- With overflow checks (a debug build, as `cargo test` runs it) the endpoint panics at `state.rs:354` (0.11.19:
  362), "attempt to subtract with overflow": a panic while processing a received packet, triggered by the peer.
- Without them (`--release`, quinn's own release profile) the difference wraps, and the saturating add pins the
  received-bytes counter at `u64::MAX`. The connection-level check `received + new_bytes > max_data` then wraps as
  well, and connection-level flow control is off for the rest of the connection. The witness opens two more streams
  that each send exactly their stream-level window (1 MiB); both are accepted although the connection limit is
  1 MiB. Expected: the second is a FLOW_CONTROL_ERROR.

**Kind and weight.** A conformance departure (§4.5 SHOULD) with two effects. A misbehaving peer that sends a FIN
below its own data only stalls its own stream (W3). If it follows the FIN with a RESET_STREAM, it can cause a panic
in a build with overflow checks, or switch off connection-level flow control in a release build (W4). The second
effect matters only when the receive window is finite: quinn's default `receive_window` is `VarInt::MAX`. One root
cause and one fix: `ingest` must reject a FIN below the largest offset received (§4.5 FINAL_SIZE_ERROR). Searched
quinn's issues and pull requests for final-size reports, "subtract with overflow", `received_reset` and `data_recvd`
on 2026-11-04. #966 (2021, closed) is a different `received_reset` panic, on final offsets near 2^62; none covers
this one.

**Through verification.** With the pin's code in `verus!`, Verus rejects `received_reset`'s `final_offset - end` and
`final_offset - credited` as possible underflows, and nothing else in the receive path apart from Q5
(`evidence/q2-verus-pin.txt`). The receive part's invariant at the pin can only state `final size <= end` for a FIN.
With fix F-Q4 (`port-audit.md` §4.10) it states RFC 9000 §4.5 exactly, and the receive path verifies. The same
change on quinn at the pin (`scripts/bench/quinn/fixes/q4-q5.patch`) turns W3 and W4 into FINAL_SIZE_ERRORs and keeps
quinn-proto's 352 tests passing.

## Q5: the connection-level credit check overflows (pin and 0.11.19)

Found in Q2 while discharging the overflow obligation of `Recv::credit_consumed_by` (`recv.rs`): it checks
`received + new_bytes > max_data` with a plain `+`, where `received` is the connection's received-bytes counter
(`data_recvd`). Every update of that counter uses `saturating_add`, and so does every growth of the limit
(`local_max_data`); the check does not. The counter stays at or below the limit, and the limit is not bounded:
whatever the peer consumes and the application releases is credited back. A RESET_STREAM consumes its whole final
size at once and, on a stream the application has not read, returns it at once. With large windows a few frames,
without any stream data, take the counter close to `u64::MAX`.

**Witness W5** (`w5_received_counter_overflow.rs`), on the pin and on 0.11.19 alike: a receive window and a stream
receive window of `VarInt::MAX` (both legal), then RESET_STREAM with final size 2^62 − 1 on fresh unidirectional
streams. After four frames the counter is 2^64 − 4. With overflow checks the fifth panics at `recv.rs:224`
(0.11.19: 220), "attempt to add with overflow". Without them, the counter and the limit saturate at `u64::MAX` and
the frames are accepted.

**Kind and weight.** A panic a peer can trigger, but only in a build with overflow checks and with a stream receive
window close to 2^62. A smaller window needs proportionally more resets: about 2^64/window streams, each opened and
then freed by the application, about 16.8 million for a 1 TiB window. Without overflow checks there is no practical
effect: the credit the peer would exceed was already granted. The fix is the same saturating arithmetic the
counter uses (`received.saturating_add(new_bytes) > max_data`). Searched quinn's issues and pull requests on
2026-11-04 ("subtract with overflow", `data_recvd`, flow control): none covers it.

**Through verification.** With the pin's code in `verus!`, and with the credit check's precondition being what the
state's invariant gives (`received <= max_data`), Verus reports `received + new_bytes` as a possible overflow
(`evidence/q2-verus-pin.txt`). With fix F-Q5 (`new_bytes > max_data - received`, `port-audit.md` §4.10) it verifies.
On quinn at the pin the same change turns W5's fifth reset into a FLOW_CONTROL_ERROR, with or without overflow checks,
and quinn-proto's 352 tests pass.

## Q6: freeing the send half of a stream the application never accepted underflows `send_streams` (pin and 0.11.19)

Found in Q2 while stating the send side's invariant. `send_streams` ("the number of streams that may have
unacknowledged data") is incremented when the application opens a stream or accepts a peer's bidirectional stream,
and decremented whenever a send half is freed (`stream_freed` with `StreamHalf::Send`). For the decrement to be safe,
every freed send half must have been counted. A send half is freed only after its FIN or its RESET_STREAM is
acknowledged, and both come from the application through `SendStream`. quinn-proto's `Connection::send_stream(id)`
accepts any id the stream map holds, including a peer's bidirectional stream the application has not accepted.

**Witness W6** (`w6_finish_unaccepted.rs`), on the pin and on 0.11.19 alike: the peer opens bidirectional stream 0
with one STREAM frame; the application, without accepting it, finishes its send half; the FIN is written and
acknowledged. With overflow checks the acknowledgement panics in `stream_freed` (`state.rs:1016`; 0.11.19: 1012),
"attempt to subtract with overflow". Without them `send_streams` wraps to `usize::MAX`.

**Kind and weight.** Contract-exposed: the premise is on the application's use of quinn-proto's API, which is
unverified code. quinn's async API hands out send streams only through `open_bi`, `open_uni` and `accept_bi`, so
quinn's users cannot reach it; a direct user of quinn-proto that addresses a peer's stream by id can. quinn-proto
only reports `send_streams` (`Streams::send_streams`), but `Connection::close`'s documentation tells applications that
a count of 0 means all outstanding stream data has been delivered. After the wrap the count never returns to 0. In
the port the premise becomes a contract on `SendStream`: `finish` and `reset` only on opened or accepted streams.

## Q7: the receiver enforces its internal limits, not the advertised ones (pin)

Found in Q3 (coupling predictions D1 and D10, `coupling.md` §6, §8.1). RFC 9000 requires a receiver to close the
connection when the peer exceeds the limits it advertised: FLOW_CONTROL_ERROR past MAX_DATA (§4.1) and
STREAM_LIMIT_ERROR for a stream id at or above the MAX_STREAMS it has sent (§4.6), both MUST. quinn-proto checks
neither against the advertised value:
- the connection credit check (`credit_consumed_by`) uses `local_max_data`, which reads and window expansions raise
  before a MAX_DATA announces it (`sent_max_data`);
- the stream-id check (`validate_receive_id`) uses `max_remote`, which `ensure_remote_streams` raises as streams
  are freed, before MAX_STREAMS announces it (`sent_max_remote`).

A peer that exceeds the advertised limit, but not the internal one, is accepted.

**Evidence.** In the coupling, the obligation "the spec closed the connection ⇒ the code returned an error" fails on
exactly that path. Diagnostic runs (not committed) with "the peer stays below the advertised limit" assumed verified,
for `received_max_stream_data` (D10) and for `received_reset` and `received` (D1).

**Weight.** Tolerance only: quinn never accepts more than it has committed internally (its buffers stay bounded by
`local_max_data`), so this is a conformance departure toward a misbehaving peer, not a memory or safety problem.

**Treatment (user decision, 2026-11-05).** The spec keeps P1 and P2 against the advertised limits. The coupling
clauses carry the premise "the peer stays within the MAX_DATA and MAX_STREAMS we advertised" (`peer_credit_ok`,
`peer_id_ok`), and this finding is recorded. A witness (Q5) and an upstream search come before any report.

**Witness W7 (2026-11-06, pin and 0.11.19).**
- (a) A RESET_STREAM at final size 1000 returns its 1000 bytes as credit at once, raising `local_max_data` before
  any MAX_DATA announces it. The peer then sends one byte past the 1,048,576 it was given, and quinn accepts it
  (`Ok`).
- (b) The application stops a peer stream and the peer resets it, which frees the stream and raises `max_remote` to
  129. The peer then opens stream index 128, above the 128 it was given, and quinn accepts it.

**Upstream (2026-11-06).** No issue or PR found: GitHub searches for advertised MAX_DATA or MAX_STREAMS, `sent_max_data`
and STREAM_LIMIT_ERROR. The open PRs #2652 and #2918 cover #2650 (Q3) only.

## Q8: a retransmitted RESET_STREAM can close the connection with FLOW_CONTROL_ERROR (pin)

Predicted before instrumentation (QR, `coupling.md` §6) and confirmed in Q3 (§8.3).
- **The first RESET_STREAM** on a stream adds `final - end` to the connection's `data_recvd`, but leaves the stream's
  `end` as it was. `Recv::reset` then returns early on the next one ("redundant reset").
- **A repeated RESET_STREAM** is checked for credit (`credit_consumed_by(final, ..)`) before that early return. The
  check counts `final - end` new bytes again.
- **The trigger.** The peer retransmits the RESET_STREAM because our acknowledgement was lost, the application has
  not yet read the reset, and other streams have used the connection credit in the meantime. The duplicate then fails
  the check, and quinn closes the connection with FLOW_CONTROL_ERROR. The retransmission is legal, and the spec does
  nothing for it (its first reset set the stream's largest offset to the final size).

**Evidence.** The coupling of `received_reset` fails at exactly one exit, `rs.reset(..)?`. Two diagnostic runs (not
committed) verified:
- one assuming the stream is not already reset;
- one assuming only that the repeated final size passes the code's own credit check.

The clause now carries `!qr_masked` (gate category 3b: one masked finding).

**Witness W8 (2026-11-06, pin and 0.11.19).** RESET_STREAM at final size 1000 on stream 0. The receiver then sends
MAX_DATA (1,049,576), and the peer uses exactly that much, legally. The retransmitted RESET_STREAM on stream 0 returns
FLOW_CONTROL_ERROR.

**Upstream (2026-11-06).** No issue or PR found. The open PR #2954 (RESET_STREAM_AT) restructures `Recv::reset` but
still checks the credit before it returns on a stream already reset.

**Fix F-Q8 (planned; prediction recorded before the change).** `Recv::reset` returns on a stream already in "Reset
Recvd" before the credit check, after the final-size check (a changed final size is still FINAL_SIZE_ERROR). The
first RESET_STREAM counted the bytes; a repeated one counts nothing, which is the spec's view: the first reset raised
the largest offset to the final size, so the second grows nothing. Prediction: with `!qr_masked` removed from
`received_reset`'s contract, it verifies; `qr_masked` is deleted; W8 passes on the patched pin.

**Fix F-Q8, done (2026-11-06).** As predicted:
- `received_reset` verifies with `qr_masked` deleted;
- W8 passes on the pin with `fixes/q8-q9.patch`, and the retransmission returns `Ok`;
- quinn-proto's 352 tests pass (`port-audit.md`, Q5 fixes).

## Q9: shrinking then growing the receive window over-credits the peer, without bound (pin)

Predicted before instrumentation (QW, `coupling.md` §6) and confirmed in Q3 (§8.7).
- **Shrinking** the connection receive window by `d` (`set_receive_window`) cannot take back credit, so quinn records
  `d` as a shrink debt: reads pay the debt before they raise the internal limit `local_max_data`.
- **Growing** the window by `e` adds all of `e` to `local_max_data` without paying the debt first, and
  `Connection::set_receive_window` queues a MAX_DATA.
- **The effect.** Shrink by `d`, then grow by `d`: the window is back where it was, but the credit has grown by `d`
  with nothing read. Each round adds `d` more. The advertised MAX_DATA passes every window the application ever
  configured (P3), so the peer may make the receiver buffer unread data past its configured memory bound. quinn's
  tests cover shrinking and growing apart, not in sequence.

**Evidence.** With the decision on D8 (`coupling.md` §8.7), the coupling keeps `receive_window + shrink debt <=
window_hi`, the largest window configured. That clause fails at exactly one place: `set_receive_window`'s growing
branch, when a debt is outstanding and the new window plus the debt passes `window_hi`. The clause now carries
`!qw_masked` (gate category 3b: one masked finding).

**Witness W9 (2026-11-06, pin and 0.11.19).** The window is 1 MiB. After ten rounds of shrinking it by half and
growing it back, with nothing read, the MAX_DATA sent is 6 MiB. The peer fills it over six streams, and quinn accepts
and buffers 6 MiB unread.

**Upstream (2026-11-06).** No issue or PR found: GitHub searches for shrink debt, `set_receive_window` and receive
window. Open PR #2582 adds a stream-level `set_stream_receive_window`; the connection-level branch is unchanged.

**Fix F-Q9 (planned; prediction recorded before the change).** In `set_receive_window`'s growing branch, the growth
pays the shrink debt first, as reads do (`add_read_credits`), and only the rest raises `local_max_data`. The return
value (whether the window grew) is unchanged. The coupling keeps `local_max_data <= window + consumed + debt` and
`window + debt <= window_hi`, and `lemma_rel_window`'s preconditions hold in both sub-cases (the growth covers the
debt, or it does not). Prediction: with `!qw_masked` removed from `set_receive_window`'s contract, it verifies
unchanged otherwise; `qw_masked` is deleted; W9 passes on the patched pin.

**Fix F-Q9, done (2026-11-06).** As predicted:
- `set_receive_window` verifies with `qw_masked` deleted;
- W9 passes on the patched pin: MAX_DATA stays at 1 MiB after the ten rounds;
- quinn-proto's tests pass.

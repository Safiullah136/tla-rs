# quinn-proto: findings

Bugs and leads of the quinn-proto case (`roadmap.md` §4), with their witnesses. A witness is a test appended to
`connection/streams/state.rs`'s test module of an unmodified revision (`scripts/bench/quinn/witness/run.sh`); the
output of each run is in `evidence/phase1-witnesses.txt`.

| Id | Property | Affected | Status | Kind |
|---|---|---|---|---|
| Q1 | P3, credit returned once | release 0.11.19 (latest) | fixed on main by `6c69f9f4` (2026-10-20), not released | known |
| Q2 | P1, stream limit | 0.11.0–0.11.18 (GHSA-53rm-773f-4q8c) | fixed in 0.11.19 (`73114d82`) and on main (`3eb7465d`) | known |
| Q3 | P1, stream limit | the pin (#2650, open) | open: STOP_SENDING above the limit is ignored, not rejected | known, open |
| Q4 | P5, final size | the pin and release 0.11.19 | open; no upstream report found (2026-11-04 search) | new (witnessed, not reported) |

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

**Kind and weight.** A conformance departure (§4.5 SHOULD) reached only by a misbehaving peer, which harms its own
streams. Searched quinn's issues and pull requests for final-size reports on 2026-11-04: none covers it.

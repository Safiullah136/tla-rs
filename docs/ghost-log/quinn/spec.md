# quinn-proto: the stream-layer spec

`src/protocol/Quic/` is an abstract model of one QUIC endpoint's stream layer, written from RFC 9000 §2–4 and §19
before any port of quinn's code (phase 1, step 3; `roadmap.md` §5). No clause comes from an implementation.

## 1. Files

| File | Content |
|---|---|
| `types.rs` | stream ids (initiator, directionality, index), the six stream-layer frames, the five connection errors |
| `sums.rs` | sums over sequences, with the update, push, append and bound lemmas |
| `endpoint.rs` | the state (`Rx`, `Tx`, `Endpoint`), the checks a frame must pass, its effect, what may be emitted, and `endpoint_step` |
| `safety.rs` | the invariant `inv`, its preservation by every step, and the theorems P1, P2, P4, P5 |

## 2. The model

- **State.** Per stream, a receive part `Rx` (bytes received, largest offset, final size, reset and stopped flags,
  bytes delivered, bytes counted as consumed, the credit in force, and whether the state was freed) and a send part
  `Tx` (bytes written, finished, the largest offset sent or committed by a reset's final size, the peer's credit,
  reset, STOP_SENDING received). Streams of one kind are numbered densely, so each kind is a sequence indexed by
  stream index; opening a stream appends to it, and the peer's frame for index N opens 0..N (§3.2).
- **Connection totals** are sums over the sequences: bytes received (final size, or largest offset), consumed, and
  sent (§4.1: "the sum of the largest received offsets on all streams"). Limits: MAX_DATA and MAX_STREAMS in both
  directions, and the connection receive window.
- **Steps.** The application (open, write, finish, reset, ordered and unordered reads, stop, free, set the window);
  emission of a frame, guarded by what RFC 9000 allows (no STREAM frame after RESET_STREAM, data within both
  credits, FIN only at the end); reception of a frame: the error the RFC asks for, or its effect, or (only for a
  stream whose state was freed) nothing.
- **Two receiver policies** that RFC 9000 leaves open are explicit: MAX_DATA is at most the receive window beyond the
  bytes consumed (read, or discarded on stop or reset, each byte once), and a finished stream's state may be freed.
  The window in the first is the largest one configured, since shrinking the window does not take back credit
  already computed (widened 2026-11-05, decision D8 in `coupling.md` §8.7).
- **The SHOULD errors of §4.5** (a changed final size, data at or past it) are required in the model: an
  implementation that skips them is a recorded departure, not a different spec.

## 3. Properties and status (2026-11-04)

`inv` holds initially and after every `endpoint_step` (`lemma_step_inv`); 29 verified, 0 errors, default rlimit,
no trigger notes.

| Property | Statement | Status |
|---|---|---|
| P1 | peer-opened streams ≤ the MAX_STREAMS we advertised, per directionality | proved (`theorem_p1`) |
| P2 | per stream, extent ≤ its MAX_STREAM_DATA; the sum ≤ the MAX_DATA we advertised | proved (`theorem_p2`) |
| P3 | MAX_DATA ≤ the largest window configured (`window_hi`) + bytes consumed, each byte counted once (consumed ≤ extent per stream, so ≤ bytes received) | the policy is in the model; the per-stream bound needs the cardinality of the delivered set (unordered reads): phase 2 |
| P4 | per stream, bytes sent ≤ the peer's MAX_STREAM_DATA; the sum ≤ the peer's MAX_DATA | proved (`theorem_p4`) |
| P5 | the largest offset received ≤ the final size, once known | proved, one-state form (`theorem_p5`); that the final size never changes is the model's checks, its transition theorem is phase 2 |
| P6 | delivered bytes are the received bytes at their offsets, each once | stated (the model keeps `data` and `delivered`): phase 2, with the two-endpoint model |
| P7 | no STREAM frame after our RESET_STREAM | a guard of emission |

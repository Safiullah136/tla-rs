# quinn-proto: the stream-layer spec

`src/protocol/Quic/` is an abstract model of one QUIC endpoint's stream layer, written from RFC 9000 §2–4 and §19
before any port of quinn's code (phase 1, step 3; `roadmap.md` §5). No clause comes from an implementation.

## 1. Files

| File | Content |
|---|---|
| `types.rs` | stream ids (initiator, directionality, index), the six stream-layer frames, the five connection errors |
| `sums.rs` | sums over sequences, with the update, push, append and bound lemmas |
| `bytes.rs` | `store` and `mark` pointwise, `mark`'s count, and the offsets below a bound (Q4; `lemma_store` and `lemma_mark` moved here from the port) |
| `endpoint.rs` | the state (`Rx`, `Tx`, `Endpoint`), the checks a frame must pass, its effect, what may be emitted, and `endpoint_step` |
| `safety.rs` | the invariant `inv`, its preservation by every step, the theorems P1–P5, and `kept` (what every step keeps) |
| `dist.rs` | two endpoints and a network that loses, duplicates and reorders frames (Q4, for P6) |
| `delivery.rs` | P6 on that model: the frame and receiver invariants, and the theorems; Q4b, premise D14 for a peer that follows the spec |
| `compose.rs` | Q4c: the two endpoints' ghost logs composed into a behavior of that model (the library's composition and run theorem), with P1–P6 at every point |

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

## 3. Properties and status (2026-11-06)

`inv` holds initially and after every `endpoint_step` (`lemma_step_inv`). Every property is proved (Q4, §4). The spec's
modules verify at the default rlimit with no trigger notes.

| Property | Statement | Status |
|---|---|---|
| P1 | peer-opened streams ≤ the MAX_STREAMS we advertised, per directionality | proved (`theorem_p1`) |
| P2 | per stream, extent ≤ its MAX_STREAM_DATA; the sum ≤ the MAX_DATA we advertised | proved (`theorem_p2`) |
| P3 | MAX_DATA ≤ the largest window configured (`window_hi`) + bytes consumed, each byte counted once (consumed ≤ extent per stream, so ≤ bytes received) | proved (`theorem_p3`, Q4) |
| P4 | per stream, bytes sent ≤ the peer's MAX_STREAM_DATA; the sum ≤ the peer's MAX_DATA | proved (`theorem_p4`) |
| P5 | the largest offset received ≤ the final size, once known; once known, the final size never changes | proved: one state (`theorem_p5`), and transition (`theorem_p5_step`, Q4) |
| P6 | what a read hands the application is what the peer application wrote at those offsets, and no offset of a stream is delivered twice | proved on the two-endpoint model (`theorem_p6`, `theorem_p6_once`, Q4) |
| P7 | no STREAM frame after our RESET_STREAM | a guard of emission |

## 4. Phase 2 proofs (Q4, 2026-11-06)

**P3.** `rx_ok` gains two parts.
- `consumed_ok` is what a stream counts as consumed. Until the stream is stopped or reset, that count is the number of
  offsets delivered. Afterwards it is the stream's extent, because every byte up to the extent is discarded. Either way
  it is at most the extent.
- `stored_ok` says three things:
  - what was received lies below the largest offset received;
  - what was delivered was received;
  - an ordered read delivered every offset below `read`.

The per-stream bound is a cardinality argument. A read's guard says its offsets were received and not delivered, so
`mark` adds exactly `n` to the delivered count (`lemma_mark_len`). The delivered set lies inside the offsets received,
all below `hw`, so it has at most `hw` elements (`lemma_len_below`), and `hw` is at most the extent.

`inv` also gains the connection bound `max_data <= window_hi + consumed_total`. `consumed_total` never decreases,
because each stream's count only grows; that needs `consumed <= extent` per stream, in the stop and reset cases. The sum
of the per-stream bounds gives `consumed_total <= recv_total`.

**P5, transition form.** `kept(s, s2)` is what every step keeps, per stream:
- the stream stays open;
- a known final size stays the same;
- nothing delivered is taken back;
- what the application wrote is a prefix of what it has written now.

`lemma_step_kept` proves `kept` for every step, and `theorem_p5_step` is its final-size part. The final size stays
because the checks reject a frame that would change it (`data_error`): a different size with FIN, or a RESET_STREAM's
size against a known one.

**P6.** The model in `dist.rs` has two endpoints and a grow-only set of frames, as TCP's (`protocol::Tcp::dist`). It
loses, duplicates and reorders frames, and it delivers only what an endpoint emitted. The proof keeps three invariants:

| Invariant | Statement | Why it holds |
|---|---|---|
| `pkt_ok` | every STREAM frame in flight carries its sender's stream at the frame's offsets | the emission guard; the sender's stream only grows at the end (`kept`) |
| `dir_ok` | every receive part stored only what the peer wrote at those offsets | a STREAM frame from the network stores bytes that `pkt_ok` gives |
| `inv` | each endpoint's own invariant | `lemma_step_inv` |

- **The bytes are the peer's.** A read takes its bytes from what was stored, and its guard says they are there
  (`read_bytes`), so they are the peer's (`theorem_p6`).
- **No offset is delivered twice.** A read's guard says its offsets were not delivered; after the read they are, and
  `kept` keeps them delivered (`theorem_p6_once`, over a behavior).
- **Composed with the port.** The port's IOMatch says the bytes quinn returns are `read_bytes` of the spec's view
  (`coupling.md` §8.13), so quinn delivers what the peer application wrote.

This model assumes nothing about agreement between the two endpoints' transport parameters.

**Q4b: premise D14.** The port assumes D14 at STREAM reception: the peer never changes the bytes at an offset
(`coupling.md` §8.11). On the model above, every STREAM frame in flight agrees with what its receiver stored
(`theorem_d14`), which is that premise for a peer following the spec. One more invariant is needed: a frame names a
stream its sender has (`ids_ok`), so a peer never names one of the receiver's streams that the receiver has not
opened.

**Q4c: from the code's logs to the model (2026-11-06).** Each side's port keeps its ghost log certified while
coupled: `coupled_live` gives `log_inv` from a fresh endpoint of its side (`lemma_fresh_side`). `compose.rs` makes
quinn an instance of the library's composition (`ghost_log_compose`) and of its run theorem (`ghost_log_run`), as
TCP's `compose.rs` does.
- **One segment, one step.** One closed segment is one endpoint step of `dist::next`.
- **The environment premise.** A frame a segment consumes is in the network from the other side.
- **`theorem_compose`.** Two certified logs, interleaved by an admissible schedule, form a behavior of the
  two-endpoint model.
- **`theorem_run_safety`.** Take any run in which each endpoint runs one call at a time, and every frame consumed was
  emitted earlier by the other side. There is a schedule that runs every segment once. Under it, at every point:
  - both endpoints satisfy `inv`, so P1–P5 hold;
  - the step taken, if a read, hands over what the peer application wrote at those offsets, none of them delivered
    before (P6).

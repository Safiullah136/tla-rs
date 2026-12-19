# proto: a retransmitted RESET_STREAM can close the connection with FLOW_CONTROL_ERROR

`Recv::reset` checks connection-level credit before it returns early for a stream already reset. The first
RESET_STREAM charged `final_offset - end` bytes to the connection, because `received_reset` adds them to
`data_recvd`. It left the stream's `end` where it was, so a repeated RESET_STREAM is charged the same bytes a second
time. If the peer has used its connection credit in the meantime, the repeat fails the check and the connection
closes with FLOW_CONTROL_ERROR. The peer did nothing wrong. A RESET_STREAM is resent until it is acknowledged
(RFC 9000 §13.3), so a lost acknowledgement is enough to trigger the repeat.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying quinn-proto's
stream layer (`connection/streams` and the assembler) with [Verus](https://github.com/verus-lang/verus), against a
model of RFC 9000's stream states and flow control (§2–4). In the model, the first RESET_STREAM raises the stream's
consumed credit to its final size, so a repeat with the same final size consumes nothing more. For
`StreamsState::received_reset`, the verifier could not prove that the code accepts every RESET_STREAM the model
accepts. It failed only at the `rs.reset(..)?` return, where a repeated RESET_STREAM is charged again. The test below
reproduces the failure on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verifier.

**Where.** The code below is from `main` 765abecf (2026-11-06), and it is the same in quinn-proto 0.11.19.

`quinn-proto/src/connection/streams/recv.rs`, `reset`:

```rust
} else if self.end > u64::from(final_offset) {
    return Err(TransportError::FINAL_SIZE_ERROR(
        "lower than high water mark",
    ));
}
self.credit_consumed_by(final_offset.into(), received, max_data)?;

if matches!(self.state, RecvState::ResetRecvd { .. }) {
    return Ok(false);
}
```

`credit_consumed_by` charges `final_offset - self.end` as new bytes. `quinn-proto/src/connection/streams/state.rs`,
`received_reset`, after the first `reset` returns `true`:

```rust
let end = rs.end;
// ...
self.data_recvd = self
    .data_recvd
    .saturating_add(u64::from(final_offset) - end);
```

`rs.end` is not raised to the final size. A repeat therefore computes the same `new_bytes` and checks
`data_recvd + new_bytes` against `local_max_data`, although `data_recvd` already includes them.

**Reproduction.** A unidirectional stream 0 receives RESET_STREAM with final size 1000 and no data. The 1000 bytes
are charged to the connection. Nothing has been read, so they also come back as credit at once. The receiver sends
MAX_DATA (1,049,576). The peer then uses exactly that much credit on stream 1, which is legal. Stream 0's
RESET_STREAM arrives again, because our acknowledgement of it was lost:

```
observed: peer used 1049576 of the MAX_DATA advertised (1049576)
observed: retransmitted RESET_STREAM on stream 0: Err(FLOW_CONTROL_ERROR)
```

To run the test:
1. Paste the function into `mod tests` at the end of `quinn-proto/src/connection/streams/state.rs`. It uses that
   module's `make` helper.
2. Run `cargo test -p quinn-proto --lib retransmitted_reset_stream -- --nocapture`.

It fails on main and passes with the patch below.

<details><summary>Test (in <code>state.rs</code>'s <code>mod tests</code>)</summary>

```rust
// A retransmitted RESET_STREAM is checked against connection-level credit again, although the first one already
// counted its bytes. Stream 0: RESET_STREAM at final size 1000 with nothing received; the 1000 bytes count against
// the connection and, the stream being unread, come back as credit at once. The receiver sends MAX_DATA, and the
// peer uses exactly the credit it was given on stream 1. Then the RESET_STREAM for stream 0 arrives again (our
// acknowledgement of it was lost). Fails on main: it returns FLOW_CONTROL_ERROR, which closes the connection.
#[test]
fn retransmitted_reset_stream() {
    let mut client = make(Side::Client);
    let s0 = StreamId::new(Side::Server, Dir::Uni, 0);
    let s1 = StreamId::new(Side::Server, Dir::Uni, 1);
    let reset = || frame::ResetStream { id: s0, error_code: 0u32.into(), final_offset: 1000u32.into() };
    let _ = client.received_reset(reset()).unwrap();
    let mut pending = Retransmits::default();
    pending.max_data = true;
    let mut buf = Vec::new();
    client.write_control_frames(&mut buf, &mut pending, &mut ThinRetransmits::default(), &mut FrameStats::default(), 1200);
    let advertised = u64::from(client.sent_max_data);
    let n = advertised - client.data_recvd;
    let _ = client
        .received(frame::Stream { id: s1, offset: 0, fin: false, data: Bytes::from(vec![0u8; n as usize]) }, n as usize)
        .unwrap();
    println!("observed: peer used {} of the MAX_DATA advertised ({})", client.data_recvd, advertised);
    let again = client.received_reset(reset());
    println!("observed: retransmitted RESET_STREAM on stream 0: {:?}", again.as_ref().map(|_| ()).map_err(|e| e.code));
    assert!(again.is_ok(), "a retransmitted RESET_STREAM closed the connection");
}
```

</details>

**Impact.** A conforming peer can have its connection closed with FLOW_CONTROL_ERROR. Four conditions must hold:
- the application has set a finite `TransportConfig::receive_window` (the default is `VarInt::MAX`);
- the peer is close to its connection credit;
- a RESET_STREAM arrives twice, because its acknowledgement was lost or the packet was duplicated;
- the stream's receive state still exists, because the application has not yet read the reset.

The open PR #2954 (RESET_STREAM_AT) restructures `Recv::reset` but keeps the credit check before the early return.
Its new comment in `ingest` gives the reason the repeat should skip the check too: "A reset already accounted for the
final size in connection-level flow control".

**Fix.** Return early for a stream already in "Reset Recvd" before the credit check, and after the final-size
check, so that a changed final size is still a FINAL_SIZE_ERROR. The first RESET_STREAM counted the bytes, and a
repeat counts nothing.

**Formally verified fix.** We made this change in our Verus port. Verus now proves that `received_reset` implements
the model's RESET_STREAM step, including repeats: a repeated RESET_STREAM with the same final size is accepted and
consumes no further credit. The upstream patch passes quinn-proto's whole suite, 351 unit tests and 3 doc tests. It
also fixes the failure shown above: the retransmitted RESET_STREAM returns `Ok`.

<details><summary>Patch against main 765abecf</summary>

```diff
diff --git a/quinn-proto/src/connection/streams/recv.rs b/quinn-proto/src/connection/streams/recv.rs
index 625d840f..107a6d9b 100644
--- a/quinn-proto/src/connection/streams/recv.rs
+++ b/quinn-proto/src/connection/streams/recv.rs
@@ -187,11 +187,12 @@ impl Recv {
                 "lower than high water mark",
             ));
         }
-        self.credit_consumed_by(final_offset.into(), received, max_data)?;
-
+        // A repeated RESET_STREAM (e.g. a retransmission) must not be checked for credit again: the first one already
+        // counted the bytes up to the final size, and `end` is not raised to it
         if matches!(self.state, RecvState::ResetRecvd { .. }) {
             return Ok(false);
         }
+        self.credit_consumed_by(final_offset.into(), received, max_data)?;
         self.state = RecvState::ResetRecvd {
             size: final_offset.into(),
             error_code,
```

</details>

# proto: a FIN below data already received lowers a stream's final size; a RESET_STREAM after it underflows `data_recvd`

`Recv::ingest` checks a STREAM frame against the final size only when a final size is already known. When none is
known, a frame with FIN sets the final size to its own end, even if data beyond that end has already arrived. The
stream's final size then lies below its largest received offset, and the stream never finishes. A RESET_STREAM that
repeats this final size is accepted. `received_reset` then computes `final_offset - end` with `final_offset < end`.
A build with overflow checks panics while processing the packet. A release build saturates `data_recvd`, which turns
off connection-level flow control for the rest of the connection.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying quinn-proto's
stream layer (`connection/streams` and the assembler) with [Verus](https://github.com/verus-lang/verus), against a
model of RFC 9000's stream states and flow control (§2–4). For `StreamsState::received_reset`, the verifier could not
prove that `u64::from(final_offset) - end` does not underflow. The comment above the subtraction covers
`final_offset - credited`, but not this difference. The cause is in `ingest`, which can set a final size below
`end`. The tests below reproduce both effects on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding itself
comes from the verifier.

**Where.** The code below is from `main` 765abecf (2026-11-06), and it is the same in quinn-proto 0.11.19.

`quinn-proto/src/connection/streams/recv.rs`, `ingest`:

```rust
if let Some(final_offset) = self.final_offset()
    && (end > final_offset || (frame.fin && end != final_offset))
{
    debug!(end, final_offset, "final size error");
    return Err(TransportError::FINAL_SIZE_ERROR(""));
}

let new_bytes = self.credit_consumed_by(end, received, max_data)?;

// Stopped streams don't need to wait for the actual data, they just need to know
// how much there was.
if frame.fin
    && !self.stopped
    && let RecvState::Recv { size } = &mut self.state
{
    *size = Some(end);
}

self.end = self.end.max(end);
```

`quinn-proto/src/connection/streams/state.rs`, `received_reset`:

```rust
Ok(if credited != final_offset.into_inner() {
    // credited is always <= end, so this won't underflow.
    self.data_recvd = self
        .data_recvd
        .saturating_add(u64::from(final_offset) - end);
    self.add_read_credits(u64::from(final_offset) - credited)
```

`Recv::reset` checks that `end <= final_offset` only while the final size is unknown. Once a low FIN has set the
final size, a RESET_STREAM that repeats it passes `reset`, because it agrees with the known size.

RFC 9000 §4.5: "Once a final size for a stream is known, it cannot change. [...] A receiver SHOULD treat receipt of
data at or beyond the final size as an error of type FINAL_SIZE_ERROR". `Recv::reset` already rejects a RESET_STREAM
whose final size is below the data received ("lower than high water mark"). `ingest` has no matching check for a
STREAM frame with FIN.

**Reproduction.** The peer sends bytes 0..32 on a unidirectional stream. It then sends a STREAM frame with FIN that
ends at 16.
- `fin_below_received_data`: the frame is accepted. The application reads all 32 bytes, and every later read
  returns `Blocked` instead of finishing.

  ```
  observed: FIN at 16 after 32 bytes: Ok(())
  observed: final size known: true, largest offset 32
  observed: read 32 bytes, then Some(Err(Blocked)) (Ok(None) would mean finished)
  ```

- `reset_after_fin_below_received_data`: next the peer sends RESET_STREAM with final size 16.
  - In a debug build, `received_reset` panics at `state.rs:354:33` with "attempt to subtract with overflow".
  - In a release build (`--release`), `data_recvd` saturates at `u64::MAX`. The check
    `received + new_bytes > max_data` in `credit_consumed_by` then wraps. Two new streams each send their full stream
    window (1 MiB). Both are accepted, although the connection window is 1 MiB:

  ```
  observed: RESET_STREAM(final 16): Ok(()); data_recvd = 18446744073709551615, local_max_data = 1048592
  observed: then 1 MiB on each of two new streams (connection window 1 MiB): [Ok(()), Ok(())]; data_recvd = 18446744073709551615
  ```

To run the tests:
1. Paste the functions into `mod tests` at the end of `quinn-proto/src/connection/streams/state.rs`. They use that
   module's `make` helper.
2. Run `cargo test -p quinn-proto --lib fin_below -- --nocapture`, with and without `--release`.

On main both tests fail, and with the patch below both pass. They assert the correct behaviour, so they can serve
as regression tests.

<details><summary>Tests (in <code>state.rs</code>'s <code>mod tests</code>)</summary>

```rust
// A STREAM frame with FIN that ends below data already received must be a FINAL_SIZE_ERROR (RFC 9000 §4.5).
// The peer sends bytes 0..32 on a unidirectional stream, then a FIN ending at 16. Fails on main: the frame is
// accepted, the final size (16) lies below the largest offset received (32), and reads never finish.
#[test]
fn fin_below_received_data() {
    let mut client = make(Side::Client);
    let id = StreamId::new(Side::Server, Dir::Uni, 0);
    let _ = client
        .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[1; 32]) }, 32)
        .unwrap();
    let r = client.received(frame::Stream { id, offset: 0, fin: true, data: Bytes::from_static(&[1; 16]) }, 16);
    println!("observed: FIN at 16 after 32 bytes: {:?}", r.as_ref().map(|_| ()).map_err(|e| e.code));
    if r.is_ok() {
        let rs = client.recv.get(&id).unwrap().as_ref().unwrap().as_open_recv().unwrap();
        println!("observed: final size known: {}, largest offset {}", !rs.final_offset_unknown(), rs.end);
        let mut pending = Retransmits::default();
        let mut recv = RecvStream { id, state: &mut client, pending: &mut pending };
        let mut chunks = recv.read(true).unwrap();
        let mut got = 0;
        let mut last = None;
        for _ in 0..4 {
            match chunks.next(usize::MAX) {
                Ok(Some(c)) => got += c.bytes.len(),
                other => {
                    last = Some(other.map(|o| o.map(|c| c.bytes.len())));
                    break;
                }
            }
        }
        let _ = chunks.finalize();
        println!("observed: read {} bytes, then {:?} (Ok(None) would mean finished)", got, last);
    }
    assert!(r.is_err(), "a FIN below data already received was accepted");
}

// After such a FIN, a RESET_STREAM repeating the final size (16) passes `Recv::reset`, and `received_reset`
// computes `final_offset - end` = 16 - 32. Fails on main: with overflow checks (a debug build) it panics; without
// them (`--release`) `data_recvd` saturates at `u64::MAX`, the check `received + new_bytes > max_data` wraps, and
// two more streams that each send their full stream window (1 MiB) are both accepted against a 1 MiB connection
// window.
#[test]
fn reset_after_fin_below_received_data() {
    let mut client = make(Side::Client);
    let id = StreamId::new(Side::Server, Dir::Uni, 0);
    let _ = client
        .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[1; 32]) }, 32)
        .unwrap();
    let r = client.received(frame::Stream { id, offset: 0, fin: true, data: Bytes::from_static(&[1; 16]) }, 16);
    println!("observed: FIN at 16 after 32 bytes: {:?}", r.as_ref().map(|_| ()).map_err(|e| e.code));
    let reset = frame::ResetStream { id, error_code: 0u32.into(), final_offset: 16u32.into() };
    let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| client.received_reset(reset)));
    let Ok(res) = out else {
        println!("observed: RESET_STREAM(final 16): panicked");
        panic!("RESET_STREAM after a FIN below data already received panics");
    };
    println!(
        "observed: RESET_STREAM(final 16): {:?}; data_recvd = {}, local_max_data = {}",
        res.as_ref().map(|_| ()).map_err(|e| e.code),
        client.data_recvd,
        client.local_max_data
    );
    let mut results = Vec::new();
    for i in 1..3 {
        let id = StreamId::new(Side::Server, Dir::Uni, i);
        let off = 1024 * 1024 - 1;
        let r = client.received(frame::Stream { id, offset: off, fin: false, data: Bytes::from_static(&[1; 1]) }, 1);
        results.push(r.map(|_| ()).map_err(|e| e.code));
    }
    println!(
        "observed: then 1 MiB on each of two new streams (connection window 1 MiB): {:?}; data_recvd = {}",
        results, client.data_recvd
    );
    assert!(results[1].is_err(), "connection-level flow control accepted data past MAX_DATA");
}
```

</details>

**Impact.** Only a peer that sends a FIN below data it has already sent can trigger this. On its own, the low FIN
stalls only that peer's stream. The stream is never freed, so it holds a slot of the peer's stream limit for the rest
of the connection. A RESET_STREAM after it has two effects:
- **Debug builds.** The peer can make the endpoint panic. This applies to any build with overflow checks.
- **Release builds.** Connection-level flow control is off for the rest of the connection. Stream-level limits still
  hold. This matters to applications that set a finite `TransportConfig::receive_window`. The default is
  `VarInt::MAX`.

**A related overflow in the same check.** `credit_consumed_by` adds `received + new_bytes` with a plain `+`, while
`data_recvd` and `local_max_data` are both updated with `saturating_add`. The limit is not bounded: credit returns
whenever the peer consumes data and the application releases it. Take a receive window and a stream receive window
of `VarInt::MAX` (both legal), and send RESET_STREAM with final size 2^62 − 1 on fresh streams. After four frames
`data_recvd` is 2^64 − 4. With overflow checks, the fifth panics at `recv.rs:224` (`received_data_counter_overflow`
below). With smaller windows it takes about 2^64 / window resets. For the default stream window that is about
1.5 × 10^13. Without overflow checks there is no practical effect. This is minor, but the fix is one line in the
same function, so it is in the patch below.

<details><summary>Test for the overflow</summary>

```rust
// `credit_consumed_by` checks `received + new_bytes > max_data` with a plain `+`, while `data_recvd` and
// `local_max_data` are both updated with `saturating_add`. With a receive window and a stream receive window of
// `VarInt::MAX`, each RESET_STREAM with final size 2^62 - 1 on a fresh stream consumes and returns 2^62 - 1 of
// connection credit. Fails on main with overflow checks: the fifth frame panics.
#[test]
fn received_data_counter_overflow() {
    let mut client =
        StreamsState::new(Side::Client, 128u32.into(), 128u32.into(), 1024 * 1024, VarInt::MAX, VarInt::MAX);
    let mut panicked = false;
    for i in 0..6 {
        let id = StreamId::new(Side::Server, Dir::Uni, i);
        let reset = frame::ResetStream { id, error_code: 0u32.into(), final_offset: VarInt::MAX };
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| client.received_reset(reset)));
        match out {
            Err(_) => {
                println!("observed: RESET_STREAM {} (final 2^62-1): panicked", i);
                panicked = true;
                break;
            }
            Ok(r) => println!(
                "observed: RESET_STREAM {} (final 2^62-1): {:?}; data_recvd = {}, local_max_data = {}",
                i,
                r.as_ref().map(|_| ()).map_err(|e| e.code),
                client.data_recvd,
                client.local_max_data
            ),
        }
    }
    assert!(!panicked, "the connection-level credit check overflowed");
}
```

</details>

**Fix.** The patch has two changes:
- `ingest` rejects a FIN that ends below `self.end` with FINAL_SIZE_ERROR. This is the check `reset` already makes
  for RESET_STREAM.
- `credit_consumed_by` compares `new_bytes > max_data - received`. With the first change, `received <= max_data`
  holds: every accepted frame passed this check, and the limit only grows. `received.saturating_add(new_bytes) >
  max_data` would also do.

**Formally verified fix.** We made the same two changes in our Verus port. Verus now proves two properties of the
receive path. A stream's final size never changes once known and is never below the largest received offset
(RFC 9000 §4.5). No arithmetic in `ingest`, `reset`, `credit_consumed_by` or `received_reset` overflows or
underflows. Against main's code, Verus rejects the two subtractions in `received_reset` and the addition in
`credit_consumed_by`, and nothing else on this path.

The upstream patch passes quinn-proto's whole suite, 351 unit tests and 3 doc tests. It also fixes the failures
shown above, in debug and release builds:
- the FIN at 16 is a FINAL_SIZE_ERROR, and so is the RESET_STREAM after it;
- both 1 MiB streams are a FLOW_CONTROL_ERROR;
- the fifth large RESET_STREAM is a FLOW_CONTROL_ERROR instead of a panic.

<details><summary>Patch against main 765abecf</summary>

```diff
diff --git a/quinn-proto/src/connection/streams/recv.rs b/quinn-proto/src/connection/streams/recv.rs
index 625d840f..0acde9ef 100644
--- a/quinn-proto/src/connection/streams/recv.rs
+++ b/quinn-proto/src/connection/streams/recv.rs
@@ -63,6 +63,12 @@ impl Recv {
             debug!(end, final_offset, "final size error");
             return Err(TransportError::FINAL_SIZE_ERROR(""));
         }
+        // A FIN below data already received would set a final size smaller than the stream's largest offset
+        // (RFC 9000 §4.5), as `reset` already rejects for RESET_STREAM
+        if frame.fin && end < self.end {
+            debug!(end, largest = self.end, "final size error");
+            return Err(TransportError::FINAL_SIZE_ERROR("lower than high water mark"));
+        }
 
         let new_bytes = self.credit_consumed_by(end, received, max_data)?;
 
@@ -221,7 +227,8 @@ impl Recv {
     ) -> Result<u64, TransportError> {
         let prev_end = self.end;
         let new_bytes = offset.saturating_sub(prev_end);
-        if offset > self.sent_max_stream_data || received + new_bytes > max_data {
+        // `received <= max_data` holds: every accepted frame passed this check, and the limit only grows
+        if offset > self.sent_max_stream_data || new_bytes > max_data - received {
             debug!(
                 received,
                 new_bytes,
```

</details>

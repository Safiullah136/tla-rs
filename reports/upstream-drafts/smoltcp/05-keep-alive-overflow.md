# tcp: a very large keep-alive interval overflows `Instant` arithmetic (panic in debug builds)

`set_keep_alive` accepts any `Duration`. The keep-alive deadline is `timestamp + interval`
(`Timer::set_for_idle`, `Timer::rewind_keep_alive`). `Instant + Duration` is
`Instant::from_micros(self.micros + rhs.total_micros() as i64)` (`src/time.rs`, line 150). An interval near
`i64::MAX` microseconds makes this addition overflow: a debug build panics, and a release build wraps
silently.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
smoltcp's TCP socket against a model of RFC 9293 with [Verus](https://github.com/verus-lang/verus), and
the verifier could not prove, for this code path, that the keep-alive deadline does not overflow
`Instant`. The test below confirms the behaviour on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding
itself comes from the verifier.

**Reproduction.** On an ESTABLISHED socket, call
`set_keep_alive(Some(Duration::from_micros(i64::MAX as u64)))`, poll, and feed an ACK. On main 24bda3b
(the same in v0.14.0), a debug build panics at `src/time.rs:150:30`. A release build does not panic.

```
observed: keep-alive of 2^63-1 us: panicked = true (debug_assertions = true)
```

To run it, append the module to `src/socket/tcp.rs` and run `cargo test --lib repro -- --nocapture`. It
prints whether the calls panicked.

<details><summary>Test module</summary>

```rust
#[cfg(test)]
mod repro {
    use super::*;
    use crate::wire::{IpRepr, Ipv4Address, Ipv4Repr};
    use std::vec;
    use std::vec::Vec;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    const LA: Ipv4Address = Ipv4Address::new(192, 168, 1, 1);
    const RA: Ipv4Address = Ipv4Address::new(192, 168, 1, 2);
    const LP: u16 = 80;
    const RP: u16 = 49500;

    #[derive(Debug, Clone, PartialEq)]
    struct Out {
        control: TcpControl,
        seq: TcpSeqNumber,
        ack: Option<TcpSeqNumber>,
        win: u16,
        payload: Vec<u8>,
    }

    impl Out {
        fn of(t: &TcpRepr) -> Out {
            Out { control: t.control, seq: t.seq_number, ack: t.ack_number, win: t.window_len, payload: t.payload.to_vec() }
        }
    }

    struct W {
        s: Socket<'static>,
        cx: Context,
    }

    impl W {
        fn new(tx: usize, rx: usize) -> W {
            let (iface, _, _) = crate::tests::setup(crate::phy::Medium::Ip);
            let mut s = Socket::new(SocketBuffer::new(vec![0; rx]), SocketBuffer::new(vec![0; tx]));
            s.set_ack_delay(None);
            W { s, cx: iface.inner }
        }

        fn at(&mut self, ms: i64) {
            self.cx.set_now(Instant::from_millis(ms));
        }

        /// The peer's segment arrives (the interface checked `accepts`).
        fn feed(&mut self, ms: i64, r: TcpRepr) -> Option<Out> {
            self.at(ms);
            let ip = IpRepr::Ipv4(Ipv4Repr {
                src_addr: RA,
                dst_addr: LA,
                next_header: IpProtocol::Tcp,
                payload_len: r.buffer_len(),
                hop_limit: 64,
            });
            assert!(self.s.accepts(&mut self.cx, &ip, &r), "segment not accepted");
            self.s.process(&mut self.cx, &ip, &r).map(|(_, t)| Out::of(&t))
        }

        /// The interface polls the socket for egress; the device takes the packet.
        fn poll(&mut self, ms: i64) -> Option<Out> {
            self.at(ms);
            let mut got = None;
            let _: Result<(), ()> = self.s.dispatch(&mut self.cx, |_, _, (_, t)| {
                got = Some(Out::of(&t));
                Ok(())
            });
            got
        }
    }

    fn seg(control: TcpControl, seq: i32, ack: Option<i32>, win: u16, payload: &[u8]) -> TcpRepr<'static> {
        TcpRepr {
            src_port: RP,
            dst_port: LP,
            control,
            seq_number: TcpSeqNumber(seq),
            ack_number: ack.map(TcpSeqNumber),
            window_len: win,
            window_scale: None,
            max_seg_size: None,
            sack_permitted: false,
            sack_ranges: [None, None, None],
            timestamp: None,
            payload: Vec::leak(payload.to_vec()),
        }
    }

    const PEER_ISN: i32 = 5000;

    /// A server socket in ESTABLISHED with `tx`/`rx` buffers: LISTEN, the peer's SYN, our SYN|ACK, the
    /// peer's ACK. Returns the socket and our ISN.
    fn established(tx: usize, rx: usize, peer_win: u16) -> (W, i32) {
        let mut w = W::new(tx, rx);
        w.s.listen(LP).unwrap();
        w.feed(0, seg(TcpControl::Syn, PEER_ISN, None, peer_win, &[]));
        let synack = w.poll(0).expect("SYN|ACK");
        assert_eq!(synack.control, TcpControl::Syn);
        let iss = synack.seq.0;
        w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), peer_win, &[]));
        assert_eq!(w.s.state(), State::Established);
        (w, iss)
    }

    #[test]
    fn huge_keep_alive_overflows() {
        let (mut w, _iss) = established(64, 64, 1000);
        let r = catch_unwind(AssertUnwindSafe(|| {
            w.s.set_keep_alive(Some(Duration::from_micros(i64::MAX as u64)));
            w.poll(1);
            w.feed(2, seg(TcpControl::None, PEER_ISN + 1, Some(_iss + 1), 1000, &[]));
            w.s.poll_at(&mut w.cx)
        }));
        println!("observed: keep-alive of 2^63-1 us: panicked = {} (debug_assertions = {})", r.is_err(), cfg!(debug_assertions));
    }
}
```

</details>

**Impact.** Low: it needs the application to configure an absurd interval. `set_timeout` and
`set_ack_delay` take unchecked `Duration`s too.

**Fix.** The patch makes the three setters clamp the duration to 2^60 microseconds, about 36,000 years. For
any clock reading in [0, 2^62] microseconds (about 146,000 years), a reading plus a setting then cannot
overflow `Instant`. Making `Instant + Duration` saturating would be
an alternative.

**Formally verified fix.** We implemented the repair in our Verus port, and Verus now proves that no timer deadline computed from these settings
overflows `Instant`, for any clock reading below 2^62 microseconds (about 146,000 years). The corresponding
upstream patch passes all 681 library tests and eliminates the reproduced failure: no panic occurs.

<details><summary>Patch against main 24bda3b</summary>

```diff
diff --git a/src/socket/tcp.rs b/src/socket/tcp.rs
index 4ea9cc6..745dff9 100644
--- a/src/socket/tcp.rs
+++ b/src/socket/tcp.rs
@@ -200,6 +200,20 @@ impl Default for RttEstimator {
     }
 }

+/// The longest timer setting: 2^60 microseconds (about 36,000 years). A longer duration is
+/// clamped to it, so that adding a setting to a clock reading cannot overflow `Instant`.
+const MAX_TIMER_DURATION_MICROS: u64 = 1 << 60;
+
+fn clamp_timer_duration(duration: Option<Duration>) -> Option<Duration> {
+    duration.map(|d| {
+        if d.total_micros() > MAX_TIMER_DURATION_MICROS {
+            Duration::from_micros(MAX_TIMER_DURATION_MICROS)
+        } else {
+            d
+        }
+    })
+}
+
 impl RttEstimator {
     /// Discard the current estimate, keeping the configured RTO bounds.
     fn reset(&mut self) {
@@ -835,14 +849,14 @@ impl<'a> Socket<'a> {
     ///   * After enabling [keep-alive](#method.set_keep_alive), the remote endpoint exceeds
     ///     the specified duration between any two packets it sends.
     pub fn set_timeout(&mut self, duration: Option<Duration>) {
-        self.timeout = duration
+        self.timeout = clamp_timer_duration(duration)
     }

     /// Set the ACK delay duration.
     ///
     /// By default, the ACK delay is set to 10ms.
     pub fn set_ack_delay(&mut self, duration: Option<Duration>) {
-        self.ack_delay = duration
+        self.ack_delay = clamp_timer_duration(duration)
     }

     /// Set the minimum retransmission timeout.
@@ -919,7 +933,7 @@ impl<'a> Socket<'a> {
     /// The keep-alive functionality together with the timeout functionality allows to react
     /// to these error conditions.
     pub fn set_keep_alive(&mut self, interval: Option<Duration>) {
-        self.keep_alive = interval;
+        self.keep_alive = clamp_timer_duration(interval);
         if self.keep_alive.is_some() {
             // If the connection is idle and we've just set the option, it would not take effect
             // until the next packet, unless we wind up the timer explicitly.
```

</details>

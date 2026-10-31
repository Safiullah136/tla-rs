# tcp: data that arrives after the peer's FIN is stored and returned to the application

In CLOSE-WAIT, after the peer's FIN, an in-window segment's text is still accepted, and the application
reads bytes past the end of the stream. The same happens in CLOSING.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
smoltcp's TCP socket against a model of RFC 9293 with [Verus](https://github.com/verus-lang/verus), and
the verifier could not prove, for this code path, that segment text is accepted only before the peer's
FIN. The test below reproduces the behaviour on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding
comes from the verification.

**Where.** `src/socket/tcp.rs`, `process` (line 1792 on main 24bda3b; the same in v0.14.0). The text is
taken in every state but LISTEN and SYN-SENT:

```rust
let (payload, payload_offset) = match self.state {
    // In LISTEN and SYN-SENT states, we have not yet synchronized with the remote end.
    State::Listen | State::SynSent => (&[][..], 0),
    _ => { /* acceptability test, then the payload is kept */ }
};
```

After the FIN, RCV.NXT is one past it, but the window still extends beyond it, so text right after the FIN
passes the acceptability test. RFC 9293 §3.10.7.4 (seventh check), for CLOSE-WAIT, CLOSING, LAST-ACK and
TIME-WAIT: "This should not occur since a FIN has been received from the remote side. Ignore the segment
text."

**Reproduction.** In ESTABLISHED the peer sends a FIN, and the socket moves to CLOSE-WAIT. The peer then
sends `b"after"` at the next sequence number, and `recv_slice` returns it (debug and release builds):

```
observed: text after the peer's FIN: recv_slice = Ok(5), bytes Some([97, 102, 116, 101, 114])
```

To run it, append the module to `src/socket/tcp.rs` and run `cargo test --lib repro -- --nocapture`. It
passes on main, because it asserts the faulty behaviour.

<details><summary>Test module</summary>

```rust
#[cfg(test)]
mod repro {
    use super::*;
    use crate::wire::{IpRepr, Ipv4Address, Ipv4Repr};
    use std::vec;
    use std::vec::Vec;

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
    fn text_after_peer_fin_is_delivered() {
        let (mut w, iss) = established(64, 64, 1000);
        w.feed(0, seg(TcpControl::Fin, PEER_ISN + 1, Some(iss + 1), 1000, &[]));
        assert_eq!(w.s.state(), State::CloseWait);
        w.feed(0, seg(TcpControl::None, PEER_ISN + 2, Some(iss + 1), 1000, b"after"));
        let mut buf = [0u8; 16];
        let r = w.s.recv_slice(&mut buf);
        println!("observed: text after the peer's FIN: recv_slice = {:?}, bytes {:?}", r, r.as_ref().ok().map(|&n| &buf[..n]));
        assert_eq!(r, Ok(5));
    }
}
```

</details>

**Impact.** A peer that sends text after its own FIN triggers this directly. Combined with #1228 (a FIN
accepted after its text was cut at the window edge), an ordinary retransmission of the cut text would also
be delivered after the end of the stream.

**Fix.** The patch ignores the payload once `rx_fin_received` is set. The acceptability test and the rest
of the segment's processing (the ACK, the TIME-WAIT timer, challenge ACKs) are unchanged.

**Formally verified fix.** We implemented the repair in our Verus port, and Verus now proves that `process` stores segment text only before the peer's
FIN. The corresponding upstream patch passes all 681 library tests and eliminates the reproduced failure:
`recv_slice` returns `Err(Finished)`.

<details><summary>Patch against main 24bda3b</summary>

```diff
diff --git a/src/socket/tcp.rs b/src/socket/tcp.rs
index 4ea9cc6..472d27a 100644
--- a/src/socket/tcp.rs
+++ b/src/socket/tcp.rs
@@ -1855,10 +1855,16 @@ impl<'a> Socket<'a> {
 
                     self.local_rx_last_seq = Some(repr.seq_number);
 
-                    (
-                        &repr.payload[overlap_start - segment_start..overlap_end - segment_start],
-                        overlap_start - window_start,
-                    )
+                    // After the peer's FIN, the segment text is ignored (RFC 9293 §3.10.7.4,
+                    // seventh check); the segment's other fields are processed as before.
+                    if self.rx_fin_received {
+                        (&[][..], 0)
+                    } else {
+                        (
+                            &repr.payload[overlap_start - segment_start..overlap_end - segment_start],
+                            overlap_start - window_start,
+                        )
+                    }
                 } else {
                     // Out-of-window RSTs are silently dropped, per RFC 9293
                     // (3.10.7.4) and RFC 5961 (3.2): no reply is sent, and the
```

</details>

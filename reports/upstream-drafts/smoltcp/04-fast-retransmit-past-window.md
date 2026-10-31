# tcp: fast retransmit can send never-sent data beyond the peer's receive window

On a fast retransmit, `dispatch` takes `min(effective_mss, tx_buffer.len())` octets from SND.UNA. It
ignores both the peer's window and the amount actually in flight. When less than an MSS is in flight and
the window is smaller than an MSS, the "retransmission" carries never-sent octets past the peer's right
window edge.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
smoltcp's TCP socket against a model of RFC 9293 with [Verus](https://github.com/verus-lang/verus), and
the verifier could not prove, for this code path, that data sent for the first time lies within the
peer's receive window. The test below confirms the behaviour on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding
itself comes from the verifier.

**Where.** `src/socket/tcp.rs`, `dispatch` (lines 2720–2723 on main 24bda3b; the same in v0.14.0):

```rust
let offset = if self.pending_fast_retransmit {
    let size = effective_mss.min(self.tx_buffer.len());
    repr.seq_number = self.local_seq_no;
    repr.payload = self.tx_buffer.get_allocated(0, size);
```

The normal path just below limits the segment by `win_limit`. RFC 9293 §3.8.6 says a sender should not send
data beyond the window. RFC 5681 §3.2 says a fast retransmit resends "what appears to be the missing segment",
which is data already sent.

**Reproduction.** The peer advertises a 100-octet window, and the application queues 1000 octets, of which
100 are sent. After an ACK of SND.UNA and three duplicates, the fast retransmission carries 536 octets.
436 of them were never sent and lie outside the window (debug and release builds):

```
observed: window 100, first segment 100 octets; fast retransmission 536 octets from SND.UNA (seq offset 0)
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
    fn fast_retransmit_sends_past_window() {
        let (mut w, iss) = established(4096, 64, 100); // the peer's window: 100 octets
        let data = vec![3u8; 1000];
        assert_eq!(w.s.send_slice(&data).unwrap(), 1000);
        let first = w.poll(0).expect("data");
        let sent = first.payload.len();
        // Three duplicate ACKs of SND.UNA (after one that records it), window unchanged.
        for _ in 0..4 {
            w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), 100, &[]));
        }
        let rtx = w.poll(0).expect("fast retransmission");
        println!(
            "observed: window 100, first segment {} octets; fast retransmission {} octets from SND.UNA (seq offset {})",
            sent, rtx.payload.len(), rtx.seq.0 - (iss + 1)
        );
        assert_eq!(sent, 100);
        assert!(rtx.payload.len() > 101, "new text past the window (and the 1-octet probe allowance)");
    }
}
```

</details>

**Impact.** The peer has to drop the octets past its window, and SND.NXT runs ahead of what the peer will
accept. An ordinary peer and network are enough: a small window, a lost segment and duplicate ACKs.

**Fix.** The patch also caps the fast-retransmit size by `flight_size()`, so only data already sent is
resent. Retransmitting sent data into a zero window, as `test_fast_retransmit_zero_window_does_not_loop`
(#1219) expects, is unaffected.

**Formally verified fix.** We implemented the repair in our Verus port, and Verus now proves that every octet `dispatch` sends for the first time lies
within the peer's receive window, apart from the single octet of a zero-window probe. The corresponding upstream patch passes all 681 library tests and
eliminates the reproduced failure: the fast retransmission carries only the 100 octets in flight.

<details><summary>Patch against main 24bda3b</summary>

```diff
diff --git a/src/socket/tcp.rs b/src/socket/tcp.rs
index 4ea9cc6..61732fd 100644
--- a/src/socket/tcp.rs
+++ b/src/socket/tcp.rs
@@ -2718,7 +2718,11 @@ impl<'a> Socket<'a> {
                 let effective_mss = local_mss.min(self.remote_mss).saturating_sub(options_len);
 
                 let offset = if self.pending_fast_retransmit {
-                    let size = effective_mss.min(self.tx_buffer.len());
+                    // A fast retransmission resends only what is in flight (RFC 5681 §3.2), never
+                    // data not sent before, which could lie past the peer's window.
+                    let size = effective_mss
+                        .min(self.tx_buffer.len())
+                        .min(self.flight_size());
                     repr.seq_number = self.local_seq_no;
                     repr.payload = self.tx_buffer.get_allocated(0, size);
 
```

</details>

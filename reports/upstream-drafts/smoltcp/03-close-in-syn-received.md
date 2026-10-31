# tcp: close() in SYN-RECEIVED sends the FIN on the ISN; the handshake or the close never completes

`close()` in SYN-RECEIVED moves the socket to FIN-WAIT-1 while its SYN is still unacknowledged. The
FIN-WAIT-1 code assumes the SYN is acknowledged. As a result, either the SYN|ACK is never sent, or the FIN
is never sent.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
smoltcp's TCP socket against a model of RFC 9293 with [Verus](https://github.com/verus-lang/verus).
For this code path, the verifier could not prove two properties:
- in `dispatch`, that a segment without SYN never takes the SYN's sequence number;
- in `process`, that an ACK counts as the ACK of our FIN only after our SYN is acknowledged.

The tests below confirm both on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding
itself comes from the verifier.

**Where.** `src/socket/tcp.rs` on main 24bda3b (the same in v0.14.0):
- **`dispatch`.** SYN|ACK is sent only in SYN-SENT and SYN-RECEIVED (line 2686), so after `close()` it is
  never sent or retransmitted again. FIN-WAIT-1 takes the data arm, which puts the FIN at `local_seq_no`
  (lines 2808–2811). That is still the ISS, the sequence number the SYN occupies.
- **`process`.** In FIN-WAIT-1, `(sent_syn, sent_fin)` is `(false, true)` (lines 1671–1676). The peer's
  ACK of the SYN (ISS + 1) therefore gives `ack_len = 1`. With an empty transmit buffer this satisfies
  `self.tx_buffer.len() + 1 == ack_len` (line 1930), so it counts as the ACK of the FIN.

RFC 9293 §3.10.4 (CLOSE in SYN-RECEIVED): "If no SENDs have been issued and there is no pending data to
send, then form a FIN segment and send it, and enter FIN-WAIT-1 state; otherwise, queue for processing after
entering ESTABLISHED state." Either way, the SYN occupies the ISS. A FIN must therefore occupy ISS + 1, and
the SYN must be retransmitted until it is acknowledged.

**Reproduction** (debug and release builds):
- **(a) `close()` before the SYN|ACK goes out**, for example in the same poll cycle as the SYN's
  arrival. Every poll emits a FIN|ACK at the ISS, never a SYN|ACK. A peer in SYN-SENT drops a segment
  without SYN or RST (§3.10.7.3), so the handshake cannot complete. The test build's ISS is 10000.
  ```
  observed: close() in SYN-RECEIVED, then polls: [(Fin, 10000, Some(5001)), (Fin, 10000, Some(5001)), (Fin, 10000, Some(5001))]
  ```
- **(b) `close()` after the SYN|ACK.** The peer's ACK of the SYN counts as the ACK of the FIN. The socket
  reaches FIN-WAIT-2 without ever sending its FIN, and the peer, in ESTABLISHED, never learns that the
  application closed.
  ```
  observed: ACK of the SYN in FIN-WAIT-1: state = FIN-WAIT-2, FINs sent afterwards = 0
  ```

To run them, append the module to `src/socket/tcp.rs` and run `cargo test --lib repro -- --nocapture`. They
pass on main, because they assert the faulty behaviour.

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
    fn close_in_syn_received_sends_fin_on_isn() {
        let mut w = W::new(64, 64);
        w.s.listen(LP).unwrap();
        w.feed(0, seg(TcpControl::Syn, PEER_ISN, None, 1000, &[]));
        w.s.close();
        assert_eq!(w.s.state(), State::FinWait1);
        let mut outs = Vec::new();
        for t in 0..5 {
            if let Some(o) = w.poll(t * 1000) { outs.push(o); }
        }
        let first = outs.first().cloned().expect("a segment");
        println!(
            "observed: close() in SYN-RECEIVED, then polls: {:?}",
            outs.iter().map(|o| (o.control, o.seq.0, o.ack.map(|a| a.0))).collect::<Vec<_>>()
        );
        assert_eq!(first.control, TcpControl::Fin);
        assert!(outs.iter().all(|o| o.control != TcpControl::Syn), "no SYN|ACK is ever sent");
    }

    #[test]
    fn ack_of_syn_is_taken_as_ack_of_fin() {
        let mut w = W::new(64, 64);
        w.s.listen(LP).unwrap();
        w.feed(0, seg(TcpControl::Syn, PEER_ISN, None, 1000, &[]));
        let synack = w.poll(0).expect("SYN|ACK");
        w.s.close();
        assert_eq!(w.s.state(), State::FinWait1);
        // The peer acknowledges our SYN (and nothing else).
        w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(synack.seq.0 + 1), 1000, &[]));
        let state = w.s.state();
        let mut fins = 0;
        for t in 1..20 {
            if let Some(o) = w.poll(t * 1000) { if o.control == TcpControl::Fin { fins += 1; } }
        }
        println!("observed: ACK of the SYN in FIN-WAIT-1: state = {}, FINs sent afterwards = {}", state, fins);
        assert_eq!(state, State::FinWait2);
        assert_eq!(fins, 0);
    }
}
```

</details>

**Impact.** An application that closes a connection during its handshake leaves the peer stuck. This
happens, for example, when a server shuts down or rejects a connection right after `accept`. In case (a)
the peer keeps retransmitting its SYN. In case (b) it holds an ESTABLISHED connection that never closes.

**Fix.** In the patch, `close()` in SYN-RECEIVED sets a new flag `close_pending`, and the socket stays in
SYN-RECEIVED. This is the RFC's "queue for processing after entering ESTABLISHED state".
- The SYN|ACK is still sent and retransmitted.
- The ACK of the SYN moves the socket to FIN-WAIT-1, or to CLOSING if the peer's FIN comes with it.
- An RST closes the socket rather than returning it to LISTEN, as it does now from FIN-WAIT-1.
- `reset()` clears the flag.
- `test_syn_received_close` now asserts the pending close instead of FIN-WAIT-1.

**Formally verified fix.** We implemented the repair in our Verus port, and Verus now proves two
properties:
- `dispatch` never places our FIN on the SYN's sequence number;
- `process` takes an ACK as the ACK of our FIN only after our SYN is acknowledged.

The corresponding upstream patch passes all 681 library tests (with `test_syn_received_close` updated). It
eliminates both reproduced failures: the FIN now goes out at ISS + 1 after the ACK of the SYN, and
FIN-WAIT-2 follows only when the FIN is acknowledged.

<details><summary>Patch against main 24bda3b</summary>

```diff
diff --git a/src/socket/tcp.rs b/src/socket/tcp.rs
index 4ea9cc6..714384b 100644
--- a/src/socket/tcp.rs
+++ b/src/socket/tcp.rs
@@ -499,6 +499,9 @@ pub struct Socket<'a> {
     assembler: Assembler,
     rx_buffer: SocketBuffer<'a>,
     rx_fin_received: bool,
+    /// Set when `close()` is called in SYN-RECEIVED: our SYN is not yet acknowledged, so the FIN
+    /// waits until it is (RFC 9293 §3.10.4) and the socket then moves to FIN-WAIT-1.
+    close_pending: bool,
     tx_buffer: SocketBuffer<'a>,
     /// Interval after which, if no inbound packets are received, the connection is aborted.
     timeout: Option<Duration>,
@@ -619,6 +622,7 @@ impl<'a> Socket<'a> {
             tx_buffer,
             rx_buffer,
             rx_fin_received: false,
+            close_pending: false,
             timeout: None,
             keep_alive: None,
             hop_limit: None,
@@ -989,6 +993,7 @@ impl<'a> Socket<'a> {
         self.tx_buffer.clear();
         self.rx_buffer.clear();
         self.rx_fin_received = false;
+        self.close_pending = false;
         self.listen_endpoint = IpListenEndpoint::default();
         self.tuple = None;
         self.local_seq_no = TcpSeqNumber::default();
@@ -1165,9 +1170,12 @@ impl<'a> Socket<'a> {
             // In the SYN-SENT state the remote endpoint is not yet synchronized and, upon
             // receiving an RST, will abort the connection.
             State::SynSent => self.set_state(State::Closed),
-            // In the SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT states the transmit half
+            // In the SYN-RECEIVED state our SYN is not yet acknowledged: the FIN is queued
+            // until it is, and the socket then moves to FIN-WAIT-1 (RFC 9293 §3.10.4).
+            State::SynReceived => self.close_pending = true,
+            // In the ESTABLISHED and CLOSE-WAIT states the transmit half
             // of the connection is open, and needs to be explicitly closed with a FIN.
-            State::SynReceived | State::Established => self.set_state(State::FinWait1),
+            State::Established => self.set_state(State::FinWait1),
             State::CloseWait => self.set_state(State::LastAck),
             // In the FIN-WAIT-1, FIN-WAIT-2, CLOSING, LAST-ACK, TIME-WAIT and CLOSED states,
             // the transmit half of the connection is already closed, and no further
@@ -1961,7 +1969,10 @@ impl<'a> Socket<'a> {
             // Here we need to additionally check `listen_endpoint`, because we want to make sure
             // that SYN-RECEIVED was actually converted from the LISTEN state (another possible
             // reason is TCP simultaneous open).
-            (State::SynReceived, TcpControl::Rst) if self.listen_endpoint.port != 0 => {
+            // (A socket closed in SYN-RECEIVED does not go back to listening.)
+            (State::SynReceived, TcpControl::Rst)
+                if self.listen_endpoint.port != 0 && !self.close_pending =>
+            {
                 tcp_trace!("received RST");
                 self.tuple = None;
                 self.set_state(State::Listen);
@@ -2012,7 +2023,13 @@ impl<'a> Socket<'a> {
 
             // ACK packets in the SYN-RECEIVED state change it to ESTABLISHED.
             (State::SynReceived, TcpControl::None) => {
-                self.set_state(State::Established);
+                if self.close_pending {
+                    // The SYN is acknowledged: the queued close takes effect.
+                    self.close_pending = false;
+                    self.set_state(State::FinWait1);
+                } else {
+                    self.set_state(State::Established);
+                }
             }
 
             // FIN packets in the SYN-RECEIVED state change it to CLOSE-WAIT.
@@ -2021,7 +2038,13 @@ impl<'a> Socket<'a> {
             (State::SynReceived, TcpControl::Fin) => {
                 self.remote_seq_no += 1;
                 self.rx_fin_received = true;
-                self.set_state(State::CloseWait);
+                if self.close_pending {
+                    // Our close came first: as from FIN-WAIT-1, the peer's FIN leads to CLOSING.
+                    self.close_pending = false;
+                    self.set_state(State::Closing);
+                } else {
+                    self.set_state(State::CloseWait);
+                }
             }
 
             // SYN|ACK packets in the SYN-SENT state change it to ESTABLISHED.
@@ -3917,7 +3940,9 @@ mod test {
     fn test_syn_received_close() {
         let mut s = socket_syn_received();
         s.close();
-        assert_eq!(s.state, State::FinWait1);
+        // The FIN waits until our SYN is acknowledged (RFC 9293 §3.10.4).
+        assert_eq!(s.state, State::SynReceived);
+        assert!(s.close_pending);
     }
 
     // =========================================================================================//
```

</details>

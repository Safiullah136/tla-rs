# tcp: an ACK of queued but unsent data is accepted, and the data is dequeued as delivered

`process` bounds an acceptable ACK by the data *queued* in the transmit buffer, not by the data *sent*
(SND.NXT). An ACK that covers queued but never-sent octets is accepted, and those octets are dequeued as
if delivered. They are never transmitted.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
smoltcp's TCP socket against a model of RFC 9293 with [Verus](https://github.com/verus-lang/verus), and
the verifier could not prove, for this code path, that an accepted ACK acknowledges only data already
sent. The test below reproduces the behaviour on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding
comes from the verification.

**Where.** `src/socket/tcp.rs`, `process` (lines 1750–1754 on main 24bda3b; the same in v0.14.0):

```rust
let unacknowledged = self.tx_buffer.len() + control_len;
let mut ack_min = self.local_seq_no;
let ack_max = self.local_seq_no + unacknowledged;
```

RFC 9293 §3.10.7.4 (fifth check): "If the ACK acks something not yet sent (SEG.ACK > SND.NXT), then send an
ACK, drop the segment, and return." smoltcp already answers an ACK above `ack_max` with a challenge ACK;
only the bound is too wide.

**Reproduction.** In ESTABLISHED the application queues 100 octets. Before the socket is polled, the peer
acknowledges all 100. The ACK is accepted, `send_queue()` drops to 0, and the next `dispatch` sends
nothing (debug and release builds):

```
observed: 100 octets queued, none sent, ACK of all 100: send queue now 0, next segment None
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
    fn ack_of_unsent_data_is_accepted() {
        let (mut w, iss) = established(4096, 64, 1000);
        w.s.send_slice(&[5u8; 100]).unwrap();
        // Nothing was sent; the peer acknowledges all 100 octets.
        w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1 + 100), 1000, &[]));
        let queued = w.s.send_queue();
        let after = w.poll(0);
        println!(
            "observed: 100 octets queued, none sent, ACK of all 100: send queue now {}, next segment {:?}",
            queued, after.map(|o| o.payload.len())
        );
        assert_eq!(queued, 0);
    }
}
```

</details>

**Impact.** It needs a peer or middlebox that acknowledges data it never received. The sender then drops
that data silently.

**Fix.** The patch adds `remote_max_seq` (SND.MAX): one past the highest sequence number sent so far.
Unlike `remote_last_seq`, it is not rewound by a retransmission timeout.
- It starts at the ISS. Every segment that occupies sequence space moves it, zero-window probes
  included.
- A non-RST segment whose ACK lies past it is refused: with a reset in SYN-SENT and SYN-RECEIVED, and with
  a challenge ACK afterwards.
- The existing range check is unchanged.
- Seven test fixtures that set `remote_last_seq` directly also set the new field.

**Formally verified fix.** We implemented the repair in our Verus port, and Verus now proves that every ACK `process` accepts acknowledges only data
already sent. The corresponding upstream patch passes all 681 library tests (with the seven fixtures
updated) and eliminates the reproduced failure: the 100 octets stay queued, and the next `dispatch` sends
them.

<details><summary>Patch against main 24bda3b</summary>

```diff
diff --git a/src/socket/tcp.rs b/src/socket/tcp.rs
index 4ea9cc6..3d39eb2 100644
--- a/src/socket/tcp.rs
+++ b/src/socket/tcp.rs
@@ -520,6 +520,9 @@ pub struct Socket<'a> {
     /// The last sequence number sent.
     /// I.e. in an idle socket, local_seq_no+tx_buffer.len().
     remote_last_seq: TcpSeqNumber,
+    /// One past the highest sequence number sent so far (SND.MAX). Unlike
+    /// `remote_last_seq`, a retransmission timeout does not rewind it.
+    remote_max_seq: TcpSeqNumber,
     /// The last acknowledgement number sent.
     /// I.e. in an idle socket, remote_seq_no+rx_buffer.len().
     remote_last_ack: Option<TcpSeqNumber>,
@@ -627,6 +630,7 @@ impl<'a> Socket<'a> {
             local_seq_no: TcpSeqNumber::default(),
             remote_seq_no: TcpSeqNumber::default(),
             remote_last_seq: TcpSeqNumber::default(),
+            remote_max_seq: TcpSeqNumber::default(),
             remote_last_ack: None,
             remote_last_win: 0,
             remote_win_len: 0,
@@ -994,6 +998,7 @@ impl<'a> Socket<'a> {
         self.local_seq_no = TcpSeqNumber::default();
         self.remote_seq_no = TcpSeqNumber::default();
         self.remote_last_seq = TcpSeqNumber::default();
+        self.remote_max_seq = TcpSeqNumber::default();
         self.remote_last_ack = None;
         self.remote_last_win = 0;
         self.remote_win_len = 0;
@@ -1140,6 +1145,7 @@ impl<'a> Socket<'a> {
         let seq = Self::random_seq_no(cx);
         self.local_seq_no = seq;
         self.remote_last_seq = seq;
+        self.remote_max_seq = seq;
         Ok(())
     }
 
@@ -1780,6 +1786,25 @@ impl<'a> Socket<'a> {
             }
         }
 
+        // An ACK must not acknowledge data never sent: SEG.ACK =< SND.NXT, where SND.NXT is taken
+        // as the highest sequence number sent so far (a retransmission timeout rewinds
+        // `remote_last_seq`). RFC 9293 §3.10.7.3 answers it with a reset in SYN-SENT, §3.10.7.4
+        // with a reset in SYN-RECEIVED and an ACK afterwards.
+        if repr.control != TcpControl::Rst
+            && let Some(ack_number) = repr.ack_number
+            && ack_number > self.remote_max_seq
+        {
+            net_debug!(
+                "unacceptable ACK ({} past the highest sequence number sent, {})",
+                ack_number,
+                self.remote_max_seq
+            );
+            if sent_syn {
+                return Some(Self::rst_reply(ip_repr, repr));
+            }
+            return self.challenge_ack_reply(cx, ip_repr, repr);
+        }
+
         let window_start = self.remote_seq_no + self.rx_buffer.len();
         let window_end = if let Some(last_ack) = self.remote_last_ack {
             last_ack + ((self.remote_last_win as usize) << self.remote_win_shift)
@@ -1996,6 +2021,7 @@ impl<'a> Socket<'a> {
                 self.local_seq_no = Self::random_seq_no(cx);
                 self.remote_seq_no = repr.seq_number + 1;
                 self.remote_last_seq = self.local_seq_no;
+                self.remote_max_seq = self.local_seq_no;
                 self.remote_has_sack = repr.sack_permitted;
                 self.remote_win_scale = repr.window_scale;
                 // Remote doesn't support window scaling, don't do it.
@@ -2874,6 +2900,11 @@ impl<'a> Socket<'a> {
         ip_repr.set_payload_len(repr.buffer_len());
         emit(cx, packet_meta, (ip_repr, repr))?;
 
+        // Whatever was sent, a zero-window probe or a keep-alive included, moves SND.MAX.
+        if repr.segment_len() > 0 {
+            self.remote_max_seq = self.remote_max_seq.max(repr.seq_number + repr.segment_len());
+        }
+
         // We have successfully emitted, if this was a fast retransmission it is not pending anymore
         self.pending_fast_retransmit = false;
 
@@ -3287,6 +3318,7 @@ mod test {
         s.local_seq_no = LOCAL_SEQ;
         s.remote_seq_no = REMOTE_SEQ + 1;
         s.remote_last_seq = LOCAL_SEQ;
+        s.remote_max_seq = LOCAL_SEQ;
         s.remote_win_len = 256;
         s
     }
@@ -3301,6 +3333,7 @@ mod test {
         s.tuple = Some(TUPLE);
         s.local_seq_no = LOCAL_SEQ;
         s.remote_last_seq = LOCAL_SEQ;
+        s.remote_max_seq = LOCAL_SEQ;
         s
     }
 
@@ -3313,6 +3346,7 @@ mod test {
         s.state = State::Established;
         s.local_seq_no = LOCAL_SEQ + 1;
         s.remote_last_seq = LOCAL_SEQ + 1;
+        s.remote_max_seq = LOCAL_SEQ + 1;
         s.remote_last_ack = Some(REMOTE_SEQ + 1);
         s.remote_last_win = s.scaled_window();
         s
@@ -3333,6 +3367,7 @@ mod test {
         s.state = State::FinWait2;
         s.local_seq_no = LOCAL_SEQ + 1 + 1;
         s.remote_last_seq = LOCAL_SEQ + 1 + 1;
+        s.remote_max_seq = LOCAL_SEQ + 1 + 1;
         s
     }
 
@@ -3340,6 +3375,7 @@ mod test {
         let mut s = socket_fin_wait_1();
         s.state = State::Closing;
         s.remote_last_seq = LOCAL_SEQ + 1 + 1;
+        s.remote_max_seq = LOCAL_SEQ + 1 + 1;
         s.remote_seq_no = REMOTE_SEQ + 1 + 1;
         s.timer = Timer::Retransmit {
             expires_at: Instant::from_millis_const(1000),
@@ -5078,6 +5114,7 @@ mod test {
         let local_seq_start = TcpSeqNumber(i32::MAX - 1);
         s.local_seq_no = local_seq_start + 1;
         s.remote_last_seq = local_seq_start + 1;
+        s.remote_max_seq = local_seq_start + 1;
         s.send_slice(b"abc").unwrap();
         recv!(s, time 1000, Ok(TcpRepr {
             seq_number: local_seq_start + 1,
@@ -6064,6 +6101,7 @@ mod test {
         let _ = s.tx_buffer.enqueue_slice(b"x");
         // Mark it as already sent (remote_last_seq is past the data byte and the FIN).
         s.remote_last_seq = LOCAL_SEQ + 1 + 1 + 1; // data(1) + FIN(1)
+        s.remote_max_seq = LOCAL_SEQ + 1 + 1 + 1;
 
         // Remote ACKs just the data byte, not the FIN (partial ACK).
         // ack_number = local_seq_no + 1  =>  ack_len = 1, ack_of_fin = false.
```

</details>

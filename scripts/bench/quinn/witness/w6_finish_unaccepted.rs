    // W6 (no-panic; lead from Q2's send-side accounting): the peer opens bidirectional stream 0 with one STREAM frame.
    // The application does not accept it, but, knowing its id, finishes its send half through `SendStream`
    // (quinn-proto's `Connection::send_stream(id)` takes any id). Once the FIN is acknowledged the send half is freed and
    // `send_streams` is decremented, although it was never incremented for this stream (it is on `open` and `accept`).
    #[test]
    fn w6_finish_unaccepted() {
        let mut server = make(Side::Server);
        let (mut pending, state) = (Retransmits::default(), ConnState::Established);
        let id = StreamId::new(Side::Client, Dir::Bi, 0);
        let _ = server
            .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[1; 4]) }, 4)
            .unwrap();
        println!("W6 before: send_streams = {}", server.send_streams);
        let r = SendStream { id, state: &mut server, pending: &mut pending, conn_state: &state }.finish();
        println!("W6 finish on the unaccepted stream: {:?}", r);
        let mut buf = Vec::new();
        let metas = server.write_stream_frames(&mut buf, 1000, true);
        println!("W6 STREAM frames written: {}", metas.len());
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            for meta in metas {
                server.received_ack_of(meta);
            }
        }));
        match out {
            Err(_) => {
                println!("W6 ack of the FIN: panicked");
                panic!("no-panic: send_streams underflow");
            }
            Ok(()) => println!("W6 ack of the FIN: ok; send_streams = {}", server.send_streams),
        }
        assert_eq!(server.send_streams, 0, "send_streams wrapped");
    }

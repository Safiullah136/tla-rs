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

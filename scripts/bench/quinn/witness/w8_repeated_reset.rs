    // W8 (P2/P3, availability; finding Q8): a retransmitted RESET_STREAM is checked for connection credit again,
    // although the first one already counted its bytes. Stream 0: RESET_STREAM at final size 1000, nothing received;
    // the 1000 bytes count against the connection and come back as credit at once. The receiver then sends MAX_DATA
    // (what `write_control_frames` does whenever a MAX_DATA is pending), so the peer may use them. The peer fills the
    // advertised limit on stream 1, legally. Its RESET_STREAM for stream 0 is retransmitted (our acknowledgement was
    // lost); the check counts 1000 new bytes and closes the connection with FLOW_CONTROL_ERROR.
    // Expected on the pin and on 0.11.19: the retransmission returns FLOW_CONTROL_ERROR; the assertion fails.
    #[test]
    fn w8_repeated_reset() {
        let mut client = make(Side::Client);
        let s0 = StreamId::new(Side::Server, Dir::Uni, 0);
        let s1 = StreamId::new(Side::Server, Dir::Uni, 1);
        let reset = || frame::ResetStream { id: s0, error_code: 0u32.into(), final_offset: 1000u32.into() };
        client.received_reset(reset()).unwrap();
        let mut pending = Retransmits::default();
        pending.max_data = true;
        let mut buf = Vec::new();
        client.write_control_frames(&mut buf, &mut pending, &mut ThinRetransmits::default(), &mut FrameStats::default(), 1200);
        let advertised = u64::from(client.sent_max_data);
        let n = advertised - client.data_recvd;
        client
            .received(frame::Stream { id: s1, offset: 0, fin: false, data: Bytes::from(vec![0u8; n as usize]) }, n as usize)
            .unwrap();
        println!("W8 peer used {} of the MAX_DATA advertised ({}), within it", client.data_recvd, advertised);
        let again = client.received_reset(reset());
        println!("W8 retransmitted RESET_STREAM on stream 0: {:?}", again.as_ref().map(|_| ()).map_err(|e| e.code));
        assert!(again.is_ok(), "a retransmitted RESET_STREAM closed the connection");
    }

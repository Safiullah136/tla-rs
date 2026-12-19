    // W7 (P1, P2; finding Q7): the receiver checks the peer against its internal limits, not the ones it advertised.
    // (a) MAX_DATA: a RESET_STREAM at final size 1000 on stream 0 returns its 1000 bytes as credit at once, raising
    //     `local_max_data`; no MAX_DATA has announced that yet. The peer then sends advertised + 1 - 1000 bytes on
    //     stream 1, one byte past the MAX_DATA it was given. RFC 9000 §4.1 requires FLOW_CONTROL_ERROR; quinn accepts.
    // (b) MAX_STREAMS: the peer opens unidirectional stream 0; the application stops it and the peer resets it, which
    //     frees it and raises `max_remote` to 129; no MAX_STREAMS has announced that yet. The peer then opens stream
    //     128, the 129th, above the 128 it was given. RFC 9000 §4.6 requires STREAM_LIMIT_ERROR; quinn accepts.
    // Expected on the pin and on 0.11.19: both frames accepted (Ok); the assertions fail.
    #[test]
    fn w7_internal_limits() {
        // (a)
        let mut client = make(Side::Client);
        let advertised = u64::from(client.sent_max_data);
        let s0 = StreamId::new(Side::Server, Dir::Uni, 0);
        let s1 = StreamId::new(Side::Server, Dir::Uni, 1);
        client
            .received_reset(frame::ResetStream { id: s0, error_code: 0u32.into(), final_offset: 1000u32.into() })
            .unwrap();
        let n = advertised + 1 - 1000;
        let r = client.received(frame::Stream { id: s1, offset: 0, fin: false, data: Bytes::from(vec![0u8; n as usize]) }, n as usize);
        println!("W7a peer total {} bytes vs MAX_DATA advertised {} (internal limit {}): {:?}",
            client.data_recvd, u64::from(client.sent_max_data), client.local_max_data, r.as_ref().map(|_| ()).map_err(|e| e.code));
        let a_rejected = r.is_err();
        // (b)
        let mut client = make(Side::Client);
        let limit = client.sent_max_remote[Dir::Uni as usize];
        let s0 = StreamId::new(Side::Server, Dir::Uni, 0);
        client.received(frame::Stream { id: s0, offset: 0, fin: false, data: Bytes::from_static(&[0; 8]) }, 8).unwrap();
        let mut pending = Retransmits::default();
        RecvStream { id: s0, state: &mut client, pending: &mut pending }.stop(0u32.into()).unwrap();
        client
            .received_reset(frame::ResetStream { id: s0, error_code: 0u32.into(), final_offset: 8u32.into() })
            .unwrap();
        let above = StreamId::new(Side::Server, Dir::Uni, limit);
        let r = client.received(frame::Stream { id: above, offset: 0, fin: false, data: Bytes::from_static(&[0; 8]) }, 8);
        println!("W7b stream index {} vs MAX_STREAMS advertised {} (internal limit {}): {:?}",
            limit, client.sent_max_remote[Dir::Uni as usize], client.max_remote[Dir::Uni as usize],
            r.as_ref().map(|_| ()).map_err(|e| e.code));
        let b_rejected = r.is_err();
        assert!(a_rejected, "P2: data past the advertised MAX_DATA accepted");
        assert!(b_rejected, "P1: a stream above the advertised MAX_STREAMS accepted");
    }

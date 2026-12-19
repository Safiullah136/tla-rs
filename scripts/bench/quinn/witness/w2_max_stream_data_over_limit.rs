    // W2 (P1, stream limit; GHSA-53rm-773f-4q8c): one MAX_STREAM_DATA frame naming a client bidi stream far above the
    // advertised limit (128). RFC 9000 §4.6 makes it a STREAM_LIMIT_ERROR. Upstream's test (3eb7465d / 73114d82) uses
    // index 2^40; the witness reports how many streams the peer counts as opened afterwards.
    #[test]
    fn w2_max_stream_data_over_limit() {
        let mut server = make(Side::Server);
        let id = StreamId::new(Side::Client, Dir::Bi, 1 << 40);
        let result = server.received_max_stream_data(id, 1);
        println!("W2 result {:?}; peer-opened bidi streams (next_remote) = {}, advertised limit (max_remote) = {}",
            result.as_ref().map_err(|e| e.code), server.next_remote[Dir::Bi as usize], server.max_remote[Dir::Bi as usize]);
        let state = ConnState::Established;
        let accepted = (0..3).filter_map(|_| Streams { state: &mut server, conn_state: &state }.accept(Dir::Bi)).count();
        println!("W2 the application can accept streams: {} of the first 3 tried", accepted);
        assert_eq!(result.map_err(|e| e.code), Err(TransportErrorCode::STREAM_LIMIT_ERROR), "P1: limit not enforced");
    }

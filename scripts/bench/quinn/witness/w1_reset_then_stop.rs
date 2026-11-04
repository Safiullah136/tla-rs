    // W1 (P3, credit returned once): the peer sends 32 bytes on a stream and resets it at final size 48; the
    // application, not having read, stops the stream. RESET_STREAM already credited the connection window up to the
    // final size (48); stop() credits the 32 unread bytes again. Upstream's regression test of 6c69f9f4 asserts 48 after
    // both; W1 also repeats it over N streams and compares the advertised window with what the peer actually used.
    #[test]
    fn w1_reset_then_stop() {
        let mut client = make(Side::Client);
        let initial_max = client.local_max_data;
        let window = client.receive_window;
        let n: u64 = 100;
        for i in 0..n {
            let id = StreamId::new(Side::Server, Dir::Uni, i);
            let _ = client
                .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[0; 32]) }, 32)
                .unwrap();
            let _ = client
                .received_reset(frame::ResetStream { id, error_code: 0u32.into(), final_offset: 48u32.into() })
                .unwrap();
            let after_reset = client.local_max_data - initial_max;
            let mut pending = Retransmits::default();
            RecvStream { id, state: &mut client, pending: &mut pending }.stop(0u32.into()).unwrap();
            if i == 0 {
                println!("W1 stream 0: credited {} after RESET_STREAM, {} after stop() (expected 48)",
                    after_reset, client.local_max_data - initial_max);
            }
        }
        // every byte the peer used is accounted (data_recvd = 48 per stream) and nothing is buffered, so the window
        // the peer may fill now should be exactly the configured receive window
        let open_window = client.local_max_data - client.data_recvd;
        println!("W1 {} streams: data_recvd {} (48 each), local_max_data - initial {}, open window {} vs configured {} (+{})",
            n, client.data_recvd, client.local_max_data - initial_max, open_window, window, open_window - window);
        assert_eq!(client.local_max_data - initial_max, 48 * n, "P3: credit returned twice");
    }

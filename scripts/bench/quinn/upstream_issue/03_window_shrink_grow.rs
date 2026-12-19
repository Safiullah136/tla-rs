    // Shrinking the receive window records a debt that read credits pay before they raise `local_max_data`; growing
    // the window adds the whole growth to `local_max_data` without paying the debt. Ten rounds of "shrink by half, grow
    // back", with nothing read, leave the window at 1 MiB and MAX_DATA at 6 MiB. Fails on main: the peer then sends
    // 6 MiB over several streams, and all of it is accepted and buffered unread.
    #[test]
    fn shrink_then_grow_receive_window() {
        let mut client = make(Side::Client);
        let window = client.receive_window;
        let d = window / 2;
        for _ in 0..10 {
            client.set_receive_window(VarInt::from_u64(window - d).unwrap());
            client.set_receive_window(VarInt::from_u64(window).unwrap());
        }
        let mut pending = Retransmits::default();
        pending.max_data = true;
        let mut buf = Vec::new();
        client.write_control_frames(&mut buf, &mut pending, &mut ThinRetransmits::default(), &mut FrameStats::default(), 1200);
        let advertised = u64::from(client.sent_max_data);
        println!(
            "observed: window {} after 10 rounds of -{} / +{}, nothing read: MAX_DATA advertised {}",
            client.receive_window, d, d, advertised
        );
        let mut left = advertised;
        let mut i = 0;
        while left > 0 {
            let n = left.min(client.stream_receive_window);
            let id = StreamId::new(Side::Server, Dir::Uni, i);
            let _ = client
                .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from(vec![0u8; n as usize]) }, n as usize)
                .unwrap();
            left -= n;
            i += 1;
        }
        println!("observed: peer sent {} bytes on {} streams, all accepted and unread", client.data_recvd, i);
        assert!(advertised <= window, "MAX_DATA passed the configured window with nothing read");
    }

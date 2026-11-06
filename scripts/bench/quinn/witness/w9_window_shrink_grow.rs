    // W9 (P3; finding Q9): shrinking the receive window records a debt that reads pay before they raise the credit;
    // growing it again adds the whole growth to the credit without paying the debt. Ten rounds of "shrink by half,
    // grow back" leave the window where it was but the credit 10 half-windows higher, with nothing read. The receiver
    // announces it (`Connection::set_receive_window` queues a MAX_DATA when the window grows), and the peer fills it
    // over several streams: the receiver buffers six times its configured window, unread.
    // Expected on the pin and on 0.11.19: MAX_DATA = 6 MiB for a 1 MiB window; all data accepted; the assertion fails.
    #[test]
    fn w9_window_shrink_grow() {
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
        println!("W9 window {} after 10 rounds of -{} / +{}, nothing read: MAX_DATA advertised {} (window + {})",
            client.receive_window, d, d, advertised, advertised - window);
        let mut left = advertised;
        let mut i = 0;
        while left > 0 {
            let n = left.min(client.stream_receive_window);
            let id = StreamId::new(Side::Server, Dir::Uni, i);
            client
                .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from(vec![0u8; n as usize]) }, n as usize)
                .unwrap();
            left -= n;
            i += 1;
        }
        println!("W9 peer sent {} bytes on {} streams, all accepted and unread (configured window {})",
            client.data_recvd, i, window);
        assert!(advertised <= window, "P3: MAX_DATA passed the largest window configured plus the bytes consumed (0)");
    }

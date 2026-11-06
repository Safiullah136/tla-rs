    // A STREAM frame with FIN that ends below data already received must be a FINAL_SIZE_ERROR (RFC 9000 §4.5).
    // The peer sends bytes 0..32 on a unidirectional stream, then a FIN ending at 16. Fails on main: the frame is
    // accepted, the final size (16) lies below the largest offset received (32), and reads never finish.
    #[test]
    fn fin_below_received_data() {
        let mut client = make(Side::Client);
        let id = StreamId::new(Side::Server, Dir::Uni, 0);
        let _ = client
            .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[1; 32]) }, 32)
            .unwrap();
        let r = client.received(frame::Stream { id, offset: 0, fin: true, data: Bytes::from_static(&[1; 16]) }, 16);
        println!("observed: FIN at 16 after 32 bytes: {:?}", r.as_ref().map(|_| ()).map_err(|e| e.code));
        if r.is_ok() {
            let rs = client.recv.get(&id).unwrap().as_ref().unwrap().as_open_recv().unwrap();
            println!("observed: final size known: {}, largest offset {}", !rs.final_offset_unknown(), rs.end);
            let mut pending = Retransmits::default();
            let mut recv = RecvStream { id, state: &mut client, pending: &mut pending };
            let mut chunks = recv.read(true).unwrap();
            let mut got = 0;
            let mut last = None;
            for _ in 0..4 {
                match chunks.next(usize::MAX) {
                    Ok(Some(c)) => got += c.bytes.len(),
                    other => {
                        last = Some(other.map(|o| o.map(|c| c.bytes.len())));
                        break;
                    }
                }
            }
            let _ = chunks.finalize();
            println!("observed: read {} bytes, then {:?} (Ok(None) would mean finished)", got, last);
        }
        assert!(r.is_err(), "a FIN below data already received was accepted");
    }

    // After such a FIN, a RESET_STREAM repeating the final size (16) passes `Recv::reset`, and `received_reset`
    // computes `final_offset - end` = 16 - 32. Fails on main: with overflow checks (a debug build) it panics; without
    // them (`--release`) `data_recvd` saturates at `u64::MAX`, the check `received + new_bytes > max_data` wraps, and
    // two more streams that each send their full stream window (1 MiB) are both accepted against a 1 MiB connection
    // window.
    #[test]
    fn reset_after_fin_below_received_data() {
        let mut client = make(Side::Client);
        let id = StreamId::new(Side::Server, Dir::Uni, 0);
        let _ = client
            .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[1; 32]) }, 32)
            .unwrap();
        let r = client.received(frame::Stream { id, offset: 0, fin: true, data: Bytes::from_static(&[1; 16]) }, 16);
        println!("observed: FIN at 16 after 32 bytes: {:?}", r.as_ref().map(|_| ()).map_err(|e| e.code));
        let reset = frame::ResetStream { id, error_code: 0u32.into(), final_offset: 16u32.into() };
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| client.received_reset(reset)));
        let Ok(res) = out else {
            println!("observed: RESET_STREAM(final 16): panicked");
            panic!("RESET_STREAM after a FIN below data already received panics");
        };
        println!(
            "observed: RESET_STREAM(final 16): {:?}; data_recvd = {}, local_max_data = {}",
            res.as_ref().map(|_| ()).map_err(|e| e.code),
            client.data_recvd,
            client.local_max_data
        );
        let mut results = Vec::new();
        for i in 1..3 {
            let id = StreamId::new(Side::Server, Dir::Uni, i);
            let off = 1024 * 1024 - 1;
            let r = client.received(frame::Stream { id, offset: off, fin: false, data: Bytes::from_static(&[1; 1]) }, 1);
            results.push(r.map(|_| ()).map_err(|e| e.code));
        }
        println!(
            "observed: then 1 MiB on each of two new streams (connection window 1 MiB): {:?}; data_recvd = {}",
            results, client.data_recvd
        );
        assert!(results[1].is_err(), "connection-level flow control accepted data past MAX_DATA");
    }

    // `credit_consumed_by` checks `received + new_bytes > max_data` with a plain `+`, while `data_recvd` and
    // `local_max_data` are both updated with `saturating_add`. With a receive window and a stream receive window of
    // `VarInt::MAX`, each RESET_STREAM with final size 2^62 - 1 on a fresh stream consumes and returns 2^62 - 1 of
    // connection credit. Fails on main with overflow checks: the fifth frame panics.
    #[test]
    fn received_data_counter_overflow() {
        let mut client =
            StreamsState::new(Side::Client, 128u32.into(), 128u32.into(), 1024 * 1024, VarInt::MAX, VarInt::MAX);
        let mut panicked = false;
        for i in 0..6 {
            let id = StreamId::new(Side::Server, Dir::Uni, i);
            let reset = frame::ResetStream { id, error_code: 0u32.into(), final_offset: VarInt::MAX };
            let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| client.received_reset(reset)));
            match out {
                Err(_) => {
                    println!("observed: RESET_STREAM {} (final 2^62-1): panicked", i);
                    panicked = true;
                    break;
                }
                Ok(r) => println!(
                    "observed: RESET_STREAM {} (final 2^62-1): {:?}; data_recvd = {}, local_max_data = {}",
                    i,
                    r.as_ref().map(|_| ()).map_err(|e| e.code),
                    client.data_recvd,
                    client.local_max_data
                ),
            }
        }
        assert!(!panicked, "the connection-level credit check overflowed");
    }

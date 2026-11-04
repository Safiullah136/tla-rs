    // W4 (no-panic + P3; lead Q4, second consequence): as W3, the peer sends bytes 0..32 on a unidirectional stream and
    // then a FIN ending at 16 (accepted: Q4). It then sends RESET_STREAM with final size 16, which agrees with the final
    // size the stream holds, so `Recv::reset` accepts it. `received_reset` then computes `final_offset - end` = 16 - 32.
    // With overflow checks (debug builds, tests) that panics; without them (release) the wrapped value saturates the
    // connection's received-bytes counter, and the connection-level check `received + new_bytes > max_data` then wraps
    // and accepts data past MAX_DATA. The witness reports both, then checks that a peer staying inside every
    // stream-level limit but exceeding the connection limit (1 MiB) is rejected.
    #[test]
    fn w4_fin_below_then_reset() {
        let mut client = make(Side::Client);
        let id = StreamId::new(Side::Server, Dir::Uni, 0);
        client
            .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[1; 32]) }, 32)
            .unwrap();
        let r = client.received(frame::Stream { id, offset: 0, fin: true, data: Bytes::from_static(&[1; 16]) }, 16);
        println!("W4 FIN at 16 after 32 bytes: {:?}", r.as_ref().map(|_| ()).map_err(|e| e.code));
        let reset = frame::ResetStream { id, error_code: 0u32.into(), final_offset: 16u32.into() };
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| client.received_reset(reset)));
        let Ok(res) = out else {
            println!("W4 RESET_STREAM(final 16): panicked");
            panic!("no-panic: RESET_STREAM after an accepted low FIN panics");
        };
        println!(
            "W4 RESET_STREAM(final 16): {:?}; data_recvd = {}, local_max_data = {}",
            res.as_ref().map(|_| ()).map_err(|e| e.code),
            client.data_recvd,
            client.local_max_data
        );
        // Two more streams, each sending exactly its stream-level window (1 MiB: one byte at offset 1 MiB - 1); the
        // second takes the connection past its 1 MiB limit.
        let mut results = Vec::new();
        for i in 1..3 {
            let id = StreamId::new(Side::Server, Dir::Uni, i);
            let off = 1024 * 1024 - 1;
            let r = client.received(frame::Stream { id, offset: off, fin: false, data: Bytes::from_static(&[1; 1]) }, 1);
            results.push(r.map(|_| ()).map_err(|e| e.code));
        }
        println!("W4 then 2 x 1 MiB on two new streams (connection limit 1 MiB): {:?}; data_recvd = {}", results, client.data_recvd);
        assert!(results[1].is_err(), "P3: connection-level flow control accepted data past MAX_DATA");
    }

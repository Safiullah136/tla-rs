    // W5 (no-panic; lead Q5): the connection's received-bytes counter (`data_recvd`) is added with `saturating_add`,
    // but `Recv::credit_consumed_by` checks `received + new_bytes > max_data` with a plain `+`. With a receive window
    // and a stream receive window of `VarInt::MAX` (both legal settings), each RESET_STREAM with final size 2^62 - 1 on
    // a fresh stream consumes 2^62 - 1 of connection credit and returns as much, so a few frames, without any stream
    // data, take the counter near `u64::MAX`; the next check overflows. The witness sends six such frames on six
    // unidirectional streams and reports each outcome.
    #[test]
    fn w5_received_counter_overflow() {
        let mut client = StreamsState::new(Side::Client, 128u32.into(), 128u32.into(), 1024 * 1024, VarInt::MAX, VarInt::MAX);
        let mut panicked = false;
        for i in 0..6 {
            let id = StreamId::new(Side::Server, Dir::Uni, i);
            let reset = frame::ResetStream { id, error_code: 0u32.into(), final_offset: VarInt::MAX };
            let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| client.received_reset(reset)));
            match out {
                Err(_) => {
                    println!("W5 RESET_STREAM {} (final 2^62-1): panicked", i);
                    panicked = true;
                    break;
                }
                Ok(r) => println!(
                    "W5 RESET_STREAM {} (final 2^62-1): {:?}; data_recvd = {}, local_max_data = {}",
                    i,
                    r.as_ref().map(|_| ()).map_err(|e| e.code),
                    client.data_recvd,
                    client.local_max_data
                ),
            }
        }
        assert!(!panicked, "no-panic: the received-bytes check overflowed");
    }

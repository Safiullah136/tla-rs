    // W3 (P5, final size; lead Q4): the peer sends bytes 0..32 on a unidirectional stream, then a STREAM frame with
    // FIN ending at 16. RFC 9000 §4.5: the final size cannot change and data at or beyond it SHOULD be a
    // FINAL_SIZE_ERROR. The witness reports whether the frame is accepted, the final size the stream then holds against
    // its largest offset, and what reads return once all 32 bytes are read.
    #[test]
    fn w3_fin_below_received() {
        let mut client = make(Side::Client);
        let id = StreamId::new(Side::Server, Dir::Uni, 0);
        let _ = client
            .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[1; 32]) }, 32)
            .unwrap();
        let r = client.received(frame::Stream { id, offset: 0, fin: true, data: Bytes::from_static(&[1; 16]) }, 16);
        println!("W3 FIN at 16 after 32 bytes: {:?}", r.as_ref().map(|_| ()).map_err(|e| e.code));
        if r.is_ok() {
            let rs = client.recv.get(&id).unwrap().as_ref().unwrap().as_open_recv().unwrap();
            println!("W3 final size known: {}, largest offset {}", !rs.final_offset_unknown(), rs.end);
            let mut pending = Retransmits::default();
            let mut recv = RecvStream { id, state: &mut client, pending: &mut pending };
            let mut chunks = recv.read(true).unwrap();
            let mut got = 0;
            let mut last = None;
            for _ in 0..4 {
                match chunks.next(usize::MAX) {
                    Ok(Some(c)) => got += c.bytes.len(),
                    other => { last = Some(other.map(|o| o.map(|c| c.bytes.len()))); break; }
                }
            }
            let _ = chunks.finalize();
            println!("W3 read {} bytes, then {:?} (Ok(None) would mean finished)", got, last);
        }
        assert!(r.is_err(), "P5: a FIN below data already received was accepted");
    }

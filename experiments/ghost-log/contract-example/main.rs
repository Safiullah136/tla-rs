include!("lib.rs");

fn main() {
    let server = examples::example();
    println!("recovered image: base={}, sum={}, tail_len={}",
        server.ram.base, server.ram.sum, server.ram.tail.len());
    for msg in &server.received {
        match msg {
            model::Msg::Ack(i) => println!("received: Ack({i})"),
            model::Msg::Reply { limit, ok } => println!("received: Reply({limit}, {ok})"),
        }
    }
    let unordered = concurrent::out_of_order_ack_witness();
    assert_eq!(unordered.image.tail, vec![10u64, 20u64]);
    assert!(unordered.received == vec![
        model::Msg::Ack(2), model::Msg::Reply { limit: 1, ok: false }, model::Msg::Ack(1),
    ]);
    let mut runs = 0;
    for size in [0usize, 1, 2, 7, 64] {
        let batch: Vec<u64> = (0..size).map(|i| (i as u64) * 10).collect();
        let witness = concurrent::open_handoff_witness(&batch);
        assert_eq!(witness.received.len(), 2 * size + 1);
        for rounds in [0usize, 1, 16, 128] {
            for _ in 0..4 {
                let out = concurrent::run(batch.clone(), rounds).expect("thread join failed");
                assert_eq!(out.image.base, 0);
                assert_eq!(out.image.tail, batch);
                assert_eq!(out.received.len(), size + 2 * rounds);
                for index in 1..=size {
                    assert!(out.received.contains(&model::Msg::Ack(index)));
                }
                // A query observes either the state before the whole batch or
                // the state after it, never an intermediate batch prefix.
                for msg in &out.received {
                    if let model::Msg::Reply { limit, ok } = msg {
                        assert!(*ok || *limit < size);
                        if *limit >= size { assert!(*ok); }
                    }
                }
                runs += 1;
            }
        }
    }
    for count in [0usize, 1, 4, 11] {
        let batches: Vec<Vec<u64>> = (0..count)
            .map(|n| (0..n).map(|i| (n * 100 + i) as u64).collect()).collect();
        let expected: Vec<u64> = batches.iter().flatten().copied().collect();
        let out = concurrent::batch_sequence(&batches);
        assert_eq!(out.image.tail, expected);
        assert_eq!(out.received.len(), expected.len() + count);
    }
    println!("concurrent: {runs} runs passed, batch sizes 0/1/2/7/64, up to 256 queries/run");
    println!("successive batches: 0/1/4/11 batches passed on the same service");
    println!("unordered Acks and deferred Close passed");
    println!("open handoff: queries between batch persistence and individual Acks passed");
}

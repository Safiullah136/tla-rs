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
    let mut sequential_runs = 0;
    for sizes in [vec![0usize], vec![1, 0, 7, 2], vec![64, 3, 0]] {
        let mut server = implementation::Server::new();
        let mut expected = Vec::new();
        for size in sizes {
            let start = expected.len();
            let batch: Vec<u64> = (0..size).map(|i| (i % 3) as u64 + 1).collect();
            expected.extend_from_slice(&batch);
            let limit = expected.len().saturating_sub(1);
            let sent_before = server.sent.len();
            examples::batch_scenario(&mut server, &batch, limit);
            assert_eq!(server.ram.base + server.ram.tail.len(), expected.len());
            assert_eq!(server.sent.len(), sent_before + size + 1);
            assert!(server.sent[sent_before] == model::Msg::Reply {
                limit, ok: limit >= expected.len(),
            });
            for i in 0..size {
                assert!(server.sent[sent_before + i + 1] == model::Msg::Ack(start + i + 1));
            }
            for slot in sent_before..server.sent.len() {
                let msg = server.deliver(slot);
                assert!(msg == server.sent[slot]);
            }
            // The next arbitrary-size batch starts from a recovered snapshot,
            // exercising nonempty history, compressed layout, and repeated values.
            server.compact();
            server.install();
            server.crash();
            server.load();
            server.restore();
            assert_eq!(server.ram.base, expected.len());
            assert_eq!(server.ram.sum, expected.iter().sum::<u64>());
            assert!(server.ram.tail.is_empty());
            assert!(server.received == server.sent);
            sequential_runs += 1;
        }
    }
    println!("sequential: {sequential_runs} arbitrary-size batches passed, including empty batches and recovery between batches");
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

    let mut multi_runs = 0;
    for (left_size,right_size) in [(0,0),(0,3),(4,0),(1,1),(2,7),(16,17),(64,64)] {
        for rounds in [0,16,128] {
            for _ in 0..4 {
                let a: Vec<u64> = (0..left_size).map(|i| i as u64+100).collect();
                let b: Vec<u64> = (0..right_size).map(|i| i as u64+200).collect();
                let ab: Vec<_> = a.iter().chain(&b).copied().collect();
                let ba: Vec<_> = b.iter().chain(&a).copied().collect();
                let out = multiwriter::run(a,b,rounds).expect("multiwriter join failed");
                assert!(out.image.tail == ab || out.image.tail == ba);
                assert_eq!(out.received.len(),left_size+right_size+rounds);
                for index in 1..=left_size+right_size {
                    assert_eq!(out.received.iter().filter(|m| **m == model::Msg::Ack(index)).count(),1);
                }
                multi_runs += 1;
            }
        }
    }
    let same = multiwriter::run(vec![7,7],vec![7,7],16).expect("equal batches join failed");
    assert_eq!(same.image.tail,vec![7,7,7,7]);
    for _ in 0..64 {
        let (out,a,b) = multiwriter::contended_ack().expect("Ack race join failed");
        assert!(a ^ b);
        assert_eq!(out.image.tail,vec![10]);
        assert!(out.received == vec![model::Msg::Ack(1)]);
    }
    println!("multiwriter: {multi_runs} interleaving runs passed; empty, unequal, and equal batches");
    println!("contended Ack: 64 runs passed, exactly one sender and one skipped duplicate");

    let _empty_table = table::Table::new(&Vec::new());
    let mut table_runs = 0;
    for size in [1usize, 2, 7, 64] {
        let values: Vec<u64> = (0..size).map(|k| k as u64 + 10).collect();
        for _ in 0..32 {
            let out = table_examples::run(&values, 0, 111, 0, 222).expect("row writers failed");
            assert!((out.first == values[0] && out.second == 111)
                || (out.second == values[0] && out.first == 222));
            table_runs += 1;
            if size > 1 {
                let out = table_examples::run(&values, 0, 111, size - 1, 222)
                    .expect("independent row writers failed");
                assert_eq!((out.first, out.second), (values[0], values[size - 1]));
                table_runs += 1;
            }
        }
        if size > 1 {
            let table = table::Table::new(&values);
            let first = table_examples::overlapping(&table, 0, 111, size - 1, 222);
            assert_eq!((first.first, first.second), (values[0], values[size - 1]));
            let next = table_examples::overlapping(&table, 0, 333, size - 1, 444);
            assert_eq!((next.first, next.second), (111, 222));
        }
    }
    println!("fine-grained table: {table_runs} threaded runs; overlapping row windows and repeated histories passed");
}

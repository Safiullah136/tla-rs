// Appended to kbucket.rs in the generated full pinned crate. No algorithm copy.
pub(crate) fn refinement_routing_witness() {
    let local = KeyBytes::new(b"routing-geometry-fixture".as_slice());
    let one = local.for_distance(Distance(U256::from(1)));
    let mut table = KBucketsTable::<KeyBytes, u64>::new(local, KBucketConfig::default());
    match table.entry(&one).unwrap() {
        Entry::Absent(e) => assert!(matches!(e.insert(1, NodeStatus::Disconnected), InsertResult::Inserted)),
        _ => panic!("fresh synthetic identity must be absent"),
    }
    let output: Vec<_> = table.closest_keys(&one).collect();
    let indices: Vec<_> = ClosestBucketsIter::new(Distance(U256::from(1))).map(|i| i.get()).collect();
    println!("routing-distance-one count={} bucket0_visits={} indices={:?}", output.len(), indices.iter().filter(|i| **i == 0).count(), indices);
    assert_eq!(output.iter().filter(|key| **key == one).count(), if crate::REFINEMENT_CORRECTED { 1 } else { 2 });
    assert_eq!(indices.len(), if crate::REFINEMENT_CORRECTED { 256 } else { 257 });
    for bit in 0..256 {
        let distance = Distance(U256::from(1) << bit);
        assert_eq!(BucketIndex::new(&distance).unwrap().get(), bit);
        let (lo, hi) = BucketIndex(bit).range();
        assert_eq!(lo, distance);
        assert!(lo <= hi);
        if bit != 255 { assert_eq!(hi.0 + 1, U256::from(1) << (bit + 1)); }
    }
    bucket::refinement_bucket_witness();
}

pub(crate) fn refinement_routing_trace(line: &str) -> String {
    bucket::refinement_bucket_trace(line)
}

pub(crate) fn refinement_geometry_trace(line: &str) -> String {
    // 64-hex target distance; zero or more 64-hex resident distances.
    fn distance(text: &str) -> Distance {
        assert_eq!(text.len(), 64);
        let mut bytes = [0u8; 32];
        for (i, byte) in bytes.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap();
        }
        Distance(U256::from_big_endian(&bytes))
    }
    let mut parts = line.split_whitespace();
    let target_distance = distance(parts.next().unwrap());
    let local = KeyBytes::new(b"routing-full-distance".as_slice());
    let target = local.for_distance(target_distance);
    let mut config = KBucketConfig::default();
    config.bucket_size = 1024;
    let mut table = KBucketsTable::<KeyBytes, ()>::new(local, config);
    for text in parts {
        let key = local.for_distance(distance(text));
        match table.entry(&key) {
            Some(Entry::Absent(e)) => assert!(matches!(e.insert((), NodeStatus::Disconnected), InsertResult::Inserted)),
            Some(Entry::Present(_, _)) | None => {},
            _ => unreachable!("capacity sufficient for geometry fixtures"),
        }
    }
    let order = ClosestBucketsIter::new(target_distance).map(|i| i.get().to_string()).collect::<Vec<_>>().join(",");
    let population = table.count_nodes_between(&target);
    let peers = table.closest_keys(&target).map(|key| format!("{:064x}", local.distance(&key).0)).collect::<Vec<_>>().join(",");
    format!("order={order};peers={peers};population={population}")
}

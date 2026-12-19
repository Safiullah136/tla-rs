// Appended to kbucket/bucket.rs. Only clock/representation access is added;
// insert/update/remove/apply_pending are the real pinned or corrected methods.
fn refinement_key(id: u64) -> KeyBytes {
    KeyBytes::new(b"routing-bucket-fixture".as_slice()).for_distance(super::Distance(super::U256::from(id)))
}
fn refinement_snapshot(bucket: &KBucket<KeyBytes, u64>) -> String {
    let nodes: Vec<_> = bucket.iter().map(|(n, s)| (n.value, s == NodeStatus::Connected)).collect();
    let pending = bucket.pending.as_ref().map(|p| (p.node.value, p.status == NodeStatus::Connected));
    format!("nodes={nodes:?};split={:?};pending={pending:?}", bucket.first_connected_pos)
}
pub(super) fn refinement_bucket_trace(line: &str) -> String {
    // b timeout ; i:id:C|D ; u:id:C|D ; r:id ; p:C|D ; x ; t:now ; a
    // t changes only host time. a is the sole lazy access, applying pending.
    let mut chunks = line.split(';');
    let config: Vec<u64> = chunks.next().unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
    let mut cfg = KBucketConfig::default();
    cfg.bucket_size = usize::try_from(config[0]).unwrap();
    assert!(cfg.bucket_size > 0);
    cfg.pending_timeout = Duration::from_secs(config[1]);
    let mut bucket = KBucket::new(cfg);
    let mut now = 0u64;
    let mut due = None;
    let mut output = Vec::new();
    for chunk in chunks {
        let args: Vec<_> = chunk.trim().split(':').collect();
        let mut event = String::from("none");
        match args[0] {
            "i" => {
                let id = args[1].parse::<u64>().unwrap();
                let key = refinement_key(id);
                let status = if args[2] == "C" { NodeStatus::Connected } else { NodeStatus::Disconnected };
                assert!(bucket.position(&key).is_none() && bucket.as_pending(&key).is_none(), "AbsentEntry discipline");
                match bucket.insert(Node { key, value: id }, status) {
                    InsertResult::Inserted => event = "inserted".into(),
                    InsertResult::Full => event = "full".into(),
                    InsertResult::Pending { disconnected } => {
                        due = Some(now.checked_add(config[1]).unwrap());
                        event = format!("pending:{}", bucket.nodes.iter().find(|n| n.key == disconnected).unwrap().value);
                    }
                }
            }
            "u" => {
                let id = args[1].parse::<u64>().unwrap();
                let status = if args[2] == "C" { NodeStatus::Connected } else { NodeStatus::Disconnected };
                bucket.update(&refinement_key(id), status);
            }
            "r" => { let id = args[1].parse::<u64>().unwrap(); bucket.remove(&refinement_key(id)); }
            "p" => bucket.update_pending(if args[1] == "C" { NodeStatus::Connected } else { NodeStatus::Disconnected }),
            "x" => { bucket.remove_pending(); }
            "t" => { let next = args[1].parse().unwrap(); assert!(next >= now); now = next; }
            "a" => {
                if let Some(p) = &mut bucket.pending {
                    // Deterministically embed the discrete host clock in Instant.
                    p.replace = if now >= due.unwrap() { Instant::now() } else { Instant::now() + Duration::from_secs(86400) };
                }
                if let Some(applied) = bucket.apply_pending() {
                    event = format!("applied:{}:{:?}", applied.inserted.value, applied.evicted.map(|n| n.value));
                }
            }
            other => panic!("unknown routing action {other}"),
        }
        if bucket.pending.is_none() { due = None; }
        output.push(format!("{event};{};deadline={due:?}", refinement_snapshot(&bucket)));
    }
    output.join("\n")
}
pub(super) fn refinement_bucket_witness() {
    for line in [
        "1 5;i:1:D;i:2:C;t:5;a",
        "1 5;i:1:D;i:2:C;t:4;u:1:C;t:5;a",
        "1 5;i:1:D;i:2:C;t:5;a;u:1:C",
        "2 5;i:1:D;i:2:C;i:3:C;r:1;t:4;a;t:5;a",
        "3 5;i:1:D;i:2:D;i:3:C;i:4:C;r:1;i:5:D;t:5;a",
        "3 0;i:1:D;i:2:D;i:3:C;i:4:C;p:D;a",
        "1 0;i:1:C;i:2:C;a",
    ] {
        println!("routing-interleaving {line}\n{}", refinement_bucket_trace(line));
    }
}

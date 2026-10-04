// Include as a normal Rust module in verify.rs; this adapter drives verified
// Bucket methods and encodes stable fixture identities, not an algorithm copy.
use crate::libp2p_kad::model::Distance;
use crate::libp2p_kad::routing::{Bucket, Outcome};
fn key(id: u64) -> Distance { Distance { words: [0, 0, 0, id] } }
pub fn run(line: &str) -> String {
    let mut chunks = line.split(';');
    let cfg: Vec<u64> = chunks.next().unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
    let mut bucket = Bucket::new(usize::try_from(cfg[0]).unwrap(), cfg[1]);
    let mut now = 0;
    let mut output = Vec::new();
    for chunk in chunks {
        let args: Vec<_> = chunk.trim().split(':').collect();
        let result = match args[0] {
            "i" => bucket.insert(key(args[1].parse().unwrap()), args[2] == "C", now),
            "u" => {
                if let Some(i) = bucket.find(key(args[1].parse().unwrap())) { bucket.update(i, args[2] == "C"); }
                Outcome::Unchanged
            }
            "r" => {
                if let Some(i) = bucket.find(key(args[1].parse().unwrap())) { bucket.remove(i); }
                Outcome::Unchanged
            }
            "p" => { bucket.update_pending(args[1] == "C"); Outcome::Unchanged }
            "x" => { bucket.remove_pending(); Outcome::Unchanged }
            "t" => { let next = args[1].parse().unwrap(); assert!(next >= now); now = next; Outcome::Unchanged }
            "a" => bucket.access(now),
            other => panic!("unknown routing action {other}"),
        };
        let event = match result {
            Outcome::Unchanged => "none".into(),
            Outcome::Inserted => "inserted".into(),
            Outcome::Full => "full".into(),
            Outcome::Pending(k) => format!("pending:{}", k.words[3]),
            Outcome::Applied(k, old) => format!("applied:{}:{:?}", k.words[3], old.map(|k| k.words[3])),
        };
        let nodes: Vec<_> = bucket.keys.iter().enumerate().map(|(i, k)| (k.words[3], i >= bucket.split)).collect();
        let split = if bucket.split == bucket.keys.len() { None } else { Some(bucket.split) };
        let pending = bucket.pending.map(|p| (p.key.words[3], p.connected));
        let deadline = bucket.pending.map(|p| p.deadline);
        output.push(format!("{event};nodes={nodes:?};split={split:?};pending={pending:?};deadline={deadline:?}"));
    }
    output.join("\n")
}

pub fn geometry(line: &str) -> String {
    use crate::libp2p_kad::routing::geometry::{bucket_index, bucket_schedule};
    use crate::libp2p_kad::routing::nearest::{Nearest, Poll};
    use crate::libp2p_kad::routing::population::count_nodes_between;
    fn distance(text: &str) -> Distance {
        assert_eq!(text.len(), 64);
        let mut words = [0u64; 4];
        for (i, word) in words.iter_mut().enumerate() {
            *word = u64::from_str_radix(&text[16 * i..16 * i + 16], 16).unwrap();
        }
        Distance { words }
    }
    let mut parts = line.split_whitespace();
    let target = distance(parts.next().unwrap());
    let local = Distance { words: [0; 4] };
    let mut buckets: Vec<_> = (0..256).map(|_| Bucket::new(1024, 60)).collect();
    for text in parts {
        let key = distance(text);
        if let Some(i) = bucket_index(&key) {
            if buckets[i].find(key).is_none() { buckets[i].insert(key, false, 0); }
        }
    }
    let order = bucket_schedule(&target).iter().map(ToString::to_string).collect::<Vec<_>>().join(",");
    let population = count_nodes_between(&buckets, &local, &target);
    let mut iterator = Nearest::new(local, target);
    let mut peers = Vec::new();
    loop {
        match iterator.poll() {
            Poll::Peer(key) => peers.push(key.words.iter().map(|word| format!("{word:016x}")).collect::<String>()),
            Poll::Load(i) => { iterator.load(&mut buckets[i], 0); }
            Poll::Done => break,
        }
    }
    format!("order={order};peers={};population={population}", peers.join(","))
}

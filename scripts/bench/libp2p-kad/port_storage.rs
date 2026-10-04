//! Compiled-port smoke: real Lookup callbacks, Store serving through the verified
//! TTL codec, publisher emission, and content-convergent successful Store puts.
use crate::libp2p_kad::{
    closest::{Lookup, Poll},
    model::Distance,
    records::{Publication, Quorum, jobs::Job, memory::{Record, Store}, time},
};

fn fixture() -> Vec<Distance> {
    std::env::var("KAD_DISTANCES").expect("real upstream hash/XOR fixture required")
        .split(';').map(|key| Distance {
            words: key.split(',').map(|n| n.parse::<u64>().unwrap())
                .collect::<Vec<_>>().try_into().unwrap(),
        }).collect()
}

fn same_content(a: &Record, b: &Record) -> bool {
    a.key == b.key && a.value == b.value && a.publisher == b.publisher
}

pub fn run() {
    let ids = fixture();
    assert!(ids.len() >= 4);
    let key = ids[0];
    let unrelated = ids[1];
    assert_ne!(key, unrelated);
    let mut world = vec![ids[1], ids[2], ids[3]];
    world.sort_by_key(|peer| peer.words);
    world.dedup();
    assert_eq!(world.len(), 3);
    let mut stores: Vec<Store> = world.iter().map(|peer| Store::new(*peer, 4, 8, 0, 0)).collect();
    for (index, store) in stores.iter_mut().enumerate() {
        store.put(Record { key: unrelated, value: vec![40 + index as u8], publisher: None, expires: None }).unwrap();
    }
    // A live finite source deadline is 1.5 seconds after sending. The codec
    // rounds to two seconds and rebases on the receiver after 250ms transit.
    let sent = 10 * time::SECOND;
    let received = sent + time::SECOND / 4;
    let source_expiry = sent + 3 * time::SECOND / 2;
    let selected = Record { key, value: vec![9], publisher: Some(world[0]), expires: Some(source_expiry) };
    stores[0].put(selected.copy()).unwrap();
    stores[1].put(Record { key, value: vec![1], publisher: Some(world[1]), expires: Some(source_expiry) }).unwrap();
    // The third replica is missing the requested record, not the unrelated key.
    assert!(time::local_get(&mut stores[2], key, sent).is_none());

    let mut lookup = Lookup::with_config(vec![world[2]], 3, 1);
    let mut publication = Publication::new(Quorum::One, 3, 3);
    let mut stream = Vec::new();
    let mut contacts = 0;
    loop {
        match lookup.next(sent, time::SECOND) {
            Poll::Contact(index) => {
                contacts += 1;
                assert!(contacts <= world.len());
                let peer = lookup.keys[index];
                let at = world.iter().position(|candidate| *candidate == peer).unwrap();
                match time::local_get(&mut stores[at], key, sent) {
                    Some(mut record) => {
                        assert_eq!(record.key, key);
                        assert!(!time::is_expired(record.expires, sent));
                        assert_eq!(record.expires, Some(source_expiry));
                        let ttl = time::encode_ttl(record.expires, sent);
                        assert_eq!(ttl, 2);
                        record.expires = time::decode_ttl(ttl, received);
                        assert_eq!(record.expires, Some(received + 2 * time::SECOND));
                        assert_ne!(record.expires, Some(source_expiry));
                        assert!(!time::is_expired(record.expires, received));
                        stream.push((peer, record));
                    },
                    None => publication.missing_record(peer),
                }
                assert!(lookup.on_success(peer, &world));
            },
            Poll::Finished => break,
            Poll::Waiting | Poll::AtCapacity => panic!("all honest responses are delivered synchronously"),
        }
    }
    let destinations = lookup.results();
    assert_eq!(destinations, world);
    assert_eq!(stream.len(), 2);
    assert_ne!(stream[0].1.value, stream[1].1.value);
    assert_eq!(publication.cache, vec![world[2]]);
    // Query success streamed conflicting values without choosing or counting a
    // value quorum. This arbitrary acceptance/selection policy is application code.
    let winner = stream.iter().find(|(_, record)| same_content(record, &selected)).unwrap().1.copy();
    assert_ne!(winner.expires, selected.expires);

    // Publisher maintenance supplies a current candidate, not a write guarantee.
    let mut job = Job::new(sent, time::SECOND);
    job.start(&stores[0], false, true, sent, Some(sent + 20 * time::SECOND));
    let mut publication_candidate = None;
    while !job.records.is_empty() {
        if let Some(record) = job.take_record(&mut stores[0], sent) {
            if record.key == key { publication_candidate = Some(record); }
        }
    }
    let publication_candidate = publication_candidate.unwrap();
    assert!(same_content(&publication_candidate, &winner));
    assert_eq!(publication_candidate.expires, selected.expires);
    assert_ne!(publication_candidate.expires, winner.expires);

    // The application sends fixed content, not a fixed absolute expiry. Each
    // destination decodes the wire TTL and applies its own local expiry clamp.
    // Only successful Store puts, not ACK accounting, establish these replicas.
    let repair_sent = sent + time::SECOND / 2;
    let repair_ttl = time::encode_ttl(winner.expires, repair_sent);
    assert_eq!(repair_ttl, 2);
    let interval_end = sent + 2 * time::SECOND;
    let mut deadlines = Vec::new();
    for peer in &destinations {
        let at = world.iter().position(|candidate| candidate == peer).unwrap();
        let repair_received = repair_sent + (at as u64 + 1) * time::SECOND / 4;
        let mut admitted = winner.copy();
        let decoded = time::decode_ttl(repair_ttl, repair_received);
        admitted.expires = time::clamp(decoded, Some(repair_received + 7 * time::SECOND / 4));
        let deadline = admitted.expires.unwrap();
        assert!(deadline > interval_end);
        assert!(deadline < decoded.unwrap());
        assert!(same_content(&admitted, &winner));
        assert_ne!(admitted.expires, winner.expires);
        deadlines.push(deadline);
        stores[at].put(admitted).unwrap();
    }
    assert!(deadlines.windows(2).all(|pair| pair[0] < pair[1]));
    for (index, store) in stores.iter_mut().enumerate() {
        let final_record = time::local_get(store, key, interval_end).unwrap();
        assert!(same_content(&final_record, &winner));
        assert_eq!(final_record.expires, Some(deadlines[index]));
        let other = time::local_get(store, unrelated, interval_end).unwrap();
        assert_eq!(other.value, vec![40 + index as u8]);
        assert_eq!(other.publisher, None);
        assert_eq!(other.expires, None);
        // Each receiver has its own finite boundary. Converged content is not
        // an agreement on expiry, a renewed hard deadline, or durable storage.
        let last_live = time::local_get(store, key, deadlines[index] - 1).unwrap();
        assert!(same_content(&last_live, &winner));
        assert_eq!(last_live.expires, Some(deadlines[index]));
        assert!(time::local_get(store, key, deadlines[index]).is_none());
        assert!(store.find_record(key).is_none());
        assert_eq!(time::local_get(store, unrelated, deadlines[index]).unwrap().value, other.value);
    }
    println!("storage composition port: exact lookup, finite-TTL rebased candidate stream, publisher source binding, accepted content repair with distinct deadlines, unrelated-key frame, and individual expiry boundaries passed");
}

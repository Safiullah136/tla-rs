//! Runs the executable (erased-proof) record/provider port, using real upstream
//! SHA256/XOR fixture words supplied by the full-crate integration adapter.
use crate::libp2p_kad::{closest::Poll, fixed::Fixed, model::Distance, records::{Publication, Quorum,
    memory::{Store, Record, Provider, ProviderAdmission, Error},
    time::{self, InboundOutcome}, jobs::Job}};

fn fixture() -> Vec<Distance> {
    std::env::var("KAD_DISTANCES").expect("real upstream hash/XOR fixture required")
        .split(';').map(|key| Distance { words: key.split(',').map(|n| n.parse::<u64>().unwrap()).collect::<Vec<_>>().try_into().unwrap() }).collect()
}
fn record(key: Distance, value: u8, expires: Option<u64>) -> Record {
    Record { key, value: vec![value], publisher: None, expires }
}

pub fn run() {
    let ids = fixture();
    assert!(ids.len() >= 4);
    let key = ids[0];
    let local = ids[1];
    let remote = ids[2];
    assert_eq!(time::encode_ttl(Some(800_000_000), 0), 1);
    assert_eq!(time::encode_ttl(Some(0), 1), 1);
    assert_eq!(time::encode_ttl(None, 0), 0);
    assert_eq!(time::encode_ttl(Some((u32::MAX as u64 + 10) * time::SECOND), 0), u32::MAX);
    assert_eq!(time::clamp(Some(60), None), Some(60));
    assert_eq!(time::clamp(None, Some(60)), Some(60));
    assert_eq!(time::clamp(Some(40), Some(60)), Some(40));
    assert_eq!(time::decode_ttl(1, 7), Some(time::SECOND + 7));

    let mut store = Store::new(local, 1, 3, 4, 1);
    store.put(Record { key, value: vec![1,2], publisher: None, expires: None }).unwrap();
    assert_eq!(store.put(Record { key, value: vec![1,2,3], publisher: None, expires: None }), Err(Error::ValueTooLarge));
    store.put(record(key, 9, None)).unwrap();
    assert_eq!(store.put(record(remote, 1, None)), Err(Error::MaxRecords));
    let outgoing = time::publish_local(&mut store, record(key, 8, None), Some(60)).unwrap();
    assert_eq!(outgoing.expires, Some(60));
    assert_eq!(store.records[0].expires, None);
    assert_eq!(store.records[0].publisher, Some(local));
    let admitted = time::local_get(&mut store, key, 59).unwrap();
    assert_eq!(admitted.value, vec![8]);

    for filtered in [false, true] {
        let mut store = Store::new(local, 8, 8, 8, 2);
        let response = time::receive(&mut store, record(key, 1, Some(60)), filtered, None, 0, 20, 0);
        assert_eq!(response.outcome, if filtered { InboundOutcome::AckOffered } else { InboundOutcome::AckStored });
        assert_eq!(response.record.expires, Some(60));
        assert_eq!(store.records.len(), usize::from(!filtered));
        let response = time::receive(&mut store, record(remote, 2, Some(0)), filtered, None, 0, 20, 0);
        assert_eq!(response.outcome, InboundOutcome::AckIgnored);
        // TTL=3.5s, one estimated node beyond k: floor first, halve to 1s.
        let now = 7;
        let response = time::receive(&mut store, record(remote, 3, None), filtered,
            Some(3_500_000_000), 21, 20, now);
        assert_eq!(response.outcome, if filtered { InboundOutcome::AckOffered } else { InboundOutcome::AckStored });
        assert_eq!(response.record.expires, Some(now + time::SECOND));
        assert!(response.skip_replication);
        let response = time::receive(&mut store, record(remote, 4, Some(60)), filtered,
            Some(3_500_000_000), 21, 20, now);
        assert_eq!(response.record.expires, Some(60));
        // A subsecond configured TTL expires immediately even at exponent 0.
        let before = store.records.len();
        let response = time::receive(&mut store, record(remote, 5, None), filtered,
            Some(time::SECOND - 1), 0, 20, now);
        assert_eq!(response.outcome, InboundOutcome::AckIgnored);
        assert_eq!(response.record.expires, Some(now));
        assert_eq!(store.records.len(), before);
        let response = time::receive(&mut store, record(remote, 6, None), filtered,
            Some(u64::MAX), 84, 20, now);
        assert_eq!(response.outcome, InboundOutcome::AckIgnored);
        assert_eq!(response.record.expires, Some(now));
        // Local publishers return before otherwise-unrepresentable addition.
        let mut own = record(remote, 7, None);
        own.publisher = Some(local);
        let response = time::receive(&mut store, own, filtered, Some(u64::MAX), 0, 20, u64::MAX);
        assert_eq!(response.outcome, InboundOutcome::AckIgnored);
        assert_eq!(response.record.expires, None);
        assert!(!response.skip_replication);
    }
    let mut publication = Publication::new(Quorum::Majority, 7, 2);
    assert_eq!(publication.required, 4);
    publication.accepted_ack(remote);
    publication.accepted_ack(ids[3]);
    assert!(!publication.quorum_reached());
    for distance in [ids[3], ids[1], ids[2]] { publication.missing_record(distance); }
    let mut expected = vec![ids[3], ids[1], ids[2]];
    expected.sort_by_key(|d| d.words);
    expected.truncate(2);
    assert_eq!(publication.cache, expected);
    let mut zero = Publication::new(Quorum::All, 0, 0);
    assert_eq!(zero.required, 1);
    assert!(!zero.quorum_reached());
    zero.missing_record(remote);
    assert!(zero.cache.is_empty());

    let mut store = Store::new(local, 8, 8, 8, 1);
    assert_eq!(store.add_provider(Provider { key, peer: remote, addresses: vec![], expires: None }), Ok(ProviderAdmission::Stored));
    assert_eq!(time::start_providing(&mut store, key), Err(Error::MaxProvidersPerKey));
    assert!(store.provided.is_empty());
    assert_eq!(store.providers[0].peer, remote);
    let mut advertisement = Fixed::new(vec![], 1);
    assert_eq!(time::next_advertisement(&mut advertisement), Poll::Finished);
    let mut advertisement = Fixed::new(vec![remote, ids[3], remote], 1);
    assert_eq!(time::next_advertisement(&mut advertisement), Poll::Contact(0));
    assert_eq!(time::next_advertisement(&mut advertisement), Poll::Contact(1));
    assert_eq!(time::next_advertisement(&mut advertisement), Poll::Finished);
    assert_eq!(advertisement.results(), vec![remote, ids[3]]);

    let mut store = Store::new(local, 8, 8, 8, 2);
    store.put(record(key, 1, Some(0))).unwrap();
    let mut job = Job::new(0, 60);
    job.start(&store, false, false, 0, None);
    store.put(record(key, 2, Some(60))).unwrap();
    assert!(job.take_record(&mut store, 0).is_none());
    assert_eq!(store.records[0].value, vec![2]);
    job.sleep(0);
    assert_eq!(job.next_due, 60);
    store.add_provider(Provider { key, peer: local, addresses: vec![], expires: Some(0) }).unwrap();
    let mut job = Job::new(0, 60);
    job.start(&store, true, false, 0, None);
    time::start_providing(&mut store, key).unwrap();
    assert!(job.take_provider(&mut store, 0).is_none());
    assert_eq!(store.provided.len(), 1);
    let mut job = Job::new(0, 60);
    job.start(&store, true, false, 0, None);
    store.remove_provider(key, local);
    assert!(job.take_provider(&mut store, 0).is_none());
    assert!(store.provided.is_empty());
    println!("record/provider port: quorum/cache, finite TTL, admission/filtering, bounded store, coherent provider index, snapshot revalidation, and scheduled-completion checks passed");
}

//! Concrete calls into the complete generated pinned crate, never substitute stores.
use crate::{Behaviour, Config, Record, ProviderRecord, Quorum, StoreInserts, record,
    store::{MemoryStore, MemoryStoreConfig, RecordStore}};
use libp2p_identity::PeerId;
use libp2p_swarm::{ConnectionId, NetworkBehaviour, ToSwarm};
use std::{task::{Context, Poll, Waker}, time::Duration};
use web_time::Instant;

pub(crate) fn peer(byte: u8) -> PeerId {
    let mut bytes = vec![0x12, 0x20];
    bytes.extend_from_slice(&[byte; 32]);
    PeerId::from_bytes(&bytes).unwrap()
}

/// Lossless ordered-list host adapter: [u64 big-endian byte length, canonical
/// Multiaddr bytes] for each address. Equality does not discard ordering or TTL.
pub(crate) fn encode_addresses(addresses: &[libp2p_core::Multiaddr]) -> Vec<u8> {
    let size = addresses.iter().map(|a| 8 + a.as_ref().len()).sum();
    let mut out = Vec::with_capacity(size);
    for address in addresses {
        let bytes: &[u8] = address.as_ref();
        out.extend_from_slice(&u64::try_from(bytes.len()).unwrap().to_be_bytes());
        out.extend_from_slice(bytes);
    }
    out
}
fn config() -> Config {
    let mut config = Config::new(crate::PROTOCOL_NAME);
    config.set_replication_interval(None).set_publication_interval(None)
        .set_provider_publication_interval(None).set_periodic_bootstrap_interval(None);
    config
}
pub(crate) fn run() {
    crate::protocol::refinement_record_wire();
    crate::jobs::refinement_record_jobs();
    crate::behaviour::refinement_record_denominators();
    cache_witness();
    provider_completion_witness();
    for filtered in [false, true] {
        let local = peer(1);
        let mut config = config();
        config.set_record_ttl(None).set_record_filtering(if filtered { StoreInserts::FilterBoth } else { StoreInserts::Unfiltered });
        let mut node = Behaviour::with_config(local, MemoryStore::new(local), config);
        let key = record::Key::new(&b"inbound");
        let mut record = Record::new(key.clone(), vec![1]);
        record.expires = Some(Instant::now() + Duration::from_secs(60));
        NetworkBehaviour::on_connection_handler_event(&mut node, peer(2), ConnectionId::new_unchecked(901), crate::handler::refinement_inbound_record(record));
        let stored = node.store_mut().get(&key).map(|r| r.into_owned());
        let mut ack = false;
        let mut offered = false;
        let mut cx = Context::from_waker(Waker::noop());
        for _ in 0..64 {
            match NetworkBehaviour::poll(&mut node, &mut cx) {
                Poll::Ready(ToSwarm::NotifyHandler { event: crate::handler::HandlerIn::PutRecordRes { .. }, .. }) => ack = true,
                Poll::Ready(ToSwarm::GenerateEvent(crate::Event::InboundRequest { request: crate::InboundRequest::PutRecord { record: Some(_), .. } })) => offered = true,
                Poll::Ready(_) => {},
                Poll::Pending => break,
            }
        }
        assert!(ack);
        assert_eq!(stored.is_some(), !filtered);
        assert_eq!(offered, filtered);
        if let Some(record) = &stored { assert_eq!(record.expires.is_some(), crate::REFINEMENT_CORRECTED); }
        println!("RECORD_INBOUND filtered={filtered} ack={ack} stored={} offered={offered} finite={}", stored.is_some(), stored.as_ref().is_some_and(|r| r.expires.is_some()));
    }
    let local = peer(1);
    let key = record::Key::new(&b"provider-full");
    let limits = MemoryStoreConfig { max_providers_per_key: 1, ..Default::default() };
    let mut store = MemoryStore::with_config(local, limits);
    store.add_provider(ProviderRecord::new(key.clone(), peer(2), vec![])).unwrap();
    let mut node = Behaviour::with_config(local, store, config());
    let started = node.start_providing(key.clone()).is_ok();
    let retained = node.store_mut().provided().any(|r| r.key == key);
    println!("PROVIDER_SATURATION started={started} local_intent_retained={retained}");
    assert_eq!(started, !crate::REFINEMENT_CORRECTED);
    assert!(!retained);

    let mut store = MemoryStore::with_config(local, MemoryStoreConfig { max_records: 1, max_value_bytes: 3, ..Default::default() });
    let key = record::Key::new(&b"local");
    store.put(Record::new(key.clone(), vec![1, 2])).unwrap();
    assert!(store.put(Record::new(key.clone(), vec![1, 2, 3])).is_err());
    store.put(Record::new(key.clone(), vec![9])).unwrap();
    assert!(store.put(Record::new(record::Key::new(&b"other"), vec![1])).is_err());
    let mut node = Behaviour::with_config(local, store, config());
    let id = node.put_record(Record::new(key.clone(), vec![8]), Quorum::All).unwrap();
    assert!(node.query(&id).is_some());
    assert_eq!(node.store_mut().get(&key).unwrap().value, vec![8]);
    println!("LOCAL_ADMISSION publication_started=true local_value_present=true durability_not_claimed");
}

fn drain(node: &mut Behaviour<MemoryStore>) -> Vec<crate::Event> {
    let mut events = Vec::new();
    let mut cx = Context::from_waker(Waker::noop());
    for _ in 0..128 {
        match NetworkBehaviour::poll(node, &mut cx) {
            Poll::Ready(ToSwarm::GenerateEvent(event)) => events.push(event),
            Poll::Ready(_) => {},
            Poll::Pending => return events,
        }
    }
    panic!("record witness failed to reach idle")
}

fn cache_witness() {
    for bound in [0, 2] {
        let local = peer(1);
        let key = record::Key::new(&b"cache-target");
        let mut store = MemoryStore::new(local);
        store.put(Record::new(key.clone(), vec![1])).unwrap();
        let mut cfg = config();
        cfg.set_caching(crate::Caching::Enabled { max_peers: bound });
        let mut node = Behaviour::with_config(local, store, cfg);
        let peers = [peer(2), peer(3), peer(4)];
        for remote in peers { node.add_address(&remote, "/memory/901".parse().unwrap()); }
        let id = node.get_record(key.clone());
        drain(&mut node);
        let token = node.refinement_request_id(id);
        let mut actual = None;
        for remote in peers {
            let response = crate::protocol::KadResponseMsg::GetValue { record: None, closer_peers: vec![] };
            let event = crate::handler::refinement_response(response, token);
            NetworkBehaviour::on_connection_handler_event(&mut node, remote, ConnectionId::new_unchecked(902), event);
            for event in drain(&mut node) {
                if let crate::Event::OutboundQueryProgressed {
                    id: qid, result: crate::QueryResult::GetRecord(Ok(crate::GetRecordOk::FinishedWithNoAdditionalRecord { cache_candidates })), ..
                } = event {
                    assert_eq!(qid, id);
                    actual = Some(cache_candidates);
                }
            }
        }
        let target = crate::kbucket::Key::from(key);
        let mut expected = peers.into_iter().map(|p| (crate::kbucket::Key::from(p).distance(&target), p)).collect::<Vec<_>>();
        expected.sort_by_key(|p| p.0);
        expected.truncate(bound as usize);
        let actual = actual.expect("completed get_record cache candidates");
        assert_eq!(actual.into_iter().collect::<Vec<_>>(), expected);
        println!("RECORD_CACHE bound={bound} missing=3 nearest_retained={} no_automatic_repair=true", expected.len());
    }
}

fn provider_completion_witness() {
    let local = peer(1);
    let mut node = Behaviour::with_config(local, MemoryStore::new(local), config());
    let key = record::Key::new(&b"provider-empty-discovery");
    let id = node.start_providing(key.clone()).unwrap();
    let completed = drain(&mut node).into_iter().any(|event| matches!(event,
        crate::Event::OutboundQueryProgressed { id: qid, result: crate::QueryResult::StartProviding(Ok(_)), .. } if qid == id));
    assert!(completed);
    assert!(node.store_mut().provided().any(|r| r.key == key));
    node.stop_providing(&key);
    assert!(!node.store_mut().provided().any(|r| r.key == key));
    println!("PROVIDER_COMPLETION empty_discovery_success=true local_stop=true remote_receipt_not_claimed=true");
}

//! Runs real codec -> handler conversion -> Behaviour on a selected request.
//! Injects the authenticated peer/connection event at the Swarm boundary; this
//! is not a live-network exploit and does not replace any upstream function.
use crate::{Behaviour, Config, Event, GetRecordOk, QueryResult, Quorum, Record, record, proto,
    protocol::KadResponseMsg, store::MemoryStore};
use libp2p_identity::PeerId;
use libp2p_swarm::{ConnectionId, NetworkBehaviour, ToSwarm};
use asynchronous_codec::{Decoder, Encoder};
use std::task::{Context, Poll, Waker};

fn peer(byte: u8) -> PeerId {
    let mut bytes = vec![0x12, 0x20];
    bytes.extend_from_slice(&[byte; 32]);
    PeerId::from_bytes(&bytes).unwrap()
}

fn node() -> (Behaviour<MemoryStore>, PeerId) {
    let local = peer(1);
    let remote = peer(2);
    let mut config = Config::new(crate::PROTOCOL_NAME);
    config.set_replication_interval(None).set_publication_interval(None)
        .set_provider_publication_interval(None).set_periodic_bootstrap_interval(None);
    let mut node = Behaviour::with_config(local, MemoryStore::new(local), config);
    node.add_address(&remote, "/memory/777".parse().unwrap());
    (node, remote)
}

fn drain(node: &mut Behaviour<MemoryStore>) -> Vec<Event> {
    let mut cx = Context::from_waker(Waker::noop());
    let mut events = Vec::new();
    for _ in 0..64 {
        match NetworkBehaviour::poll(node, &mut cx) {
            Poll::Ready(ToSwarm::GenerateEvent(event)) => events.push(event),
            Poll::Ready(_) => {},
            Poll::Pending => return events,
        }
    }
    panic!("witness did not reach idle after 64 immediate actions")
}

fn deliver(node: &mut Behaviour<MemoryStore>, remote: PeerId, id: crate::RefinementRequestId, response: KadResponseMsg) {
    let mut codec = prost_codec::Codec::<proto::Message>::new(16 * 1024);
    let mut bytes = bytes::BytesMut::new();
    codec.encode(response.into(), &mut bytes).unwrap();
    let decoded = KadResponseMsg::try_from(codec.decode(&mut bytes).unwrap().unwrap()).unwrap();
    let event = crate::handler::refinement_response(decoded, id);
    NetworkBehaviour::on_connection_handler_event(node, remote, ConnectionId::new_unchecked(1), event);
}

fn disjoint_payload() {
    let local = peer(1);
    let key = record::Key::new(&b"disjoint-record");
    let target = crate::kbucket::Key::new(key.clone());
    let mut candidates: Vec<_> = (2..=255).map(peer).collect();
    candidates.sort_by_key(|p| target.distance(&crate::kbucket::Key::from(*p)));
    let (c, a, b) = (candidates[0], candidates[1], candidates[2]);
    let mut config = Config::new(crate::PROTOCOL_NAME);
    config.set_replication_factor(1.try_into().unwrap()).set_parallelism(2.try_into().unwrap())
        .disjoint_query_paths(true).set_replication_interval(None).set_publication_interval(None)
        .set_provider_publication_interval(None).set_periodic_bootstrap_interval(None);
    let mut node = Behaviour::with_config(local, MemoryStore::new(local), config);
    node.add_address(&a, "/memory/801".parse().unwrap());
    node.add_address(&b, "/memory/802".parse().unwrap());
    let id = node.get_record(key.clone());
    drain(&mut node);
    assert_eq!(node.query(&id).unwrap().stats().num_requests(), 2);
    let token = node.refinement_request_id(id);
    deliver(&mut node, a, token, KadResponseMsg::GetValue {
        record: None,
        closer_peers: vec![crate::protocol::KadPeer {
            node_id: c, multiaddrs: vec!["/memory/803".parse().unwrap()],
            connection_ty: crate::protocol::ConnectionType::NotConnected,
        }],
    });
    drain(&mut node);
    assert_eq!(node.query(&id).unwrap().stats().num_requests(), 3);
    // B's owner completed on A. The other path still waits for B and C.
    deliver(&mut node, b, token, KadResponseMsg::GetValue {
        record: Some(Record::new(key.clone(), b"nonowner-record".to_vec())), closer_peers: vec![],
    });
    let found = drain(&mut node).into_iter().any(|event| matches!(event,
        Event::OutboundQueryProgressed { id: actual, result: QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(record))), .. }
            if actual == id && record.peer == Some(b) && record.record.key == key));
    println!("DISJOINT_GET owner_finished=true nonowner_waiting=true matching_record_delivered={found}");
    assert!(found, "a live non-owning path accepted B's response; its record must not be discarded");
}

pub fn run() {
    for matching in [true, false] {
        let (mut node, remote) = node();
        let requested = record::Key::new(&b"requested-key");
        let received = if matching { requested.clone() } else { record::Key::new(&b"different-key") };
        let id = node.get_record(requested.clone());
        drain(&mut node);
        assert_eq!(node.query(&id).unwrap().stats().num_requests(), 1);
        let token = node.refinement_request_id(id);
        deliver(&mut node, remote, token, KadResponseMsg::GetValue {
            record: Some(Record::new(received.clone(), b"remote-value".to_vec())),
            closer_peers: vec![],
        });
        let mut found = false;
        for event in drain(&mut node) {
            if let Event::OutboundQueryProgressed { id: actual, result: QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(record))), .. } = event {
                assert_eq!(actual, id);
                assert_eq!(record.peer, Some(remote));
                assert_eq!(record.record.key, received);
                found = true;
            }
        }
        assert_eq!(found, matching || !crate::REFINEMENT_CORRECTED);
        println!("GET_VALUE matching_key={matching}: FoundRecord={found}; corrected={}", crate::REFINEMENT_CORRECTED);
    }
    for (matching_key, matching_value) in [(true, true), (false, true), (true, false), (false, false)] {
        let (mut node, remote) = node();
        let key = record::Key::new(&b"put-key");
        let value = b"put-value".to_vec();
        let id = node.put_record_to(Record::new(key.clone(), value.clone()), vec![remote].into_iter(), Quorum::One);
        drain(&mut node);
        assert_eq!(node.query(&id).unwrap().stats().num_requests(), 1);
        let token = node.refinement_request_id(id);
        deliver(&mut node, remote, token, KadResponseMsg::PutValue {
            key: if matching_key { key.clone() } else { record::Key::new(&b"wrong-ack-key") },
            value: if matching_value { value } else { b"wrong-ack-value".to_vec() },
        });
        let mut success = false;
        for event in drain(&mut node) {
            if let Event::OutboundQueryProgressed { id: actual, result: QueryResult::PutRecord(Ok(result)), step, .. } = event {
                assert_eq!(actual, id);
                assert_eq!(result.key, key);
                assert!(step.last);
                success = true;
            }
        }
        assert_eq!(success, (matching_key && matching_value) || !crate::REFINEMENT_CORRECTED);
        println!("PUT_VALUE matching_key={matching_key} matching_value={matching_value}: quorum_one_success={success}; corrected={}", crate::REFINEMENT_CORRECTED);
    }
    let (mut node, remote) = node();
    let key = record::Key::new(&b"distinct-quorum");
    let value = vec![1, 2, 3];
    let id = node.put_record_to(Record::new(key.clone(), value.clone()), vec![remote, remote].into_iter(), Quorum::All);
    drain(&mut node);
    assert_eq!(node.query(&id).unwrap().stats().num_requests(), 1);
    let token = node.refinement_request_id(id);
    deliver(&mut node, remote, token, KadResponseMsg::PutValue { key, value });
    let success = drain(&mut node).into_iter().any(|event| {
        matches!(event, Event::OutboundQueryProgressed { result: QueryResult::PutRecord(Ok(_)), .. })
    });
    assert_eq!(success, crate::REFINEMENT_CORRECTED);
    println!("PUT_VALUE duplicate_destination quorum_all_succeeded={success}; corrected={}", crate::REFINEMENT_CORRECTED);

    let (mut node, remote) = self::node();
    let id = node.get_record(record::Key::new(&b"wrong-kind"));
    drain(&mut node);
    let token = node.refinement_request_id(id);
    deliver(&mut node, remote, token, KadResponseMsg::FindNode { closer_peers: vec![] });
    let stats = *node.query(&id).unwrap().stats();
    assert_eq!(stats.num_successes(), if crate::REFINEMENT_CORRECTED { 0 } else { 1 });
    assert_eq!(stats.num_failures(), if crate::REFINEMENT_CORRECTED { 1 } else { 0 });
    println!("GET_VALUE wrong_response_kind success={} failure={}", stats.num_successes(), stats.num_failures());

    // A public finish advances bootstrap to its next FIND_NODE phase while an
    // earlier selected request can still deliver its one permitted response.
    let (mut node, _) = self::node();
    let local = crate::kbucket::Key::from(peer(1));
    let remote = (2..=255).map(peer).find(|id| {
        local.distance(&crate::kbucket::Key::from(*id)).0.to_big_endian()[0] < 128
    }).unwrap();
    node.add_address(&remote, "/memory/778".parse().unwrap());
    let id = node.bootstrap().unwrap();
    drain(&mut node);
    let previous_phase = node.refinement_request_id(id);
    node.query_mut(&id).unwrap().finish();
    drain(&mut node);
    assert!(node.query(&id).unwrap().stats().num_requests() > 0);
    assert_eq!(node.query(&id).unwrap().stats().num_successes(), 0);
    deliver(&mut node, remote, previous_phase, KadResponseMsg::FindNode { closer_peers: vec![] });
    let stale_accepted = node.query(&id).unwrap().stats().num_successes() == 1;
    assert_eq!(stale_accepted, !crate::REFINEMENT_CORRECTED);
    println!("BOOTSTRAP previous_phase_response_accepted={stale_accepted}; corrected={}", crate::REFINEMENT_CORRECTED);
    bootstrap_timeout_phase();

    let (mut node, remote) = self::node();
    let key = record::Key::new(&b"two-phase-put");
    let value = b"published-value".to_vec();
    let id = node.put_record(Record::new(key.clone(), value.clone()), Quorum::One).unwrap();
    drain(&mut node);
    let discovery = node.refinement_request_id(id);
    deliver(&mut node, remote, discovery, KadResponseMsg::FindNode { closer_peers: vec![] });
    drain(&mut node);
    let storing = node.refinement_request_id(id);
    assert_eq!(discovery != storing, crate::REFINEMENT_CORRECTED);
    assert_eq!(node.query(&id).unwrap().stats().num_requests(), 1);
    deliver(&mut node, remote, storing, KadResponseMsg::PutValue { key: key.clone(), value });
    let succeeded = drain(&mut node).into_iter().any(|event| matches!(event,
        Event::OutboundQueryProgressed { id: actual, result: QueryResult::PutRecord(Ok(result)), step, .. }
            if actual == id && result.key == key && step.last));
    assert!(succeeded && node.query(&id).is_none());
    println!("PUT_VALUE discovery/store public_id_retained=true fresh_phase={} valid_ack_succeeded=true", discovery != storing);

    let (mut node, remote) = self::node();
    let key = record::Key::new(&b"one-way-provider");
    let id = node.start_providing(key.clone()).unwrap();
    drain(&mut node);
    let discovery = node.refinement_request_id(id);
    deliver(&mut node, remote, discovery, KadResponseMsg::FindNode { closer_peers: vec![] });
    let completed = drain(&mut node).into_iter().any(|event| matches!(event,
        Event::OutboundQueryProgressed { id: actual, result: QueryResult::StartProviding(Ok(result)), step, .. }
            if actual == id && result.key == key && step.last));
    assert!(completed && node.query(&id).is_none());
    println!("ADD_PROVIDER discovered_destination=true completed_without_remote_confirmation=true");
    disjoint_payload();
    println!("BOUNDARY: real codec/handler/Behaviour response checks; Swarm source identity injected, no network attack claimed");
}

/// [K7-1] KAD-02 without the application's `finish`: a bootstrap phase that times out continues to the next target
/// while its request is still out, and the reply to that request is taken as the next phase's answer
/// (failure-log #36: the refinement proof's response arm cannot match it to a request of the current phase).
fn bootstrap_timeout_phase() {
    let local = peer(1);
    let mut config = Config::new(crate::PROTOCOL_NAME);
    config.set_replication_interval(None).set_publication_interval(None)
        .set_provider_publication_interval(None).set_periodic_bootstrap_interval(None)
        .set_query_timeout(std::time::Duration::from_millis(300));
    let mut node = Behaviour::with_config(local, MemoryStore::new(local), config);
    let (a, b) = (peer(2), peer(3));
    node.add_address(&a, "/memory/781".parse().unwrap());
    node.add_address(&b, "/memory/782".parse().unwrap());
    let id = node.bootstrap().unwrap();
    // phase 1 (the node's own key): both peers answer, the phase finishes, the bootstrap continues (phase 2)
    drain(&mut node);
    let token = node.refinement_request_id(id);
    deliver(&mut node, a, token, KadResponseMsg::FindNode { closer_peers: vec![] });
    deliver(&mut node, b, token, KadResponseMsg::FindNode { closer_peers: vec![] });
    let phase1_done = drain(&mut node).iter().any(|e| matches!(e,
        Event::OutboundQueryProgressed { result: QueryResult::Bootstrap(Ok(_)), step, .. } if step.count.get() == 1));
    // phase 2 contacts both peers again; neither answers before the query timeout: the phase times out, the bootstrap
    // continues (phase 3) and contacts them again; phase 2's requests are still out
    let phase2_token = node.refinement_request_id(id);
    let phase2_requests = node.query(&id).unwrap().stats().num_requests();
    std::thread::sleep(std::time::Duration::from_millis(400));
    let phase2_timed_out = drain(&mut node).iter().any(|e| matches!(e,
        Event::OutboundQueryProgressed { result: QueryResult::Bootstrap(Err(_)), step, .. } if step.count.get() == 2));
    let phase3_successes_before = node.query(&id).unwrap().stats().num_successes();
    // the reply to phase 2's request to `a` arrives
    deliver(&mut node, a, phase2_token, KadResponseMsg::FindNode { closer_peers: vec![] });
    let accepted = node.query(&id).unwrap().stats().num_successes() == phase3_successes_before + 1;
    if !crate::REFINEMENT_CORRECTED { assert!(phase1_done && phase2_timed_out && accepted); }
    println!("BOOTSTRAP_TIMEOUT phase1_finished={phase1_done} phase2_requests={phase2_requests} phase2_timed_out={phase2_timed_out} previous_phase_response_accepted={accepted}; corrected={}", crate::REFINEMENT_CORRECTED);
}


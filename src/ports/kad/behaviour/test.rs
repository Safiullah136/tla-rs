//! Port of rust-libp2p `protocols/kad/src/behaviour/test.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2019 Parity Technologies (UK) Ltd.
//
// Permission is hereby granted, free of charge, to any person obtaining a
// copy of this software and associated documentation files (the "Software"),
// to deal in the Software without restriction, including without limitation
// the rights to use, copy, modify, merge, publish, distribute, sublicense,
// and/or sell copies of the Software, and to permit persons to whom the
// Software is furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
// OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
// DEALINGS IN THE SOFTWARE.

#![cfg(test)]

use crate::ports::kad::shims::futures::{future::poll_fn, prelude::*};
use crate::ports::kad::shims::futures_timer::Delay;
use crate::ports::kad::shims::libp2p_core::{
    Transport,
    multiaddr::{Protocol, multiaddr},
    multihash::Multihash,
    transport::MemoryTransport,
    upgrade,
};
use libp2p_identity as identity;
use libp2p_noise as noise;
use crate::ports::kad::shims::libp2p_swarm::{self as swarm, Swarm, SwarmEvent};
use libp2p_yamux as yamux;
use quickcheck::*;
use crate::ports::kad::shims::rand::{Rng, RngExt, SeedableRng, random, rngs::StdRng};
use tokio::runtime::Runtime;

use super::*;
use crate::ports::kad::{
    K_VALUE, PROTOCOL_NAME, SHA_256_MH,
    record::{Key, store::MemoryStore},
};

type TestSwarm = Swarm<Behaviour<MemoryStore>>;

fn build_node() -> (Multiaddr, TestSwarm) {
    build_node_with_config(Default::default())
}

fn build_node_with_config(cfg: Config) -> (Multiaddr, TestSwarm) {
    let local_key = identity::Keypair::generate_ed25519();
    let local_public_key = local_key.public();
    let transport = MemoryTransport::default()
        .upgrade(upgrade::Version::V1)
        .authenticate(noise::Config::new(&local_key).unwrap())
        .multiplex(yamux::Config::default())
        .boxed();

    let local_id = local_public_key.to_peer_id();
    let store = MemoryStore::new(local_id);
    let behaviour = Behaviour::with_config(local_id, store, cfg);

    let mut swarm = Swarm::new(
        transport,
        behaviour,
        local_id,
        swarm::Config::with_tokio_executor(),
    );

    let address: Multiaddr = Protocol::Memory(random::<u64>()).into();
    swarm.listen_on(address.clone()).unwrap();
    swarm.add_external_address(address.clone());

    (address, swarm)
}

/// Builds swarms, each listening on a port. Does *not* connect the nodes together.
fn build_nodes(num: usize) -> Vec<(Multiaddr, TestSwarm)> {
    build_nodes_with_config(num, Default::default())
}

/// Builds swarms, each listening on a port. Does *not* connect the nodes together.
fn build_nodes_with_config(num: usize, cfg: Config) -> Vec<(Multiaddr, TestSwarm)> {
    (0..num)
        .map(|_| build_node_with_config(cfg.clone()))
        .collect()
}

fn build_connected_nodes(total: usize, step: usize) -> Vec<(Multiaddr, TestSwarm)> {
    build_connected_nodes_with_config(total, step, Default::default())
}

fn build_connected_nodes_with_config(
    total: usize,
    step: usize,
    cfg: Config,
) -> Vec<(Multiaddr, TestSwarm)> {
    let mut swarms = build_nodes_with_config(total, cfg);
    let swarm_ids: Vec<_> = swarms
        .iter()
        .map(|(addr, swarm)| (addr.clone(), *swarm.local_peer_id()))
        .collect();

    let mut i = 0;
    for (j, (addr, peer_id)) in swarm_ids.iter().enumerate().skip(1) {
        if i < swarm_ids.len() {
            swarms[i]
                .1
                .behaviour_mut()
                .add_address(peer_id, addr.clone());
        }
        if j % step == 0 {
            i += step;
        }
    }

    swarms
}

fn build_fully_connected_nodes_with_config(
    total: usize,
    cfg: Config,
) -> Vec<(Multiaddr, TestSwarm)> {
    let mut swarms = build_nodes_with_config(total, cfg);
    let swarm_addr_and_peer_id: Vec<_> = swarms
        .iter()
        .map(|(addr, swarm)| (addr.clone(), *swarm.local_peer_id()))
        .collect();

    for (_addr, swarm) in swarms.iter_mut() {
        for (addr, peer) in &swarm_addr_and_peer_id {
            swarm.behaviour_mut().add_address(peer, addr.clone());
        }
    }

    swarms
}

fn random_multihash() -> Multihash<64> {
    Multihash::wrap(SHA_256_MH, &crate::ports::kad::shims::rand::random::<[u8; 32]>()).unwrap()
}

#[derive(Clone, Debug)]
struct Seed([u8; 32]);

impl Arbitrary for Seed {
    fn arbitrary(g: &mut Gen) -> Seed {
        let seed = core::array::from_fn(|_| u8::arbitrary(g));
        Seed(seed)
    }
}

#[test]
fn bootstrap() {
    fn prop(seed: Seed) {
        let mut rng = StdRng::from_seed(seed.0);

        let num_total = rng.random_range(2..20);
        // When looking for the closest node to a key, Kademlia considers
        // K_VALUE nodes to query at initialization. If `num_group` is larger
        // than K_VALUE the remaining locally known nodes will not be
        // considered. Given that no other node is aware of them, they would be
        // lost entirely. To prevent the above restrict `num_group` to be equal
        // or smaller than K_VALUE.
        let num_group = crate::ports::kad::shims::rand::random_range(1..(num_total % K_VALUE.get()) + 2);

        let mut cfg = Config::new(PROTOCOL_NAME);
        // Disabling periodic bootstrap and automatic bootstrap to prevent the bootstrap from
        // triggering automatically.
        cfg.set_periodic_bootstrap_interval(None);
        cfg.set_automatic_bootstrap_throttle(None);
        if crate::ports::kad::shims::rand::random() {
            cfg.disjoint_query_paths(true);
        }

        let mut swarms = build_connected_nodes_with_config(num_total, num_group, cfg)
            .into_iter()
            .map(|(_a, s)| s)
            .collect::<Vec<_>>();

        let swarm_ids: Vec<_> = swarms.iter().map(Swarm::local_peer_id).cloned().collect();

        let qid = swarms[0].behaviour_mut().bootstrap().unwrap();

        // Expected known peers
        let expected_known = swarm_ids.iter().skip(1).cloned().collect::<HashSet<_>>();
        let mut first = true;

        // Run test
        let rt = Runtime::new().unwrap();
        rt.block_on(poll_fn(move |ctx| {
            for (i, swarm) in swarms.iter_mut().enumerate() {
                loop {
                    match swarm.poll_next_unpin(ctx) {
                        Poll::Ready(Some(SwarmEvent::Behaviour(
                            Event::OutboundQueryProgressed {
                                id,
                                result: QueryResult::Bootstrap(Ok(ok)),
                                ..
                            },
                        ))) => {
                            assert_eq!(id, qid);
                            assert_eq!(i, 0);
                            if first {
                                // Bootstrapping must start with a self-lookup.
                                assert_eq!(ok.peer, swarm_ids[0]);
                            }
                            first = false;
                            if ok.num_remaining == 0 {
                                assert_eq!(
                                    swarm.behaviour_mut().queries.size(),
                                    0,
                                    "Expect no remaining queries when `num_remaining` is zero.",
                                );
                                let mut known = HashSet::new();
                                for b in swarm.behaviour_mut().kbuckets.iter() {
                                    for e in b.iter() {
                                        known.insert(*e.node.key.preimage());
                                    }
                                }
                                assert_eq!(expected_known, known);
                                return Poll::Ready(());
                            }
                        }
                        // Ignore any other event.
                        Poll::Ready(Some(_)) => (),
                        e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                        Poll::Pending => break,
                    }
                }
            }
            Poll::Pending
        }))
    }

    QuickCheck::new().tests(10).quickcheck(prop as fn(_) -> _)
}

#[test]
fn query_iter() {
    fn distances<K>(key: &kbucket::Key<K>, peers: Vec<PeerId>) -> Vec<Distance> {
        peers
            .into_iter()
            .map(kbucket::Key::from)
            .map(|k| k.distance(key))
            .collect()
    }

    fn run(rng: &mut impl Rng) {
        let num_total = rng.random_range(2..20);
        let mut config = Config::new(PROTOCOL_NAME);
        // Disabling periodic bootstrap and automatic bootstrap to prevent the bootstrap from
        // triggering automatically.
        config.set_periodic_bootstrap_interval(None);
        config.set_automatic_bootstrap_throttle(None);
        let mut swarms = build_connected_nodes_with_config(num_total, 1, config)
            .into_iter()
            .map(|(_a, s)| s)
            .collect::<Vec<_>>();
        let swarm_ids: Vec<_> = swarms.iter().map(Swarm::local_peer_id).cloned().collect();

        // Ask the first peer in the list to search a random peer. The search should
        // propagate forwards through the list of peers.
        let search_target = PeerId::random();
        let search_target_key = kbucket::Key::from(search_target);
        let qid = swarms[0].behaviour_mut().get_closest_peers(search_target);

        match swarms[0].behaviour_mut().query(&qid) {
            Some(q) => match q.info() {
                QueryInfo::GetClosestPeers { key, step, .. } => {
                    assert_eq!(&key[..], search_target.to_bytes().as_slice());
                    assert_eq!(usize::from(step.count), 1);
                }
                i => panic!("Unexpected query info: {i:?}"),
            },
            None => panic!("Query not found: {qid:?}"),
        }

        // Set up expectations.
        let expected_swarm_id = swarm_ids[0];
        let expected_peer_ids: Vec<_> = swarm_ids.iter().skip(1).cloned().collect();
        let mut expected_distances = distances(&search_target_key, expected_peer_ids.clone());
        expected_distances.sort();

        // Run test
        let rt = Runtime::new().unwrap();
        rt.block_on(poll_fn(move |ctx| {
            for (i, swarm) in swarms.iter_mut().enumerate() {
                loop {
                    match swarm.poll_next_unpin(ctx) {
                        Poll::Ready(Some(SwarmEvent::Behaviour(
                            Event::OutboundQueryProgressed {
                                id,
                                result: QueryResult::GetClosestPeers(Ok(ok)),
                                ..
                            },
                        ))) => {
                            assert_eq!(id, qid);
                            assert_eq!(&ok.key[..], search_target.to_bytes().as_slice());
                            assert_eq!(swarm_ids[i], expected_swarm_id);
                            assert_eq!(swarm.behaviour_mut().queries.size(), 0);
                            let peer_ids =
                                ok.peers.into_iter().map(|p| p.peer_id).collect::<Vec<_>>();
                            assert!(expected_peer_ids.iter().all(|p| peer_ids.contains(p)));
                            let key = kbucket::Key::new(ok.key);
                            assert_eq!(expected_distances, distances(&key, peer_ids));
                            return Poll::Ready(());
                        }
                        // Ignore any other event.
                        Poll::Ready(Some(_)) => (),
                        e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                        Poll::Pending => break,
                    }
                }
            }
            Poll::Pending
        }))
    }

    let mut rng = crate::ports::kad::shims::rand::rng();
    for _ in 0..10 {
        run(&mut rng)
    }
}

#[test]
fn unresponsive_not_returned_direct() {
    let _ = tracing_subscriber::fmt()
        .with_env_filter(tracing_subscriber::EnvFilter::from_default_env())
        .try_init();
    // Build one node. It contains fake addresses to non-existing nodes. We ask it to find a
    // random peer. We make sure that no fake address is returned.

    let mut swarms = build_nodes(1)
        .into_iter()
        .map(|(_a, s)| s)
        .collect::<Vec<_>>();

    // Add fake addresses.
    for _ in 0..10 {
        swarms[0]
            .behaviour_mut()
            .add_address(&PeerId::random(), Protocol::Udp(10u16).into());
    }

    // Ask first to search a random value.
    let search_target = PeerId::random();
    swarms[0].behaviour_mut().get_closest_peers(search_target);

    let rt = Runtime::new().unwrap();
    rt.block_on(poll_fn(move |ctx| {
        for swarm in &mut swarms {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        result: QueryResult::GetClosestPeers(Ok(ok)),
                        ..
                    }))) => {
                        assert_eq!(&ok.key[..], search_target.to_bytes().as_slice());
                        assert_eq!(ok.peers.len(), 0);
                        return Poll::Ready(());
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }

        Poll::Pending
    }))
}

#[test]
fn unresponsive_not_returned_indirect() {
    // Build two nodes. Node #2 knows about node #1. Node #1 contains fake addresses to
    // non-existing nodes. We ask node #2 to find a random peer. We make sure that no fake address
    // is returned.

    let mut swarms = build_nodes(2);

    // Add fake addresses to first.
    for _ in 0..10 {
        swarms[0]
            .1
            .behaviour_mut()
            .add_address(&PeerId::random(), multiaddr![Udp(10u16)]);
    }

    // Connect second to first.
    let first_peer_id = *swarms[0].1.local_peer_id();
    let first_address = swarms[0].0.clone();
    swarms[1]
        .1
        .behaviour_mut()
        .add_address(&first_peer_id, first_address);

    // Drop the swarm addresses.
    let mut swarms = swarms
        .into_iter()
        .map(|(_addr, swarm)| swarm)
        .collect::<Vec<_>>();

    // Ask second to search a random value.
    let search_target = PeerId::random();
    swarms[1].behaviour_mut().get_closest_peers(search_target);

    let rt = Runtime::new().unwrap();
    rt.block_on(poll_fn(move |ctx| {
        for swarm in &mut swarms {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        result: QueryResult::GetClosestPeers(Ok(ok)),
                        ..
                    }))) => {
                        assert_eq!(&ok.key[..], search_target.to_bytes().as_slice());
                        assert_eq!(ok.peers.len(), 1);
                        assert_eq!(ok.peers[0].peer_id, first_peer_id);
                        return Poll::Ready(());
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }

        Poll::Pending
    }))
}

// Test the result of get_closest_peers with different num_results
// Note that the result is capped after exceeds K_VALUE
#[test]
fn get_closest_with_different_num_results() {
    let k_value = K_VALUE.get();
    for replication_factor in [5, k_value / 2, k_value] {
        for num_results in k_value / 2..k_value * 2 {
            get_closest_with_different_num_results_inner(num_results, replication_factor)
        }
    }
}

fn get_closest_with_different_num_results_inner(num_results: usize, replication_factor: usize) {
    let k_value = K_VALUE.get();
    let num_of_nodes = 3 * k_value;
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_replication_factor(NonZeroUsize::new(replication_factor).unwrap());
    let swarms = build_connected_nodes_with_config(num_of_nodes, replication_factor - 1, cfg);

    let mut swarms = swarms
        .into_iter()
        .map(|(_addr, swarm)| swarm)
        .collect::<Vec<_>>();

    // Ask first to search a random value.
    let search_target = PeerId::random();
    let Some(num_results_nonzero) = std::num::NonZeroUsize::new(num_results) else {
        panic!("Unexpected NonZeroUsize val of {num_results}");
    };
    swarms[0]
        .behaviour_mut()
        .get_n_closest_peers(search_target, num_results_nonzero);

    let rt = Runtime::new().unwrap();
    rt.block_on(poll_fn(move |ctx| {
        for swarm in &mut swarms {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        result: QueryResult::GetClosestPeers(Ok(ok)),
                        ..
                    }))) => {
                        assert_eq!(&ok.key[..], search_target.to_bytes().as_slice());
                        if num_results > k_value {
                            assert_eq!(ok.peers.len(), k_value, "Failed with replication_factor: {replication_factor}, num_results: {num_results}");
                        } else {
                            assert_eq!(ok.peers.len(), num_results, "Failed with replication_factor: {replication_factor}, num_results: {num_results}");
                        }

                        return Poll::Ready(());
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }

        Poll::Pending
    }))
}

#[test]
fn get_record_not_found() {
    let mut swarms = build_nodes(3);

    let swarm_ids: Vec<_> = swarms
        .iter()
        .map(|(_addr, swarm)| *swarm.local_peer_id())
        .collect();

    let (second, third) = (swarms[1].0.clone(), swarms[2].0.clone());
    swarms[0]
        .1
        .behaviour_mut()
        .add_address(&swarm_ids[1], second);
    swarms[1]
        .1
        .behaviour_mut()
        .add_address(&swarm_ids[2], third);

    // Drop the swarm addresses.
    let mut swarms = swarms
        .into_iter()
        .map(|(_addr, swarm)| swarm)
        .collect::<Vec<_>>();

    let target_key = record::Key::from(random_multihash());
    let qid = swarms[0].behaviour_mut().get_record(target_key.clone());

    let rt = Runtime::new().unwrap();
    rt.block_on(poll_fn(move |ctx| {
        for swarm in &mut swarms {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        id,
                        result: QueryResult::GetRecord(Err(e)),
                        ..
                    }))) => {
                        assert_eq!(id, qid);
                        if let GetRecordError::NotFound { key, closest_peers } = e {
                            assert_eq!(key, target_key);
                            assert_eq!(closest_peers.len(), 2);
                            assert!(closest_peers.contains(&swarm_ids[1]));
                            assert!(closest_peers.contains(&swarm_ids[2]));
                            return Poll::Ready(());
                        } else {
                            panic!("Unexpected error result: {e:?}");
                        }
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }

        Poll::Pending
    }))
}

/// A node joining a fully connected network via three (ALPHA_VALUE) bootnodes
/// should be able to put a record to the X closest nodes of the network where X
/// is equal to the configured replication factor.
#[test]
fn put_record() {
    fn prop(records: Vec<Record>, seed: Seed, filter_records: bool, drop_records: bool) {
        let mut rng = StdRng::from_seed(seed.0);
        let replication_factor =
            NonZeroUsize::new(rng.random_range(1..(K_VALUE.get() / 2) + 1)).unwrap();
        // At least 4 nodes, 1 under test + 3 bootnodes.
        let num_total = usize::max(4, replication_factor.get() * 2);

        let mut config = Config::new(PROTOCOL_NAME);
        config.set_replication_factor(replication_factor);
        // Disabling periodic bootstrap and automatic bootstrap to prevent the bootstrap from
        // triggering automatically.
        config.set_periodic_bootstrap_interval(None);
        config.set_automatic_bootstrap_throttle(None);
        if rng.random() {
            config.disjoint_query_paths(true);
        }

        if filter_records {
            config.set_record_filtering(StoreInserts::FilterBoth);
        }

        let mut swarms = {
            let mut fully_connected_swarms =
                build_fully_connected_nodes_with_config(num_total - 1, config.clone());

            let mut single_swarm = build_node_with_config(config);
            // Connect `single_swarm` to three bootnodes.
            for swarm in fully_connected_swarms.iter().take(3) {
                single_swarm
                    .1
                    .behaviour_mut()
                    .add_address(swarm.1.local_peer_id(), swarm.0.clone());
            }

            let mut swarms = vec![single_swarm];
            swarms.append(&mut fully_connected_swarms);

            // Drop the swarm addresses.
            swarms
                .into_iter()
                .map(|(_addr, swarm)| swarm)
                .collect::<Vec<_>>()
        };

        #[allow(clippy::mutable_key_type)] // False positive, we never modify `Bytes`.
        let records = records
            .into_iter()
            .take(num_total)
            .map(|mut r| {
                // We don't want records to expire prematurely, as they would
                // be removed from storage and no longer replicated, but we still
                // want to check that an explicitly set expiration is preserved.
                r.expires = r.expires.map(|t| t + Duration::from_secs(60));
                (r.key.clone(), r)
            })
            .collect::<HashMap<_, _>>();

        // Initiate put_record queries.
        let mut qids = HashSet::new();
        for r in records.values() {
            let qid = swarms[0]
                .behaviour_mut()
                .put_record(r.clone(), Quorum::All)
                .unwrap();
            match swarms[0].behaviour_mut().query(&qid) {
                Some(q) => match q.info() {
                    QueryInfo::PutRecord { phase, record, .. } => {
                        assert_eq!(phase, &PutRecordPhase::GetClosestPeers);
                        assert_eq!(record.key, r.key);
                        assert_eq!(record.value, r.value);
                        assert!(record.expires.is_some());
                        qids.insert(qid);
                    }
                    i => panic!("Unexpected query info: {i:?}"),
                },
                None => panic!("Query not found: {qid:?}"),
            }
        }

        // Each test run republishes all records once.
        let mut republished = false;
        // The accumulated results for one round of publishing.
        let mut results = Vec::new();

        let rt = Runtime::new().unwrap();
        rt.block_on(poll_fn(move |ctx| {
            loop {
                // Poll all swarms until they are "Pending".
                for swarm in &mut swarms {
                    loop {
                        match swarm.poll_next_unpin(ctx) {
                            Poll::Ready(Some(SwarmEvent::Behaviour(
                                Event::OutboundQueryProgressed {
                                    id,
                                    result: QueryResult::PutRecord(res),
                                    stats,
                                    step: index,
                                },
                            )))
                            | Poll::Ready(Some(SwarmEvent::Behaviour(
                                Event::OutboundQueryProgressed {
                                    id,
                                    result: QueryResult::RepublishRecord(res),
                                    stats,
                                    step: index,
                                },
                            ))) => {
                                assert!(qids.is_empty() || qids.remove(&id));
                                assert!(stats.duration().is_some());
                                assert!(stats.num_successes() >= replication_factor.get() as u32);
                                assert!(stats.num_requests() >= stats.num_successes());
                                assert_eq!(stats.num_failures(), 0);
                                assert_eq!(usize::from(index.count), 1);
                                assert!(index.last);
                                match res {
                                    Err(e) => panic!("{e:?}"),
                                    Ok(ok) => {
                                        assert!(records.contains_key(&ok.key));
                                        let record =
                                            swarm.behaviour_mut().store.get(&ok.key).unwrap();
                                        results.push(record.into_owned());
                                    }
                                }
                            }
                            Poll::Ready(Some(SwarmEvent::Behaviour(Event::InboundRequest {
                                request: InboundRequest::PutRecord { record, .. },
                            }))) => {
                                if !drop_records {
                                    if let Some(record) = record {
                                        assert_eq!(
                                            swarm.behaviour().record_filtering,
                                            StoreInserts::FilterBoth
                                        );
                                        // Accept the record
                                        swarm
                                            .behaviour_mut()
                                            .store_mut()
                                            .put(record)
                                            .expect("record is stored");
                                    } else {
                                        assert_eq!(
                                            swarm.behaviour().record_filtering,
                                            StoreInserts::Unfiltered
                                        );
                                    }
                                }
                            }
                            // Ignore any other event.
                            Poll::Ready(Some(_)) => (),
                            e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                            Poll::Pending => break,
                        }
                    }
                }

                // All swarms are Pending and not enough results have been collected
                // so far, thus wait to be polled again for further progress.
                if results.len() != records.len() {
                    return Poll::Pending;
                }

                // Consume the results, checking that each record was replicated
                // correctly to the closest peers to the key.
                while let Some(r) = results.pop() {
                    let expected = records.get(&r.key).unwrap();

                    assert_eq!(r.key, expected.key);
                    assert_eq!(r.value, expected.value);
                    assert_eq!(r.expires, expected.expires);
                    assert_eq!(r.publisher, Some(*swarms[0].local_peer_id()));

                    let key = kbucket::Key::new(r.key.clone());
                    let mut expected = swarms
                        .iter()
                        .skip(1)
                        .map(Swarm::local_peer_id)
                        .cloned()
                        .collect::<Vec<_>>();
                    expected.sort_by(|id1, id2| {
                        kbucket::Key::from(*id1)
                            .distance(&key)
                            .cmp(&kbucket::Key::from(*id2).distance(&key))
                    });

                    let expected = expected
                        .into_iter()
                        .take(replication_factor.get())
                        .collect::<HashSet<_>>();

                    let actual = swarms
                        .iter()
                        .skip(1)
                        .filter_map(|swarm| {
                            if swarm.behaviour().store.get(key.preimage()).is_some() {
                                Some(*swarm.local_peer_id())
                            } else {
                                None
                            }
                        })
                        .collect::<HashSet<_>>();

                    if swarms[0].behaviour().record_filtering != StoreInserts::Unfiltered
                        && drop_records
                    {
                        assert_eq!(actual.len(), 0);
                    } else {
                        assert_eq!(actual.len(), replication_factor.get());

                        let actual_not_expected =
                            actual.difference(&expected).collect::<Vec<&PeerId>>();
                        assert!(
                            actual_not_expected.is_empty(),
                            "Did not expect records to be stored on nodes {actual_not_expected:?}.",
                        );

                        let expected_not_actual =
                            expected.difference(&actual).collect::<Vec<&PeerId>>();
                        assert!(
                            expected_not_actual.is_empty(),
                            "Expected record to be stored on nodes {expected_not_actual:?}.",
                        );
                    }
                }

                if republished {
                    assert_eq!(
                        swarms[0].behaviour_mut().store.records().count(),
                        records.len()
                    );
                    assert_eq!(swarms[0].behaviour_mut().queries.size(), 0);
                    for k in records.keys() {
                        swarms[0].behaviour_mut().store.remove(k);
                    }
                    assert_eq!(swarms[0].behaviour_mut().store.records().count(), 0);
                    // All records have been republished, thus the test is complete.
                    return Poll::Ready(());
                }

                // Tell the replication job to republish asap.
                swarms[0]
                    .behaviour_mut()
                    .put_record_job
                    .as_mut()
                    .unwrap()
                    .asap(true);
                republished = true;
            }
        }))
    }

    QuickCheck::new()
        .tests(4)
        .quickcheck(prop as fn(_, _, _, _) -> _)
}

#[test]
fn get_record() {
    let mut swarms = build_nodes(3);

    // Let first peer know of second peer and second peer know of third peer.
    for i in 0..2 {
        let (peer_id, address) = (
            *Swarm::local_peer_id(&swarms[i + 1].1),
            swarms[i + 1].0.clone(),
        );
        swarms[i].1.behaviour_mut().add_address(&peer_id, address);
    }

    // Drop the swarm addresses.
    let mut swarms = swarms
        .into_iter()
        .map(|(_addr, swarm)| swarm)
        .collect::<Vec<_>>();

    let record = Record::new(random_multihash(), vec![4, 5, 6]);

    swarms[2].behaviour_mut().store.put(record.clone()).unwrap();
    let qid = swarms[0].behaviour_mut().get_record(record.key.clone());

    let rt = Runtime::new().unwrap();
    rt.block_on(poll_fn(move |ctx| {
        for swarm in &mut swarms {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        id,
                        result: QueryResult::GetRecord(Ok(r)),
                        step: ProgressStep { count, last },
                        ..
                    }))) => {
                        assert_eq!(id, qid);
                        if usize::from(count) == 1 {
                            assert!(!last);
                            assert!(matches!(r, GetRecordOk::FoundRecord(_)));
                            if let GetRecordOk::FoundRecord(r) = r {
                                assert_eq!(r.record, record);
                            }
                        } else if last {
                            assert_eq!(usize::from(count), 2);
                            assert!(matches!(
                                r,
                                GetRecordOk::FinishedWithNoAdditionalRecord { .. }
                            ));
                        }
                        return Poll::Ready(());
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }

        Poll::Pending
    }))
}

#[test]
fn get_record_many() {
    // TODO: Randomise
    let num_nodes = 12;
    let mut swarms = build_connected_nodes(num_nodes, 3)
        .into_iter()
        .map(|(_addr, swarm)| swarm)
        .collect::<Vec<_>>();
    let num_results = 10;

    let record = Record::new(random_multihash(), vec![4, 5, 6]);

    for swarm in swarms.iter_mut().take(num_nodes) {
        swarm.behaviour_mut().store.put(record.clone()).unwrap();
    }

    let quorum = Quorum::N(NonZeroUsize::new(num_results).unwrap());
    let qid = swarms[0].behaviour_mut().get_record(record.key.clone());

    let rt = Runtime::new().unwrap();
    rt.block_on(poll_fn(move |ctx| {
        for (i, swarm) in swarms.iter_mut().enumerate() {
            let mut records = Vec::new();
            let quorum = quorum.eval(swarm.behaviour().queries.config().replication_factor);
            loop {
                if i == 0 && records.len() >= quorum.get() {
                    swarm.behaviour_mut().query_mut(&qid).unwrap().finish();
                }
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        id,
                        result: QueryResult::GetRecord(Ok(r)),
                        step: ProgressStep { count: _, last },
                        ..
                    }))) => {
                        assert_eq!(id, qid);
                        if let GetRecordOk::FoundRecord(r) = r {
                            assert_eq!(r.record, record);
                            records.push(r);
                        }

                        if last {
                            return Poll::Ready(());
                        }
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }
        Poll::Pending
    }))
}

/// A node joining a fully connected network via three (ALPHA_VALUE) bootnodes
/// should be able to add itself as a provider to the X closest nodes of the
/// network where X is equal to the configured replication factor.
#[test]
fn add_provider() {
    fn prop(keys: Vec<record::Key>, seed: Seed) {
        let mut rng = StdRng::from_seed(seed.0);
        let replication_factor =
            NonZeroUsize::new(rng.random_range(1..(K_VALUE.get() / 2) + 1)).unwrap();
        // At least 4 nodes, 1 under test + 3 bootnodes.
        let num_total = usize::max(4, replication_factor.get() * 2);

        let mut config = Config::new(PROTOCOL_NAME);
        config.set_replication_factor(replication_factor);
        // Disabling periodic bootstrap and automatic bootstrap to prevent the bootstrap from
        // triggering automatically.
        config.set_periodic_bootstrap_interval(None);
        config.set_automatic_bootstrap_throttle(None);
        if rng.random() {
            config.disjoint_query_paths(true);
        }

        let mut swarms = {
            let mut fully_connected_swarms =
                build_fully_connected_nodes_with_config(num_total - 1, config.clone());

            let mut single_swarm = build_node_with_config(config);
            // Connect `single_swarm` to three bootnodes.
            for swarm in fully_connected_swarms.iter().take(3) {
                single_swarm
                    .1
                    .behaviour_mut()
                    .add_address(swarm.1.local_peer_id(), swarm.0.clone());
            }

            let mut swarms = vec![single_swarm];
            swarms.append(&mut fully_connected_swarms);

            // Drop addresses before returning.
            swarms
                .into_iter()
                .map(|(_addr, swarm)| swarm)
                .collect::<Vec<_>>()
        };

        #[allow(clippy::mutable_key_type)] // False positive, we never modify `Bytes`.
        let keys: HashSet<_> = keys.into_iter().take(num_total).collect();

        // Each test run publishes all records twice.
        let mut published = false;
        let mut republished = false;
        // The accumulated results for one round of publishing.
        let mut results = Vec::new();

        // Initiate the first round of publishing.
        let mut qids = HashSet::new();
        for k in &keys {
            let qid = swarms[0]
                .behaviour_mut()
                .start_providing(k.clone())
                .unwrap();
            qids.insert(qid);
        }

        let rt = Runtime::new().unwrap();
        rt.block_on(poll_fn(move |ctx| {
            loop {
                // Poll all swarms until they are "Pending".
                for swarm in &mut swarms {
                    loop {
                        match swarm.poll_next_unpin(ctx) {
                            Poll::Ready(Some(SwarmEvent::Behaviour(
                                Event::OutboundQueryProgressed {
                                    id,
                                    result: QueryResult::StartProviding(res),
                                    ..
                                },
                            )))
                            | Poll::Ready(Some(SwarmEvent::Behaviour(
                                Event::OutboundQueryProgressed {
                                    id,
                                    result: QueryResult::RepublishProvider(res),
                                    ..
                                },
                            ))) => {
                                assert!(qids.is_empty() || qids.remove(&id));
                                match res {
                                    Err(e) => panic!("{e:?}"),
                                    Ok(ok) => {
                                        assert!(keys.contains(&ok.key));
                                        results.push(ok.key);
                                    }
                                }
                            }
                            // Ignore any other event.
                            Poll::Ready(Some(_)) => (),
                            e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                            Poll::Pending => break,
                        }
                    }
                }

                if results.len() == keys.len() {
                    // All requests have been sent for one round of publishing.
                    published = true
                }

                if !published {
                    // Still waiting for all requests to be sent for one round
                    // of publishing.
                    return Poll::Pending;
                }

                // A round of publishing is complete. Consume the results, checking that
                // each key was published to the `replication_factor` closest peers.
                while let Some(key) = results.pop() {
                    // Collect the nodes that have a provider record for `key`.
                    let actual = swarms
                        .iter()
                        .skip(1)
                        .filter_map(|swarm| {
                            if swarm.behaviour().store.providers(&key).len() == 1 {
                                Some(*Swarm::local_peer_id(swarm))
                            } else {
                                None
                            }
                        })
                        .collect::<HashSet<_>>();

                    if actual.len() != replication_factor.get() {
                        // Still waiting for some nodes to process the request.
                        results.push(key);
                        return Poll::Pending;
                    }

                    let mut expected = swarms
                        .iter()
                        .skip(1)
                        .map(Swarm::local_peer_id)
                        .cloned()
                        .collect::<Vec<_>>();
                    let kbucket_key = kbucket::Key::new(key);
                    expected.sort_by(|id1, id2| {
                        kbucket::Key::from(*id1)
                            .distance(&kbucket_key)
                            .cmp(&kbucket::Key::from(*id2).distance(&kbucket_key))
                    });

                    let expected = expected
                        .into_iter()
                        .take(replication_factor.get())
                        .collect::<HashSet<_>>();

                    assert_eq!(actual, expected);
                }

                // One round of publishing is complete.
                assert!(results.is_empty());
                for swarm in &swarms {
                    assert_eq!(swarm.behaviour().queries.size(), 0);
                }

                if republished {
                    assert_eq!(
                        swarms[0].behaviour_mut().store.provided().count(),
                        keys.len()
                    );
                    for k in &keys {
                        swarms[0].behaviour_mut().stop_providing(k);
                    }
                    assert_eq!(swarms[0].behaviour_mut().store.provided().count(), 0);
                    // All records have been republished, thus the test is complete.
                    return Poll::Ready(());
                }

                // Initiate the second round of publishing by telling the
                // periodic provider job to run asap.
                swarms[0]
                    .behaviour_mut()
                    .add_provider_job
                    .as_mut()
                    .unwrap()
                    .asap();
                published = false;
                republished = true;
            }
        }))
    }

    QuickCheck::new().tests(3).quickcheck(prop as fn(_, _))
}

/// User code should be able to start queries beyond the internal
/// query limit for background jobs. Originally this even produced an
/// arithmetic overflow, see https://github.com/libp2p/rust-libp2p/issues/1290.
#[test]
fn exceed_jobs_max_queries() {
    let (_addr, mut swarm) = build_node();
    let num = JOBS_MAX_QUERIES + 1;
    for _ in 0..num {
        swarm.behaviour_mut().get_closest_peers(PeerId::random());
    }

    assert_eq!(swarm.behaviour_mut().queries.size(), num);

    let rt = Runtime::new().unwrap();
    rt.block_on(poll_fn(move |ctx| {
        for _ in 0..num {
            // There are no other nodes, so the queries finish instantly.
            loop {
                if let Poll::Ready(Some(e)) = swarm.poll_next_unpin(ctx) {
                    match e {
                        SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                            result: QueryResult::GetClosestPeers(Ok(r)),
                            ..
                        }) => break assert!(r.peers.is_empty()),
                        SwarmEvent::Behaviour(Event::ModeChanged { .. }) => {}
                        SwarmEvent::Behaviour(e) => panic!("Unexpected event: {e:?}"),
                        _ => {}
                    }
                } else {
                    panic!("Expected event")
                }
            }
        }
        Poll::Ready(())
    }))
}

#[test]
fn exp_decr_expiration_overflow() {
    fn prop_no_panic(ttl: Duration, factor: u32) {
        exp_decrease(ttl, factor);
    }

    // Right shifting a u64 by >63 results in a panic.
    prop_no_panic(Config::new(PROTOCOL_NAME).record_ttl.unwrap(), 64);

    quickcheck(prop_no_panic as fn(_, _))
}

#[test]
fn disjoint_query_does_not_finish_before_all_paths_did() {
    let mut config = Config::new(PROTOCOL_NAME);
    config.disjoint_query_paths(true);
    // I.e. setting the amount disjoint paths to be explored to 2.
    config.set_parallelism(NonZeroUsize::new(2).unwrap());
    // Disabling periodic bootstrap and automatic bootstrap to prevent the bootstrap from triggering
    // automatically.
    config.set_periodic_bootstrap_interval(None);
    config.set_automatic_bootstrap_throttle(None);

    let mut alice = build_node_with_config(config);
    let mut trudy = build_node(); // Trudy the intrudor, an adversary.
    let mut bob = build_node();

    let key = Key::from(
        Multihash::<64>::wrap(SHA_256_MH, &crate::ports::kad::shims::rand::random::<[u8; 32]>())
            .expect("32 array to fit into 64 byte multihash"),
    );
    let record_bob = Record::new(key.clone(), b"bob".to_vec());
    let record_trudy = Record::new(key.clone(), b"trudy".to_vec());

    // Make `bob` and `trudy` aware of their version of the record searched by
    // `alice`.
    bob.1.behaviour_mut().store.put(record_bob.clone()).unwrap();
    trudy.1.behaviour_mut().store.put(record_trudy).unwrap();

    // Make `trudy` and `bob` known to `alice`.
    alice
        .1
        .behaviour_mut()
        .add_address(trudy.1.local_peer_id(), trudy.0.clone());
    alice
        .1
        .behaviour_mut()
        .add_address(bob.1.local_peer_id(), bob.0.clone());

    // Drop the swarm addresses.
    let (mut alice, mut bob, mut trudy) = (alice.1, bob.1, trudy.1);

    // Have `alice` query the Dht for `key` with a quorum of 1.
    alice.behaviour_mut().get_record(key);

    // The default peer timeout is 10 seconds. Choosing 1 seconds here should
    // give enough head room to prevent connections to `bob` to time out.
    let mut before_timeout = Delay::new(Duration::from_secs(1));

    // Poll only `alice` and `trudy` expecting `alice` not yet to return a query
    // result as it is not able to connect to `bob` just yet.
    let addr_trudy = *Swarm::local_peer_id(&trudy);
    let rt = Runtime::new().unwrap();
    rt.block_on(poll_fn(|ctx| {
        for (i, swarm) in [&mut alice, &mut trudy].iter_mut().enumerate() {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        result: QueryResult::GetRecord(result),
                        step,
                        ..
                    }))) => {
                        if i != 0 {
                            panic!("Expected `QueryResult` from Alice.")
                        }
                        if step.last {
                            panic!(
                                "Expected query not to finish until all \
                                 disjoint paths have been explored.",
                            );
                        }
                        match result {
                            Ok(GetRecordOk::FoundRecord(r)) => {
                                assert_eq!(r.peer, Some(addr_trudy));
                            }
                            Ok(_) => {}
                            Err(e) => panic!("{e:?}"),
                        }
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    Poll::Ready(None) => panic!("Expected Kademlia behaviour not to finish."),
                    Poll::Pending => break,
                }
            }
        }

        // Make sure not to wait until connections to `bob` time out.
        before_timeout.poll_unpin(ctx)
    }));

    // Make sure `alice` has exactly one query with `trudy`'s record only.
    assert_eq!(1, alice.behaviour().queries.iter().count());

    alice
        .behaviour()
        .queries
        .iter()
        .for_each(|q| match &q.info {
            QueryInfo::GetRecord { step, .. } => {
                assert_eq!(usize::from(step.count), 2);
            }
            i => panic!("Unexpected query info: {i:?}"),
        });

    // Poll `alice` and `bob` expecting `alice` to return a successful query
    // result as it is now able to explore the second disjoint path.
    let records = rt.block_on(poll_fn(|ctx| {
        let mut records = Vec::new();
        for (i, swarm) in [&mut alice, &mut bob].iter_mut().enumerate() {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        result: QueryResult::GetRecord(result),
                        step,
                        ..
                    }))) => {
                        if i != 0 {
                            panic!("Expected `QueryResult` from Alice.")
                        }
                        match result {
                            Ok(ok) => {
                                if let GetRecordOk::FoundRecord(record) = ok {
                                    records.push(record);
                                }
                                if records.len() == 1 {
                                    return Poll::Ready(records);
                                }
                                if step.last {
                                    break;
                                }
                            }
                            Err(e) => unreachable!("{:?}", e),
                        }
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    Poll::Ready(None) => panic!("Expected Kademlia behaviour not to finish.",),
                    Poll::Pending => break,
                }
            }
        }

        Poll::Pending
    }));

    assert_eq!(1, records.len());
    assert!(records.contains(&PeerRecord {
        peer: Some(*Swarm::local_peer_id(&bob)),
        record: record_bob,
    }));
}

/// Tests that peers are not automatically inserted into
/// the routing table with `BucketInserts::Manual`.
#[test]
fn manual_bucket_inserts() {
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_kbucket_inserts(BucketInserts::Manual);
    // 1 -> 2 -> [3 -> ...]
    let mut swarms = build_connected_nodes_with_config(3, 1, cfg);
    // The peers and their addresses for which we expect `RoutablePeer` events.
    let mut expected = swarms
        .iter()
        .skip(2)
        .map(|(a, s)| {
            let pid = *Swarm::local_peer_id(s);
            let addr = a.clone().with(Protocol::P2p(pid));
            (addr, pid)
        })
        .collect::<HashMap<_, _>>();
    // We collect the peers for which a `RoutablePeer` event
    // was received in here to check at the end of the test
    // that none of them was inserted into a bucket.
    let mut routable = Vec::new();
    // Start an iterative query from the first peer.
    swarms[0]
        .1
        .behaviour_mut()
        .get_closest_peers(PeerId::random());
    let rt = Runtime::new().unwrap();
    rt.block_on(poll_fn(move |ctx| {
        for (_, swarm) in swarms.iter_mut() {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::RoutablePeer {
                        peer,
                        address,
                    }))) => {
                        assert_eq!(peer, expected.remove(&address).expect("Missing address"));
                        routable.push(peer);
                        if expected.is_empty() {
                            for peer in routable.iter() {
                                let bucket = swarm.behaviour_mut().kbucket(*peer).unwrap();
                                assert!(bucket.iter().all(|e| e.node.key.preimage() != peer));
                            }
                            return Poll::Ready(());
                        }
                    }
                    Poll::Ready(..) => {}
                    Poll::Pending => break,
                }
            }
        }
        Poll::Pending
    }));
}

#[test]
fn network_behaviour_on_address_change() {
    let local_peer_id = PeerId::random();

    let remote_peer_id = PeerId::random();
    let connection_id = ConnectionId::new_unchecked(0);
    let old_address: Multiaddr = Protocol::Memory(1).into();
    let new_address: Multiaddr = Protocol::Memory(2).into();

    let mut kademlia = Behaviour::new(local_peer_id, MemoryStore::new(local_peer_id));

    let endpoint = ConnectedPoint::Dialer {
        address: old_address.clone(),
        role_override: Endpoint::Dialer,
        port_use: PortUse::Reuse,
    };

    // Mimic a connection being established.
    kademlia.on_swarm_event(FromSwarm::ConnectionEstablished(ConnectionEstablished {
        peer_id: remote_peer_id,
        connection_id,
        endpoint: &endpoint,
        failed_addresses: &[],
        other_established: 0,
    }));

    // At this point the remote is not yet known to support the
    // configured protocol name, so the peer is not yet in the
    // local routing table and hence no addresses are known.
    assert!(
        kademlia
            .handle_pending_outbound_connection(
                connection_id,
                Some(remote_peer_id),
                &[],
                Endpoint::Dialer
            )
            .unwrap()
            .is_empty()
    );

    // Mimic the connection handler confirming the protocol for
    // the test connection, so that the peer is added to the routing table.
    kademlia.on_connection_handler_event(
        remote_peer_id,
        connection_id,
        HandlerEvent::ProtocolConfirmed { endpoint },
    );

    assert_eq!(
        vec![old_address.clone()],
        kademlia
            .handle_pending_outbound_connection(
                connection_id,
                Some(remote_peer_id),
                &[],
                Endpoint::Dialer
            )
            .unwrap(),
    );

    kademlia.on_swarm_event(FromSwarm::AddressChange(AddressChange {
        peer_id: remote_peer_id,
        connection_id,
        old: &ConnectedPoint::Dialer {
            address: old_address,
            role_override: Endpoint::Dialer,
            port_use: PortUse::Reuse,
        },
        new: &ConnectedPoint::Dialer {
            address: new_address.clone(),
            role_override: Endpoint::Dialer,
            port_use: PortUse::Reuse,
        },
    }));

    assert_eq!(
        vec![new_address],
        kademlia
            .handle_pending_outbound_connection(
                connection_id,
                Some(remote_peer_id),
                &[],
                Endpoint::Dialer
            )
            .unwrap(),
    );
}

#[test]
fn get_providers_single() {
    fn prop(key: record::Key) {
        let (_, mut single_swarm) = build_node();
        single_swarm
            .behaviour_mut()
            .start_providing(key.clone())
            .expect("could not provide");

        let rt = Runtime::new().unwrap();
        rt.block_on(async {
            match single_swarm.next().await.unwrap() {
                SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                    result: QueryResult::StartProviding(Ok(_)),
                    ..
                }) => {}
                SwarmEvent::Behaviour(Event::ModeChanged { .. }) => {}
                SwarmEvent::Behaviour(e) => panic!("Unexpected event: {e:?}"),
                _ => {}
            }
        });

        let query_id = single_swarm.behaviour_mut().get_providers(key);

        rt.block_on(async {
            loop {
                match single_swarm.next().await.unwrap() {
                    SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        id,
                        result: QueryResult::GetProviders(Ok(ok)),
                        step: index,
                        ..
                    }) if id == query_id => {
                        if index.last {
                            assert!(matches!(
                                ok,
                                GetProvidersOk::FinishedWithNoAdditionalRecord { .. }
                            ));
                            break;
                        } else {
                            assert!(matches!(ok, GetProvidersOk::FoundProviders { .. }));
                            if let GetProvidersOk::FoundProviders { providers, .. } = ok {
                                assert_eq!(providers.len(), 1);
                                assert!(providers.contains(single_swarm.local_peer_id()));
                            }
                        }
                    }
                    SwarmEvent::Behaviour(e) => panic!("Unexpected event: {e:?}"),
                    _ => {}
                }
            }
        });
    }
    QuickCheck::new().tests(10).quickcheck(prop as fn(_))
}

fn get_providers_limit<const N: usize>() {
    fn prop<const N: usize>(key: record::Key) {
        let mut swarms = build_nodes(3);

        // Let first peer know of second peer and second peer know of third peer.
        for i in 0..2 {
            let (peer_id, address) = (
                *Swarm::local_peer_id(&swarms[i + 1].1),
                swarms[i + 1].0.clone(),
            );
            swarms[i].1.behaviour_mut().add_address(&peer_id, address);
        }

        // Drop the swarm addresses.
        let mut swarms = swarms
            .into_iter()
            .map(|(_addr, swarm)| swarm)
            .collect::<Vec<_>>();

        // Provide the content on peer 2 and 3.
        for swarm in swarms.iter_mut().take(3).skip(1) {
            swarm
                .behaviour_mut()
                .start_providing(key.clone())
                .expect("could not provide");
        }

        // Query with expecting a single provider.
        let query_id = swarms[0].behaviour_mut().get_providers(key.clone());

        let mut all_providers: Vec<PeerId> = vec![];

        let rt = Runtime::new().unwrap();
        rt.block_on(poll_fn(move |ctx| {
            for (i, swarm) in swarms.iter_mut().enumerate() {
                loop {
                    match swarm.poll_next_unpin(ctx) {
                        Poll::Ready(Some(SwarmEvent::Behaviour(
                            Event::OutboundQueryProgressed {
                                id,
                                result: QueryResult::GetProviders(Ok(ok)),
                                step: index,
                                ..
                            },
                        ))) if i == 0 && id == query_id => {
                            if index.last {
                                assert!(matches!(
                                    ok,
                                    GetProvidersOk::FinishedWithNoAdditionalRecord { .. }
                                ));
                                assert_eq!(all_providers.len(), N);
                                return Poll::Ready(());
                            } else {
                                assert!(matches!(ok, GetProvidersOk::FoundProviders { .. }));
                                if let GetProvidersOk::FoundProviders {
                                    key: found_key,
                                    providers,
                                } = ok
                                {
                                    // There are a total of 2 providers.
                                    assert_eq!(key, found_key);
                                    for provider in &providers {
                                        // Providers should be either 2 or 3
                                        assert_ne!(swarm.local_peer_id(), provider);
                                    }
                                    all_providers.extend(providers);

                                    // If we have all providers, finish.
                                    if all_providers.len() == N {
                                        swarm.behaviour_mut().query_mut(&id).unwrap().finish();
                                    }
                                }
                                return Poll::Ready(());
                            }
                        }
                        Poll::Ready(..) => {}
                        Poll::Pending => break,
                    }
                }
            }
            Poll::Pending
        }));
    }

    QuickCheck::new().tests(10).quickcheck(prop::<N> as fn(_))
}

#[test]
fn get_providers_limit_n_1() {
    get_providers_limit::<1>();
}

#[test]
fn get_providers_limit_n_2() {
    get_providers_limit::<2>();
}

#[test]
fn get_providers_limit_n_5() {
    get_providers_limit::<5>();
}

// Test that nodes respond with K amount of peers even when replication factor is set lower than K.
#[test]
fn get_closest_peers_should_return_up_to_k_peers() {
    let k_value = K_VALUE.get();

    // Rplication factor should not influence the amount of peers returned in `GetClosestPeers`.
    for replication_factor in 5..k_value + 1 {
        // Should be enough nodes for every node to have >= K nodes in their RT.
        let num_of_nodes = 3 * k_value;

        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.set_replication_factor(NonZeroUsize::new(replication_factor).unwrap());

        let swarms = build_connected_nodes_with_config(num_of_nodes, replication_factor - 1, cfg);
        let mut swarms = swarms
            .into_iter()
            .map(|(_addr, swarm)| swarm)
            .collect::<Vec<_>>();

        // Ask first node to search for a random peer.
        let search_target = PeerId::random();
        swarms[0].behaviour_mut().get_closest_peers(search_target);

        let rt = Runtime::new().unwrap();
        rt.block_on(poll_fn(move |ctx| {
            for swarm in &mut swarms {
                loop {
                    match swarm.poll_next_unpin(ctx) {
                        Poll::Ready(Some(SwarmEvent::Behaviour(
                            Event::OutboundQueryProgressed {
                                result: QueryResult::GetClosestPeers(Ok(ok)),
                                ..
                            },
                        ))) => {
                            assert_eq!(&ok.key[..], search_target.to_bytes().as_slice());
                            // Verify that we get K_VALUE amount of peers even with lower
                            // replication factor.
                            assert_eq!(
                                ok.peers.len(),
                                k_value,
                                "Expected K_VALUE ({}) peers but got {}",
                                k_value,
                                ok.peers.len()
                            );
                            return Poll::Ready(());
                        }
                        // Ignore any other event.
                        Poll::Ready(Some(_)) => (),
                        e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                        Poll::Pending => break,
                    }
                }
            }
            Poll::Pending
        }))
    }
}

// [fix, KAD-06] a regression test: a node with no local record TTL stores a received record with the deadline the
// record carries. Before the fix the deadline became `None`, "never expires".
#[test]
fn received_record_keeps_its_deadline_without_local_ttl() {
    let (addr0, mut swarm0) = build_node();
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_record_ttl(None);
    let (addr1, mut swarm1) = build_node_with_config(cfg);
    let _ = addr0;
    swarm0.behaviour_mut().add_address(swarm1.local_peer_id(), addr1);

    let mut record = Record::new(random_multihash(), vec![1, 2, 3]);
    record.expires = Some(Instant::now() + Duration::from_secs(3600));
    let key = record.key.clone();
    let qid = swarm0.behaviour_mut().put_record(record, Quorum::One).unwrap();

    let rt = Runtime::new().unwrap();
    let mut swarms = vec![swarm0, swarm1];
    let swarms = rt.block_on(poll_fn(move |ctx| {
        for swarm in &mut swarms {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        id,
                        result: QueryResult::PutRecord(res),
                        step: ProgressStep { last: true, .. },
                        ..
                    }))) => {
                        assert_eq!(id, qid);
                        assert!(res.is_ok(), "the record was stored remotely: {res:?}");
                        return Poll::Ready(std::mem::take(&mut swarms));
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }
        Poll::Pending
    }));
    let stored = swarms[1].behaviour().store.get(&key).expect("node 1 stored the record").into_owned();
    assert!(stored.expires.is_some(), "the received record keeps a finite deadline");
}

// [fix, KAD-03] a regression test: `put_record_to` with a destination named twice and `Quorum::All` succeeds once
// the one distinct destination stores the record. Before the fix the quorum counted the repeat (2 of 2 required)
// while the query contacts the peer once, so the put failed.
#[test]
fn put_record_to_counts_distinct_destinations() {
    let (_addr0, mut swarm0) = build_node();
    let (addr1, swarm1) = build_node();
    let peer1 = *swarm1.local_peer_id();
    swarm0.behaviour_mut().add_address(&peer1, addr1);

    let record = Record::new(random_multihash(), vec![7, 8, 9]);
    let qid = swarm0
        .behaviour_mut()
        .put_record_to(record, vec![peer1, peer1].into_iter(), Quorum::All);

    let rt = Runtime::new().unwrap();
    let mut swarms = vec![swarm0, swarm1];
    rt.block_on(poll_fn(move |ctx| {
        for swarm in &mut swarms {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        id,
                        result: QueryResult::PutRecord(res),
                        step: ProgressStep { last: true, .. },
                        ..
                    }))) => {
                        assert_eq!(id, qid);
                        assert!(res.is_ok(), "every distinct destination stored the record: {res:?}");
                        return Poll::Ready(());
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }
        Poll::Pending
    }))
}

// [fix, KAD-16] a regression test: a GET_PROVIDERS reply's providers are reported to the application, not taken as
// lookup candidates. X knows only Y; Y holds a provider record naming P and no closer peer. Before the fix X also
// sent P a GET_PROVIDERS request.
#[test]
fn providers_are_not_lookup_candidates() {
    let (_ax, mut x) = build_node();
    let (ay, mut y) = build_node();
    let (ap, p) = build_node();
    let (yid, pid) = (*y.local_peer_id(), *p.local_peer_id());
    let key = Key::new(&b"providers-not-candidates".to_vec());
    y.behaviour_mut()
        .store
        .add_provider(ProviderRecord::new(key.clone(), pid, vec![ap]))
        .unwrap();
    x.behaviour_mut().add_address(&yid, ay);
    let qid = x.behaviour_mut().get_providers(key);

    let rt = Runtime::new().unwrap();
    let mut swarms = vec![x, y, p];
    let (mut found, mut p_asked) = (false, false);
    let (found, p_asked) = rt.block_on(poll_fn(move |ctx| {
        for (i, swarm) in swarms.iter_mut().enumerate() {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        id,
                        result: QueryResult::GetProviders(res),
                        step,
                        ..
                    }))) if i == 0 && id == qid => {
                        if let Ok(GetProvidersOk::FoundProviders { providers, .. }) = res {
                            found |= providers.contains(&pid);
                        }
                        if step.last {
                            return Poll::Ready((found, p_asked));
                        }
                    }
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::InboundRequest {
                        request: InboundRequest::GetProvider { .. },
                    }))) if i == 2 => p_asked = true,
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }
        Poll::Pending
    }));
    assert!(found, "Y's reply reports P as a provider");
    assert!(!p_asked, "P, a provider and no closer peer, is not a lookup candidate");
}

// [fix, KAD-18] a regression test (the `late_reply` witness as a test): a GET_VALUE reply that arrives after a dial
// failure has failed its peer in the query is not reported. X asks Y and Z; while Y's request is in flight, a dial to
// Y at an unreachable address fails, which fails Y in every query; then Y answers. Z, never polled, keeps the query
// running. Before the fix X reported `FoundRecord` from Y although the query counts Y as failed.
#[tokio::test]
async fn late_reply_from_failed_peer_is_not_reported() {
    use crate::ports::kad::shims::libp2p_swarm::dial_opts::{DialOpts, PeerCondition};
    use libp2p_swarm_test::SwarmExt;

    fn kad(k: identity::Keypair) -> Behaviour<MemoryStore> {
        let local = k.public().to_peer_id();
        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.set_periodic_bootstrap_interval(None);
        Behaviour::with_config(local, MemoryStore::new(local), cfg)
    }
    async fn drive_one(s: &mut Swarm<Behaviour<MemoryStore>>, d: Duration) -> Vec<SwarmEvent<Event>> {
        let mut evs = vec![];
        let deadline = tokio::time::sleep(d);
        tokio::pin!(deadline);
        loop {
            tokio::select! {
                _ = &mut deadline => return evs,
                ev = s.next_swarm_event() => evs.push(ev),
            }
        }
    }

    let mut x = Swarm::new_ephemeral_tokio(kad);
    let mut y = Swarm::new_ephemeral_tokio(kad);
    let mut z = Swarm::new_ephemeral_tokio(kad);
    let (zaddr, _) = z.listen().with_memory_addr_external().await;
    z.behaviour_mut().set_mode(Some(Mode::Server));
    let zid = *z.local_peer_id();
    let (yaddr, _) = y.listen().with_memory_addr_external().await;
    x.listen().with_memory_addr_external().await;
    x.behaviour_mut().set_mode(Some(Mode::Server));
    y.behaviour_mut().set_mode(Some(Mode::Server));
    let yid = *y.local_peer_id();
    let key = Key::new(&b"late-reply".to_vec());
    y.behaviour_mut().store.put(Record::new(key.clone(), b"v".to_vec())).unwrap();
    x.behaviour_mut().add_address(&yid, yaddr);
    x.behaviour_mut().add_address(&zid, zaddr);
    x.connect(&mut y).await;
    x.connect(&mut z).await;

    let qid = x.behaviour_mut().get_record(key);
    let _ = drive_one(&mut x, Duration::from_millis(300)).await;
    let r = x.dial(
        DialOpts::peer_id(yid)
            .addresses(vec!["/memory/4242424242".parse().unwrap()])
            .condition(PeerCondition::Always)
            .build(),
    );
    let evs = drive_one(&mut x, Duration::from_millis(300)).await;
    let dial_failed = r.is_err()
        || evs.iter().any(|e| matches!(e, SwarmEvent::OutgoingConnectionError { peer_id: Some(p), .. } if *p == yid));
    assert!(dial_failed, "the dial to Y at an unreachable address failed");

    let mut found_from_y = false;
    let deadline = tokio::time::sleep(Duration::from_secs(2));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            ev = x.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                    id, result: QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(pr))), ..
                }) = ev {
                    if id == qid && pr.peer == Some(yid) {
                        found_from_y = true;
                        break;
                    }
                }
            }
            _ = y.next_swarm_event() => {}
        }
    }
    assert!(!found_from_y, "Y's reply, after the query failed Y, is not reported");
}

// [fix, KAD-15] a regression test (the `kad15` witness as a test): after `stop_providing`, the running publication of
// the key announces nothing; it still ends and reports its result. Before the fix Y received X's ADD_PROVIDER and
// stored X as a provider of a key X no longer provides.
#[tokio::test]
async fn stopped_provider_is_not_announced() {
    use libp2p_swarm_test::SwarmExt;

    fn kad(k: identity::Keypair) -> Behaviour<MemoryStore> {
        let local = k.public().to_peer_id();
        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.set_periodic_bootstrap_interval(None);
        Behaviour::with_config(local, MemoryStore::new(local), cfg)
    }
    let mut x = Swarm::new_ephemeral_tokio(kad);
    let mut y = Swarm::new_ephemeral_tokio(kad);
    x.listen().with_memory_addr_external().await;
    let (yaddr, _) = y.listen().with_memory_addr_external().await;
    x.behaviour_mut().set_mode(Some(Mode::Server));
    y.behaviour_mut().set_mode(Some(Mode::Server));
    let (xid, yid) = (*x.local_peer_id(), *y.local_peer_id());
    x.behaviour_mut().add_address(&yid, yaddr);
    x.connect(&mut y).await;

    let key = Key::new(&b"stopped-provider".to_vec());
    let qid = x.behaviour_mut().start_providing(key.clone()).unwrap();
    x.behaviour_mut().stop_providing(&key);

    // both swarms run for 2 s, so that an announcement sent just before the publication ends still reaches Y
    let (mut finished, mut announced) = (false, false);
    let deadline = tokio::time::sleep(Duration::from_secs(2));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            ev = x.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                    id, result: QueryResult::StartProviding(_), step, ..
                }) = ev {
                    if id == qid && step.last {
                        finished = true;
                    }
                }
            }
            ev = y.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::InboundRequest { request: InboundRequest::AddProvider { .. } }) = ev {
                    announced = true;
                }
            }
        }
    }
    let stored_at_y = y.behaviour_mut().store.providers(&key).iter().any(|p| p.provider == xid);
    assert!(finished, "the publication ended");
    assert!(!announced && !stored_at_y, "X, which stopped providing the key, was not announced to Y");
}

// [fix, KAD-11, KAD-12, KAD-13] a regression test: the setters keep only durations the behaviour can use. A zero job
// interval disables the job (it used to make the job's `poll` panic); a duration a clock reading cannot take is capped
// (it used to make `Instant + Duration` panic, for the TTLs on any peer's request).
#[test]
fn config_keeps_only_usable_durations() {
    let cap = Duration::from_secs(u32::MAX as u64);
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_replication_interval(Some(Duration::ZERO))
        .set_publication_interval(Some(Duration::ZERO))
        .set_provider_publication_interval(Some(Duration::ZERO))
        .set_record_ttl(Some(Duration::MAX))
        .set_provider_record_ttl(Some(Duration::MAX))
        .set_periodic_bootstrap_interval(Some(Duration::MAX))
        .set_kbucket_pending_timeout(Duration::MAX);
    assert_eq!(cfg.record_replication_interval, None, "KAD-11");
    assert_eq!(cfg.record_publication_interval, None, "KAD-11");
    assert_eq!(cfg.provider_publication_interval, None, "KAD-11");
    assert_eq!(cfg.periodic_bootstrap_interval, Some(cap), "KAD-11");
    assert!(format!("{:?}", cfg.kbucket_config).contains(&format!("pending_timeout: {cap:?}")), "KAD-12");
    assert_eq!(cfg.record_ttl, Some(cap), "KAD-13");
    assert_eq!(cfg.provider_record_ttl, Some(cap), "KAD-13");
    // usable values are kept as they are
    cfg.set_record_ttl(Some(Duration::from_secs(60))).set_replication_interval(Some(Duration::from_millis(500)));
    assert_eq!(cfg.record_ttl, Some(Duration::from_secs(60)));
    assert_eq!(cfg.record_replication_interval, Some(Duration::from_millis(500)));
}

// [fix, KAD-13] a regression test, end to end: a node configured with `record_ttl = Duration::MAX` stores a record a
// peer puts to it. Before the fix the node panicked on the request ("overflow when adding duration to instant").
#[test]
fn huge_record_ttl_survives_a_put() {
    let (_addr0, mut swarm0) = build_node();
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_record_ttl(Some(Duration::MAX));
    let (addr1, swarm1) = build_node_with_config(cfg);
    swarm0.behaviour_mut().add_address(swarm1.local_peer_id(), addr1);
    let record = Record::new(random_multihash(), vec![4, 2]);
    let key = record.key.clone();
    let qid = swarm0.behaviour_mut().put_record(record, Quorum::One).unwrap();

    let rt = Runtime::new().unwrap();
    let mut swarms = vec![swarm0, swarm1];
    let swarms = rt.block_on(poll_fn(move |ctx| {
        for swarm in &mut swarms {
            loop {
                match swarm.poll_next_unpin(ctx) {
                    Poll::Ready(Some(SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        id,
                        result: QueryResult::PutRecord(res),
                        step: ProgressStep { last: true, .. },
                        ..
                    }))) => {
                        assert_eq!(id, qid);
                        assert!(res.is_ok(), "the record was stored remotely: {res:?}");
                        return Poll::Ready(std::mem::take(&mut swarms));
                    }
                    // Ignore any other event.
                    Poll::Ready(Some(_)) => (),
                    e @ Poll::Ready(_) => panic!("Unexpected return value: {e:?}"),
                    Poll::Pending => break,
                }
            }
        }
        Poll::Pending
    }));
    assert!(swarms[1].behaviour().store.get(&key).is_some(), "node 1 stored the record");
}

// [fix, KAD-02] a regression test (the first cut's `BOOTSTRAP previous_phase_response_accepted` witness): the reply
// to a request of a bootstrap phase that has ended is not taken by the next phase. Before the fix the reply was
// matched by the query's identifier alone and counted as the next phase's success.
#[test]
fn reply_of_an_ended_phase_is_dropped() {
    use crate::ports::kad::shims::libp2p_swarm::{ConnectionId, NetworkBehaviour, ToSwarm};
    fn drain(node: &mut Behaviour<MemoryStore>) {
        let mut cx = Context::from_waker(std::task::Waker::noop());
        for _ in 0..64 {
            match NetworkBehaviour::poll(node, &mut cx) {
                Poll::Ready(ToSwarm::GenerateEvent(_)) | Poll::Ready(_) => {}
                Poll::Pending => return,
            }
        }
        panic!("the behaviour did not reach idle");
    }
    let local = PeerId::random();
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_replication_interval(None)
        .set_publication_interval(None)
        .set_provider_publication_interval(None)
        .set_periodic_bootstrap_interval(None);
    let mut node = Behaviour::with_config(local, MemoryStore::new(local), cfg);
    // a peer outside the farthest bucket, so that the next phase contacts it again
    let local_key = kbucket::Key::from(local);
    let remote = std::iter::repeat_with(PeerId::random)
        .find(|p| local_key.distance(&kbucket::Key::from(*p)).0.to_big_endian()[0] < 128)
        .unwrap();
    node.add_address(&remote, "/memory/778".parse().unwrap());
    let id = node.bootstrap().unwrap();
    drain(&mut node);
    let previous_phase = node.queries.get(&id).unwrap().request_id();
    node.query_mut(&id).unwrap().finish();
    drain(&mut node);
    assert_eq!(node.query(&id).unwrap().stats().num_successes(), 0);
    let event = HandlerEvent::FindNodeRes { closer_peers: vec![], query_id: previous_phase };
    NetworkBehaviour::on_connection_handler_event(&mut node, remote, ConnectionId::new_unchecked(1), event);
    assert_eq!(node.query(&id).unwrap().stats().num_successes(), 0,
        "the reply to the ended phase's request is not taken by the next phase");
}

// [fix, KAD-01] a regression test (the first cut's `GET_VALUE wrong_response_kind` witness, and a record for another
// key): a reply that does not answer its request is the request's failure, not its answer.
#[test]
fn reply_that_does_not_answer_its_request_fails_it() {
    use crate::ports::kad::shims::libp2p_swarm::{ConnectionId, NetworkBehaviour, ToSwarm};
    fn drain(node: &mut Behaviour<MemoryStore>) -> Vec<Event> {
        let mut cx = Context::from_waker(std::task::Waker::noop());
        let mut events = Vec::new();
        for _ in 0..64 {
            match NetworkBehaviour::poll(node, &mut cx) {
                Poll::Ready(ToSwarm::GenerateEvent(e)) => events.push(e),
                Poll::Ready(_) => {}
                Poll::Pending => return events,
            }
        }
        panic!("the behaviour did not reach idle");
    }
    fn fresh_node() -> (Behaviour<MemoryStore>, PeerId) {
        let local = PeerId::random();
        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.set_replication_interval(None)
            .set_publication_interval(None)
            .set_provider_publication_interval(None)
            .set_periodic_bootstrap_interval(None);
        let mut node = Behaviour::with_config(local, MemoryStore::new(local), cfg);
        let remote = PeerId::random();
        node.add_address(&remote, "/memory/777".parse().unwrap());
        (node, remote)
    }
    // a FIND_NODE reply to a GET_VALUE request
    let (mut node, remote) = fresh_node();
    let id = node.get_record(Key::new(&b"wrong-kind"));
    drain(&mut node);
    let token = node.queries.get(&id).unwrap().request_id();
    let event = HandlerEvent::FindNodeRes { closer_peers: vec![], query_id: token };
    NetworkBehaviour::on_connection_handler_event(&mut node, remote, ConnectionId::new_unchecked(1), event);
    let stats = *node.query(&id).unwrap().stats();
    assert_eq!((stats.num_successes(), stats.num_failures()), (0, 1), "a reply of another kind fails the request");
    // a GET_VALUE reply with a record for another key
    let (mut node, remote) = fresh_node();
    let id = node.get_record(Key::new(&b"asked"));
    drain(&mut node);
    let token = node.queries.get(&id).unwrap().request_id();
    let other = Record::new(Key::new(&b"other"), vec![1]);
    let event = HandlerEvent::GetRecordRes { record: Some(other), closer_peers: vec![], query_id: token };
    NetworkBehaviour::on_connection_handler_event(&mut node, remote, ConnectionId::new_unchecked(1), event);
    let found = drain(&mut node).into_iter().any(|e| matches!(e,
        Event::OutboundQueryProgressed { result: QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(_))), .. }));
    assert!(!found, "a record for another key is not reported");
}

// [fix, KAD-17] a regression test (the `client_mode` witness's `client_queries` case): a client-mode peer that the
// node dialed and that then opens a Kademlia stream of its own does not enter the node's routing table. Before the
// fix the inbound stream confirmed the protocol, and the node inserted the client with the dialed address.
#[tokio::test]
async fn dialed_client_that_queries_stays_out_of_the_table() {
    use libp2p_swarm_test::SwarmExt;

    fn kad(k: identity::Keypair) -> Behaviour<MemoryStore> {
        let local = k.public().to_peer_id();
        Behaviour::with_config(local, MemoryStore::new(local), Config::new(PROTOCOL_NAME))
    }
    let mut x = Swarm::new_ephemeral_tokio(kad);
    let mut c = Swarm::new_ephemeral_tokio(kad);
    let (xaddr, _) = x.listen().with_memory_addr_external().await;
    c.listen().with_memory_addr_external().await;
    x.behaviour_mut().set_mode(Some(Mode::Server));
    c.behaviour_mut().set_mode(Some(Mode::Client));
    let (xid, cid) = (*x.local_peer_id(), *c.local_peer_id());
    x.connect(&mut c).await; // X dials C
    c.behaviour_mut().add_address(&xid, xaddr);
    c.behaviour_mut().get_closest_peers(PeerId::random()); // C opens a Kademlia stream to X

    let mut c_added = false;
    let deadline = tokio::time::sleep(Duration::from_secs(2));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            ev = x.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::RoutingUpdated { peer, .. }) = ev {
                    c_added |= peer == cid;
                }
            }
            _ = c.next_swarm_event() => {}
        }
    }
    let c_in_table = x.behaviour_mut().kbuckets().any(|b| b.iter().any(|e| e.node.key.preimage() == &cid));
    assert!(!c_added && !c_in_table, "a client-mode peer stays out of the routing table");
}

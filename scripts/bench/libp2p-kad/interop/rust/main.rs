// [K8-2] rust-libp2p Kademlia side of the interoperability run (run.sh): the kad crate of the tree it is built
// against (upstream, or the fork whose kad crate is the verified port) talks to go-libp2p-kad-dht servers.
use std::{path::PathBuf, time::{Duration, Instant}};

use futures::StreamExt;
use libp2p::{
    kad::{self, store::MemoryStore, GetProvidersOk, GetRecordOk, QueryId, QueryResult, Quorum, Record, RecordKey},
    multiaddr::Protocol, noise, swarm::{StreamProtocol, SwarmEvent}, tcp, yamux, Multiaddr, PeerId, Swarm,
};
use sha2::Digest;

const PROTO: StreamProtocol = StreamProtocol::new("/interop/kad/1.0.0");

fn mh(content: &str) -> Vec<u8> {
    let mut v = vec![0x12, 0x20];
    v.extend_from_slice(&sha2::Sha256::digest(content.as_bytes()));
    v
}

async fn wait_for(swarm: &mut Swarm<kad::Behaviour<MemoryStore>>, id: QueryId) -> Vec<QueryResult> {
    let mut results = Vec::new();
    let deadline = tokio::time::Instant::now() + Duration::from_secs(60);
    loop {
        let ev = tokio::time::timeout_at(deadline, swarm.select_next_some()).await;
        let Ok(ev) = ev else { return results };
        if let SwarmEvent::Behaviour(kad::Event::OutboundQueryProgressed { id: qid, result, step, .. }) = ev {
            if qid == id {
                results.push(result);
                if step.last { return results; }
            }
        }
    }
}

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    let dir = PathBuf::from(std::env::args().nth(1).expect("exchange dir"));
    let start = Instant::now();
    while !dir.join("go-addrs").exists() {
        anyhow::ensure!(start.elapsed() < Duration::from_secs(120), "no go-addrs");
        tokio::time::sleep(Duration::from_millis(200)).await;
    }
    let mut swarm = libp2p::SwarmBuilder::with_new_identity()
        .with_tokio()
        .with_tcp(tcp::Config::default(), noise::Config::new, yamux::Config::default)?
        .with_behaviour(|key| {
            let id = key.public().to_peer_id();
            let mut cfg = kad::Config::new(PROTO);
            cfg.set_query_timeout(Duration::from_secs(30));
            kad::Behaviour::with_config(id, MemoryStore::new(id), cfg)
        })?
        .with_swarm_config(|c| c.with_idle_connection_timeout(Duration::from_secs(120)))
        .build();
    swarm.behaviour_mut().set_mode(Some(kad::Mode::Server));
    swarm.listen_on("/ip4/127.0.0.1/tcp/0".parse()?)?;
    // INTEROP_EXTERNAL=1: the listen address is declared an external address (an application would confirm one via
    // identify/autonat), so that the provider announcement carries it
    if std::env::var("INTEROP_EXTERNAL").as_deref() == Ok("1") {
        loop {
            if let SwarmEvent::NewListenAddr { address, .. } = swarm.select_next_some().await {
                swarm.add_external_address(address);
                break;
            }
        }
    }
    let mut go_peers = Vec::new();
    for line in std::fs::read_to_string(dir.join("go-addrs"))?.lines() {
        let mut addr: Multiaddr = line.parse()?;
        let Some(Protocol::P2p(peer)) = addr.pop() else { continue };
        if !go_peers.contains(&peer) { go_peers.push(peer); }
        swarm.behaviour_mut().add_address(&peer, addr);
    }

    let id = swarm.behaviour_mut().get_closest_peers(PeerId::random());
    let r = wait_for(&mut swarm, id).await;
    let peers: Vec<PeerId> = r.iter().filter_map(|x| match x { QueryResult::GetClosestPeers(Ok(ok)) => Some(ok.peers.iter().map(|p| p.peer_id).collect::<Vec<_>>()), _ => None }).flatten().collect();
    println!("RUST closest peers={} go_peers_among_them={}", peers.len(), peers.iter().filter(|p| go_peers.contains(p)).count());

    let id = swarm.behaviour_mut().get_record(RecordKey::new(&"/v/go-key"));
    let r = wait_for(&mut swarm, id).await;
    let value = r.iter().find_map(|x| match x {
        QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(rec))) => Some(String::from_utf8_lossy(&rec.record.value).into_owned()),
        _ => None });
    println!("RUST get go-key value={value:?}");

    let id = swarm.behaviour_mut().put_record(Record::new(RecordKey::new(&"/v/rust-key"), b"rust-value".to_vec()), Quorum::One)?;
    let r = wait_for(&mut swarm, id).await;
    println!("RUST put rust-key ok={}", r.iter().any(|x| matches!(x, QueryResult::PutRecord(Ok(_)))));

    let id = swarm.behaviour_mut().start_providing(RecordKey::new(&mh("rust-content")))?;
    let r = wait_for(&mut swarm, id).await;
    println!("RUST provide rust-content ok={}", r.iter().any(|x| matches!(x, QueryResult::StartProviding(Ok(_)))));

    let id = swarm.behaviour_mut().get_providers(RecordKey::new(&mh("go-content")));
    let r = wait_for(&mut swarm, id).await;
    let providers: Vec<PeerId> = r.iter().filter_map(|x| match x {
        QueryResult::GetProviders(Ok(GetProvidersOk::FoundProviders { providers, .. })) => Some(providers.iter().copied().collect::<Vec<_>>()),
        _ => None }).flatten().collect();
    println!("RUST get-providers go-content go_provider_found={}", providers.contains(&go_peers[0]));

    std::fs::write(dir.join("rust-done"), format!("{}\n", swarm.local_peer_id()))?;
    // serve the Go nodes' queries until they are done
    let start = Instant::now();
    while !dir.join("go-done").exists() && start.elapsed() < Duration::from_secs(120) {
        let _ = tokio::time::timeout(Duration::from_millis(200), swarm.select_next_some()).await;
    }
    Ok(())
}

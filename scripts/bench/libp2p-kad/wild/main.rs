// [K8-3] A rust-libp2p Kademlia node on the public IPFS DHT for a while, built against the instrumented copy of
// upstream (instrument.py): bootstraps, lookups, record and provider queries, then the trigger counts.
use std::time::{Duration, Instant};

use futures::StreamExt;
use libp2p::{identity, kad, noise, swarm::{StreamProtocol, SwarmEvent}, tcp, yamux, PeerId};

const BOOTNODES: [&str; 4] = [
    "QmNnooDu7bfjPFoTZYxMNLWUQJyrVwtbZg5gBMjTezGAJN",
    "QmQCU2EcMqAqQPR2i9bChDtGNJchTbq5TbXJJ16u19uLTa",
    "QmbLHAnMoJPWSCR5Zhtx6BHJX9KiKNN6tpvbUcqanj75Nb",
    "QmcZf59bWwK5XFi76CZX8cbJ4BhTzzA3gU1ZjYZcYW3dwt",
];
// content ids with many providers on the IPFS network (unixfs empty directory, the go-ipfs readme directory, ...)
const CIDS: [&str; 4] = [
    "QmUNLLsPACCz1vLxQVkXqqLX5R1X345qqfHbsf67hvA3Nn",
    "QmQPeNsJPyVWPFDVHb9Yz8c9ksZBocmwCqRvbBHJ4Qd6uG",
    "QmPZ9gcCEpqKTo6aq61g2nXGUhM4iCL3ewB6LDXZCtioEB",
    "QmbFMke1KXqnYyBBWxB74N4c5SBnJMVAiMNRcGu6x1AwQH",
];

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    let secs: u64 = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(600);
    let key = identity::Keypair::generate_ed25519();
    let mut swarm = libp2p::SwarmBuilder::with_existing_identity(key)
        .with_tokio()
        .with_tcp(tcp::Config::default(), noise::Config::new, yamux::Config::default)?
        .with_dns()?
        .with_behaviour(|key| {
            let id = key.public().to_peer_id();
            let cfg = kad::Config::new(StreamProtocol::new("/ipfs/kad/1.0.0"));
            kad::Behaviour::with_config(id, kad::store::MemoryStore::new(id), cfg)
        })?
        .with_swarm_config(|c| c.with_idle_connection_timeout(Duration::from_secs(30)))
        .build();
    for p in BOOTNODES {
        swarm.behaviour_mut().add_address(&p.parse()?, "/dnsaddr/bootstrap.libp2p.io".parse()?);
    }
    let _ = swarm.behaviour_mut().bootstrap();
    let start = Instant::now();
    let mut tick = tokio::time::interval(Duration::from_secs(1));
    let (mut n, mut events, mut bootstraps) = (0u64, 0u64, 1u64);
    let mut last_boot = Instant::now();
    while start.elapsed() < Duration::from_secs(secs) {
        tokio::select! {
            _ = tick.tick() => {
                if swarm.behaviour_mut().iter_queries().count() < 24 {
                    match n % 3 {
                        0 => { swarm.behaviour_mut().get_closest_peers(PeerId::random()); }
                        1 => { swarm.behaviour_mut().get_record(kad::RecordKey::new(&format!("/pk/{}", PeerId::random()))); }
                        _ => {
                            let mh = bs58::decode(CIDS[(n as usize / 3) % CIDS.len()]).into_vec()?;
                            swarm.behaviour_mut().get_providers(kad::RecordKey::new(&mh));
                        }
                    }
                    n += 1;
                }
                if last_boot.elapsed() > Duration::from_secs(60) {
                    if swarm.behaviour_mut().bootstrap().is_ok() { bootstraps += 1; }
                    last_boot = Instant::now();
                }
            }
            ev = swarm.select_next_some() => {
                if let SwarmEvent::Behaviour(kad::Event::OutboundQueryProgressed { .. }) = ev { events += 1; }
            }
        }
    }
    println!("WILD run_secs={secs}");
    println!("WILD queries_started={n}");
    println!("WILD bootstraps_started={bootstraps}");
    println!("WILD query_progress_events={events}");
    print!("{}", libp2p::kad::wild::report());
    Ok(())
}

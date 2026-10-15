// Witnesses for KAD-14, KAD-15 and KAD-16 (found by the K3 refinement proof; see docs/ghost-log/libp2p/findings.md).
// Unmodified upstream crate, public API only, in-memory swarms, no identify.
use std::{num::NonZeroUsize, time::Duration};

use libp2p_identity::PeerId;
use libp2p_kad::{
    store::{MemoryStore, RecordStore},
    Behaviour, Config, Event, InboundRequest, Mode, ProviderRecord, RecordKey, PROTOCOL_NAME,
};
use libp2p_swarm::{Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;

type Kad = Behaviour<MemoryStore>;

fn kad_with(k: libp2p_identity::Keypair, factor: Option<usize>) -> Kad {
    let local = k.public().to_peer_id();
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_periodic_bootstrap_interval(None);
    if let Some(f) = factor {
        cfg.set_replication_factor(NonZeroUsize::new(f).unwrap());
    }
    Behaviour::with_config(local, MemoryStore::new(local), cfg)
}

/// A server-mode swarm and its listen address (as text: the address type is not re-exported here).
async fn server(factor: Option<usize>) -> (Swarm<Kad>, String) {
    let mut s = Swarm::new_ephemeral_tokio(move |k| kad_with(k, factor));
    let (addr, _) = s.listen().with_memory_addr_external().await;
    s.behaviour_mut().set_mode(Some(Mode::Server));
    (s, addr.to_string())
}

/// KAD-14: a FIND_NODE reply has up to K_VALUE (20) closer peers whatever the configured replication factor.
async fn kad14(factor: usize) {
    let (mut x, _) = server(None).await;
    let (mut y, yaddr) = server(Some(factor)).await;
    let yid = *y.local_peer_id();
    for n in 0..10u64 {
        y.behaviour_mut().add_address(&PeerId::random(), format!("/memory/{}", 7_000_000 + n).parse().unwrap());
    }
    x.behaviour_mut().add_address(&yid, yaddr.parse().unwrap());
    x.connect(&mut y).await;
    x.behaviour_mut().get_closest_peers(PeerId::random());
    let mut seen = None;
    let deadline = tokio::time::sleep(Duration::from_secs(5));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            _ = x.next_swarm_event() => {}
            ev = y.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::InboundRequest { request: InboundRequest::FindNode { num_closer_peers } }) = ev {
                    seen = Some(num_closer_peers);
                    break;
                }
            }
        }
    }
    println!("KAD14 factor={factor}: peers_in_table=10 find_node_reply_closer_peers={seen:?}");
}

/// KAD-15: a publication started by `start_providing` still announces the node after `stop_providing`.
async fn kad15(stop: bool) {
    let (mut x, _) = server(None).await;
    let (mut y, yaddr) = server(None).await;
    let (xid, yid) = (*x.local_peer_id(), *y.local_peer_id());
    x.behaviour_mut().add_address(&yid, yaddr.parse().unwrap());
    x.connect(&mut y).await;
    let key = RecordKey::new(&b"kad15".to_vec());
    x.behaviour_mut().start_providing(key.clone()).unwrap();
    if stop {
        x.behaviour_mut().stop_providing(&key);
    }
    let mut announced = false;
    let deadline = tokio::time::sleep(Duration::from_secs(5));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            _ = x.next_swarm_event() => {}
            ev = y.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::InboundRequest { request: InboundRequest::AddProvider { .. } }) = ev {
                    announced = true;
                    break;
                }
            }
        }
    }
    let stored_at_y = y.behaviour_mut().store_mut().providers(&key).iter().any(|p| p.provider == xid);
    let x_provides = x.behaviour_mut().store_mut().provided().any(|p| p.key == key);
    println!("KAD15 stop_providing={stop}: x_still_provides={x_provides} add_provider_reached_y={announced} y_stores_x_as_provider={stored_at_y}");
}

/// KAD-16: a GET_PROVIDERS reply's providers become lookup candidates, which the querier then contacts.
async fn kad16(with_provider: bool) {
    let (mut x, _) = server(None).await;
    let (mut y, yaddr) = server(None).await;
    let (mut p, paddr) = server(None).await;
    let (yid, pid) = (*y.local_peer_id(), *p.local_peer_id());
    let key = RecordKey::new(&b"kad16".to_vec());
    if with_provider {
        y.behaviour_mut().store_mut().add_provider(ProviderRecord::new(key.clone(), pid, vec![paddr.parse().unwrap()])).unwrap();
    }
    x.behaviour_mut().add_address(&yid, yaddr.parse().unwrap());
    x.connect(&mut y).await;
    x.behaviour_mut().get_providers(key);
    let mut p_asked = false;
    let deadline = tokio::time::sleep(Duration::from_secs(5));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            _ = x.next_swarm_event() => {}
            _ = y.next_swarm_event() => {}
            ev = p.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::InboundRequest { request: InboundRequest::GetProvider { .. } }) = ev {
                    p_asked = true;
                    break;
                }
            }
        }
    }
    println!("KAD16 y_returns_provider_p={with_provider}: p_not_among_closer_peers=true p_sent_get_providers={p_asked}");
}

#[tokio::main]
async fn main() {
    kad14(20).await;
    kad14(3).await;
    kad15(false).await;
    kad15(true).await;
    kad16(false).await;
    kad16(true).await;
}

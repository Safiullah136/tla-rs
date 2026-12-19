// KAD-17 witness: a client-mode peer that a server-mode node dialed enters the node's routing table as soon
// as it opens a Kademlia stream on that connection (handler.rs, `on_fully_negotiated_inbound` marks the
// protocol supported; the behaviour inserts the dialed address). Unmodified upstream crate, public API only,
// two in-memory swarms, no identify; see docs/ghost-log/libp2p/findings.md, KAD-17.
use std::time::Duration;

use libp2p_identity::PeerId;
use libp2p_kad::{store::MemoryStore, Behaviour, Config, Event, GetClosestPeersError, Mode, QueryResult,
    PROTOCOL_NAME};
use libp2p_swarm::{Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;

type Kad = Behaviour<MemoryStore>;

fn kad(k: libp2p_identity::Keypair) -> Kad {
    let local = k.public().to_peer_id();
    Behaviour::with_config(local, MemoryStore::new(local), Config::new(PROTOCOL_NAME))
}

fn in_table(s: &mut Swarm<Kad>, p: &PeerId) -> bool {
    s.behaviour_mut().kbuckets().any(|b| b.iter().any(|e| e.node.key.preimage() == p))
}

/// Drive both swarms for `d`, returning the peers `x` reported as added to its routing table.
async fn drive(x: &mut Swarm<Kad>, c: &mut Swarm<Kad>, d: Duration) -> Vec<PeerId> {
    let mut added = vec![];
    let deadline = tokio::time::sleep(d);
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => return added,
            ev = x.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::RoutingUpdated { peer, .. }) = ev { added.push(peer) }
            }
            _ = c.next_swarm_event() => {}
        }
    }
}

async fn run(case: &str, c_mode: Mode, c_queries: bool) {
    let mut x = Swarm::new_ephemeral_tokio(kad);
    let mut c = Swarm::new_ephemeral_tokio(kad);
    let (xaddr, _) = x.listen().with_memory_addr_external().await;
    c.listen().with_memory_addr_external().await;
    x.behaviour_mut().set_mode(Some(Mode::Server));
    c.behaviour_mut().set_mode(Some(c_mode));
    let (xid, cid) = (*x.local_peer_id(), *c.local_peer_id());

    // X dials C (X's endpoint is the dialer, carrying C's address).
    x.connect(&mut c).await;
    if c_queries {
        // C learns X and uses the connection for a lookup of its own: an outbound Kademlia stream to X (the
        // address also schedules C's automatic bootstrap, another lookup over the same connection). In the
        // silent control C knows no peer and sends nothing.
        c.behaviour_mut().add_address(&xid, xaddr);
        c.behaviour_mut().get_closest_peers(PeerId::random());
    }
    let added = drive(&mut x, &mut c, Duration::from_secs(2)).await;
    let c_in_x = in_table(&mut x, &cid);

    // X now uses its table: a lookup from X contacts C, which refuses Kademlia in client mode.
    x.behaviour_mut().get_closest_peers(PeerId::random());
    let mut x_lookup = String::from("none");
    let deadline = tokio::time::sleep(Duration::from_secs(5));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            ev = x.next_swarm_event() => match ev {
                SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                    result: QueryResult::GetClosestPeers(r), step, ..
                }) if step.last => {
                    x_lookup = match r {
                        Ok(ok) => format!("ok:{}", ok.peers.len()),
                        Err(GetClosestPeersError::Timeout { peers, .. }) => format!("timeout:{}", peers.len()),
                    };
                    break;
                }
                _ => {}
            },
            _ = c.next_swarm_event() => {}
        }
    }
    println!(
        "CLIENT_MODE {case}: c_mode={:?} c_queried={c_queries} routing_updated_c={} c_in_x_table={c_in_x} \
         x_lookup={x_lookup} c_mode_now={:?}",
        c_mode,
        added.contains(&cid),
        c.behaviour().mode()
    );
}

#[tokio::main]
async fn main() {
    run("control_client_silent", Mode::Client, false).await;
    run("control_server_queries", Mode::Server, true).await;
    run("client_queries", Mode::Client, true).await;
}

// KAD-13 witness: a record or provider TTL accepted by the public `Config::set_record_ttl` /
// `Config::set_provider_record_ttl` lets any remote peer panic the node with an ordinary PUT_VALUE or
// ADD_PROVIDER request (behaviour.rs `record_received`: `now + exp_decrease(ttl, ..)`; `provider_received`:
// `Instant::now() + ttl`). Unmodified upstream crate, public API only, two in-memory swarms; see
// docs/ghost-log/libp2p/findings.md, KAD-13. The `local_*` cases call `put_record` / `put_record_to` with the
// same TTL, without a swarm.
use std::time::Duration;

use libp2p_identify as identify;
use libp2p_identity::Keypair;
use libp2p_kad::{
    store::MemoryStore, Behaviour, Config, Event, InboundRequest, Quorum, Record, RecordKey, PROTOCOL_NAME,
};
use libp2p_swarm::{NetworkBehaviour, Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;

#[derive(NetworkBehaviour)]
#[behaviour(prelude = "libp2p_swarm::derive_prelude")]
struct Node {
    identify: identify::Behaviour,
    kad: Behaviour<MemoryStore>,
}

fn node(k: Keypair, record_ttl: Option<Duration>, provider_ttl: Option<Duration>) -> Node {
    let local = k.public().to_peer_id();
    let mut cfg = Config::new(PROTOCOL_NAME);
    if let Some(t) = record_ttl {
        cfg.set_record_ttl(Some(t));
    }
    if let Some(t) = provider_ttl {
        cfg.set_provider_record_ttl(Some(t));
    }
    Node {
        identify: identify::Behaviour::new(identify::Config::new("/witness/1".into(), k.public())),
        kad: Behaviour::with_config(local, MemoryStore::new(local), cfg),
    }
}

async fn run(case: &str, record_ttl: Option<Duration>, provider_ttl: Option<Duration>, provide: bool) {
    let mut x = Swarm::new_ephemeral_tokio(|k| node(k, record_ttl, provider_ttl));
    let mut b = Swarm::new_ephemeral_tokio(|k| node(k, None, None));
    x.listen().with_memory_addr_external().await;
    let xid = *x.local_peer_id();

    // B dials X; identify confirms Kademlia; B inserts X into its routing table.
    b.connect(&mut x).await;
    // X reports when the PUT_VALUE / ADD_PROVIDER request has been processed (`Event::InboundRequest`,
    // emitted after the expiry is computed; the lookup's FIND_NODE requests before it are skipped).
    let x_task = tokio::spawn(async move {
        loop {
            if let SwarmEvent::Behaviour(NodeEvent::Kad(Event::InboundRequest {
                request: InboundRequest::PutRecord { .. } | InboundRequest::AddProvider { .. },
            })) = x.next_swarm_event().await
            {
                return;
            }
        }
    });
    b.wait(|e| match e {
        SwarmEvent::Behaviour(NodeEvent::Kad(Event::RoutingUpdated { peer, .. })) if peer == xid => Some(()),
        _ => None,
    })
    .await;

    // B sends an ordinary request; X is its closest (only) peer.
    let key = RecordKey::new(&b"witness-key");
    if provide {
        b.behaviour_mut().kad.start_providing(key).unwrap();
    } else {
        b.behaviour_mut().kad.put_record(Record::new(key, b"v".to_vec()), Quorum::One).unwrap();
    }
    let b_task = tokio::spawn(async move { b.loop_on_next().await });
    let outcome = tokio::time::timeout(Duration::from_secs(10), x_task).await;
    b_task.abort();
    match outcome {
        Ok(Err(e)) => println!("REMOTE_TTL {case}: x_panicked={}", e.is_panic()),
        Ok(Ok(())) => println!("REMOTE_TTL {case}: x_panicked=false x_received_request=true"),
        Err(_) => println!("REMOTE_TTL {case}: x_panicked=false x_received_request=false (10 s)"),
    }
}

/// The same record TTL on a local call: `put_record` and `put_record_to` compute `Instant::now() + ttl`.
fn local(case: &str, record_ttl: Option<Duration>, to: bool) {
    let k = Keypair::generate_ed25519();
    let mut n = node(k, record_ttl, None);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let rec = Record::new(RecordKey::new(&b"witness-key"), b"v".to_vec());
        if to {
            n.kad.put_record_to(rec, std::iter::empty(), Quorum::One);
        } else {
            n.kad.put_record(rec, Quorum::One).unwrap();
        }
    }));
    println!("REMOTE_TTL {case}: panicked={}", r.is_err());
}

#[tokio::main]
async fn main() {
    local("local_put_record_default", None, false);
    local("local_put_record_ttl_max", Some(Duration::MAX), false);
    local("local_put_record_to_ttl_max", Some(Duration::MAX), true);
    run("record_control_default", None, None, false).await;
    run("record_ttl_max", Some(Duration::MAX), None, false).await;
    run("provider_control_default", None, None, true).await;
    run("provider_ttl_max", None, Some(Duration::MAX), true).await;
}

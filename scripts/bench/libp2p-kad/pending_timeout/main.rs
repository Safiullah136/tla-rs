// KAD-12 witness: a bucket pending timeout accepted by the public `Config::set_kbucket_pending_timeout`
// panics the node when a confirmed peer meets a full bucket (kbucket/bucket.rs, `Instant::now() +
// self.pending_timeout`). Unmodified upstream crate, public API only, two in-memory swarms; see
// docs/ghost-log/libp2p/findings.md, KAD-12.
use std::time::Duration;

use libp2p_identify as identify;
use libp2p_identity::{Keypair, PeerId};
use libp2p_kad::{store::MemoryStore, Behaviour, Config, Event, KBucketKey, PROTOCOL_NAME};
use libp2p_swarm::{NetworkBehaviour, Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;

#[derive(NetworkBehaviour)]
#[behaviour(prelude = "libp2p_swarm::derive_prelude")]
struct Node {
    identify: identify::Behaviour,
    kad: Behaviour<MemoryStore>,
}

fn node(k: Keypair, pending_timeout: Option<Duration>) -> Node {
    let local = k.public().to_peer_id();
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_kbucket_size(std::num::NonZeroUsize::new(1).unwrap());
    if let Some(t) = pending_timeout {
        cfg.set_kbucket_pending_timeout(t);
    }
    Node {
        identify: identify::Behaviour::new(identify::Config::new("/witness/1".into(), k.public())),
        kad: Behaviour::with_config(local, MemoryStore::new(local), cfg),
    }
}

fn bucket(local: &PeerId, p: &PeerId) -> Option<u32> {
    KBucketKey::from(*local).distance(&KBucketKey::from(*p)).ilog2()
}

async fn run(case: &str, pending_timeout: Option<Duration>) {
    let mut x = Swarm::new_ephemeral_tokio(|k| node(k, pending_timeout));
    let mut b = Swarm::new_ephemeral_tokio(|k| node(k, None));
    b.listen().with_memory_addr_external().await;
    let (xid, bid) = (*x.local_peer_id(), *b.local_peer_id());

    // Fill B's bucket (size 1) at X with a disconnected peer A.
    let a = loop {
        let a = PeerId::random();
        if bucket(&xid, &a) == bucket(&xid, &bid) {
            break a;
        }
    };
    x.behaviour_mut().kad.add_address(&a, "/memory/1".parse().unwrap());

    // X dials B; identify confirms that B speaks Kademlia; X tries to insert B as connected.
    x.connect(&mut b).await;
    tokio::spawn(b.loop_on_next());
    let handle = tokio::spawn(async move {
        loop {
            if let SwarmEvent::Behaviour(NodeEvent::Kad(Event::PendingRoutablePeer { peer, .. })) =
                x.next_swarm_event().await
            {
                return peer;
            }
        }
    });
    match tokio::time::timeout(Duration::from_secs(20), handle).await {
        Ok(Ok(peer)) => println!("PENDING_TIMEOUT {case}: panicked=false pending_peer_is_b={}", peer == bid),
        Ok(Err(e)) => println!("PENDING_TIMEOUT {case}: panicked={}", e.is_panic()),
        Err(_) => println!("PENDING_TIMEOUT {case}: timeout"),
    }
}

#[tokio::main]
async fn main() {
    run("control_default", None).await;
    run("max", Some(Duration::MAX)).await;
}

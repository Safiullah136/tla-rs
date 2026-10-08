// [O-K1] The stall of disjoint lookups (docs/ghost-log/libp2p/roadmap.md §0.1, evidence/k7-2d-stall.txt): the perf
// workload's 30-node ring with disjoint paths, lookups one at a time, each lookup's duration and stats printed
// (`DONE q ms= .. SLOW` over 1 s), with the connection events. Build it against a rust-libp2p tree carrying
// kdbg.diff (prints, tagged KDBG, of each request, response, query error, closed connection and dial failure with
// the local peer id, and in the disjoint iterator of an outcome no path took, DJ-LOST, and of a path joining a peer
// whose outcome is still `Waiting`, DJ-JOINWAIT). kg38fix.diff is the fix that removes the stall. Cargo.toml as in
// perf/run.sh plus `tracing-subscriber = { version = "0.3", features = ["env-filter"] }`; REPS runs, RUST_LOG.
use std::time::{Duration, Instant};
use libp2p_identity::PeerId;
use libp2p_kad::{store::MemoryStore, Behaviour, Config, Mode, PROTOCOL_NAME};
use libp2p_swarm::{Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;

#[tokio::main]
async fn main() {
    let _ = tracing_subscriber::fmt().with_env_filter(tracing_subscriber::EnvFilter::from_default_env())
        .with_writer(std::io::stderr).with_timer(tracing_subscriber::fmt::time::uptime()).try_init();
    let reps: usize = std::env::var("REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(5);
    for r in 0..reps {
        eprintln!("=== RUN {r}");
        let mut swarms: Vec<Swarm<Behaviour<MemoryStore>>> = Vec::new();
        let mut addrs = Vec::new();
        for _ in 0..30 {
            let mut s = Swarm::new_ephemeral_tokio(|k| {
                let local = k.public().to_peer_id();
                let mut cfg = Config::new(PROTOCOL_NAME);
                cfg.set_periodic_bootstrap_interval(None);
                cfg.disjoint_query_paths(true);
                Behaviour::with_config(local, MemoryStore::new(local), cfg)
            });
            let (a, _) = s.listen().with_memory_addr_external().await;
            s.behaviour_mut().set_mode(Some(Mode::Server));
            addrs.push(a);
            swarms.push(s);
        }
        let ids: Vec<PeerId> = swarms.iter().map(|s| *s.local_peer_id()).collect();
        for (i, id) in ids.iter().enumerate() { eprintln!("NODE {i} {id}"); }
        for i in 0..30 { for j in [(i + 1) % 30, (i + 29) % 30] { let a = addrs[j].clone(); swarms[i].behaviour_mut().add_address(&ids[j], a); } }
        let t0 = Instant::now();
        for q in 0..60 {
            let who = q % 30;
            let t_q = Instant::now();
            let qid = swarms[who].behaviour_mut().get_closest_peers(PeerId::random());
            eprintln!("LOOKUP {q} node={who} qid={qid:?} t={:?}", t0.elapsed());
            let deadline = Instant::now() + Duration::from_secs(20);
            'wait: loop {
                if Instant::now() > deadline { break; }
                let futs = swarms.iter_mut().enumerate().map(|(i, s)| Box::pin(async move { (i, s.next_swarm_event().await) }));
                let ((i, ev), _, _) = futures::future::select_all(futs).await;
                match &ev {
                    SwarmEvent::ConnectionClosed { peer_id, cause, .. } => eprintln!("EV node={i} closed peer={peer_id} cause={cause:?} t={:?}", t0.elapsed()),
                    SwarmEvent::ConnectionEstablished { peer_id, .. } => eprintln!("EV node={i} established peer={peer_id} t={:?}", t0.elapsed()),
                    SwarmEvent::OutgoingConnectionError { peer_id, error, .. } => eprintln!("EV node={i} dialerr peer={peer_id:?} err={error} t={:?}", t0.elapsed()),
                    _ => {}
                }
                if i == who {
                    if let SwarmEvent::Behaviour(libp2p_kad::Event::OutboundQueryProgressed { id, step, stats, .. }) = ev {
                        if id == qid && step.last {
                            let ms = t_q.elapsed().as_millis();
                            eprintln!("DONE {q} ms={ms} stats req={} ok={} fail={}{}", stats.num_requests(), stats.num_successes(), stats.num_failures(), if ms > 1000 { " SLOW" } else { "" });
                            break 'wait;
                        }
                    }
                }
            }
        }
    }
}

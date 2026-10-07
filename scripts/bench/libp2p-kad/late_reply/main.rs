// KAD-18 witness (failure-log #31): a GET_VALUE reply that arrives after a dial failure has failed its candidate is still
// reported as a found record. X asks Y for a record; while the request is in flight (Y not yet polled), a dial to Y at
// an unreachable address fails, and the behaviour fails Y in every query (`on_dial_failure`); Y's reply then arrives
// and X reports `FoundRecord` from Y, with Y counted as failed. A third swarm Z, asked too and never polled, keeps the
// query running. Unmodified upstream crate, public API only, two
// in-memory swarms; see docs/ghost-log/libp2p/findings.md, KAD-18.
use std::time::Duration;

use libp2p_identity::PeerId;
use libp2p_kad::{
    store::{MemoryStore, RecordStore},
    Behaviour, Config, Event, GetRecordOk, Mode, QueryResult, Record, RecordKey, PROTOCOL_NAME,
};
use libp2p_swarm::{dial_opts::{DialOpts, PeerCondition}, Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;

type Kad = Behaviour<MemoryStore>;

fn kad(k: libp2p_identity::Keypair) -> Kad {
    let local = k.public().to_peer_id();
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_periodic_bootstrap_interval(None);
    Behaviour::with_config(local, MemoryStore::new(local), cfg)
}

/// Drive `s` alone for `d`; the events it yields.
async fn drive_one(s: &mut Swarm<Kad>, d: Duration) -> Vec<SwarmEvent<Event>> {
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

async fn run(case: &str, bad_dial: bool) {
    let mut x = Swarm::new_ephemeral_tokio(kad);
    let mut y = Swarm::new_ephemeral_tokio(kad);
    // Z keeps the query running: it is asked too and never polled, so its request stays in flight.
    let mut z = Swarm::new_ephemeral_tokio(kad);
    let (zaddr, _) = z.listen().with_memory_addr_external().await;
    z.behaviour_mut().set_mode(Some(Mode::Server));
    let zid = *z.local_peer_id();
    let (yaddr, _) = y.listen().with_memory_addr_external().await;
    x.listen().with_memory_addr_external().await;
    x.behaviour_mut().set_mode(Some(Mode::Server));
    y.behaviour_mut().set_mode(Some(Mode::Server));
    let yid = *y.local_peer_id();
    let key = RecordKey::new(&b"late-reply".to_vec());
    y.behaviour_mut().store_mut().put(Record::new(key.clone(), b"v".to_vec())).unwrap();
    x.behaviour_mut().add_address(&yid, yaddr);
    x.behaviour_mut().add_address(&zid, zaddr);
    x.connect(&mut y).await;
    x.connect(&mut z).await;

    // X asks Y; Y is not polled, so the request stays in flight.
    let qid = x.behaviour_mut().get_record(key.clone());
    let _ = drive_one(&mut x, Duration::from_millis(300)).await;

    let mut dial_failed = false;
    if bad_dial {
        // A dial to Y at an unreachable address fails while the connection to Y is up.
        let r = x.dial(
            DialOpts::peer_id(yid)
                .addresses(vec!["/memory/4242424242".parse().unwrap()])
                .condition(PeerCondition::Always)
                .build(),
        );
        let evs = drive_one(&mut x, Duration::from_millis(300)).await;
        dial_failed = r.is_err()
            || evs.iter().any(|e| matches!(e, SwarmEvent::OutgoingConnectionError { peer_id: Some(p), .. } if *p == yid));
    }

    // Now Y answers.
    let mut found_from_y = false;
    let mut failures = 0;
    let mut successes = 0;
    let deadline = tokio::time::sleep(Duration::from_secs(5));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            ev = x.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::OutboundQueryProgressed { id, result: QueryResult::GetRecord(r), stats, .. }) = ev {
                    if id == qid {
                        if let Ok(GetRecordOk::FoundRecord(pr)) = r {
                            found_from_y = pr.peer == Some(yid);
                            failures = stats.num_failures();
                            successes = stats.num_successes();
                            break;
                        }
                    }
                }
            }
            _ = y.next_swarm_event() => {}
        }
    }
    println!("LATE_REPLY {case}: dial_failed={dial_failed} found_from_y={found_from_y} failures={failures} successes={successes}");
}

#[tokio::main]
async fn main() {
    run("control_no_dial_failure", false).await;
    run("dial_failure_in_flight", true).await;
    let _ = PeerId::random();
}

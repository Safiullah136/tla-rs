// KAD-04 case D witness (failure-log #34): the record job publishes a snapshot copy of a record that was replaced
// after the snapshot. X holds 11 records; 90 queries to a silent peer Z occupy the jobs' capacity (100 queries), so
// the replication run that snapshots the 11 records can start only 10 publications. X then replaces every record
// with a new value; when Z's queries time out, the job publishes its 11th snapshot copy, with the old value, to Y.
// Unmodified upstream crate, public API only, three in-memory swarms; see docs/ghost-log/libp2p/findings.md, KAD-04.
use std::{collections::HashSet, time::Duration};

use libp2p_kad::{
    store::{MemoryStore, RecordStore},
    Behaviour, BucketInserts, Config, Event, InboundRequest, Mode, Quorum, Record, RecordKey, StoreInserts, PROTOCOL_NAME,
};
use libp2p_swarm::{Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;

type Kad = Behaviour<MemoryStore>;

fn kad(k: libp2p_identity::Keypair, jobs: bool, filter: bool) -> Kad {
    let local = k.public().to_peer_id();
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_periodic_bootstrap_interval(None);
    cfg.set_query_timeout(Duration::from_secs(3));
    cfg.set_publication_interval(None);
    cfg.set_replication_interval(if jobs { Some(Duration::from_secs(1)) } else { None });
    if filter {
        cfg.set_record_filtering(StoreInserts::FilterBoth);
    }
    if jobs {
        // X's table holds only what the test adds (Y): Z, connected but silent, must not join the lookups
        cfg.set_kbucket_inserts(BucketInserts::Manual);
    }
    Behaviour::with_config(local, MemoryStore::new(local), cfg)
}

const OLD: &[u8] = b"old";
const NEW: &[u8] = b"new";

async fn run(replace: bool) {
    let mut x = Swarm::new_ephemeral_tokio(|k| kad(k, true, false));
    let mut y = Swarm::new_ephemeral_tokio(|k| kad(k, false, true));
    let mut z = Swarm::new_ephemeral_tokio(|k| kad(k, false, false));
    let (yaddr, _) = y.listen().with_memory_addr_external().await;
    z.listen().with_memory_addr_external().await;
    for s in [&mut x, &mut y, &mut z] {
        s.behaviour_mut().set_mode(Some(Mode::Server));
    }
    let (yid, zid) = (*y.local_peer_id(), *z.local_peer_id());
    x.behaviour_mut().add_address(&yid, yaddr);
    x.connect(&mut y).await;
    x.connect(&mut z).await; // Z is never polled again: requests to it hang until the query timeout

    let keys: Vec<RecordKey> = (0..11u8).map(|i| RecordKey::new(&vec![b'k', i])).collect();
    for k in &keys {
        x.behaviour_mut().store_mut().put(Record::new(k.clone(), OLD.to_vec())).unwrap();
    }
    for i in 0..90u32 {
        let filler = Record::new(RecordKey::new(&i.to_be_bytes().to_vec()), b"filler".to_vec());
        x.behaviour_mut().put_record_to(filler, std::iter::once(zid), Quorum::One);
    }

    // Phase 1: X alone (Y not polled, so the publications' lookups wait): the replication run snapshots the 11
    // records and starts the 10 publications the capacity allows.
    let deadline = tokio::time::sleep(Duration::from_millis(1800));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            _ = x.next_swarm_event() => {}
        }
    }
    let queries_at_replacement = x.behaviour_mut().iter_queries().count();

    // Phase 2: every record is replaced; the job's last snapshot copy goes out once capacity frees.
    if replace {
        for k in &keys {
            x.behaviour_mut().store_mut().put(Record::new(k.clone(), NEW.to_vec())).unwrap();
        }
    }
    let mut seen: HashSet<Vec<u8>> = HashSet::new(); // the first PUT of each key: the snapshot run's
    let mut late_old = 0;
    let mut late_new = 0;
    let deadline = tokio::time::sleep(Duration::from_secs(4));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            _ = x.next_swarm_event() => {}
            ev = y.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::InboundRequest { request: InboundRequest::PutRecord { record: Some(r), .. } }) = ev {
                    if keys.contains(&r.key) && !seen.contains(&r.key.to_vec()) {
                        seen.insert(r.key.to_vec());
                        if r.value == OLD { late_old += 1 } else { late_new += 1 }
                    }
                }
            }
        }
    }
    let x_values_now: HashSet<Vec<u8>> = keys.iter().map(|k| x.behaviour_mut().store_mut().get(k).unwrap().value.clone()).collect();
    println!(
        "STALE_REPUBLISH replaced={replace}: queries_in_pool_at_replacement={queries_at_replacement} (90 to Z + the run's \
         publications) x_store_values_after={:?} first_put_per_key_old_value={late_old} first_put_per_key_new_value={late_new}",
        x_values_now.iter().map(|v| String::from_utf8_lossy(v).into_owned()).collect::<Vec<_>>()
    );
}

#[tokio::main]
async fn main() {
    run(false).await;
    run(true).await;
}

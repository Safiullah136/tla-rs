// KAD-11 witness: job intervals accepted by the public `Config` setters panic inside the
// periodic jobs (jobs.rs). Unmodified upstream crate, public API only; see
// docs/ghost-log/libp2p/findings.md, KAD-11.
use std::{panic, task::Context, time::Duration};

use futures::task::noop_waker_ref;
use libp2p_identity::PeerId;
use libp2p_kad::{store::MemoryStore, Behaviour, Config, PROTOCOL_NAME};
use libp2p_swarm::NetworkBehaviour;

fn run(case: &str, configure: fn(&mut Config)) {
    let local = PeerId::random();
    let mut config = Config::new(PROTOCOL_NAME);
    config
        .set_replication_interval(None)
        .set_publication_interval(None)
        .set_provider_publication_interval(None)
        .set_periodic_bootstrap_interval(None);
    configure(&mut config);
    let result = panic::catch_unwind(panic::AssertUnwindSafe(|| {
        let mut node = Behaviour::with_config(local, MemoryStore::new(local), config);
        let mut cx = Context::from_waker(noop_waker_ref());
        let _ = node.poll(&mut cx);
    }));
    println!("JOB_INTERVAL {case}: construct_or_first_poll_panicked={}", result.is_err());
}

fn main() {
    run("control_none", |_| {});
    run("replication", |c| { c.set_replication_interval(Some(Duration::ZERO)); });
    run("publication", |c| { c.set_publication_interval(Some(Duration::ZERO)); });
    run("provider_publication", |c| { c.set_provider_publication_interval(Some(Duration::ZERO)); });
    run("replication_max", |c| { c.set_replication_interval(Some(Duration::MAX)); });
    run("provider_publication_max", |c| { c.set_provider_publication_interval(Some(Duration::MAX)); });
}

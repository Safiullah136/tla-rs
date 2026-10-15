// Witness: a periodic bootstrap interval accepted by the public `Config::set_periodic_bootstrap_interval`
// panics `Behaviour::with_config` under futures-timer 3.0.3 (upstream's lock), whose `Delay::new` computes
// `Instant::now() + dur`; futures-timer 3.0.4 saturates instead. Unmodified upstream crate, public API only;
// see docs/ghost-log/libp2p/findings.md, KAD-11.
use std::{panic, time::Duration};

use libp2p_identity::PeerId;
use libp2p_kad::{store::MemoryStore, Behaviour, Config, PROTOCOL_NAME};

fn run(case: &str, interval: Option<Duration>) {
    let local = PeerId::random();
    let mut config = Config::new(PROTOCOL_NAME);
    config.set_periodic_bootstrap_interval(interval);
    let result = panic::catch_unwind(panic::AssertUnwindSafe(|| {
        let _node = Behaviour::with_config(local, MemoryStore::new(local), config);
    }));
    println!("BOOTSTRAP_INTERVAL {case}: construct_panicked={}", result.is_err());
}

fn main() {
    run("default_5min", Some(Duration::from_secs(300)));
    run("max", Some(Duration::MAX));
}

use crate::libp2p_kad::{correlation::Allocator, phases::{Lifecycle, Stage}};

pub fn run() {
    let mut pool = Allocator::new();
    for stage in [Stage::PutDiscovery, Stage::ProviderDiscovery] {
        let mut query = Lifecycle::new(&mut pool, stage);
        let first = query.token;
        assert!(query.accepts(first));
        assert!(query.finish_phase(&mut pool, false, 0));
        assert_eq!(query.token.query, first.query);
        assert!(!query.accepts(first));
        assert!(query.accepts(query.token));
        assert_eq!(query.stage, if stage == Stage::PutDiscovery { Stage::PutStore } else { Stage::ProviderSend });
        let last = query.token;
        assert!(!query.finish_phase(&mut pool, false, 0));
        assert_eq!(query.stage, Stage::Done);
        assert!(!query.accepts(last));
    }
    for stage in [Stage::BootstrapStart, Stage::Closest, Stage::GetRecord, Stage::GetProviders, Stage::PutDiscovery, Stage::ProviderDiscovery] {
        let mut query = Lifecycle::new(&mut pool, stage);
        let token = query.token;
        assert!(!query.finish_phase(&mut pool, true, 255));
        assert_eq!(query.stage, Stage::Done);
        assert!(!query.accepts(token));
    }
    for refreshes in [0, 1, 2, 254, 255] {
        let mut query = Lifecycle::new(&mut pool, Stage::BootstrapStart);
        let public_id = query.token.query;
        let mut previous = query.token;
        assert_eq!(query.finish_phase(&mut pool, false, refreshes), refreshes > 0);
        for remaining in (0..refreshes).rev() {
            assert_eq!(query.stage, Stage::BootstrapRefresh { remaining });
            assert!(!query.accepts(previous));
            assert_eq!(query.token.query, public_id);
            previous = query.token;
            assert_eq!(query.finish_phase(&mut pool, remaining % 2 == 0, 0), remaining > 0);
        }
        assert_eq!(query.stage, Stage::Done);
        assert!(!query.accepts(previous));
    }
    let first = Lifecycle::new(&mut pool, Stage::GetRecord);
    let second = Lifecycle::new(&mut pool, Stage::GetRecord);
    assert!(!first.accepts(second.token) && !second.accepts(first.token));
    println!("phase lifecycle smoke: fresh continuations, timeout branches, terminal rejection, bounded bootstrap refresh and query isolation passed");
}

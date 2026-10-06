//! Reachable positive/negative histories against the actual Verus model.
//! These prove nonvacuity and boundary behavior; they are not upstream execution.
use vstd::prelude::*;
use crate::TiKV::model::*;
use crate::TiKV::safety::*;

verus! {

spec fn config() -> Config {
    Map::empty()
        .insert(1, Intent { primary: 10, keys: Set::empty().insert(10).insert(20),
            data_keys: Set::empty().insert(10).insert(20), initial_floor: 2 })
        .insert(2, Intent { primary: 20, keys: Set::empty().insert(20),
            data_keys: Set::empty().insert(20), initial_floor: 3 })
}

proof fn advance(c: Config, s: State, a: Action) -> (n: State)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures n == apply(c, s, a), inv(c, n),
{
    step_safe(c, s, a);
    apply(c, s, a)
}

proof fn lazy_secondaries_and_delayed_commit()
{
    let c = config();
    assert(config_ok(c));
    init_safe(c);
    let s = advance(c, initial(), Action::Begin { txn: 1 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 10 });
    assert(c[1].keys.contains(20) && !owns(s, 1, 20));
    assert(!all_locked(c, s, 1));
    assert(!enabled(c, s, Action::IssueCommit { txn: 1, ts: 3 }));
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 20 });
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 3 });
    let s = advance(c, s, Action::Snapshot { ts: 4 });
    let old = Read { ts: 4, key: 20, writer: 0 };
    assert(!enabled(c, s, Action::ReadKey { read: old }));
    assert(!enabled(c, s, Action::ResolveCommit { txn: 1, key: 20 }));
    let s = advance(c, s, Action::CommitPrimary { txn: 1 });
    assert(s.commits[1] == 3 && owns(s, 1, 20) && !s.installed.contains((1, 20)));
    assert(!enabled(c, s, Action::ReadKey { read: old }));
    // Even a true primary decision is insufficient until status evidence is sent.
    assert(!enabled(c, s, Action::ResolveCommit { txn: 1, key: 20 }));
    let r = Read { ts: 4, key: 20, writer: 1 };
    assert(!enabled(c, s, Action::ReadThrough { read: r }));
    let s = advance(c, s, Action::ObserveStatus { txn: 1 });
    let s = advance(c, s, Action::ReadThrough { read: r });
    assert(s.reads.contains(r) && owns(s, 1, 20) && !s.installed.contains((1, 20)));
    let s = advance(c, s, Action::ResolveCommit { txn: 1, key: 20 });
    assert(s.reads.contains(r) && s.installed.contains((1, 20)));
    let s = advance(c, s, Action::ReadKey { read: r });
    let s = advance(c, s, Action::ReadKey { read: Read { ts: 4, key: 10, writer: 1 } });
    assert(latest(c, s, r));
    assert(!enabled(c, s, Action::AbortPrimary { txn: 1 }));
    assert(!enabled(c, s, Action::ResolveAbort { txn: 1, key: 20 }));
}

proof fn min_push_fences_stale_commit()
{
    let c = config();
    assert(config_ok(c));
    init_safe(c);
    let s = advance(c, initial(), Action::Begin { txn: 1 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 10 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 20 });
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 3 });
    let s = advance(c, s, Action::Snapshot { ts: 4 });
    let s = advance(c, s, Action::PushMin { txn: 1, lower: 5 });
    let r = Read { ts: 4, key: 20, writer: 0 };
    // The independent model admits a direct local-min proof as well as evidence.
    assert(enabled(c, s, Action::ReadKey { read: r }));
    let s = advance(c, s, Action::ReadKey { read: r });
    let s = advance(c, s, Action::AuthorizeBypass { txn: 1, snapshot: 4 });
    let s = advance(c, s, Action::ReadKey { read: r });
    assert(!enabled(c, s, Action::CommitPrimary { txn: 1 }));
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 6 });
    // Reissuing the ticket cannot erase an older in-flight primary-last batch.
    assert(s.tickets[1] == 6 && s.lower[1] == 5);
    assert(crate::ports::tikv::decision_batch::batch_authority(c,s,1,seq![20u64,10u64],3));
    let s = advance(c, s, Action::CommitPrimary { txn: 1 });
    let s = advance(c, s, Action::ObserveStatus { txn: 1 });
    let s = advance(c, s, Action::ResolveCommit { txn: 1, key: 20 });
    assert(s.reads.contains(r) && latest(c, s, r));
    let s = advance(c, s, Action::ReadKey { read: r });
    assert(s.commits[1] == 6 && r.writer == 0);
}

proof fn rollback_before_late_prewrite()
{
    let c = config();
    assert(config_ok(c));
    init_safe(c);
    let s = advance(c, initial(), Action::Begin { txn: 1 });
    let s = advance(c, s, Action::AbortPrimary { txn: 1 });
    assert(!enabled(c, s, Action::Prewrite { txn: 1, key: 10 }));
    // A late secondary request is possible; global abort is not a local prewrite guard.
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 20 });
    assert(owns(s, 1, 20) && s.aborted.contains(1));
    assert(!enabled(c, s, Action::CommitPrimary { txn: 1 }));
    assert(!enabled(c, s, Action::ResolveAbort { txn: 1, key: 20 }));
    let s = advance(c, s, Action::ObserveStatus { txn: 1 });
    let s = advance(c, s, Action::ResolveAbort { txn: 1, key: 20 });
    assert(!owns(s, 1, 20) && s.rollback.contains((1, 20)));
    // Physical rollback collapse can permit another secondary prewrite, while
    // logical rollback history and the primary fence remain intact.
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 20 });
    assert(owns(s, 1, 20) && s.rollback.contains((1, 20)));
    assert(!enabled(c, s, Action::Prewrite { txn: 1, key: 10 }));
    assert(!enabled(c, s, Action::IssueCommit { txn: 1, ts: 3 }));
    assert(!enabled(c, s, Action::ResolveCommit { txn: 1, key: 20 }));
    let s = advance(c, s, Action::ResolveAbort { txn: 1, key: 20 });
    atomicity(c, s, 1, 20);
    assert(!owns(s, 1, 20) && s.rollback.contains((1, 20)));
    assert(!s.installed.contains((1, 20)));
}

proof fn concurrent_writers_conflict()
{
    let c = config();
    assert(config_ok(c));
    init_safe(c);
    let s = advance(c, initial(), Action::Begin { txn: 1 });
    let s = advance(c, s, Action::Begin { txn: 2 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 10 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 20 });
    assert(!enabled(c, s, Action::Prewrite { txn: 2, key: 20 }));
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 3 });
    let s = advance(c, s, Action::CommitPrimary { txn: 1 });
    let s = advance(c, s, Action::ObserveStatus { txn: 1 });
    let s = advance(c, s, Action::ResolveCommit { txn: 1, key: 20 });
    // Releasing the lock does not make an old snapshot eligible to overwrite.
    assert(s.installed.contains((1, 20)) && s.commits[1] == 3);
    assert(!enabled(c, s, Action::Prewrite { txn: 2, key: 20 }));
    let s = advance(c, s, Action::AbortPrimary { txn: 2 });
    assert(s.commits[1] == 3 && s.aborted.contains(2));
}

proof fn read_through_orders_all_logical_versions()
{
    let c = Map::empty()
        .insert(1, Intent { primary: 10, keys: Set::empty().insert(10),
            data_keys: Set::empty().insert(10), initial_floor: 2 })
        .insert(4, Intent { primary: 20, keys: Set::empty().insert(10).insert(20),
            data_keys: Set::empty().insert(10), initial_floor: 5 });
    assert(config_ok(c));
    init_safe(c);
    let s = advance(c, initial(), Action::Begin { txn: 1 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 10 });
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 3 });
    let s = advance(c, s, Action::CommitPrimary { txn: 1 });
    let s = advance(c, s, Action::Begin { txn: 4 });
    let s = advance(c, s, Action::Prewrite { txn: 4, key: 10 });
    let s = advance(c, s, Action::Prewrite { txn: 4, key: 20 });
    let s = advance(c, s, Action::IssueCommit { txn: 4, ts: 6 });
    let s = advance(c, s, Action::Snapshot { ts: 7 });
    let r = Read { ts: 7, key: 10, writer: 4 };
    let old = Read { ts: 7, key: 10, writer: 1 };
    assert(!enabled(c, s, Action::ReadThrough { read: r }));
    assert(!enabled(c, s, Action::ReadKey { read: old }));
    let s = advance(c, s, Action::CommitPrimary { txn: 4 });
    assert(visible(c, s, 7, 10, 1) && visible(c, s, 7, 10, 4));
    assert(local_latest(c, s, old) && !latest(c, s, old));
    assert(!enabled(c, s, Action::ReadThrough { read: r }));
    let s = advance(c, s, Action::ObserveStatus { txn: 4 });
    let s = advance(c, s, Action::ReadThrough { read: r });
    assert(latest(c, s, r) && owns(s, 4, 10) && !s.installed.contains((4, 10)));
    let s = advance(c, s, Action::ReadThrough { read: r });
    let s = advance(c, s, Action::ResolveCommit { txn: 4, key: 10 });
    let s = advance(c, s, Action::ReadKey { read: r });
    let neutral = Read { ts: 7, key: 20, writer: 0 };
    let s = advance(c, s, Action::ReadKey { read: neutral });
    assert(s.installed.contains((4, 20)) && !visible(c, s, 7, 20, 4));
    assert(latest(c, s, r) && latest(c, s, neutral));
}

proof fn neutral_lock_preserves_older_data()
{
    let c = Map::empty()
        .insert(1, Intent { primary: 10, keys: Set::empty().insert(10),
            data_keys: Set::empty().insert(10), initial_floor: 2 })
        .insert(4, Intent { primary: 20, keys: Set::empty().insert(10).insert(20),
            data_keys: Set::empty().insert(20), initial_floor: 5 });
    assert(config_ok(c));
    init_safe(c);
    let s = advance(c, initial(), Action::Begin { txn: 1 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 10 });
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 3 });
    let s = advance(c, s, Action::CommitPrimary { txn: 1 });
    let s = advance(c, s, Action::Begin { txn: 4 });
    let s = advance(c, s, Action::Prewrite { txn: 4, key: 10 });
    let s = advance(c, s, Action::Prewrite { txn: 4, key: 20 });
    let s = advance(c, s, Action::IssueCommit { txn: 4, ts: 6 });
    let s = advance(c, s, Action::Snapshot { ts: 7 });
    let r = Read { ts: 7, key: 10, writer: 1 };
    assert(owns(s, 4, 10) && s.lower[4] <= 7 && !s.bypass.contains((4, 7)));
    let s = advance(c, s, Action::ReadKey { read: r });
    let s = advance(c, s, Action::CommitPrimary { txn: 4 });
    let s = advance(c, s, Action::ObserveStatus { txn: 4 });
    assert(!enabled(c, s, Action::ReadThrough { read: Read { ts: 7, key: 10, writer: 4 } }));
    let s = advance(c, s, Action::ReadKey { read: r });
    let s = advance(c, s, Action::ResolveCommit { txn: 4, key: 10 });
    assert(s.installed.contains((4, 10)) && !visible(c, s, 7, 10, 4));
    let s = advance(c, s, Action::ReadKey { read: r });
    assert(latest(c, s, r) && s.commits[4] == 6);
}

proof fn initial_floor_allows_local_bypass()
{
    let c = Map::empty().insert(1, Intent {
        primary: 10, keys: Set::empty().insert(10).insert(20),
        data_keys: Set::empty().insert(10).insert(20), initial_floor: 9 });
    assert(config_ok(c));
    init_safe(c);
    let s = advance(c, initial(), Action::Begin { txn: 1 });
    assert(s.lower[1] == 9);
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 10 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 20 });
    let s = advance(c, s, Action::Snapshot { ts: 4 });
    let r = Read { ts: 4, key: 20, writer: 0 };
    assert(!s.bypass.contains((1, 4)) && !s.abort_auth.contains(1));
    let s = advance(c, s, Action::ReadKey { read: r });
    assert(!enabled(c, s, Action::IssueCommit { txn: 1, ts: 5 }));
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 9 });
    let s = advance(c, s, Action::CommitPrimary { txn: 1 });
    let s = advance(c, s, Action::ObserveStatus { txn: 1 });
    assert(!enabled(c, s, Action::ReadThrough { read: Read { ts: 4, key: 20, writer: 1 } }));
    let s = advance(c, s, Action::ReadKey { read: r });
    let s = advance(c, s, Action::ResolveCommit { txn: 1, key: 20 });
    let s = advance(c, s, Action::ReadKey { read: r });
    assert(s.reads.contains(r) && latest(c, s, r) && s.commits[1] == 9);
}

proof fn tickets_remain_distinct_after_reissue()
{
    let c = Map::empty()
        .insert(1, Intent { primary: 10, keys: Set::empty().insert(10),
            data_keys: Set::empty().insert(10), initial_floor: 2 })
        .insert(2, Intent { primary: 20, keys: Set::empty().insert(20),
            data_keys: Set::empty().insert(20), initial_floor: 3 })
        .insert(3, Intent { primary: 30, keys: Set::empty().insert(30),
            data_keys: Set::empty().insert(30), initial_floor: 4 });
    assert(config_ok(c));
    init_safe(c);
    let s = advance(c, initial(), Action::Begin { txn: 1 });
    let s = advance(c, s, Action::Begin { txn: 2 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 10 });
    let s = advance(c, s, Action::Prewrite { txn: 2, key: 20 });
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 3 });
    assert(!enabled(c, s, Action::Begin { txn: 3 }));
    assert(!enabled(c, s, Action::IssueCommit { txn: 2, ts: 3 }));
    let s = advance(c, s, Action::IssueCommit { txn: 2, ts: 4 });
    assert(!enabled(c, s, Action::Cancel { txn: 1 }));
    assert(!enabled(c, s, Action::IssueCommit { txn: 1, ts: 5 }));
    let s = advance(c, s, Action::PushMin { txn: 1, lower: 4 });
    assert(s.tickets[1] < s.lower[1]);
    assert(!enabled(c, s, Action::CommitPrimary { txn: 1 }));
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 5 });
    assert(s.tickets[1] == 5 && s.tickets[2] == 4);
    let s = advance(c, s, Action::CommitPrimary { txn: 2 });
    let s = advance(c, s, Action::CommitPrimary { txn: 1 });
    assert(s.commits[1] != s.commits[2]);
    assert(s.commits[1] != 1 && s.commits[1] != 2);
    assert(s.commits[2] != 1 && s.commits[2] != 2);
}

proof fn cancellation_cleans_secondary_before_primary()
{
    let keys = Set::empty().insert(10).insert(20).insert(30);
    let c = Map::empty().insert(1, Intent {
        primary: 10, keys, data_keys: keys, initial_floor: 2 });
    assert(config_ok(c));
    init_safe(c);
    let s = advance(c, initial(), Action::Begin { txn: 1 });
    assert(s.locks == Map::<int,int>::empty());
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 10 });
    assert(s.locks == Map::<int,int>::empty().insert(10,1));
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 20 });
    assert(!s.locks.dom().contains(30));
    assert(c[1].keys.contains(30));
    assert(!owns(s,1,30));
    assert(!all_locked(c,s,1)) by {
        if all_locked(c,s,1) {
            assert(owns(s,1,30));
            assert(false);
        }
    }
    assert(!enabled(c, s, Action::ResolveAbort { txn: 1, key: 20 }));
    let s = advance(c, s, Action::Cancel { txn: 1 });
    let s = advance(c, s, Action::ObserveStatus { txn: 1 });
    assert(s.cancelled.contains(1) && !s.aborted.contains(1) && !s.abort_auth.contains(1));
    assert(!enabled(c, s, Action::ResolveAbort { txn: 1, key: 10 }));
    let s = advance(c, s, Action::ResolveAbort { txn: 1, key: 20 });
    assert(s.rollback.contains((1, 20)) && !owns(s, 1, 20));
    assert(owns(s, 1, 10) && !s.rollback.contains((1, 10)) && !s.aborted.contains(1));
    // Delayed requests can refill secondaries, even after a collapsed rollback.
    // Cancellation, not a fabricated primary status, prevents subsequent commit.
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 20 });
    let s = advance(c, s, Action::Prewrite { txn: 1, key: 30 });
    assert(all_locked(c, s, 1));
    assert(!enabled(c, s, Action::IssueCommit { txn: 1, ts: 3 }));
    assert(!enabled(c, s, Action::CommitPrimary { txn: 1 }));
    assert(!enabled(c, s, Action::ResolveCommit { txn: 1, key: 20 }));
    atomicity(c, s, 1, 20);
    assert(!s.installed.contains((1, 20)));
    let s = advance(c, s, Action::ResolveAbort { txn: 1, key: 20 });
    let s = advance(c, s, Action::ResolveAbort { txn: 1, key: 30 });
    assert(!s.aborted.contains(1) && owns(s, 1, 10));
    let s = advance(c, s, Action::AbortPrimary { txn: 1 });
    assert(s.cancelled.contains(1) && s.aborted.contains(1));
    assert(s.rollback.contains((1, 10)) && !owns(s, 1, 10));
    assert(!enabled(c, s, Action::Prewrite { txn: 1, key: 10 }));
    let s = advance(c, s, Action::ResolveAbort { txn: 1, key: 10 });
    assert(s.cancelled.contains(1) && !s.tickets.dom().contains(1));
}

} // verus!

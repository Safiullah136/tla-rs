//! Reachable positive/negative histories against the actual Verus model.
//! These prove nonvacuity and boundary behavior; they are not upstream execution.
use vstd::prelude::*;
use crate::TiKV::model::*;
use crate::TiKV::safety::*;

verus! {

spec fn config() -> Config {
    Map::empty()
        .insert(1, Intent { primary: 10, keys: Set::empty().insert(10).insert(20) })
        .insert(2, Intent { primary: 20, keys: Set::empty().insert(20) })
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
    let s = advance(c, s, Action::ObserveStatus { txn: 1 });
    let s = advance(c, s, Action::ResolveCommit { txn: 1, key: 20 });
    let r = Read { ts: 4, key: 20, writer: 1 };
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
    assert(!enabled(c, s, Action::ReadKey { read: r }));
    let s = advance(c, s, Action::AuthorizeBypass { txn: 1, snapshot: 4 });
    let s = advance(c, s, Action::ReadKey { read: r });
    assert(!enabled(c, s, Action::CommitPrimary { txn: 1 }));
    let s = advance(c, s, Action::IssueCommit { txn: 1, ts: 6 });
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
    assert(!enabled(c, s, Action::Prewrite { txn: 1, key: 20 }));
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

} // verus!

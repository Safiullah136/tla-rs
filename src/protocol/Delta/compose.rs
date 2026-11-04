//! [DL2 step 3c] The composition (docs/ghost-log/delta-rs/coupling.md §4): a log whose every version is a landed
//! commit is the log of a run of the spec, and the writers' reports are that run's `respond` steps.
//!
//! `landed(log, k, t)`: version k is `commit_of(id, t)`, and t satisfies at version k what `txn_ok` asks at
//! preparation, with the commit guard `no_conflict` over the versions before k. The run prepares each version's
//! transaction right before its commit (`run_of`); a transaction prepared that late is the same transaction for the
//! spec, since `txn_ok` reads only the log up to its read version and the freshness of its files. The reports come
//! last: a committed transaction says `Committed(v)`; one that is in no version and says `Conflict` is prepared and
//! fails first; `Unknown` may be said of any.
use vstd::prelude::*;

use super::model::*;
use super::safety::*;

verus! {

/// Version k of `log` is transaction t's commit, prepared right before it.
pub open spec fn landed(log: Seq<Commit>, k: int, t: Txn) -> bool {
    let pre = log.take(k);
    &&& 0 <= k < log.len()
    &&& log[k] == commit_of(log[k].txn, t)
    &&& -1 <= t.read < k
    &&& (t.read == -1 ==> k == 0)
    &&& (forall|f: int| #[trigger] t.removes.contains_key(f) ==> reads(pre, t).contains(f))
    &&& t.adds.dom().disjoint(t.removes.dom())
    &&& (t.read == -1 ==> t.meta is Some && t.proto is Some)
    &&& (t.read >= 0 ==> proto_at(pre, t.read + 1) is Some && t.supports.contains(proto_at(pre, t.read + 1)->0))
    &&& (t.proto is Some ==> t.supports.contains(t.proto->0))
    &&& (t.iso == Iso::SnapshotIsolation ==> data_change(t.adds).is_empty() && data_change(t.removes).is_empty())
    &&& (t.blind ==> is_blind(t))
    &&& no_conflict(pre, t)
}

/// Distinct versions add distinct files (the host's fresh data file paths).
pub open spec fn adds_fresh(log: Seq<Commit>) -> bool {
    forall|i: int, j: int, f: int|
        0 <= i < j < log.len() && #[trigger] log[i].adds.contains_key(f) ==> !(#[trigger] log[j]).adds.contains_key(f)
}

/// Distinct versions are distinct transactions' (P1, as the writers guarantee it).
pub open spec fn owners_distinct(log: Seq<Commit>) -> bool {
    forall|i: int, j: int| #![trigger log[i], log[j]] 0 <= i < log.len() && 0 <= j < log.len() && log[i].txn == log[j].txn ==> i == j
}

pub open spec fn init_state() -> State {
    State { log: Seq::empty(), txns: Map::empty(), phase: Map::empty(), told: Map::empty() }
}

/// The state after versions 0..k-1, each prepared right before its commit.
pub open spec fn run_state(log: Seq<Commit>, ts: Seq<Txn>, k: int) -> State
    decreases k,
{
    if k <= 0 {
        init_state()
    } else {
        let s = run_state(log, ts, k - 1);
        let id = log[k - 1].txn;
        State {
            log: s.log.push(commit_of(id, ts[k - 1])),
            txns: s.txns.insert(id, ts[k - 1]),
            phase: s.phase.insert(id, Phase::Committed(k - 1)),
            told: s.told,
        }
    }
}

/// Between `run_state(k)` and `run_state(k + 1)`: version k's transaction prepared.
pub open spec fn mid_state(log: Seq<Commit>, ts: Seq<Txn>, k: int) -> State {
    let s = run_state(log, ts, k);
    State { txns: s.txns.insert(log[k].txn, ts[k]), phase: s.phase.insert(log[k].txn, Phase::Prepared), ..s }
}

/// The run that commits versions 0..k-1.
pub open spec fn run_of(log: Seq<Commit>, ts: Seq<Txn>, k: int) -> Seq<State>
    decreases k,
{
    if k <= 0 {
        seq![init_state()]
    } else {
        run_of(log, ts, k - 1).push(mid_state(log, ts, k - 1)).push(run_state(log, ts, k))
    }
}

/// A behaviour of the spec.
pub open spec fn is_run(r: Seq<State>) -> bool {
    &&& r.len() > 0
    &&& init(r[0])
    &&& forall|i: int| 0 <= i < r.len() - 1 ==> #[trigger] next(r[i], r[i + 1])
}

/// What the committed prefix looks like.
pub open spec fn run_state_ok(log: Seq<Commit>, ts: Seq<Txn>, k: int) -> bool {
    let s = run_state(log, ts, k);
    &&& s.log == log.take(k)
    &&& s.told == Map::<int, Outcome>::empty()
    &&& forall|id: int| #[trigger] s.txns.contains_key(id) <==> exists|j: int| #![trigger log[j]] 0 <= j < k && log[j].txn == id
    &&& s.phase.dom() == s.txns.dom()
    &&& forall|j: int| 0 <= j < k ==> s.txns[(#[trigger] log[j]).txn] == ts[j] && s.phase[log[j].txn] == Phase::Committed(j)
}

pub proof fn lemma_run_state(log: Seq<Commit>, ts: Seq<Txn>, k: int)
    requires
        0 <= k <= log.len(),
        ts.len() == log.len(),
        owners_distinct(log),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] landed(log, j, ts[j]),
    ensures
        run_state_ok(log, ts, k),
    decreases k,
{
    if k == 0 {
        assert(log.take(0) =~= Seq::<Commit>::empty());
        assert(Map::<int, Txn>::empty().dom() =~= Map::<int, Phase>::empty().dom());
    } else {
        lemma_run_state(log, ts, k - 1);
        let s0 = run_state(log, ts, k - 1);
        let s = run_state(log, ts, k);
        assert(landed(log, k - 1, ts[k - 1]));
        assert(s0.log == log.take(k - 1));
        assert(log.take(k) =~= log.take(k - 1).push(log[k - 1]));
        assert(s.log == log.take(k));
        assert(s.told == s0.told);
        assert forall|id: int| #[trigger] s.txns.contains_key(id) <==> exists|j: int| #![trigger log[j]] 0 <= j < k && log[j].txn == id by {
            if s.txns.contains_key(id) && id != log[k - 1].txn {
                assert(s0.txns.contains_key(id));
                let j = choose|j: int| #![trigger log[j]] 0 <= j < k - 1 && log[j].txn == id;
                assert(0 <= j < k && log[j].txn == id);
            }
            if s.txns.contains_key(id) && id == log[k - 1].txn {
                assert(0 <= k - 1 < k && log[k - 1].txn == id);
            }
            if exists|j: int| #![trigger log[j]] 0 <= j < k && log[j].txn == id {
                let j = choose|j: int| #![trigger log[j]] 0 <= j < k && log[j].txn == id;
                if j < k - 1 {
                    assert(s0.txns.contains_key(id));
                }
            }
        }
        assert(s.phase.dom() =~= s.txns.dom());
        assert forall|j: int| 0 <= j < k implies s.txns[(#[trigger] log[j]).txn] == ts[j] && s.phase[log[j].txn] == Phase::Committed(j) by {
            if j < k - 1 {
                assert(log[j].txn != log[k - 1].txn);
            }
        }
    }
}

/// Committing version k from `run_state(k)` is two steps of the spec: prepare, then commit.
pub proof fn lemma_run_step(log: Seq<Commit>, ts: Seq<Txn>, k: int)
    requires
        0 <= k < log.len(),
        ts.len() == log.len(),
        owners_distinct(log),
        adds_fresh(log),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] landed(log, j, ts[j]),
    ensures
        next(run_state(log, ts, k), mid_state(log, ts, k)),
        next(mid_state(log, ts, k), run_state(log, ts, k + 1)),
{
    lemma_run_state(log, ts, k);
    let s = run_state(log, ts, k);
    let m = mid_state(log, ts, k);
    let id = log[k].txn;
    let t = ts[k];
    assert(landed(log, k, t));
    assert(!s.txns.contains_key(id)) by {
        if s.txns.contains_key(id) {
            let j = choose|j: int| #![trigger log[j]] 0 <= j < k && log[j].txn == id;
            assert(log[j].txn == log[k].txn);
        }
    }
    // txn_ok at s: the files t adds are fresh
    assert forall|f: int| #[trigger] t.adds.contains_key(f) implies fresh(s, f) by {
        assert(log[k].adds == t.adds);
        assert forall|i: int| 0 <= i < s.log.len() implies !(#[trigger] s.log[i]).adds.contains_key(f) by {
            assert(s.log[i] == log[i]);
        }
        assert forall|u: int| s.txns.contains_key(u) implies !(#[trigger] s.txns[u]).adds.contains_key(f) by {
            let j = choose|j: int| #![trigger log[j]] 0 <= j < k && log[j].txn == u;
            assert(s.txns[log[j].txn] == ts[j]);
            assert(landed(log, j, ts[j]));
            assert(log[j].adds == ts[j].adds);
        }
    }
    assert(txn_ok(s, t));
    assert(prepare(s, m, id, t));
    // commit at m
    assert(m.log == log.take(k));
    let s1 = run_state(log, ts, k + 1);
    assert(m.phase.insert(id, Phase::Committed(m.log.len() as int)) =~= s1.phase);
    assert(m.txns =~= s1.txns);
    assert(commit(m, s1, id));
}

/// `run_of(k)` is a behaviour ending in `run_state(k)`.
pub proof fn lemma_run_of(log: Seq<Commit>, ts: Seq<Txn>, k: int)
    requires
        0 <= k <= log.len(),
        ts.len() == log.len(),
        owners_distinct(log),
        adds_fresh(log),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] landed(log, j, ts[j]),
    ensures
        is_run(run_of(log, ts, k)),
        run_of(log, ts, k).last() == run_state(log, ts, k),
    decreases k,
{
    if k == 0 {
        assert(init(init_state()));
    } else {
        lemma_run_of(log, ts, k - 1);
        lemma_run_step(log, ts, k - 1);
        let r0 = run_of(log, ts, k - 1);
        let r = run_of(log, ts, k);
        assert(r.len() == r0.len() + 2);
        assert(r[0] == r0[0]);
        assert forall|i: int| 0 <= i < r.len() - 1 implies #[trigger] next(r[i], r[i + 1]) by {
            if i < r0.len() - 1 {
                assert(r[i] == r0[i] && r[i + 1] == r0[i + 1]);
            } else if i == r0.len() - 1 {
                assert(r[i] == r0.last());
            }
        }
    }
}

/// The composition: a log whose every version is a landed commit is the log of a behaviour of the spec, which
/// satisfies P1, P2, P4 and P5 (`safety.rs`).
pub proof fn theorem_compose(log: Seq<Commit>, ts: Seq<Txn>)
    requires
        ts.len() == log.len(),
        owners_distinct(log),
        adds_fresh(log),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] landed(log, j, ts[j]),
    ensures
        is_run(run_of(log, ts, log.len() as int)),
        run_of(log, ts, log.len() as int).last().log == log,
        inv(run_of(log, ts, log.len() as int).last()),
{
    let n = log.len() as int;
    lemma_run_of(log, ts, n);
    lemma_run_state(log, ts, n);
    assert(log.take(n) =~= log);
    lemma_run_inv(run_of(log, ts, n), run_of(log, ts, n).len() - 1);
}

/// Every state of a behaviour satisfies the invariant.
pub proof fn lemma_run_inv(r: Seq<State>, i: int)
    requires
        is_run(r),
        0 <= i < r.len(),
    ensures
        inv(r[i]),
    decreases i,
{
    if i == 0 {
        lemma_init(r[0]);
    } else {
        lemma_run_inv(r, i - 1);
        let j = i - 1;
        assert(next(r[j], r[j + 1]));
        lemma_next(r[j], r[j + 1]);
    }
}

/// A landed version removes only files live before it (P5b): it read them, and no version since its read removed
/// them (the remove-vs-remove rule).
pub proof fn lemma_landed_removes_live(log: Seq<Commit>, k: int, t: Txn)
    requires
        landed(log, k, t),
    ensures
        forall|f: int| #[trigger] log[k].removes.contains_key(f) ==> live(log, k).contains(f),
{
    let pre = log.take(k);
    assert forall|f: int| #[trigger] log[k].removes.contains_key(f) implies live(log, k).contains(f) by {
        assert(t.removes.contains_key(f));
        assert(reads(pre, t).contains(f));
        assert(live(pre, t.read + 1).contains(f));
        lemma_live_kept(pre, t, t.read + 1, k, f);
        crate::protocol::Delta::live::lemma_live_take(log, k, k);
    }
}

/// A file live after `a` versions that no version in `a..b` removes is live after `b`.
pub proof fn lemma_live_kept(log: Seq<Commit>, t: Txn, a: int, b: int, f: int)
    requires
        0 <= a <= b <= log.len(),
        live(log, a).contains(f),
        t.removes.contains_key(f),
        forall|i: int| t.read + 1 <= i < log.len() ==> !conflict(log, t, #[trigger] log[i]),
        t.read + 1 <= a,
    ensures
        live(log, b).contains(f),
    decreases b - a,
{
    if b > a {
        lemma_live_kept(log, t, a, b - 1, f);
        assert(!conflict(log, t, log[b - 1]));
        assert(!log[b - 1].removes.contains_key(f));
    }
}

} // verus!

//! [DL0] Safety of the Delta commit model (model.rs; docs/ghost-log/delta-rs/spec.md §4).
//!
//! Proved here: P1 (a single serial history), P2 (what writers tell applications agrees with the log), P4 (every
//! commit's writer supports the protocol in force before it) and P5 (no entry adds and removes the same file),
//! from one inductive invariant. P3 (serializable writes) is stated in spec.md §4 and proved in phase 2.
use vstd::prelude::*;

use super::model::*;
use super::live::{lemma_live_take, lemma_live_kept};

verus! {

// ---------------------------------------------------------------- properties

/// P1. Every version is one transaction's commit, and a transaction is in the log at most once.
pub open spec fn single_history(s: State) -> bool {
    forall|i: int, j: int|
        #![trigger s.log[i], s.log[j]]
        0 <= i < s.log.len() && 0 <= j < s.log.len() && s.log[i].txn == s.log[j].txn ==> i == j
}

/// P2. "Committed at v" means the transaction is version v; "conflict" means it is in no version. (With P1, a
/// transaction reported as unknown is in at most one version.)
pub open spec fn reports_ok(s: State) -> bool {
    forall|id: int|
        #[trigger] s.told.contains_key(id) ==> match s.told[id] {
            Outcome::Committed(v) => 0 <= v < s.log.len() && s.log[v].txn == id,
            Outcome::Conflict => forall|i: int| 0 <= i < s.log.len() ==> (#[trigger] s.log[i]).txn != id,
            Outcome::Unknown => true,
        }
}

/// P4. A writer commits version i only if it supports the protocol in force after versions 0..i-1; version 0 is
/// the table's creation.
pub open spec fn protocol_ok(s: State) -> bool {
    forall|i: int|
        0 <= i < s.log.len() ==> i == 0 || (proto_at(s.log, i) is Some && s.txns[(#[trigger] s.log[i]).txn].supports.contains(
            proto_at(s.log, i)->0,
        ))
}

/// P5. No entry has two reconciling actions for one file: it never adds and removes the same key.
pub open spec fn one_action_per_file(s: State) -> bool {
    forall|i: int| 0 <= i < s.log.len() ==> (#[trigger] s.log[i]).adds.dom().disjoint(s.log[i].removes.dom())
}

// ---------------------------------------------------------------- the invariant

/// What `txn_ok` established at preparation that stays true as the log grows.
pub open spec fn txn_inv(s: State, t: Txn) -> bool {
    &&& -1 <= t.read < s.log.len()
    &&& (t.read == -1 ==> t.meta is Some && t.proto is Some)
    &&& (t.read >= 0 ==> proto_at(s.log, t.read + 1) is Some && t.supports.contains(proto_at(s.log, t.read + 1)->0))
    &&& (t.proto is Some ==> t.supports.contains(t.proto->0))
    &&& t.adds.dom().disjoint(t.removes.dom())
    // [DL3] it removes files live at its read version (it read them)
    &&& forall|f: int| #[trigger] t.removes.contains_key(f) ==> live(s.log, t.read + 1).contains(f)
    // [DL3] snapshot isolation only for a transaction that changes no data
    &&& (t.iso == Iso::SnapshotIsolation ==> data_change(t.adds).is_empty() && data_change(t.removes).is_empty())
}

pub open spec fn inv(s: State) -> bool {
    &&& s.phase.dom() == s.txns.dom()
    &&& s.told.dom().subset_of(s.txns.dom())
    &&& forall|id: int| #[trigger] s.txns.contains_key(id) ==> txn_inv(s, s.txns[id])
    // every version is its transaction's commit, and the transaction knows it
    &&& forall|i: int|
        0 <= i < s.log.len() ==> s.txns.contains_key((#[trigger] s.log[i]).txn) && s.phase[s.log[i].txn]
            == Phase::Committed(i) && s.log[i] == commit_of(s.log[i].txn, s.txns[s.log[i].txn])
            && s.txns[s.log[i].txn].read < i
    // a committed transaction is at its version
    &&& forall|id: int|
        #[trigger] s.phase.contains_key(id) ==> match s.phase[id] {
            Phase::Committed(v) => 0 <= v < s.log.len() && s.log[v].txn == id,
            _ => true,
        }
    // what writers said agrees with the phase
    &&& forall|id: int|
        #[trigger] s.told.contains_key(id) ==> match s.told[id] {
            Outcome::Committed(v) => s.phase[id] == Phase::Committed(v),
            Outcome::Conflict => s.phase[id] == Phase::Failed,
            Outcome::Unknown => true,
        }
    &&& protocol_ok(s)
    // [DL3] every version passed the commit guard over the versions before it
    &&& forall|i: int| 0 <= i < s.log.len() ==> no_conflict(s.log.take(i), s.txns[(#[trigger] s.log[i]).txn])
    // [DL3] P5b: every Remove of version i names a file live before it
    &&& forall|i: int, f: int| 0 <= i < s.log.len() && #[trigger] s.log[i].removes.contains_key(f) ==> live(s.log, i).contains(f)
}

/// The live files after n versions stay the same when the log grows.
pub proof fn lemma_live_push(log: Seq<Commit>, c: Commit, n: int)
    requires
        0 <= n <= log.len(),
    ensures
        live(log.push(c), n) == live(log, n),
{
    lemma_live_take(log.push(c), log.len() as int, n);
    assert(log.push(c).take(log.len() as int) =~= log);
}

// ---------------------------------------------------------------- the table at a version is fixed by the prefix

pub proof fn lemma_proto_at_push(log: Seq<Commit>, c: Commit, n: int)
    requires
        n <= log.len(),
    ensures
        proto_at(log.push(c), n) == proto_at(log, n),
    decreases n,
{
    if n > 0 {
        assert(log.push(c)[n - 1] == log[n - 1]);
        lemma_proto_at_push(log, c, n - 1);
    }
}

/// The protocol after version n is the one after version m (m <= n), or one that a commit in m..n-1 set.
pub proof fn lemma_proto_at_range(log: Seq<Commit>, m: int, n: int)
    requires
        0 <= m <= n <= log.len(),
    ensures
        proto_at(log, n) == proto_at(log, m) || exists|k: int|
            m <= k < n && (#[trigger] log[k]).proto is Some && proto_at(log, n) == log[k].proto,
    decreases n - m,
{
    if n > m {
        if log[n - 1].proto is None {
            lemma_proto_at_range(log, m, n - 1);
            if proto_at(log, n - 1) != proto_at(log, m) {
                let k = choose|k: int|
                    m <= k < n - 1 && (#[trigger] log[k]).proto is Some && proto_at(log, n - 1) == log[k].proto;
                assert(m <= k < n && log[k].proto is Some && proto_at(log, n) == log[k].proto);
            }
        } else {
            assert(m <= n - 1 < n && log[n - 1].proto is Some && proto_at(log, n) == log[n - 1].proto);
        }
    }
}

/// Version 0 is a creation, which carries Metadata.
pub proof fn lemma_version0_has_meta(s: State)
    requires
        inv(s),
        s.log.len() > 0,
    ensures
        s.log[0].meta is Some,
{
    let c = s.log[0];
    assert(s.txns.contains_key(c.txn));
    let tc = s.txns[c.txn];
    assert(txn_inv(s, tc));
    assert(c == commit_of(c.txn, tc) && tc.read < 0);
}

/// A creator conflicts with an existing table: the first version's Metadata.
pub proof fn lemma_creator_conflicts(log: Seq<Commit>, t: Txn)
    requires
        log.len() > 0,
        log[0].meta is Some,
        t.read == -1,
    ensures
        !no_conflict(log, t),
{
    assert(conflict(log, t, log[0]));
}

/// No protocol change it does not support since its read: the writer supports the protocol at the end.
pub proof fn lemma_supported_at_end(log: Seq<Commit>, t: Txn)
    requires
        0 <= t.read,
        t.read + 1 <= log.len(),
        proto_at(log, t.read + 1) is Some,
        t.supports.contains(proto_at(log, t.read + 1)->0),
        no_conflict(log, t),
    ensures
        proto_at(log, log.len() as int) is Some && t.supports.contains(proto_at(log, log.len() as int)->0),
{
    let n = log.len() as int;
    lemma_proto_at_range(log, t.read + 1, n);
    if proto_at(log, n) != proto_at(log, t.read + 1) {
        let k = choose|k: int| t.read + 1 <= k < n && (#[trigger] log[k]).proto is Some && proto_at(log, n) == log[k].proto;
        assert(!conflict(log, t, log[k]));
    }
}

/// A transaction that passed the conflict checks commits under a protocol it supports.
pub proof fn lemma_commit_protocol(s: State, id: int)
    requires
        inv(s),
        s.txns.contains_key(id),
        no_conflict(s.log, s.txns[id]),
        s.log.len() > 0,
    ensures
        proto_at(s.log, s.log.len() as int) is Some && s.txns[id].supports.contains(
            proto_at(s.log, s.log.len() as int)->0,
        ),
{
    let t = s.txns[id];
    assert(txn_inv(s, t));
    if t.read == -1 {
        lemma_version0_has_meta(s);
        lemma_creator_conflicts(s.log, t);
    } else {
        lemma_supported_at_end(s.log, t);
    }
}

// ---------------------------------------------------------------- induction

pub proof fn lemma_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
    assert(s.phase.dom() == s.txns.dom());
}

pub proof fn lemma_next_prepare(s: State, s_: State, id: int, t: Txn)
    requires
        inv(s),
        prepare(s, s_, id, t),
    ensures
        inv(s_),
{
    assert(s_.phase.dom() == s_.txns.dom());
    assert forall|i: int| 0 <= i < s_.log.len() implies s_.txns.contains_key((#[trigger] s_.log[i]).txn)
        && s_.phase[s_.log[i].txn] == Phase::Committed(i) && s_.log[i] == commit_of(
        s_.log[i].txn,
        s_.txns[s_.log[i].txn],
    ) && s_.txns[s_.log[i].txn].read < i by {
        assert(s.txns.contains_key(s.log[i].txn));
    }
    assert forall|u: int| #[trigger] s_.txns.contains_key(u) implies txn_inv(s_, s_.txns[u]) by {
        if u != id {
            assert(txn_inv(s, s.txns[u]));
        } else {
            assert forall|f: int| #[trigger] t.removes.contains_key(f) implies live(s.log, t.read + 1).contains(f) by {
                assert(reads(s.log, t).contains(f));
            }
        }
    }
    assert forall|i: int| 0 <= i < s_.log.len() implies no_conflict(s_.log.take(i), s_.txns[(#[trigger] s_.log[i]).txn]) by {
        assert(s.txns.contains_key(s.log[i].txn));
        assert(no_conflict(s.log.take(i), s.txns[s.log[i].txn]));
    }
    assert forall|i: int| 0 <= i < s_.log.len() implies i == 0 || (proto_at(s_.log, i) is Some
        && s_.txns[(#[trigger] s_.log[i]).txn].supports.contains(proto_at(s_.log, i)->0)) by {
        assert(s.txns.contains_key(s.log[i].txn));
    }
}

pub proof fn lemma_next_commit(s: State, s_: State, id: int)
    requires
        inv(s),
        commit(s, s_, id),
    ensures
        inv(s_),
{
    let t = s.txns[id];
    let n = s.log.len() as int;
    let c = commit_of(id, t);
    assert(s_.log == s.log.push(c));
    assert(txn_inv(s, t));
    if n > 0 {
        lemma_commit_protocol(s, id);
    }
    assert(s_.phase.dom() == s_.txns.dom());
    assert forall|u: int| #[trigger] s_.txns.contains_key(u) implies txn_inv(s_, s_.txns[u]) by {
        let tu = s.txns[u];
        assert(txn_inv(s, tu));
        if tu.read >= 0 {
            lemma_proto_at_push(s.log, c, tu.read + 1);
        }
        lemma_live_push(s.log, c, tu.read + 1);
    }
    assert forall|i: int| 0 <= i < s_.log.len() implies no_conflict(s_.log.take(i), s_.txns[(#[trigger] s_.log[i]).txn]) by {
        if i < n {
            assert(s_.log[i] == s.log[i]);
            assert(s.txns.contains_key(s.log[i].txn));
            assert(no_conflict(s.log.take(i), s.txns[s.log[i].txn]));
            assert(s_.log.take(i) =~= s.log.take(i));
        } else {
            assert(s_.log.take(i) =~= s.log);
        }
    }
    assert forall|i: int, f: int| 0 <= i < s_.log.len() && #[trigger] s_.log[i].removes.contains_key(f) implies live(s_.log, i).contains(f) by {
        lemma_live_push(s.log, c, i);
        if i < n {
            assert(s_.log[i] == s.log[i]);
        } else {
            assert(t.removes.contains_key(f));
            assert(live(s.log, t.read + 1).contains(f));
            lemma_live_kept(s.log, t, t.read + 1, n, f);
        }
    }
    assert forall|i: int| 0 <= i < s_.log.len() implies s_.txns.contains_key((#[trigger] s_.log[i]).txn)
        && s_.phase[s_.log[i].txn] == Phase::Committed(i) && s_.log[i] == commit_of(
        s_.log[i].txn,
        s_.txns[s_.log[i].txn],
    ) && s_.txns[s_.log[i].txn].read < i by {
        if i < n {
            assert(s_.log[i] == s.log[i]);
            assert(s.txns.contains_key(s.log[i].txn));
            // the version's transaction was committed, so it is not the one committing now
            assert(s.phase[s.log[i].txn] == Phase::Committed(i));
        }
    }
    assert forall|u: int| #[trigger] s_.phase.contains_key(u) implies match s_.phase[u] {
        Phase::Committed(v) => 0 <= v < s_.log.len() && s_.log[v].txn == u,
        _ => true,
    } by {
        if u != id {
            if let Phase::Committed(v) = s.phase[u] {
                assert(s_.log[v] == s.log[v]);
            }
        }
    }
    assert forall|u: int| #[trigger] s_.told.contains_key(u) implies match s_.told[u] {
        Outcome::Committed(v) => s_.phase[u] == Phase::Committed(v),
        Outcome::Conflict => s_.phase[u] == Phase::Failed,
        Outcome::Unknown => true,
    } by {
        if u == id {
            // id was Prepared, so nothing but Unknown was said about it
            assert(s.told[u] is Unknown);
        }
    }
    assert forall|i: int| 0 <= i < s_.log.len() implies i == 0 || (proto_at(s_.log, i) is Some
        && s_.txns[(#[trigger] s_.log[i]).txn].supports.contains(proto_at(s_.log, i)->0)) by {
        lemma_proto_at_push(s.log, c, i);
        if i < n {
            assert(s_.log[i] == s.log[i]);
            assert(s.txns.contains_key(s.log[i].txn));
        }
    }
}

pub proof fn lemma_next_fail(s: State, s_: State, id: int)
    requires
        inv(s),
        fail(s, s_, id),
    ensures
        inv(s_),
{
    assert(s_.phase.dom() == s_.txns.dom());
    assert forall|i: int| 0 <= i < s_.log.len() implies s_.txns.contains_key((#[trigger] s_.log[i]).txn)
        && s_.phase[s_.log[i].txn] == Phase::Committed(i) && s_.log[i] == commit_of(
        s_.log[i].txn,
        s_.txns[s_.log[i].txn],
    ) && s_.txns[s_.log[i].txn].read < i by {
        assert(s.txns.contains_key(s.log[i].txn));
        assert(s.phase[s.log[i].txn] == Phase::Committed(i));
    }
    assert forall|u: int| #[trigger] s_.told.contains_key(u) implies match s_.told[u] {
        Outcome::Committed(v) => s_.phase[u] == Phase::Committed(v),
        Outcome::Conflict => s_.phase[u] == Phase::Failed,
        Outcome::Unknown => true,
    } by {
        if u == id {
            assert(s.told[u] is Unknown);
        }
    }
    assert forall|u: int| #[trigger] s_.txns.contains_key(u) implies txn_inv(s_, s_.txns[u]) by {
        assert(txn_inv(s, s.txns[u]));
    }
    assert forall|i: int| 0 <= i < s_.log.len() implies i == 0 || (proto_at(s_.log, i) is Some
        && s_.txns[(#[trigger] s_.log[i]).txn].supports.contains(proto_at(s_.log, i)->0)) by {
        assert(s.txns.contains_key(s.log[i].txn));
    }
}

pub proof fn lemma_next_respond(s: State, s_: State, id: int, o: Outcome)
    requires
        inv(s),
        respond(s, s_, id, o),
    ensures
        inv(s_),
{
    assert(s_.told.dom().subset_of(s_.txns.dom()));
    assert forall|u: int| #[trigger] s_.txns.contains_key(u) implies txn_inv(s_, s_.txns[u]) by {
        assert(txn_inv(s, s.txns[u]));
    }
    assert forall|i: int| 0 <= i < s_.log.len() implies s_.txns.contains_key((#[trigger] s_.log[i]).txn)
        && s_.phase[s_.log[i].txn] == Phase::Committed(i) && s_.log[i] == commit_of(
        s_.log[i].txn,
        s_.txns[s_.log[i].txn],
    ) && s_.txns[s_.log[i].txn].read < i by {
        assert(s.txns.contains_key(s.log[i].txn));
    }
    assert forall|i: int| 0 <= i < s_.log.len() implies i == 0 || (proto_at(s_.log, i) is Some
        && s_.txns[(#[trigger] s_.log[i]).txn].supports.contains(proto_at(s_.log, i)->0)) by {
        assert(s.txns.contains_key(s.log[i].txn));
    }
}

pub proof fn lemma_next(s: State, s_: State)
    requires
        inv(s),
        next(s, s_),
    ensures
        inv(s_),
{
    if exists|id: int, t: Txn| #[trigger] prepare(s, s_, id, t) {
        let (id, t) = choose|id: int, t: Txn| #[trigger] prepare(s, s_, id, t);
        lemma_next_prepare(s, s_, id, t);
    } else if exists|id: int| #[trigger] commit(s, s_, id) {
        let id = choose|id: int| #[trigger] commit(s, s_, id);
        lemma_next_commit(s, s_, id);
    } else if exists|id: int| #[trigger] fail(s, s_, id) {
        let id = choose|id: int| #[trigger] fail(s, s_, id);
        lemma_next_fail(s, s_, id);
    } else {
        let (id, o) = choose|id: int, o: Outcome| #[trigger] respond(s, s_, id, o);
        lemma_next_respond(s, s_, id, o);
    }
}

/// P1, P2, P4 and P5 follow from the invariant.
pub proof fn lemma_safety(s: State)
    requires
        inv(s),
    ensures
        single_history(s),
        reports_ok(s),
        protocol_ok(s),
        one_action_per_file(s),
{
    assert forall|i: int, j: int|
        #![trigger s.log[i], s.log[j]]
        0 <= i < s.log.len() && 0 <= j < s.log.len() && s.log[i].txn == s.log[j].txn implies i == j by {
        assert(s.phase[s.log[i].txn] == Phase::Committed(i));
        assert(s.phase[s.log[j].txn] == Phase::Committed(j));
    }
    assert forall|id: int| #[trigger] s.told.contains_key(id) implies match s.told[id] {
        Outcome::Committed(v) => 0 <= v < s.log.len() && s.log[v].txn == id,
        Outcome::Conflict => forall|i: int| 0 <= i < s.log.len() ==> (#[trigger] s.log[i]).txn != id,
        Outcome::Unknown => true,
    } by {
        assert(s.phase.contains_key(id));
        if let Outcome::Conflict = s.told[id] {
            assert forall|i: int| 0 <= i < s.log.len() implies (#[trigger] s.log[i]).txn != id by {
                if s.log[i].txn == id {
                    assert(s.phase[id] == Phase::Committed(i));
                }
            }
        }
    }
    assert forall|i: int| 0 <= i < s.log.len() implies (#[trigger] s.log[i]).adds.dom().disjoint(
        s.log[i].removes.dom(),
    ) by {
        assert(txn_inv(s, s.txns[s.log[i].txn]));
    }
}

} // verus!

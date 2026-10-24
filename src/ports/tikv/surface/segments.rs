//! [T-slice] From a command's chain to the node log's segments (roadmap §3.2, §3.4: the candidate change `Δ`).
//! A command's certificate (`commands/{commit,prewrite}.rs`) is a chain over the keys it processed: the buffer
//! states between the keys and each key's outcome at the snapshot's view. This module folds such a chain into
//! the store's log: one `action_seg` per key the command wrote (a duplicate commit, a prewrite of the
//! transaction's own lock, a `CheckNotExists`, a swallowed error append nothing), each certified by the key's
//! certificate (`couple.rs`) at the view the batch has reached, so that at the end the log's certificate holds,
//! the Couple ties the view after the whole batch to the log's replay, and the facts the next command's
//! certificates need (`store_facts`, the freshness of the timestamps) are carried through. This is what the
//! store's effect event (roadmap §3.3) appends to `H`.

use vstd::prelude::*;
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, TLabel, Entry, local_guard, local_apply, local_cert, replay, log_inv, fully_closed,
    action_seg, lemma_action_seg, push_sets, local_sets, Field, Value as FValue};
use crate::protocol::TiKV::t0_instance::lemma_action_seg_prefix;
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, lock_of, axiom_kid, axiom_kof, axiom_with_ts, key_hash};
use vstd::iset::ISet;
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, TTL_BOUND, key_same};
use crate::ports::tikv::surface::couple::{held, commit_outcome, mine, lock_floor, is_data_lock, installs, rolls_back, couple, store_facts, fresh_at,
    fresh_start, apply_modify, view_after, untouched, lemma_untouched, commit_chain, commit_bytes, commit_ev, commit_action,
    commit_label, commit_view, lemma_commit_batch_view, lemma_commit_keeps_untouched, lemma_commit_cert, prewrite_ev,
    prewrite_label, prewrite_view, lock_record_ok, lemma_prewrite_cert, batch_held, lemma_commit_batch_held};
use crate::ports::tikv::storage::txn::{prewrite_step, lock_batch, lock_shape, lock_type_of, long_value};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain, lemma_lock_batch_keeps_untouched, permuted, muts, Optimistic};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock};
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Key, Mutation, OldValue, LockType, TimeStamp, Value};
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_WRITE, CF_DEFAULT};

verus! {

broadcast use axiom_kid, axiom_kof, axiom_with_ts;

// ---------------------------------------------------------------------------------------------------
// The view: what the Couple and `view_ok` read
// ---------------------------------------------------------------------------------------------------

/// The Couple reads a view's lock and write column families only (a prewrite's long value, in the default CF,
/// is outside the relation).
pub proof fn lemma_couple_lock_write(cfg: TCfg, i: int, v1: MvccView, v2: MvccView, s: Proj)
    requires v1.lock == v2.lock, v1.write == v2.write, couple(cfg, i, v1, s),
    ensures couple(cfg, i, v2, s),
{
    // the terms the Couple reads agree, instantiated from either side
    assert forall|kb: Seq<u8>| #[trigger] lock_at(v2, kb) == lock_at(v1, kb) by {}
    assert forall|kb: Seq<u8>| #[trigger] lock_at(v1, kb) == lock_at(v2, kb) by {}
    assert forall|kb: Seq<u8>, c: int| #[trigger] write_at(v2, kb, c) == write_at(v1, kb, c) by {}
    assert forall|kb: Seq<u8>, c: int| #[trigger] write_at(v1, kb, c) == write_at(v2, kb, c) by {}
    assert forall|kb: Seq<u8>, c: int| #[trigger] has_version(v2, kb, c) == has_version(v1, kb, c) by {}
    assert forall|kb: Seq<u8>, c: int| #[trigger] has_version(v1, kb, c) == has_version(v2, kb, c) by {}
    assert forall|kb: Seq<u8>, t: int, c: int| #[trigger] installs(v2, kb, t, c) == installs(v1, kb, t, c) by {}
    assert forall|kb: Seq<u8>, t: int, c: int| #[trigger] installs(v1, kb, t, c) == installs(v2, kb, t, c) by {}
    assert forall|kb: Seq<u8>, t: int| #[trigger] rolls_back(v2, kb, t) == rolls_back(v1, kb, t) by {}
    assert forall|kb: Seq<u8>, t: int| #[trigger] rolls_back(v1, kb, t) == rolls_back(v2, kb, t) by {}
    // the installed-record clauses: the witness carries over
    assert forall|t: int, k: int| mine(cfg, i, k) implies
        (#[trigger] s.installed.dom().contains((t, k)) <==> exists|c: int| #[trigger] installs(v2, kof(k), t, c)) by {
        if s.installed.dom().contains((t, k)) {
            let c = choose|c: int| #[trigger] installs(v1, kof(k), t, c);
            assert(installs(v2, kof(k), t, c));
        } else {
            if exists|c: int| #[trigger] installs(v2, kof(k), t, c) {
                let c = choose|c: int| #[trigger] installs(v2, kof(k), t, c);
                assert(installs(v1, kof(k), t, c));
            }
        }
    }
}

/// The Couple reads the locks, their minima, the installed records, the rollbacks and the primary fields
/// only: a projection change elsewhere (the status authorities, the reads) keeps it.
pub proof fn lemma_couple_same_proj(cfg: TCfg, i: int, v: MvccView, s1: Proj, s2: Proj)
    requires
        s1.locks == s2.locks, s1.lock_min == s2.lock_min, s1.mins == s2.mins, s1.installed == s2.installed, s1.rollback == s2.rollback,
        s1.commits == s2.commits, s1.aborted == s2.aborted,
        couple(cfg, i, v, s1), store_facts(cfg, i, s1),
    ensures couple(cfg, i, v, s2), store_facts(cfg, i, s2),
{
}

/// `view_ok` reads the lock and write column families only.
pub proof fn lemma_view_ok_lock_write(v1: MvccView, v2: MvccView)
    requires v1.lock == v2.lock, v1.write == v2.write, view_ok(v1),
    ensures view_ok(v2),
{
}

// ---------------------------------------------------------------------------------------------------
// The facts a store's projection carries, across one action
// ---------------------------------------------------------------------------------------------------

/// A commit of `k` by `t` at `c` keeps `store_facts`: it unlocks `k` and installs `(t, k)`, and the installed
/// record's transaction is known; the other keys' freshness is untouched.
pub proof fn lemma_commit_keeps_facts(cfg: TCfg, i: int, s: Proj, k: int, t: int, c: int)
    requires store_facts(cfg, i, s), tx_known(cfg, t),
    ensures
        store_facts(cfg, i, local_apply(cfg, s, commit_ev(c), commit_action(cfg, k, t))),
        forall|k2: int, c2: int| k2 != k && #[trigger] fresh_at(s, k2, c2) ==>
            fresh_at(local_apply(cfg, s, commit_ev(c), commit_action(cfg, k, t)), k2, c2),
        forall|k2: int, t2: int| k2 != k && #[trigger] fresh_start(s, k2, t2) ==>
            fresh_start(local_apply(cfg, s, commit_ev(c), commit_action(cfg, k, t)), k2, t2),
        forall|k2: int, c2: int| c2 != c && #[trigger] fresh_at(s, k2, c2) ==>
            fresh_at(local_apply(cfg, s, commit_ev(c), commit_action(cfg, k, t)), k2, c2),
        // [T2-3d] and every key keeps its freshness for any start timestamp other than the commit timestamp installed
        forall|k2: int, t2: int| t2 != c && #[trigger] fresh_start(s, k2, t2) ==>
            fresh_start(local_apply(cfg, s, commit_ev(c), commit_action(cfg, k, t)), k2, t2),
{
    let s_ = local_apply(cfg, s, commit_ev(c), commit_action(cfg, k, t));
    assert(s_.rollback == s.rollback);
    assert forall|k2: int, t2: int| t2 != c && #[trigger] fresh_start(s, k2, t2) implies fresh_start(s_, k2, t2) by {
        assert forall|u: int| #[trigger] s_.installed.dom().contains((u, k2)) implies s_.installed[(u, k2)] != t2 by {
            if (u, k2) == (t, k) { assert(s_.installed[(u, k2)] == c); } else { assert(s.installed.dom().contains((u, k2))); }
        }
    }
    assert forall|k2: int, c2: int| c2 != c && #[trigger] fresh_at(s, k2, c2) implies fresh_at(s_, k2, c2) by {
        assert forall|u: int| #[trigger] s_.installed.dom().contains((u, k2)) implies s_.installed[(u, k2)] != c2 by {
            if (u, k2) == (t, k) {
                assert(s_.installed[(u, k2)] == c);
            } else {
                assert(s.installed.dom().contains((u, k2)));
            }
        }
    }
    assert forall|k2: int, c2: int| k2 != k && #[trigger] fresh_at(s, k2, c2) implies fresh_at(s_, k2, c2) by {
        assert forall|u: int| #[trigger] s_.installed.dom().contains((u, k2)) implies s_.installed[(u, k2)] != c2 by {
            assert(s.installed.dom().contains((u, k2)));
        }
    }
    assert forall|k2: int, t2: int| k2 != k && #[trigger] fresh_start(s, k2, t2) implies fresh_start(s_, k2, t2) by {
        assert forall|u: int| #[trigger] s_.installed.dom().contains((u, k2)) implies s_.installed[(u, k2)] != t2 by {
            assert(s.installed.dom().contains((u, k2)));
        }
    }
}

/// A prewrite of `k` by `t` keeps `store_facts`: the new lock's transaction is known, and the guard says `(t, k)`
/// is not installed and (on a primary) not rolled back; the installed and rollback sets are untouched.
pub proof fn lemma_prewrite_keeps_facts(cfg: TCfg, i: int, s: Proj, k: int, t: int)
    requires
        store_facts(cfg, i, s), tx_known(cfg, t),
        local_guard(cfg, i, s, prewrite_ev(), Action::Prewrite { txn: t, key: k }),
    ensures
        store_facts(cfg, i, local_apply(cfg, s, prewrite_ev(), Action::Prewrite { txn: t, key: k })),
        local_apply(cfg, s, prewrite_ev(), Action::Prewrite { txn: t, key: k }).installed == s.installed,
        local_apply(cfg, s, prewrite_ev(), Action::Prewrite { txn: t, key: k }).rollback == s.rollback,
{
}

// ---------------------------------------------------------------------------------------------------
// The keys a command touches: hosted here, distinct, of the transaction
// ---------------------------------------------------------------------------------------------------

/// The keys of a request on store `i` for transaction `t`: encoded, distinct, hosted by `i`, keys of `t`.
pub open spec fn keys_hosted(cfg: TCfg, i: int, keys: Seq<Key>, t: int) -> bool {
    &&& forall|j: int| 0 <= j < keys.len() ==>
        is_encoded(#[trigger] keys[j].0@) && mine(cfg, i, kid(keys[j].0@)) && cfg.c[t].keys.contains(kid(keys[j].0@))
    &&& forall|j: int, j2: int| 0 <= j < j2 < keys.len() ==> #[trigger] keys[j].0@ != #[trigger] keys[j2].0@
}

/// A mutation that writes its key (`Put` / `Insert` / `Delete`; a `Lock` only reads it).
pub open spec fn is_data_mutation(m: Mutation) -> bool { m is Put || m is Insert || m is Delete }

/// The mutations of a prewrite request on store `i` for transaction `t`: their keys as `keys_hosted`, and the
/// client contract (roadmap §3.6 (d)): a mutation writes its key iff the key is one of the transaction's data keys.
pub open spec fn muts_hosted(cfg: TCfg, i: int, ms: Seq<Mutation>, t: int) -> bool {
    &&& forall|j: int| 0 <= j < ms.len() ==> {
        let kb = (#[trigger] ms[j]).spec_key().0@;
        &&& is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb))
        &&& (is_data_mutation(ms[j]) <==> cfg.c[t].data_keys.contains(kid(kb)))
    }
    &&& forall|j: int, j2: int| 0 <= j < j2 < ms.len() ==> (#[trigger] ms[j]).spec_key().0@ != (#[trigger] ms[j2]).spec_key().0@
}

/// The minimum a prewrite request puts on its transaction's commit timestamp (the lock record's `lock_floor`).
pub open spec fn floor_of(start_ts: TimeStamp, min_commit_ts: TimeStamp) -> int {
    if min_commit_ts.0 as int > start_ts.0 as int + 1 { min_commit_ts.0 as int } else { start_ts.0 as int + 1 }
}

/// Distinct encoded keys have distinct ids.
pub proof fn lemma_kid_distinct(kb: Seq<u8>, kb2: Seq<u8>)
    requires is_encoded(kb), is_encoded(kb2), kb != kb2,
    ensures kid(kb) != kid(kb2),
{
    if kid(kb) == kid(kb2) { assert(kof(kid(kb)) == kof(kid(kb2))); }
}

/// Key `k2` is none of `keys`.
pub open spec fn outside(keys: Seq<Key>, k2: int) -> bool {
    forall|j: int| 0 <= j < keys.len() ==> kid(#[trigger] keys[j].0@) != k2
}

// ---------------------------------------------------------------------------------------------------
// The log grows by appending
// ---------------------------------------------------------------------------------------------------

/// `log2` extends `log` (the store's history only grows, roadmap §3.3).
pub open spec fn extends(log: Seq<Entry>, log2: Seq<Entry>) -> bool {
    &&& log.len() <= log2.len()
    &&& forall|k: int| 0 <= k < log.len() ==> #[trigger] log2[k] == log[k]
}

pub proof fn lemma_extends_refl(log: Seq<Entry>)
    ensures extends(log, log),
{
}

pub proof fn lemma_extends_trans(a: Seq<Entry>, b: Seq<Entry>, c: Seq<Entry>)
    requires extends(a, b), extends(b, c),
    ensures extends(a, c),
{
    assert forall|k: int| 0 <= k < a.len() implies #[trigger] c[k] == a[k] by { assert(b[k] == a[k]); }
}

proof fn lemma_push_sets_len(log: Seq<Entry>, fs: Seq<(Field, FValue)>)
    ensures push_sets(log, fs).len() == log.len() + fs.len(),
    decreases fs.len(),
{
    if fs.len() > 0 { lemma_push_sets_len(log, fs.drop_last()); }
}

/// A segment extends the log it is appended to.
pub proof fn lemma_action_seg_extends(cfg: TCfg, log: Seq<Entry>, label: TLabel)
    ensures extends(log, action_seg(cfg, log, label)),
{
    lemma_action_seg_prefix(cfg, log, label);
    lemma_push_sets_len(log.push(Entry::Tick), local_sets(cfg, replay(log), label));
}

// ---------------------------------------------------------------------------------------------------
// The commit command: its chain as segments
// ---------------------------------------------------------------------------------------------------

/// The log after the first `j` keys of a commit command: a segment per key the command wrote (`outs[j]` a
/// released lock), nothing for a duplicate.
pub open spec fn commit_log(cfg: TCfg, log: Seq<Entry>, keys: Seq<Key>, t: int, cts: int, outs: Seq<Option<ReleasedLock>>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        let l = commit_log(cfg, log, keys, t, cts, outs, j - 1);
        if outs[j - 1] is Some { action_seg(cfg, l, commit_label(cfg, kid(keys[j - 1].0@), t, cts)) } else { l }
    }
}

/// The chain of a commit command, folded into the log key by key (roadmap §3.4): from a certified log whose replay
/// the snapshot's view represents, and the chain the command certified at that view, the log with the segments of
/// the first `j` keys is certified, its replay is represented by the view after the batch so far, the store's
/// facts hold of it, and the remaining keys are still fresh for the commit timestamp and untouched by the batch.
pub proof fn lemma_commit_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        commit_chain(v, keys, start_ts, cts, states, outs),
        keys_hosted(cfg, i, keys, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        // [T2-4e] the keys the chain commits are fresh for the commit timestamp (a key already committed — the
        // duplicate's `None` — gets no segment and needs no freshness)
        forall|j2: int| 0 <= j2 < keys.len() && outs[j2] is Some ==> fresh_at(replay(log), kid(#[trigger] keys[j2].0@), cts.0 as int),
        start_ts.0 < cts.0,
        0 <= j <= keys.len(),
    ensures
        log_inv(cfg, i, commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)),
        fully_closed(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)),
        couple(cfg, i, view_after(v, states[j].modifies@), replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j))),
        view_ok(view_after(v, states[j].modifies@)),
        store_facts(cfg, i, replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j))),
        forall|j2: int| j <= j2 < keys.len() && outs[j2] is Some ==>
            fresh_at(replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)), kid(#[trigger] keys[j2].0@), cts.0 as int),
        forall|j2: int| j <= j2 < keys.len() ==> untouched(states[j].modifies@, #[trigger] keys[j2].0@),
        // the keys outside the command keep their freshness facts
        forall|k2: int, c2: int| outside(keys, k2) && #[trigger] fresh_at(replay(log), k2, c2) ==>
            fresh_at(replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)), k2, c2),
        forall|k2: int, t2: int| outside(keys, k2) && #[trigger] fresh_start(replay(log), k2, t2) ==>
            fresh_start(replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)), k2, t2),
        // and every key keeps its freshness at any other commit timestamp
        forall|k2: int, c2: int| c2 != cts.0 as int && #[trigger] fresh_at(replay(log), k2, c2) ==>
            fresh_at(replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)), k2, c2),
        // [T2-3d] and for any start timestamp other than the commit timestamp
        forall|k2: int, t2: int| t2 != cts.0 as int && #[trigger] fresh_start(replay(log), k2, t2) ==>
            fresh_start(replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)), k2, t2),
        // the evidence fields are untouched (the composition reads them); the primary's commit installs the status
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commit_auth == replay(log).commit_auth,
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).aborted == replay(log).aborted,
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).abort_auth == replay(log).abort_auth,
        forall|t2: int| t2 != start_ts.0 as int ==>
            (#[trigger] replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits.dom().contains(t2)
                == replay(log).commits.dom().contains(t2)),
        (exists|j2: int| 0 <= j2 < j && outs[j2] is Some && kid((#[trigger] keys[j2]).0@) == cfg.c[start_ts.0 as int].primary) ==>
            replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits.dom().contains(start_ts.0 as int)
            && replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits[start_ts.0 as int] == cts.0 as int,
        !(exists|j2: int| 0 <= j2 < j && outs[j2] is Some && kid((#[trigger] keys[j2]).0@) == cfg.c[start_ts.0 as int].primary) ==>
            replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits == replay(log).commits,
    decreases j,
{
    let t = start_ts.0 as int;
    let c = cts.0 as int;
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
        assert(view_after(v, states[0].modifies@) == v);
        assert(commit_log(cfg, log, keys, t, c, outs, 0) == log);
        assert forall|j2: int| 0 <= j2 < keys.len() implies untouched(states[0].modifies@, #[trigger] keys[j2].0@) by {}
    } else {
        lemma_commit_segments(cfg, i, log, v, keys, start_ts, cts, states, outs, j - 1);
        let l = commit_log(cfg, log, keys, t, c, outs, j - 1);
        let s = replay(l);
        let old = states[j - 1].modifies@;
        let new = states[j].modifies@;
        let kb = keys[j - 1].0@;
        let k = kid(kb);
        let vj = view_after(v, old);
        assert(commit_outcome_at(v, keys, start_ts, cts, states, outs, j - 1));
        assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].keys.contains(k));
        match outs[j - 1] {
            Some(rel) => {
                let lock = lock_at(v, kb).unwrap();
                assert(untouched(old, kb));
                lemma_untouched(v, old, kb);
                assert(lock_at(vj, kb) == Some(lock));
                let b = commit_bytes(old, new);
                assert(fresh_at(s, k, c));
                lemma_commit_cert(cfg, i, vj, s, kb, lock, start_ts, c, b);
                let label = commit_label(cfg, k, t, c);
                let s_ = local_apply(cfg, s, commit_ev(c), commit_action(cfg, k, t));
                assert(local_cert(cfg, i, s, s_, label));
                lemma_action_seg(cfg, i, l, label);
                let l2 = action_seg(cfg, l, label);
                assert(commit_log(cfg, log, keys, t, c, outs, j) == l2);
                assert(replay(l2) == s_);
                lemma_commit_batch_view(v, old, new, kb, c);
                assert(view_after(v, new) == commit_view(vj, kb, c, b));
                lemma_commit_keeps_facts(cfg, i, s, k, t, c);
                assert forall|j2: int| j <= j2 < keys.len() && outs[j2] is Some implies fresh_at(s_, kid(#[trigger] keys[j2].0@), c) by {
                    assert(keys[j2].0@ != kb);
                    lemma_kid_distinct(keys[j2].0@, kb);
                    assert(fresh_at(s, kid(keys[j2].0@), c));
                }
                assert forall|j2: int| j <= j2 < keys.len() implies untouched(new, #[trigger] keys[j2].0@) by {
                    assert(keys[j2].0@ != kb);
                    lemma_commit_keeps_untouched(old, new, kb, c, keys[j2].0@);
                }
                assert forall|k2: int, c2: int| outside(keys, k2) && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(s_, k2, c2) by {
                    assert(k2 != k);
                    assert(fresh_at(s, k2, c2));
                }
                assert forall|k2: int, t2: int| outside(keys, k2) && #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(s_, k2, t2) by {
                    assert(k2 != k);
                    assert(fresh_start(s, k2, t2));
                }
                assert forall|k2: int, c2: int| c2 != c && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(s_, k2, c2) by {
                    assert(fresh_at(s, k2, c2));
                }
                assert forall|k2: int, t2: int| t2 != c && #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(s_, k2, t2) by {
                    assert(fresh_start(s, k2, t2));
                }
                assert(s_.commit_auth == s.commit_auth);
            assert(s_.abort_auth == s.abort_auth);
                assert(s_.aborted == s.aborted);
                if k == cfg.c[t].primary {
                    assert(s_.commits == s.commits.insert(t, c));
                    assert(kid(keys[j - 1].0@) == cfg.c[t].primary && outs[j - 1] is Some);
                } else {
                    assert(s_.commits == s.commits);
                    assert forall|j2: int| 0 <= j2 < j && outs[j2] is Some && kid((#[trigger] keys[j2]).0@) == cfg.c[t].primary implies j2 < j - 1 by {}
                }
            },
            None => {
                assert(states[j] == states[j - 1]);
                assert(commit_log(cfg, log, keys, t, c, outs, j) == l);
            },
        }
    }
}

/// The `j`-th conjunct of `commit_chain`, named for the induction.
pub open spec fn commit_outcome_at(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int) -> bool
{
    crate::ports::tikv::surface::couple::commit_outcome(v, keys[j].0@, start_ts, cts, states[j], states[j + 1], outs[j])
}

// ---------------------------------------------------------------------------------------------------
// The prewrite command: its chain as segments
// ---------------------------------------------------------------------------------------------------

/// Mutation `m` wrote its lock (`prewrite_step`'s writing branch): it went through, the key did not carry the
/// transaction's own lock already, and it is not a `CheckNotExists`.
pub open spec fn prewrite_writes(v: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, r: MvccResult<(TimeStamp, OldValue)>) -> bool {
    &&& r is Ok
    &&& !(lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts)
    &&& !(m is CheckNotExists)
}

/// The log after the first `j` mutations of a prewrite command: a segment per mutation that wrote its lock.
pub open spec fn prewrite_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        let l = prewrite_log(cfg, log, v, ms, start_ts, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        if prewrite_writes(v, kb, ms[j - 1], start_ts, outs[j - 1]) {
            action_seg(cfg, l, prewrite_label(kid(kb), start_ts.0 as int))
        } else { l }
    }
}

/// A lock batch's effect on the view: the lock inserted, the write CF untouched (the long value goes to the
/// default CF).
pub proof fn lemma_lock_batch_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64)
    requires lock_batch(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source),
    ensures
        view_after(v0, new).lock == view_after(v0, old).lock.insert(kb, new[new.len() - 1]->Put_2@),
        view_after(v0, new).write == view_after(v0, old).write,
{
    let n = old.len() as int;
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert(CF_DEFAULT@ != CF_WRITE@);
    assert(CF_WRITE@ != CF_LOCK@);
    if long_value(value) {
        let m1 = new[n];
        let m2 = new[n + 1];
        assert(new.drop_last() =~= old.push(m1));
        assert(old.push(m1).drop_last() =~= old);
        assert(new.last() == m2);
        assert(old.push(m1).last() == m1);
        assert(view_after(v0, new) == apply_modify(view_after(v0, old.push(m1)), m2));
        assert(view_after(v0, old.push(m1)) == apply_modify(view_after(v0, old), m1));
    } else {
        let m1 = new[n];
        assert(new.drop_last() =~= old);
        assert(new.last() == m1);
        assert(view_after(v0, new) == apply_modify(view_after(v0, old), m1));
    }
}

/// The lock record a gated prewrite writes is one `view_ok` admits (`lock_record_ok`), with the request's floor
/// and the mutation's kind.
proof fn lemma_lock_shape_ok(l: crate::ports::tikv::txn_types::Lock, m: Mutation, primary: Seq<u8>, start_ts: TimeStamp, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64)
    requires
        !(m is CheckNotExists),
        lock_shape(l, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(),
            txn_size, min_commit_ts, txn_source),
        start_ts.0 > 0, ttl < TTL_BOUND,
    ensures
        lock_record_ok(l), l.ts == start_ts,
        lock_floor(l) == floor_of(start_ts, min_commit_ts),
        is_data_lock(l) <==> is_data_mutation(m),
{
}

/// Two lock maps agree at key `k`: present in one iff in the other, with the same transaction.
pub open spec fn locks_agree_at(m1: Map<int, int>, m2: Map<int, int>, k: int) -> bool {
    m1.dom().contains(k) == m2.dom().contains(k) && (m2.dom().contains(k) ==> m1[k] == m2[k])
}

/// The locks of a prewrite chain's log at the keys not among its first `j` mutations: as in `log` (the frame of
/// the chain on the other keys).
pub open spec fn prewrite_locks_framed(log: Seq<Entry>, l2: Seq<Entry>, ms: Seq<Mutation>, j: int) -> bool {
    forall|k2: int| !(exists|j2: int| 0 <= j2 < j && kid((#[trigger] ms[j2]).spec_key().0@) == k2) ==>
        #[trigger] locks_agree_at(replay(l2).locks, replay(log).locks, k2)
}

/// The frame at `j = 0`: the log itself.
proof fn lemma_locks_framed_zero(log: Seq<Entry>, ms: Seq<Mutation>)
    ensures prewrite_locks_framed(log, log, ms, 0),
{
    assert forall|k2: int| !(exists|j2: int| 0 <= j2 < 0 && kid((#[trigger] ms[j2]).spec_key().0@) == k2) implies
        #[trigger] locks_agree_at(replay(log).locks, replay(log).locks, k2) by {}
}

/// The frame, read at one key.
proof fn lemma_locks_framed_at(log: Seq<Entry>, l2: Seq<Entry>, ms: Seq<Mutation>, j: int, k2: int)
    requires
        prewrite_locks_framed(log, l2, ms, j),
        !(exists|j2: int| 0 <= j2 < j && kid((#[trigger] ms[j2]).spec_key().0@) == k2),
    ensures locks_agree_at(replay(l2).locks, replay(log).locks, k2),
{
}

/// The frame of a chain of `j - 1` mutations is a frame of `j` (fewer keys are exempt).
proof fn lemma_locks_framed_mono(log: Seq<Entry>, l2: Seq<Entry>, ms: Seq<Mutation>, j: int)
    requires j >= 1, prewrite_locks_framed(log, l2, ms, j - 1),
    ensures prewrite_locks_framed(log, l2, ms, j),
{
    assert forall|k2: int| !(exists|j2: int| 0 <= j2 < j && kid((#[trigger] ms[j2]).spec_key().0@) == k2) implies
        #[trigger] locks_agree_at(replay(l2).locks, replay(log).locks, k2) by {
        assert(!(exists|j2: int| 0 <= j2 < j - 1 && kid((#[trigger] ms[j2]).spec_key().0@) == k2));
        lemma_locks_framed_at(log, l2, ms, j - 1, k2);
    }
}

/// The frame across the `j`-th mutation's lock: the new log locks the mutation's key and nothing else.
proof fn lemma_locks_framed_step(log: Seq<Entry>, l: Seq<Entry>, l2: Seq<Entry>, ms: Seq<Mutation>, j: int, t: int)
    requires
        j >= 1, prewrite_locks_framed(log, l, ms, j - 1),
        replay(l2).locks == replay(l).locks.insert(kid(ms[j - 1].spec_key().0@), t),
    ensures prewrite_locks_framed(log, l2, ms, j),
{
    let k = kid(ms[j - 1].spec_key().0@);
    assert forall|k2: int| !(exists|j2: int| 0 <= j2 < j && kid((#[trigger] ms[j2]).spec_key().0@) == k2) implies
        #[trigger] locks_agree_at(replay(l2).locks, replay(log).locks, k2) by {
        assert(!(exists|j2: int| 0 <= j2 < j - 1 && kid((#[trigger] ms[j2]).spec_key().0@) == k2));
        lemma_locks_framed_at(log, l, ms, j - 1, k2);
        assert(k != k2);
        assert(replay(l2).locks.dom().contains(k2) == replay(l).locks.dom().contains(k2));
        assert(replay(l).locks.dom().contains(k2) ==> replay(l2).locks[k2] == replay(l).locks[k2]);
    }
}

/// The chain of a prewrite command, folded into the log mutation by mutation (roadmap §3.4): as
/// `lemma_commit_segments`, with the client contract on the request (`muts_hosted`: the mutation kinds name the
/// transaction's data keys; the request's floor is the transaction's initial floor) and the freshness of the
/// transaction at each key (no record of a key committed at `t`).
pub proof fn lemma_prewrite_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        prewrite_chain(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs),
        muts_hosted(cfg, i, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        forall|j2: int| 0 <= j2 < ms.len() ==> fresh_start(replay(log), kid((#[trigger] ms[j2]).spec_key().0@), start_ts.0 as int),
        0 <= j <= ms.len(),
    ensures
        log_inv(cfg, i, prewrite_log(cfg, log, v, ms, start_ts, outs, j)),
        fully_closed(prewrite_log(cfg, log, v, ms, start_ts, outs, j)),
        couple(cfg, i, view_after(v, states[j]), replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j))),
        view_ok(view_after(v, states[j])),
        store_facts(cfg, i, replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j))),
        forall|j2: int| j <= j2 < ms.len() ==>
            fresh_start(replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)), kid((#[trigger] ms[j2]).spec_key().0@), start_ts.0 as int),
        forall|j2: int| j <= j2 < ms.len() ==> untouched(states[j], (#[trigger] ms[j2]).spec_key().0@),
        // a prewrite installs and rolls back nothing: every freshness fact survives
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).installed == replay(log).installed,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).rollback == replay(log).rollback,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).commit_auth == replay(log).commit_auth,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).abort_auth == replay(log).abort_auth, // [T2-4g]
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).commits == replay(log).commits,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).aborted == replay(log).aborted,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).pushed == replay(log).pushed,
        // the locks: the written mutations' keys locked by the transaction, the others as before
        prewrite_locks_framed(log, prewrite_log(cfg, log, v, ms, start_ts, outs, j), ms, j),
        forall|j2: int| 0 <= j2 < j && prewrite_writes(v, (#[trigger] ms[j2]).spec_key().0@, ms[j2], start_ts, outs[j2]) ==>
            replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).locks.dom().contains(kid(ms[j2].spec_key().0@))
            && replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).locks[kid(ms[j2].spec_key().0@)] == start_ts.0 as int,
    decreases j,
{
    let t = start_ts.0 as int;
    if j == 0 {
        assert(states[0].len() == 0);
        assert(view_after(v, states[0]) == v);
        assert(prewrite_log(cfg, log, v, ms, start_ts, outs, 0) == log);
        assert forall|j2: int| 0 <= j2 < ms.len() implies untouched(states[0], (#[trigger] ms[j2]).spec_key().0@) by {}
        // the lock frame, spelled in the postcondition's terms (a brittle instantiation otherwise)
        lemma_locks_framed_zero(log, ms);
        assert(prewrite_log(cfg, log, v, ms, start_ts, outs, j) == log);
    } else {
        lemma_prewrite_segments(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs, j - 1);
        let l = prewrite_log(cfg, log, v, ms, start_ts, outs, j - 1);
        let s = replay(l);
        let old = states[j - 1];
        let new = states[j];
        let m = ms[j - 1];
        let kb = m.spec_key().0@;
        let k = kid(kb);
        let vj = view_after(v, old);
        let r = outs[j - 1];
        assert((r is Ok && prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, old, new, r))
            || (r is Err && new == old));
        assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].keys.contains(k));
        if prewrite_writes(v, kb, m, start_ts, r) {
            assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, old, new, r));
            assert(lock_at(v, kb) is None);
            assert(lock_batch(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source));
            assert(untouched(old, kb));
            lemma_untouched(v, old, kb);
            assert(lock_at(vj, kb) is None);
            assert(rolls_back(vj, kb, t) == rolls_back(v, kb, t));
            let b = new[new.len() - 1]->Put_2@;
            let lk = lock_of(b).unwrap();
            lemma_lock_shape_ok(lk, m, primary, start_ts, ttl, txn_size, min_commit_ts, txn_source);
            assert(fresh_start(s, k, t));
            lemma_prewrite_cert(cfg, i, vj, s, kb, lk, start_ts, b);
            let label = prewrite_label(k, t);
            let s_ = local_apply(cfg, s, prewrite_ev(), Action::Prewrite { txn: t, key: k });
            assert(local_cert(cfg, i, s, s_, label));
            lemma_action_seg(cfg, i, l, label);
            let l2 = action_seg(cfg, l, label);
            assert(prewrite_log(cfg, log, v, ms, start_ts, outs, j) == l2);
            assert(replay(l2) == s_);
            lemma_lock_batch_view(v, old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source);
            let pv = prewrite_view(vj, kb, b);
            assert(view_after(v, new).lock == pv.lock);
            assert(view_after(v, new).write == pv.write);
            lemma_couple_lock_write(cfg, i, pv, view_after(v, new), s_);
            lemma_view_ok_lock_write(pv, view_after(v, new));
            lemma_prewrite_keeps_facts(cfg, i, s, k, t);
            assert forall|j2: int| j <= j2 < ms.len() implies fresh_start(s_, kid((#[trigger] ms[j2]).spec_key().0@), t) by {
                assert(fresh_start(s, kid(ms[j2].spec_key().0@), t));
            }
            assert(s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed);
            assert(s_.locks == s.locks.insert(k, t));
            lemma_locks_framed_step(log, l, l2, ms, j, t);
            assert(prewrite_log(cfg, log, v, ms, start_ts, outs, j) == l2);
            assert forall|j2: int| 0 <= j2 < j && prewrite_writes(v, (#[trigger] ms[j2]).spec_key().0@, ms[j2], start_ts, outs[j2]) implies
                s_.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s_.locks[kid(ms[j2].spec_key().0@)] == t by {
                if j2 < j - 1 {
                    assert(ms[j2].spec_key().0@ != kb);
                    lemma_kid_distinct(ms[j2].spec_key().0@, kb);
                }
            }
            assert forall|j2: int| j <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {
                assert(ms[j2].spec_key().0@ != kb);
                lemma_lock_batch_keeps_untouched(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size,
                    min_commit_ts, txn_source, ms[j2].spec_key().0@);
            }
        } else {
            assert(new == old);
            assert(prewrite_log(cfg, log, v, ms, start_ts, outs, j) == l);
            lemma_locks_framed_mono(log, l, ms, j);
            assert(prewrite_log(cfg, log, v, ms, start_ts, outs, j) == l);
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// Certificate stability (roadmap §3.4): a chain certified at the snapshot holds at the effect
// ---------------------------------------------------------------------------------------------------

/// [T2-4g] A prewrite chain reads its keys only (the lock, the versions, the rollback record): it holds at any view
/// agreeing with the snapshot's on them (`key_same`: the latches on the keys).
pub proof fn lemma_prewrite_chain_stable_same(v: MvccView, v2: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        prewrite_chain(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs),
        forall|j: int| 0 <= j < ms.len() ==> key_same(v, v2, (#[trigger] ms[j]).spec_key().0@),
    ensures prewrite_chain(v2, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs),
{
    let t = start_ts.0 as int;
    assert forall|j: int| 0 <= j < ms.len() implies
        (((#[trigger] outs[j]) is Ok && prewrite_step(v2, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, states[j], states[j + 1], outs[j]))
        || (outs[j] is Err && states[j + 1] == states[j])) by {
        let kb = ms[j].spec_key().0@;
        assert(key_same(v, v2, kb));
        if outs[j] is Ok {
            assert(prewrite_step(v, kb, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, states[j], states[j + 1], outs[j]));
            assert(lock_at(v2, kb) == lock_at(v, kb));
            assert forall|c: int| #[trigger] has_version(v2, kb, c) == has_version(v, kb, c) by {}
            assert(rolls_back(v2, kb, t) == rolls_back(v, kb, t));
        }
    }
}

/// [T2-4g] A lock batch for `kb` adds entries of `kb` alone (the value's entry at `kb`'s timestamped key, the lock at `kb`).
pub proof fn lemma_lock_batch_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, dom: ISet<u64>)
    requires
        lock_batch(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source),
        batch_held(old, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new, dom),
{
    let n = old.len() as int;
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < new.len() implies held(#[trigger] new[j], dom) by {
        if j < n { assert(new[j] == old[j]); }
        else if long_value(value) {
            if j == n { assert(held(new[n], dom)); } else { assert(held(new[n + 1], dom)); }
        } else { assert(held(new[n], dom)); }
    }
}

/// [T2-4g] A prewrite chain's batch writes its keys' hashes alone: held when the command holds its keys' tokens.
pub proof fn lemma_prewrite_chain_held(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, dom: ISet<u64>, j: int)
    requires
        prewrite_chain(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs),
        forall|j2: int| 0 <= j2 < ms.len() ==> dom.contains(key_hash((#[trigger] ms[j2]).spec_key().0@)),
        0 <= j <= ms.len(),
    ensures batch_held(states[j], dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].len() == 0);
    } else {
        lemma_prewrite_chain_held(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs, dom, j - 1);
        let m = ms[j - 1];
        let kb = m.spec_key().0@;
        let r = outs[j - 1];
        assert((r is Ok && prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, states[j - 1], states[j], r))
            || (r is Err && states[j] == states[j - 1]));
        if prewrite_writes(v, kb, m, start_ts, r) {
            lemma_lock_batch_held(states[j - 1], states[j], kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source, dom);
        } else {
            assert(states[j] == states[j - 1]);
        }
    }
}

/// A commit chain reads its keys only, so it holds at any view that differs from the snapshot's on other keys
/// (the batches other commands append between the snapshot and the effect, under the latches on `K`).
pub proof fn lemma_commit_chain_stable(v: MvccView, delta: Seq<Modify>, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>)
    requires
        commit_chain(v, keys, start_ts, cts, states, outs),
        forall|j: int| 0 <= j < keys.len() ==> untouched(delta, #[trigger] keys[j].0@),
    ensures commit_chain(view_after(v, delta), keys, start_ts, cts, states, outs),
{
    let v2 = view_after(v, delta);
    let t = start_ts.0 as int;
    assert forall|j: int| 0 <= j < keys.len() implies
        #[trigger] commit_outcome(v2, keys[j].0@, start_ts, cts, states[j], states[j + 1], outs[j]) by {
        let kb = keys[j].0@;
        assert(commit_outcome(v, kb, start_ts, cts, states[j], states[j + 1], outs[j]));
        lemma_untouched(v, delta, kb);
        assert forall|u: int, c: int| #[trigger] installs(v, kb, u, c) == installs(v2, kb, u, c) by {}
        assert forall|u: int, c: int| #[trigger] installs(v2, kb, u, c) == installs(v, kb, u, c) by {}
        if outs[j] is None {
            let c = choose|c: int| #[trigger] installs(v, kb, t, c);
            assert(installs(v2, kb, t, c));
        }
    }
}

/// [T2] `lemma_commit_chain_stable` from the keys' agreement alone (`key_same`, which a held token gives through
/// `lemma_slice_frame`): the chain holds at any view that agrees with the snapshot's on its keys.
pub proof fn lemma_commit_chain_stable_same(v: MvccView, v2: MvccView, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>)
    requires
        commit_chain(v, keys, start_ts, cts, states, outs),
        forall|j: int| 0 <= j < keys.len() ==> key_same(v, v2, (#[trigger] keys[j]).0@),
    ensures commit_chain(v2, keys, start_ts, cts, states, outs),
{
    let t = start_ts.0 as int;
    assert forall|j: int| 0 <= j < keys.len() implies
        #[trigger] commit_outcome(v2, keys[j].0@, start_ts, cts, states[j], states[j + 1], outs[j]) by {
        let kb = keys[j].0@;
        assert(commit_outcome(v, kb, start_ts, cts, states[j], states[j + 1], outs[j]));
        assert(key_same(v, v2, kb));
        assert forall|u: int, c: int| #[trigger] installs(v, kb, u, c) == installs(v2, kb, u, c) by {}
        assert forall|u: int, c: int| #[trigger] installs(v2, kb, u, c) == installs(v, kb, u, c) by {}
        if outs[j] is None {
            let c = choose|c: int| #[trigger] installs(v, kb, t, c);
            assert(installs(v2, kb, t, c));
        }
    }
}

/// [T2] A commit chain's batch writes its keys' hashes alone: held when the command holds its keys' tokens.
pub proof fn lemma_commit_chain_held(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, dom: ISet<u64>, j: int)
    requires
        commit_chain(v, keys, start_ts, cts, states, outs),
        forall|j2: int| 0 <= j2 < keys.len() ==> dom.contains(key_hash((#[trigger] keys[j2]).0@)),
        0 <= j <= keys.len(),
    ensures batch_held(states[j].modifies@, dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
    } else {
        lemma_commit_chain_held(v, keys, start_ts, cts, states, outs, dom, j - 1);
        let kb = keys[j - 1].0@;
        assert(commit_outcome_at(v, keys, start_ts, cts, states, outs, j - 1));
        if outs[j - 1] is Some {
            lemma_commit_batch_held(states[j - 1].modifies@, states[j].modifies@, kb, cts.0 as int, dom);
        }
    }
}

/// A commit chain of other keys leaves `other` untouched (the frame of a command's batch).
pub proof fn lemma_commit_chain_untouched(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, other: Seq<u8>, j: int)
    requires
        commit_chain(v, keys, start_ts, cts, states, outs),
        forall|j2: int| 0 <= j2 < keys.len() ==> #[trigger] keys[j2].0@ != other,
        0 <= j <= keys.len(),
    ensures untouched(states[j].modifies@, other),
    decreases j,
{
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
    } else {
        lemma_commit_chain_untouched(v, keys, start_ts, cts, states, outs, other, j - 1);
        let kb = keys[j - 1].0@;
        assert(commit_outcome_at(v, keys, start_ts, cts, states, outs, j - 1));
        if outs[j - 1] is Some {
            lemma_commit_keeps_untouched(states[j - 1].modifies@, states[j].modifies@, kb, cts.0 as int, other);
        }
    }
}

/// A prewrite chain reads its keys only: it holds at any view that differs from the snapshot's on other keys.
pub proof fn lemma_prewrite_chain_stable(v: MvccView, delta: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        prewrite_chain(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs),
        forall|j: int| 0 <= j < ms.len() ==> untouched(delta, (#[trigger] ms[j]).spec_key().0@),
    ensures
        prewrite_chain(view_after(v, delta), ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs),
        forall|j: int| 0 <= j < ms.len() ==>
            prewrite_writes(view_after(v, delta), (#[trigger] ms[j]).spec_key().0@, ms[j], start_ts, outs[j])
                == prewrite_writes(v, ms[j].spec_key().0@, ms[j], start_ts, outs[j]),
{
    let v2 = view_after(v, delta);
    let t = start_ts.0 as int;
    assert forall|j: int| 0 <= j < ms.len() implies
        (((#[trigger] outs[j]) is Ok && prewrite_step(v2, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, states[j], states[j + 1], outs[j]))
        || (outs[j] is Err && states[j + 1] == states[j]))
        && prewrite_writes(v2, ms[j].spec_key().0@, ms[j], start_ts, outs[j]) == prewrite_writes(v, ms[j].spec_key().0@, ms[j], start_ts, outs[j]) by {
        let kb = ms[j].spec_key().0@;
        lemma_untouched(v, delta, kb);
        assert(rolls_back(v2, kb, t) == rolls_back(v, kb, t));
    }
}

/// The log a prewrite chain folds to is the same from the effect's view as from the snapshot's.
pub proof fn lemma_prewrite_log_stable(cfg: TCfg, log: Seq<Entry>, v: MvccView, delta: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        forall|j2: int| 0 <= j2 < ms.len() ==>
            prewrite_writes(view_after(v, delta), (#[trigger] ms[j2]).spec_key().0@, ms[j2], start_ts, outs[j2])
                == prewrite_writes(v, ms[j2].spec_key().0@, ms[j2], start_ts, outs[j2]),
        0 <= j <= ms.len(),
    ensures prewrite_log(cfg, log, view_after(v, delta), ms, start_ts, outs, j) == prewrite_log(cfg, log, v, ms, start_ts, outs, j),
    decreases j,
{
    if j > 0 {
        lemma_prewrite_log_stable(cfg, log, v, delta, ms, start_ts, outs, j - 1);
        assert(prewrite_writes(view_after(v, delta), ms[j - 1].spec_key().0@, ms[j - 1], start_ts, outs[j - 1])
            == prewrite_writes(v, ms[j - 1].spec_key().0@, ms[j - 1], start_ts, outs[j - 1]));
    }
}

/// A prewrite chain of other keys leaves `other` untouched.
pub proof fn lemma_prewrite_chain_untouched(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, other: Seq<u8>, j: int)
    requires
        prewrite_chain(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs),
        forall|j2: int| 0 <= j2 < ms.len() ==> (#[trigger] ms[j2]).spec_key().0@ != other,
        0 <= j <= ms.len(),
    ensures untouched(states[j], other),
    decreases j,
{
    if j == 0 {
        assert(states[0].len() == 0);
    } else {
        lemma_prewrite_chain_untouched(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs, other, j - 1);
        let m = ms[j - 1];
        let kb = m.spec_key().0@;
        let r = outs[j - 1];
        assert((r is Ok && prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, states[j - 1], states[j], r))
            || (r is Err && states[j] == states[j - 1]));
        if prewrite_writes(v, kb, m, start_ts, r) {
            lemma_lock_batch_keeps_untouched(states[j - 1], states[j], kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(),
                txn_size, min_commit_ts, txn_source, other);
        } else {
            assert(states[j] == states[j - 1]);
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The folded logs extend the log; the request's facts across the scan's reordering
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_commit_log_extends(cfg: TCfg, log: Seq<Entry>, keys: Seq<Key>, t: int, cts: int, outs: Seq<Option<ReleasedLock>>, j: int)
    requires 0 <= j,
    ensures extends(log, commit_log(cfg, log, keys, t, cts, outs, j)),
    decreases j,
{
    if j == 0 {
        lemma_extends_refl(log);
    } else {
        lemma_commit_log_extends(cfg, log, keys, t, cts, outs, j - 1);
        let l = commit_log(cfg, log, keys, t, cts, outs, j - 1);
        if outs[j - 1] is Some {
            let label = commit_label(cfg, kid(keys[j - 1].0@), t, cts);
            lemma_action_seg_extends(cfg, l, label);
            lemma_extends_trans(log, l, action_seg(cfg, l, label));
        }
    }
}

pub proof fn lemma_prewrite_log_extends(cfg: TCfg, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires 0 <= j,
    ensures extends(log, prewrite_log(cfg, log, v, ms, start_ts, outs, j)),
    decreases j,
{
    if j == 0 {
        lemma_extends_refl(log);
    } else {
        lemma_prewrite_log_extends(cfg, log, v, ms, start_ts, outs, j - 1);
        let l = prewrite_log(cfg, log, v, ms, start_ts, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        if prewrite_writes(v, kb, ms[j - 1], start_ts, outs[j - 1]) {
            let label = prewrite_label(kid(kb), start_ts.0 as int);
            lemma_action_seg_extends(cfg, l, label);
            lemma_extends_trans(log, l, action_seg(cfg, l, label));
        }
    }
}

/// An optimistic prewrite's mutations are plain mutations.
pub proof fn lemma_muts_optimistic(ms: Seq<Mutation>)
    ensures muts::<Optimistic>(ms) == ms,
{
    assert(muts::<Optimistic>(ms) =~= ms);
}

/// The request's facts hold of the mutations in the order processed (an index permutation of the request's).
pub proof fn lemma_muts_hosted_perm(cfg: TCfg, i: int, ns: Seq<Mutation>, ms: Seq<Mutation>, perm: Seq<int>, t: int)
    requires permuted(ns, ms, perm), muts_hosted(cfg, i, ns, t),
    ensures muts_hosted(cfg, i, ms, t),
{
    assert forall|j: int| 0 <= j < ms.len() implies {
        let kb = (#[trigger] ms[j]).spec_key().0@;
        &&& is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb))
        &&& (is_data_mutation(ms[j]) <==> cfg.c[t].data_keys.contains(kid(kb)))
    } by {
        assert(ms[j] == ns[perm[j]]);
    }
    assert forall|j: int, j2: int| 0 <= j < j2 < ms.len() implies (#[trigger] ms[j]).spec_key().0@ != (#[trigger] ms[j2]).spec_key().0@ by {
        assert(ms[j] == ns[perm[j]]);
        assert(ms[j2] == ns[perm[j2]]);
        assert(perm[j] != perm[j2]);
    }
}

} // verus!

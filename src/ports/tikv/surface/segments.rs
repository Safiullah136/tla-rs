//! [T-slice] From a command's chain to the node log's segments (roadmap §3.2, §3.4: the candidate change `Δ`).
//! A command's certificate (`commands/{commit,prewrite}.rs`) is a chain over the keys it processed: the buffer
//! states between the keys and each key's outcome at the snapshot's view. This module folds such a chain into
//! the store's log: one `action_seg` per key the command wrote (a duplicate commit, a prewrite of the
//! transaction's own lock, a `CheckNotExists`, a swallowed error append nothing), each certified by the key's
//! certificate (`couple.rs`) at the view the batch has reached, so that at the end the log's certificate holds,
//! the Couple ties the view after the whole batch to the log's replay, and the facts the next command's
//! certificates need (`store_facts`, the freshness of the timestamps) are carried through. This is what the
//! store's effect event (roadmap §3.3) appends to `H`.

use crate::ports::tikv::surface::state_match::coupled;
use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::opener;
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, TLabel, Entry, local_guard, local_apply, local_cert, replay, log_inv, fully_closed,
    action_seg, lemma_action_seg, push_sets, local_sets, Field, Value as FValue};
use crate::protocol::TiKV::t0_instance::lemma_action_seg_prefix;
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, lock_of, axiom_kid, axiom_kof, axiom_with_ts, key_hash, with_ts, user_of};
use vstd::iset::ISet;
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, TTL_BOUND, key_same};
use crate::ports::tikv::surface::couple::{held, commit_outcome, mine, lock_floor, is_data_lock, installs, rolls_back, couple, store_facts, fresh_at,
    fresh_start, apply_modify, view_after, untouched, lemma_untouched, commit_chain, commit_bytes, commit_ev, commit_action, lemma_marked_of_fresh, fresh_installed, commit_marked,
    commit_label, commit_view, lemma_commit_batch_view, lemma_commit_keeps_untouched, lemma_commit_cert, prewrite_ev,
    prewrite_label, prewrite_view, lock_record_ok, lemma_prewrite_cert, batch_held, lemma_commit_batch_held};
use crate::ports::tikv::storage::txn::{prewrite_step, lock_batch, lock_shape, lock_type_of, long_value};
use crate::ports::tikv::storage::txn::{lock_batch_async, lock_shape_async, too_large};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_async, sec_at, lemma_lock_batch_async_keeps_untouched};
use crate::ports::tikv::surface::couple::{lock_record_async_ok, prewrite_async_ev, prewrite_async_label, lemma_prewrite_async_cert, concerns, lock_txn};
use crate::ports::tikv::surface::couple::decided_commit; // [T3b-4 step 2b]
use crate::protocol::TiKV::model::Read;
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
    crate::ports::tikv::surface::couple::lemma_giveup_keep_writes(cfg, i, v1, s, v2, s); // [PL-2]
    crate::ports::tikv::surface::couple::lemma_push_keep_writes(cfg, i, v1, s, v2, s); // [PL-2]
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
        s1.fence == s2.fence, // [T3b-3]
        s1.commits == s2.commits, s1.aborted == s2.aborted, s1.decided == s2.decided, // [T3b-4 step 2]
        s1.pess == s2.pess, s1.cp == s2.cp, // [T4b]
        s1.gave_up == s2.gave_up, s1.pushed == s2.pushed, // [PL-2]
        // [T3b-4 step 2b] the authority may differ (the status observed): its facts are asked of `s2` directly
        forall|t: int| #[trigger] s2.commit_auth.dom().contains(t) ==> s2.commits.dom().contains(t) && s2.commit_auth[t] == s2.commits[t],
        forall|t: int| #[trigger] s2.decided.dom().contains(t) ==> s2.commit_auth.dom().contains(t) && s2.commit_auth[t] == s2.decided[t],
        forall|t: int| #[trigger] s2.abort_auth.contains(t) ==> s2.aborted.contains(t), // [T3b-4 step 2b-3]
        couple(cfg, i, v, s1), store_facts(cfg, i, s1),
    ensures couple(cfg, i, v, s2), store_facts(cfg, i, s2),
{
}

/// `view_ok` reads the lock and write column families only.
pub proof fn lemma_view_ok_lock_write(v1: MvccView, v2: MvccView)
    requires v1.lock == v2.lock, v1.write == v2.write, view_ok(v1),
    ensures view_ok(v2),
{
    // [T3b-5] the lock marks' clauses read the lock and the records, the same in both views
    assert forall|k: Seq<u8>| #[trigger] v2.lock.dom().contains(k) implies crate::ports::tikv::surface::views::lock_marks_ok(v2, k) by {
        assert(v1.lock.dom().contains(k));
        assert(crate::ports::tikv::surface::views::key_same(v1, v2, k));
        crate::ports::tikv::surface::views::lemma_lock_marks_of_key_same(v1, v2, k);
    }
}

// ---------------------------------------------------------------------------------------------------
// The facts a store's projection carries, across one action
// ---------------------------------------------------------------------------------------------------

/// A commit of `k` by `t` at `c` keeps `store_facts`: it unlocks `k` and installs `(t, k)`, and the installed
/// record's transaction is known; the other keys' freshness is untouched.
pub proof fn lemma_commit_keeps_facts(cfg: TCfg, i: int, s: Proj, k: int, t: int, c: int)
    requires
        store_facts(cfg, i, s), tx_known(cfg, t),
        // [T3b-4 step 2] the lock released is `t`'s ([step 2b] decided or not: a decided primary's commit installs it);
        // an undecided primary's commit is of an uncommitted transaction (the Couple at the call sites)
        s.locks.dom().contains(k) && s.locks[k] == t,
        k == cfg.c[t].primary && !s.decided.dom().contains(t) ==> !s.commits.dom().contains(t),
    ensures
        store_facts(cfg, i, local_apply(cfg, s, commit_ev(c), commit_action(cfg, s, k, t))),
        forall|k2: int, c2: int| k2 != k && #[trigger] fresh_at(s, k2, c2) ==>
            fresh_at(local_apply(cfg, s, commit_ev(c), commit_action(cfg, s, k, t)), k2, c2),
        forall|k2: int, t2: int| k2 != k && #[trigger] fresh_start(s, k2, t2) ==>
            fresh_start(local_apply(cfg, s, commit_ev(c), commit_action(cfg, s, k, t)), k2, t2),
        forall|k2: int, c2: int| c2 != c && #[trigger] fresh_at(s, k2, c2) ==>
            fresh_at(local_apply(cfg, s, commit_ev(c), commit_action(cfg, s, k, t)), k2, c2),
        // [T2-3d] and every key keeps its freshness for any start timestamp other than the commit timestamp installed
        forall|k2: int, t2: int| t2 != c && #[trigger] fresh_start(s, k2, t2) ==>
            fresh_start(local_apply(cfg, s, commit_ev(c), commit_action(cfg, s, k, t)), k2, t2),
{
    let s_ = local_apply(cfg, s, commit_ev(c), commit_action(cfg, s, k, t));
    assert(s_.rollback == s.rollback);
    // [T3b-4 step 2] a decided transaction keeps its primary's lock and minimum, or its record: the lock released is
    // `t`'s ([step 2b] a decided `t`'s primary is installed by this very commit)
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s_.decided == s.decided);
        if !s.installed.dom().contains((t2, cfg.c[t2].primary)) {
            assert(s.locks[cfg.c[t2].primary] == t2);
            if cfg.c[t2].primary == k { assert(t2 == t); assert(s_.installed.dom().contains((t, k))); }
        }
    }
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
    // [T3b-4 step 2] the key was unlocked: no decided transaction's primary lock is there to lose
    let s_ = local_apply(cfg, s, prewrite_ev(), Action::Prewrite { txn: t, key: k });
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s_.decided == s.decided);
        if !s.installed.dom().contains((t2, cfg.c[t2].primary)) { assert(cfg.c[t2].primary != k); }
    }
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
    lemma_push_sets_len(log.push(opener(cfg, label)), local_sets(cfg, replay(log), label));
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
        if outs[j - 1] is Some {
            // [T4c] a stale pessimistic lock of the transaction, removed with no record: its pessimistic rollback
            if outs[j - 1].unwrap().commit_ts.0 == 0 {
                action_seg(cfg, l, crate::ports::tikv::surface::couple::pess_rollback_label(kid(keys[j - 1].0@), t))
            } else { action_seg(cfg, l, commit_label(cfg, replay(l), kid(keys[j - 1].0@), t, cts)) }
        } else { l }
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
        coupled(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        commit_chain(v, keys, start_ts, cts, states, outs),
        keys_hosted(cfg, i, keys, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        // [T2-4e] the keys the chain commits are fresh for the commit timestamp (a key already committed — the
        // duplicate's `None` — gets no segment and needs no freshness)
        forall|j2: int| 0 <= j2 < keys.len() && outs[j2] is Some ==> fresh_at(replay(log), kid(#[trigger] keys[j2].0@), cts.0 as int),
        start_ts.0 < cts.0,
        decided_commit(replay(log), start_ts.0 as int, cts.0 as int), // [T3b-4 step 2b] a decided transaction: decided and committed at `cts`
        !replay(log).gave_up.contains(start_ts.0 as int), // [PL-2] the client contract: no commit of a given-up transaction
        0 <= j <= keys.len(),
    ensures
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).decided == replay(log).decided, // [T3b-4 step 2]
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).gave_up == replay(log).gave_up, // [PL-2]
        log_inv(cfg, i, commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)),
        fully_closed(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)),
        coupled(cfg, i, view_after(v, states[j].modifies@), replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j))),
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
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).fence == replay(log).fence, // [T3b-3]
        crate::ports::tikv::surface::couple::mins_shrink(replay(log), replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j))), // [T3b-4 step 2b-3]
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).aborted == replay(log).aborted,
        // [T4c-H3i] a record appears for `start_ts` alone (the transaction frame)
        forall|p: (int, int)| p.0 != start_ts.0 as int && #[trigger] replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).installed.dom().contains(p)
            ==> replay(log).installed.dom().contains(p),
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).abort_auth == replay(log).abort_auth,
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).decided == replay(log).decided, // [T3b-4 step 2] the frame on the decisions
        forall|t2: int| t2 != start_ts.0 as int ==>
            (#[trigger] replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits.dom().contains(t2)
                == replay(log).commits.dom().contains(t2)),
        (exists|j2: int| 0 <= j2 < j && outs[j2] is Some && outs[j2].unwrap().commit_ts.0 != 0 && kid((#[trigger] keys[j2]).0@) == cfg.c[start_ts.0 as int].primary) ==>
            replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits.dom().contains(start_ts.0 as int)
            && replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits[start_ts.0 as int] == cts.0 as int,
        !(exists|j2: int| 0 <= j2 < j && outs[j2] is Some && outs[j2].unwrap().commit_ts.0 != 0 && kid((#[trigger] keys[j2]).0@) == cfg.c[start_ts.0 as int].primary) ==>
            replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits == replay(log).commits,
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    // [PL-9] the classic freshness gives what the general fold needs (`lemma_marked_of_fresh`), and the fold keeps the
    // rollbacks and the fences, so the freshness of the keys still ahead
    let c = cts.0 as int;
    assert forall|j2: int| 0 <= j2 < keys.len() && outs[j2] is Some implies commit_key_ok(replay(log), v, #[trigger] keys[j2].0@, c) by {
        assert(is_encoded(keys[j2].0@) && mine(cfg, i, kid(keys[j2].0@)));
        lemma_marked_of_fresh(cfg, i, v, replay(log), keys[j2].0@, c);
    }
    lemma_commit_segments_m(cfg, i, log, v, keys, start_ts, cts, states, outs, j);
    let l = commit_log(cfg, log, keys, start_ts.0 as int, c, outs, j);
    assert forall|j2: int| j <= j2 < keys.len() && outs[j2] is Some implies fresh_at(replay(l), kid(#[trigger] keys[j2].0@), c) by {
        assert(fresh_at(replay(log), kid(keys[j2].0@), c));
        assert(fresh_installed(replay(l), kid(keys[j2].0@), c));
    }
}

/// [PL-9] What a commit's fold needs of a key it writes: no installed record at the commit timestamp, and a rollback there,
/// if any, marked on the lock (TiKV's overlapped rollback: the record carries it as its flag); a stale pessimistic lock
/// writes no record and needs neither mark.
pub open spec fn commit_key_ok(s: Proj, v: MvccView, kb: Seq<u8>, cts: int) -> bool {
    &&& fresh_installed(s, kid(kb), cts)
    &&& ((lock_at(v, kb) is Some && crate::ports::tikv::surface::couple::is_pess_lock(lock_at(v, kb).unwrap())) || commit_marked(v, kb, cts))
}

pub proof fn lemma_commit_segments_m(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        commit_chain(v, keys, start_ts, cts, states, outs),
        keys_hosted(cfg, i, keys, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        // [T2-4e] the keys the chain commits are fresh for the commit timestamp (a key already committed — the
        // duplicate's `None` — gets no segment and needs no freshness); [PL-9] fresh as a commit needs it: no installed
        // record there, a rollback there marked on the lock (`commit_key_ok`)
        forall|j2: int| 0 <= j2 < keys.len() && outs[j2] is Some ==> commit_key_ok(replay(log), v, #[trigger] keys[j2].0@, cts.0 as int),
        start_ts.0 < cts.0,
        decided_commit(replay(log), start_ts.0 as int, cts.0 as int), // [T3b-4 step 2b] a decided transaction: decided and committed at `cts`
        !replay(log).gave_up.contains(start_ts.0 as int), // [PL-2] the client contract: no commit of a given-up transaction
        0 <= j <= keys.len(),
    ensures
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).decided == replay(log).decided, // [T3b-4 step 2]
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).gave_up == replay(log).gave_up, // [PL-2]
        log_inv(cfg, i, commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)),
        fully_closed(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)),
        couple(cfg, i, view_after(v, states[j].modifies@), replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j))),
        view_ok(view_after(v, states[j].modifies@)),
        store_facts(cfg, i, replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j))),
        forall|j2: int| j <= j2 < keys.len() && outs[j2] is Some ==>
            fresh_installed(replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)), kid(#[trigger] keys[j2].0@), cts.0 as int),
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).rollback == replay(log).rollback, // [PL-9]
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
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).fence == replay(log).fence, // [T3b-3]
        crate::ports::tikv::surface::couple::mins_shrink(replay(log), replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j))), // [T3b-4 step 2b-3]
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).aborted == replay(log).aborted,
        // [T4c-H3i] a record appears for `start_ts` alone (the transaction frame)
        forall|p: (int, int)| p.0 != start_ts.0 as int && #[trigger] replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).installed.dom().contains(p)
            ==> replay(log).installed.dom().contains(p),
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).abort_auth == replay(log).abort_auth,
        replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).decided == replay(log).decided, // [T3b-4 step 2] the frame on the decisions
        forall|t2: int| t2 != start_ts.0 as int ==>
            (#[trigger] replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits.dom().contains(t2)
                == replay(log).commits.dom().contains(t2)),
        (exists|j2: int| 0 <= j2 < j && outs[j2] is Some && outs[j2].unwrap().commit_ts.0 != 0 && kid((#[trigger] keys[j2]).0@) == cfg.c[start_ts.0 as int].primary) ==>
            replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits.dom().contains(start_ts.0 as int)
            && replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits[start_ts.0 as int] == cts.0 as int,
        !(exists|j2: int| 0 <= j2 < j && outs[j2] is Some && outs[j2].unwrap().commit_ts.0 != 0 && kid((#[trigger] keys[j2]).0@) == cfg.c[start_ts.0 as int].primary) ==>
            replay(commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j)).commits == replay(log).commits,
    decreases j,
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let t = start_ts.0 as int;
    let c = cts.0 as int;
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
        assert(view_after(v, states[0].modifies@) == v);
        assert(commit_log(cfg, log, keys, t, c, outs, 0) == log);
        assert(crate::ports::tikv::surface::couple::mins_shrink(replay(log), replay(log))); // [T3b-4 step 2b-3]
        assert forall|j2: int| 0 <= j2 < keys.len() implies untouched(states[0].modifies@, #[trigger] keys[j2].0@) by {}
    } else {
        lemma_commit_segments_m(cfg, i, log, v, keys, start_ts, cts, states, outs, j - 1);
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
                if crate::ports::tikv::surface::couple::is_pess_lock(lock) {
                    // [T4c] the transaction's stale pessimistic lock, removed with no record: its pessimistic rollback
                    assert(kof(k) == kb);
                    assert(rel.commit_ts.0 == 0);
                    let label = crate::ports::tikv::surface::couple::pess_rollback_label(k, t);
                    crate::ports::tikv::surface::couple::lemma_pess_rollback_cert(cfg, i, vj, s, kb, start_ts);
                    let s_ = local_apply(cfg, s, crate::protocol::TiKV::ghost_log::no_ev(), Action::PessimisticRollback { txn: t, key: k });
                    lemma_action_seg(cfg, i, l, label);
                    let l2 = action_seg(cfg, l, label);
                    assert(commit_log(cfg, log, keys, t, c, outs, j) == l2);
                    assert(replay(l2) == s_);
                    // the view after: the unlock alone
                    assert(new == old.push(new.last()));
                    assert(new.drop_last() == old);
                    crate::ports::tikv::surface::abort::lemma_apply_unlock(vj, new.last(), kb);
                    assert(view_after(v, new) == crate::ports::tikv::surface::couple::pess_rollback_view(vj, kb));
                    assert(s.locks.dom().contains(k) && s.locks[k] == t && s.pess.dom().contains(k));
                    crate::ports::tikv::surface::couple::lemma_pess_rollback_keeps_facts(cfg, i, s, k, t);
                    assert(s_.decided == s.decided && s_.commits == s.commits && s_.installed == s.installed && s_.mins == s.mins.remove(k));
                    assert(crate::ports::tikv::surface::couple::mins_shrink(s, s_));
                    crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), s, s_);
                    assert forall|j2: int| j <= j2 < keys.len() && outs[j2] is Some implies fresh_installed(s_, kid(#[trigger] keys[j2].0@), c) by {
                        assert(keys[j2].0@ != kb);
                        lemma_kid_distinct(keys[j2].0@, kb);
                        assert(fresh_installed(s, kid(keys[j2].0@), c));
                    }
                    assert(s_.rollback == s.rollback); // [PL-9]
                    assert forall|j2: int| j <= j2 < keys.len() implies untouched(new, #[trigger] keys[j2].0@) by {
                        assert(keys[j2].0@ != kb);
                        crate::ports::tikv::surface::couple::lemma_unlock_keeps_untouched(states[j - 1], states[j], kb, keys[j2].0@);
                    }
                    assert forall|k2: int, c2: int| outside(keys, k2) && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(s_, k2, c2) by {
                        assert(fresh_at(s, k2, c2));
                    }
                    assert forall|k2: int, t2: int| outside(keys, k2) && #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(s_, k2, t2) by {
                        assert(fresh_start(s, k2, t2));
                    }
                    assert forall|k2: int, c2: int| c2 != c && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(s_, k2, c2) by {
                        assert(fresh_at(s, k2, c2));
                    }
                    assert forall|k2: int, t2: int| t2 != c && #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(s_, k2, t2) by {
                        assert(fresh_start(s, k2, t2));
                    }
                    assert(s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.aborted == s.aborted && s_.fence == s.fence);
                    assert forall|j2: int| 0 <= j2 < j && outs[j2] is Some && outs[j2].unwrap().commit_ts.0 != 0 && kid((#[trigger] keys[j2]).0@) == cfg.c[t].primary implies j2 < j - 1 by {}
                } else {
                    let b = commit_bytes(old, new);
                    // [PL-9] the key as the commit needs it: no installed record at `c` (carried), a rollback at `c` marked
                    // on the lock (read at the snapshot's view: the key is untouched so far)
                    assert(fresh_installed(s, k, c));
                    assert(commit_key_ok(replay(log), v, kb, c));
                    assert(lock_at(v, kb) == Some(lock) && !crate::ports::tikv::surface::couple::is_pess_lock(lock));
                    assert(commit_marked(v, kb, c));
                    assert(rolls_back(vj, kb, c) == rolls_back(v, kb, c));
                    assert(commit_marked(vj, kb, c));
                    assert(decided_commit(s, t, c)); // [T3b-4 step 2b] the frame at the previous key (`decided` kept; `commits[t]` at `c` once committed)
                    assert(kof(k) == kb);
                    assert(lock_at(vj, kof(k)) == Some(lock));
                    assert(s.locks.dom().contains(k));
                    assert(lock_txn(lock) == t);
                    assert(s.locks[k] == t);
                    lemma_commit_cert(cfg, i, vj, s, kb, lock, start_ts, c, b);
                    let label = commit_label(cfg, s, k, t, c);
                    let s_ = local_apply(cfg, s, commit_ev(c), commit_action(cfg, s, k, t));
                    assert(local_cert(cfg, i, s, s_, label));
                    lemma_action_seg(cfg, i, l, label);
                    let l2 = action_seg(cfg, l, label);
                    assert(commit_log(cfg, log, keys, t, c, outs, j) == l2);
                    assert(replay(l2) == s_);
                    assert(s_.locks == s.locks.remove(k) && s_.mins == s.mins.remove(k)); // [T3b-4 step 2b-3] the minima frame
                    assert(crate::ports::tikv::surface::couple::mins_shrink(s, s_));
                    crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), s, s_);
                    lemma_commit_batch_view(v, old, new, kb, c);
                    assert(view_after(v, new) == commit_view(vj, kb, c, b));
                    assert(k == cfg.c[t].primary && !s.decided.dom().contains(t) ==> !s.commits.dom().contains(t)) by { // [T3b-4 step 2b] the Couple
                        if k == cfg.c[t].primary { assert(crate::protocol::TiKV::ghost_log::primary_home(cfg, t) == i); assert(!s.installed.dom().contains((t, k))); }
                    }
                    lemma_commit_keeps_facts(cfg, i, s, k, t, c);
                    assert forall|j2: int| j <= j2 < keys.len() && outs[j2] is Some implies fresh_installed(s_, kid(#[trigger] keys[j2].0@), c) by {
                        assert(keys[j2].0@ != kb);
                        lemma_kid_distinct(keys[j2].0@, kb);
                        assert(fresh_installed(s, kid(keys[j2].0@), c));
                    }
                    assert(s_.rollback == s.rollback); // [PL-9]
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
                        assert(kid(keys[j - 1].0@) == cfg.c[t].primary && outs[j - 1] is Some && outs[j - 1].unwrap().commit_ts.0 != 0);
                    } else {
                        assert(s_.commits == s.commits);
                        assert forall|j2: int| 0 <= j2 < j && outs[j2] is Some && outs[j2].unwrap().commit_ts.0 != 0 && kid((#[trigger] keys[j2]).0@) == cfg.c[t].primary implies j2 < j - 1 by {}
                    }
                }
            },
            None => {
                assert(states[j] == states[j - 1]);
                assert(commit_log(cfg, log, keys, t, c, outs, j) == l);
            },
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// [T4c-H3f] The pessimistic rollback command: its chain as segments
// ---------------------------------------------------------------------------------------------------

/// [T4c-H3f] The keys a pessimistic rollback request names: encoded, hosted here, distinct (a pessimistic lock may sit on
/// a key the transaction only locks, so no key of the transaction is asked for).
pub open spec fn pr_hosted(cfg: TCfg, i: int, keys: Seq<Key>) -> bool {
    &&& forall|j: int| 0 <= j < keys.len() ==> is_encoded(#[trigger] keys[j].0@) && mine(cfg, i, kid(keys[j].0@))
    &&& forall|j: int, j2: int| 0 <= j < j2 < keys.len() ==> #[trigger] keys[j].0@ != #[trigger] keys[j2].0@
}

/// [T4c-H3f] The log after the first `j` keys of a pessimistic rollback: a `PessimisticRollback` segment per key whose lock
/// went, nothing for the others.
pub open spec fn pr_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, fut: TimeStamp, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        let l = pr_log(cfg, log, v, keys, start_ts, fut, j - 1);
        if crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_rolls(v, keys[j - 1].0@, start_ts, fut) {
            action_seg(cfg, l, crate::ports::tikv::surface::couple::pess_rollback_label(kid(keys[j - 1].0@), start_ts.0 as int))
        } else { l }
    }
}

pub open spec fn pr_sched(sched: Seq<int>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, fut: TimeStamp, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { sched } else {
        let sc = pr_sched(sched, v, keys, start_ts, fut, j - 1);
        if crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_rolls(v, keys[j - 1].0@, start_ts, fut) { sc.push(0) } else { sc }
    }
}

/// [T4c-H3f] The chain of a pessimistic rollback, folded into the log key by key: each removed lock is the transaction's
/// pessimistic lock (`lemma_pess_rollback_cert`); the log stays certified and coupled to the view after the batch so far;
/// the remaining keys are untouched; the step writes the locks, their minima and the pessimistic marks alone.
pub proof fn lemma_pr_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, fut: TimeStamp,
    states: Seq<MvccTxn>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_chain(v, keys, start_ts, fut, states),
        pr_hosted(cfg, i, keys),
        0 <= j <= keys.len(),
    ensures ({
        let l = pr_log(cfg, log, v, keys, start_ts, fut, j);
        &&& log_inv(cfg, i, l) && fully_closed(l) && extends(log, l)
        &&& couple(cfg, i, view_after(v, states[j].modifies@), replay(l))
        &&& view_ok(view_after(v, states[j].modifies@))
        &&& store_facts(cfg, i, replay(l))
        &&& forall|j2: int| j <= j2 < keys.len() ==> untouched(states[j].modifies@, #[trigger] keys[j2].0@)
        &&& replay(l) == (Proj { locks: replay(l).locks, lock_min: replay(l).lock_min, mins: replay(l).mins, pess: replay(l).pess, ..replay(log) })
        &&& crate::ports::tikv::surface::couple::mins_shrink(replay(log), replay(l))
    }),
    decreases j,
{
    let t = start_ts.0 as int;
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
        assert(view_after(v, states[0].modifies@) == v);
        lemma_extends_refl(log);
        assert(crate::ports::tikv::surface::couple::mins_shrink(replay(log), replay(log)));
        assert forall|j2: int| 0 <= j2 < keys.len() implies untouched(states[0].modifies@, #[trigger] keys[j2].0@) by {}
    } else {
        lemma_pr_segments(cfg, i, log, v, keys, start_ts, fut, states, j - 1);
        let l = pr_log(cfg, log, v, keys, start_ts, fut, j - 1);
        let s = replay(l);
        let old = states[j - 1];
        let new = states[j];
        let kb = keys[j - 1].0@;
        let k = kid(kb);
        let vj = view_after(v, old.modifies@);
        assert(crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_outcome_at(v, keys, start_ts, fut, states, j - 1));
        assert(crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_key_outcome(v, kb, start_ts, fut, old, new));
        assert(is_encoded(kb) && mine(cfg, i, k));
        assert(untouched(old.modifies@, kb));
        lemma_untouched(v, old.modifies@, kb);
        assert(lock_at(vj, kb) == lock_at(v, kb));
        if crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_rolls(v, kb, start_ts, fut) {
            assert(kof(k) == kb);
            // the Couple at the running view, step by step
            assert(lock_at(vj, kof(k)) is Some);
            assert(s.locks.dom().contains(k));
            assert(s.locks[k] == lock_txn(lock_at(vj, kof(k)).unwrap()));
            assert(s.locks[k] == t);
            assert(crate::ports::tikv::surface::couple::is_pess_lock(lock_at(vj, kof(k)).unwrap()));
            assert(s.pess.dom().contains(k));
            assert(!crate::ports::tikv::surface::couple::has_min(cfg, k, lock_at(vj, kof(k)).unwrap()));
            assert(!s.mins.dom().contains(k));
            let label = crate::ports::tikv::surface::couple::pess_rollback_label(k, t);
            crate::ports::tikv::surface::couple::lemma_pess_rollback_cert(cfg, i, vj, s, kb, start_ts);
            let s_ = local_apply(cfg, s, crate::protocol::TiKV::ghost_log::no_ev(), Action::PessimisticRollback { txn: t, key: k });
            lemma_action_seg(cfg, i, l, label);
            let l2 = action_seg(cfg, l, label);
            assert(pr_log(cfg, log, v, keys, start_ts, fut, j) == l2);
            assert(replay(l2) == s_);
            crate::ports::tikv::surface::couple::lemma_pess_rollback_keeps_facts(cfg, i, s, k, t);
            lemma_action_seg_extends(cfg, l, label);
            lemma_extends_trans(log, l, l2);
            // the view after: the unlock alone
            assert(new.modifies@ == old.modifies@.push(new.modifies@.last()));
            assert(new.modifies@.drop_last() == old.modifies@);
            crate::ports::tikv::surface::abort::lemma_apply_unlock(vj, new.modifies@.last(), kb);
            assert(view_after(v, new.modifies@) == crate::ports::tikv::surface::couple::pess_rollback_view(vj, kb));
            assert(crate::ports::tikv::surface::couple::mins_shrink(s, s_));
            crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), s, s_);
            assert forall|j2: int| j <= j2 < keys.len() implies untouched(new.modifies@, #[trigger] keys[j2].0@) by {
                assert(keys[j2].0@ != kb);
                crate::ports::tikv::surface::couple::lemma_unlock_keeps_untouched(old, new, kb, keys[j2].0@);
            }
        } else {
            assert(new == old);
            assert(pr_log(cfg, log, v, keys, start_ts, fut, j) == l);
        }
    }
}

/// [T4c-H3f] A pessimistic rollback's chain reads each key alone: the same at a view agreeing on the keys.
pub proof fn lemma_pr_chain_stable_same(v: MvccView, v2: MvccView, keys: Seq<Key>, start_ts: TimeStamp, fut: TimeStamp, states: Seq<MvccTxn>)
    requires
        crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_chain(v, keys, start_ts, fut, states),
        forall|j: int| 0 <= j < keys.len() ==> key_same(v, v2, (#[trigger] keys[j]).0@),
    ensures crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_chain(v2, keys, start_ts, fut, states),
{
    assert forall|j: int| 0 <= j < keys.len() implies #[trigger] crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_outcome_at(v2, keys, start_ts, fut, states, j) by {
        assert(crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_outcome_at(v, keys, start_ts, fut, states, j));
        assert(key_same(v, v2, keys[j].0@));
    }
}

/// [T4c-H3f] A pessimistic rollback's batch holds entries of its keys alone.
pub proof fn lemma_pr_chain_held(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, fut: TimeStamp, states: Seq<MvccTxn>, dom: ISet<u64>, j: int)
    requires
        crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_chain(v, keys, start_ts, fut, states),
        forall|j2: int| 0 <= j2 < keys.len() ==> dom.contains(key_hash((#[trigger] keys[j2]).0@)),
        0 <= j <= keys.len(),
    ensures crate::ports::tikv::surface::couple::batch_held(states[j].modifies@, dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
        assert forall|i: int| 0 <= i < states[0].modifies@.len() implies held(#[trigger] states[0].modifies@[i], dom) by {}
    } else {
        lemma_pr_chain_held(v, keys, start_ts, fut, states, dom, j - 1);
        assert(crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_outcome_at(v, keys, start_ts, fut, states, j - 1));
        if crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_rolls(v, keys[j - 1].0@, start_ts, fut) {
            crate::ports::tikv::surface::couple::lemma_unlock_batch_held(states[j - 1], states[j], keys[j - 1].0@, dom);
        } else {
            assert(states[j] == states[j - 1]);
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// [T4c-H3f] The acquire command: its chain as segments
// ---------------------------------------------------------------------------------------------------

/// [T4c-H3f] The acquire's premises on a request (`acq_ready`'s, as the fold reads them): a pessimistic transaction's
/// request on keys it may lock, hosted here, encoded and distinct; a TSO start, a bounded TTL, the request's primary the
/// transaction's, the feature switch off; [T4c-H3l] the request's minimum at most the transaction's floor. [PL-2] P-1 (the
/// transaction pending at the store) is withdrawn: the static part is all, and `log` is read no more.
pub open spec fn acq_premises(cfg: TCfg, i: int, log: Seq<Entry>, keys: Seq<(Key, bool, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, fut: TimeStamp, min_commit_ts: TimeStamp) -> bool
{
    acq_static(cfg, i, keys, start_ts, primary, ttl, fut, min_commit_ts)
}

/// [T4c-H3j] The acquire's premises that read no history (the request's shape and the client contract).
pub open spec fn acq_static(cfg: TCfg, i: int, keys: Seq<(Key, bool, bool)>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    fut: TimeStamp, min_commit_ts: TimeStamp) -> bool
{
    let t = start_ts.0 as int;
    &&& tx_known(cfg, t) && cfg.pessimistic.contains(t) && start_ts.0 > 0 && fut.0 >= start_ts.0
    // [T4c-H3l] the client contract: the acquire's minimum puts a floor at most the transaction's (client-go takes
    // `for_update_ts + 1` for its acquires and its prewrite, and prewrites at its latest `for_update_ts`)
    &&& floor_of(start_ts, min_commit_ts) <= cfg.c[t].initial_floor
    &&& ttl < TTL_BOUND && !crate::ports::tikv::surface::host_types::features_enabled()
    &&& kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[t].primary
    &&& forall|j: int| 0 <= j < keys.len() ==> is_encoded((#[trigger] keys[j]).0.0@) && mine(cfg, i, kid(keys[j].0.0@))
        && cfg.c[t].lockable.contains(kid(keys[j].0.0@)) && !keys[j].2
    &&& forall|j: int, j2: int| 0 <= j < j2 < keys.len() ==> (#[trigger] keys[j]).0.0@ != (#[trigger] keys[j2]).0.0@
}

/// [T4c-H3j] An acquire's chain reads each key alone: the same at a view agreeing on the keys.
pub proof fn lemma_acq_chain_stable_same(v: MvccView, v2: MvccView, keys: Seq<(Key, bool, bool)>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, fut: TimeStamp, min_commit_ts: TimeStamp, allow: bool, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(crate::ports::tikv::storage::PessimisticLockKeyResult, OldValue)>>)
    requires
        crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_chain(v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs),
        forall|j: int| 0 <= j < keys.len() ==> key_same(v, v2, (#[trigger] keys[j]).0.0@),
    ensures crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_chain(v2, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs),
{
    assert forall|j: int| 0 <= j < keys.len() implies #[trigger] crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_at(v2, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs, j) by {
        assert(crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_at(v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs, j));
        let kb = keys[j].0.0@;
        assert(key_same(v, v2, kb));
        if states[j + 1] != states[j] {
            let f = states[j + 1].last()->PessimisticLock_1.for_update_ts;
            crate::ports::tikv::surface::couple::lemma_acquire_facts_same(v, v2, kb, start_ts, fut, allow, f);
        }
    }
}

/// [T4c-H3j] An acquire's batch holds entries of its keys alone.
pub proof fn lemma_acq_chain_held(v: MvccView, keys: Seq<(Key, bool, bool)>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, fut: TimeStamp,
    min_commit_ts: TimeStamp, allow: bool, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(crate::ports::tikv::storage::PessimisticLockKeyResult, OldValue)>>, dom: ISet<u64>, j: int)
    requires
        crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_chain(v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs),
        forall|j2: int| 0 <= j2 < keys.len() ==> dom.contains(key_hash((#[trigger] keys[j2]).0.0@)),
        0 <= j <= keys.len(),
    ensures crate::ports::tikv::surface::couple::batch_held(states[j], dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].len() == 0);
        assert forall|n: int| 0 <= n < states[0].len() implies held(#[trigger] states[0][n], dom) by {}
    } else {
        lemma_acq_chain_held(v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs, dom, j - 1);
        assert(crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_at(v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs, j - 1));
        if states[j] != states[j - 1] {
            assert(states[j] == states[j - 1].push(states[j].last()));
            assert forall|n: int| 0 <= n < states[j].len() implies held(#[trigger] states[j][n], dom) by {
                if n < states[j - 1].len() { assert(states[j][n] == states[j - 1][n]); }
                else { assert(states[j][n] == states[j].last()); assert(dom.contains(key_hash(keys[j - 1].0.0@))); }
            }
        }
    }
}

/// [T4c-H3f] The `j`-th key's acquire wrote its lock entry (the second disjunct of `acquire_step`).
pub open spec fn acq_writes(states: Seq<Seq<Modify>>, j: int) -> bool { states[j + 1] != states[j] }

/// [T4c-H3f] The lock the `j`-th key's acquire wrote.
pub open spec fn acq_lock(states: Seq<Seq<Modify>>, j: int) -> crate::ports::tikv::txn_types::PessimisticLock {
    states[j + 1].last()->PessimisticLock_1
}

/// [T4c-H3f] The log after the first `j` keys of an acquire: an `AcquirePessimistic` segment per lock written, at the
/// `for_update_ts` it carries.
pub open spec fn acq_log(cfg: TCfg, log: Seq<Entry>, keys: Seq<(Key, bool, bool)>, t: int, states: Seq<Seq<Modify>>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        let l = acq_log(cfg, log, keys, t, states, j - 1);
        if acq_writes(states, j - 1) {
            action_seg(cfg, l, crate::ports::tikv::surface::couple::acquire_label(kid(keys[j - 1].0.0@), t, acq_lock(states, j - 1).for_update_ts.0 as int))
        } else { l }
    }
}

pub open spec fn acq_sched(sched: Seq<int>, states: Seq<Seq<Modify>>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { sched } else {
        let sc = acq_sched(sched, states, j - 1);
        if acq_writes(states, j - 1) { sc.push(0) } else { sc }
    }
}

/// [T4c-H3f] The chain of an acquire, folded into the log key by key: each written lock is certified
/// (`lemma_acquire_cert`, the action's facts re-read at the running view, P-1 from the request); the log stays certified
/// and coupled to the view after the batch so far; the remaining keys are untouched; the step writes the locks, their
/// minima, the pessimistic marks and the conflict points alone.
pub proof fn lemma_acq_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, keys: Seq<(Key, bool, bool)>,
    start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, fut: TimeStamp, min_commit_ts: TimeStamp, allow: bool,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(crate::ports::tikv::storage::PessimisticLockKeyResult, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_chain(v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs),
        acq_premises(cfg, i, log, keys, start_ts, primary, ttl, fut, min_commit_ts),
        0 <= j <= keys.len(),
    ensures ({
        let l = acq_log(cfg, log, keys, start_ts.0 as int, states, j);
        &&& log_inv(cfg, i, l) && fully_closed(l) && extends(log, l)
        &&& couple(cfg, i, view_after(v, states[j]), replay(l))
        &&& view_ok(view_after(v, states[j]))
        &&& store_facts(cfg, i, replay(l))
        &&& forall|j2: int| j <= j2 < keys.len() ==> untouched(states[j], #[trigger] keys[j2].0.0@)
        &&& replay(l) == (Proj { locks: replay(l).locks, lock_min: replay(l).lock_min, pess: replay(l).pess, cp: replay(l).cp, ..replay(log) })
        // [T4c-H3j] an existing lock keeps its owner (a fresh lock lands on a free key, a re-lock keeps the owner)
        &&& forall|k2: int| #[trigger] replay(log).locks.dom().contains(k2) ==> replay(l).locks.dom().contains(k2) && replay(l).locks[k2] == replay(log).locks[k2]
    }),
    decreases j,
{
    let t = start_ts.0 as int;
    if j == 0 {
        assert(view_after(v, states[0]) == v);
        lemma_extends_refl(log);
        assert forall|j2: int| 0 <= j2 < keys.len() implies untouched(states[0], #[trigger] keys[j2].0.0@) by {}
    } else {
        lemma_acq_segments(cfg, i, log, v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs, j - 1);
        let l = acq_log(cfg, log, keys, t, states, j - 1);
        let s = replay(l);
        let old = states[j - 1];
        let new = states[j];
        let kb = keys[j - 1].0.0@;
        let k = kid(kb);
        let vj = view_after(v, old);
        assert(crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_at(v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs, j - 1));
        assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].lockable.contains(k));
        assert(untouched(old, kb));
        lemma_untouched(v, old, kb);
        if acq_writes(states, j - 1) {
            let pl = acq_lock(states, j - 1);
            let f = pl.for_update_ts.0 as int;
            assert(new == old.push(new.last()));
            assert(new.drop_last() == old);
            crate::ports::tikv::surface::couple::lemma_acquire_facts_same(v, vj, kb, start_ts, fut, allow, pl.for_update_ts);
            assert(kof(k) == kb);
            // the request's primary names the key when the key is the transaction's primary
            assert(k == cfg.c[t].primary ==> crate::ports::tikv::surface::codec::enc_key(pl.primary@) == kb) by {
                crate::ports::tikv::surface::codec::axiom_enc_dec(primary);
                if k == cfg.c[t].primary {
                    crate::ports::tikv::surface::codec::axiom_kid(kb);
                    crate::ports::tikv::surface::codec::axiom_kid(crate::ports::tikv::surface::codec::enc_key(primary));
                    assert(kb == crate::ports::tikv::surface::codec::enc_key(primary));
                }
            }
            assert(pl.min_commit_ts == min_commit_ts); // [T4c-H3l] the record's minimum is the request's
            crate::ports::tikv::surface::couple::lemma_acquire_cert(cfg, i, vj, s, kb, start_ts, fut, allow, pl);
            let label = crate::ports::tikv::surface::couple::acquire_label(k, t, f);
            let s_ = local_apply(cfg, s, crate::ports::tikv::surface::couple::acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: f });
            lemma_action_seg(cfg, i, l, label);
            let l2 = action_seg(cfg, l, label);
            assert(acq_log(cfg, log, keys, t, states, j) == l2);
            assert(replay(l2) == s_);
            crate::ports::tikv::surface::couple::lemma_acquire_keeps_facts(cfg, i, s, k, t, f);
            lemma_action_seg_extends(cfg, l, label);
            lemma_extends_trans(log, l, l2);
            assert(view_after(v, new) == crate::ports::tikv::surface::couple::acquire_view(vj, kb, pl));
            assert forall|j2: int| j <= j2 < keys.len() implies untouched(new, #[trigger] keys[j2].0.0@) by {
                assert(keys[j2].0.0@ != kb);
                assert forall|n: int| 0 <= n < new.len() implies !concerns(#[trigger] new[n], keys[j2].0.0@) by {
                    if n < old.len() { assert(new[n] == old[n]); }
                }
            }
        } else {
            assert(new == old);
            assert(acq_log(cfg, log, keys, t, states, j) == l);
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// [T4c-H3g] The pessimistic prewrite command: its chain as segments
// ---------------------------------------------------------------------------------------------------

/// [T4c-H3g] A pessimistic prewrite's batch: the lock record put (after the long value, if any), the write CF untouched.
pub proof fn lemma_lock_batch_p_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, value: Option<Value>, txn_size: u64, txn_source: u64)
    requires crate::ports::tikv::storage::txn::lock_batch_p(old, new, kb, lock_type, primary, start_ts, value, txn_size, txn_source),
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

/// [T4c-H3g] The pessimistic prewrite's premises (`pp_ready`'s, as the fold reads them): the optimistic prewrite's request
/// contract (`muts_hosted`, the floor, the primary, a TSO start, a bounded TTL) for a pessimistic transaction, on keys it
/// may lock, at a `for_update_ts` at or above its start. [T4c-H3l] They read no view: the floor of the transaction's
/// pessimistic lock at a secondary, which the conversion reads, is the Couple's (`lemma_pess_floor`; the acquire's
/// request contract).
pub open spec fn pp_premises(cfg: TCfg, i: int, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    min_commit_ts: TimeStamp, fut: TimeStamp) -> bool
{
    let t = start_ts.0 as int;
    &&& muts_hosted(cfg, i, ms, t) && tx_known(cfg, t) && cfg.pessimistic.contains(t)
    &&& start_ts.0 > 0 && ttl < TTL_BOUND && fut.0 >= start_ts.0
    &&& floor_of(start_ts, min_commit_ts) == cfg.c[t].initial_floor
    &&& kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[t].primary
    &&& forall|j: int| 0 <= j < ms.len() ==> cfg.c[t].lockable.contains(kid((#[trigger] ms[j]).spec_key().0@))
}

/// [T4c-H3g] The premises hold of the mutations in the order processed (an index permutation of the request's).
pub proof fn lemma_pp_premises_perm(cfg: TCfg, i: int, ns: Seq<crate::ports::tikv::storage::txn::commands::prewrite::PessimisticMutation>,
    ms: Seq<crate::ports::tikv::storage::txn::commands::prewrite::PessimisticMutation>, perm: Seq<int>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    min_commit_ts: TimeStamp, fut: TimeStamp)
    requires
        permuted(ns, ms, perm),
        pp_premises(cfg, i, muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ns), start_ts, primary, ttl, min_commit_ts, fut),
    ensures pp_premises(cfg, i, muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms), start_ts, primary, ttl, min_commit_ts, fut),
{
    let a = muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ns);
    let b = muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms);
    assert(permuted(a, b, perm)) by {
        assert forall|j: int| 0 <= j < b.len() implies #[trigger] b[j] == a[perm[j]] by { assert(ms[j] == ns[perm[j]]); }
    }
    lemma_muts_hosted_perm(cfg, i, a, b, perm, start_ts.0 as int);
    assert forall|j: int| 0 <= j < b.len() implies cfg.c[start_ts.0 as int].lockable.contains(kid((#[trigger] b[j]).spec_key().0@)) by {
        assert(b[j] == a[perm[j]]);
    }
}

/// [T4c-H3g] The `j`-th mutation wrote its record.
pub open spec fn pp_writes(states: Seq<Seq<Modify>>, j: int) -> bool { states[j + 1] != states[j] }

/// [T4c-H3g] The record the `j`-th mutation wrote (the batch's last entry).
pub open spec fn pp_bytes(states: Seq<Seq<Modify>>, j: int) -> Seq<u8> { states[j + 1].last()->Put_2@ }

/// [T4c-H3g] The log after the first `j` mutations of a pessimistic prewrite: per record written, over the transaction's
/// pessimistic lock the conversion's `PrewritePessimistic` (then, on a pushed primary, `PushMin`), over a free key the
/// amend's `AcquirePessimistic` at the start then `PrewritePessimistic`.
pub open spec fn pp_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, t: int, states: Seq<Seq<Modify>>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        let l = pp_log(cfg, log, v, ms, t, states, j - 1);
        let k = kid(ms[j - 1].spec_key().0@);
        if pp_writes(states, j - 1) {
            if lock_at(v, ms[j - 1].spec_key().0@) is Some {
                let l1 = action_seg(cfg, l, crate::ports::tikv::surface::couple::prewrite_pess_label(k, t));
                let lk = lock_of(pp_bytes(states, j - 1)).unwrap();
                if crate::ports::tikv::surface::couple::conv_pushed(cfg, lk) { action_seg(cfg, l1, crate::ports::tikv::surface::abort::push_label(t, lock_floor(lk))) } else { l1 }
            } else {
                action_seg(cfg, action_seg(cfg, l, crate::ports::tikv::surface::couple::acquire_label(k, t, t)), crate::ports::tikv::surface::couple::prewrite_pess_label(k, t))
            }
        } else { l }
    }
}

/// [T4c-H3g] The log after the first segment of the `j`-th mutation's record (the conversion's `PrewritePessimistic`, the
/// amend's `AcquirePessimistic`): what the composition admits before the second.
pub open spec fn pp_mid(cfg: TCfg, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, t: int, states: Seq<Seq<Modify>>, j: int) -> Seq<Entry> {
    let l = pp_log(cfg, log, v, ms, t, states, j);
    let k = kid(ms[j].spec_key().0@);
    if lock_at(v, ms[j].spec_key().0@) is Some { action_seg(cfg, l, crate::ports::tikv::surface::couple::prewrite_pess_label(k, t)) }
    else { action_seg(cfg, l, crate::ports::tikv::surface::couple::acquire_label(k, t, t)) }
}

pub open spec fn pp_sched(sched: Seq<int>, cfg: TCfg, v: MvccView, ms: Seq<Mutation>, states: Seq<Seq<Modify>>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { sched } else {
        let sc = pp_sched(sched, cfg, v, ms, states, j - 1);
        if pp_writes(states, j - 1) {
            if lock_at(v, ms[j - 1].spec_key().0@) is Some && !crate::ports::tikv::surface::couple::conv_pushed(cfg, lock_of(pp_bytes(states, j - 1)).unwrap()) { sc.push(0) }
            else { sc.push(0).push(0) }
        } else { sc }
    }
}

/// [T4c-H3g] The chain of a pessimistic prewrite, folded into the log mutation by mutation: each record written certifies
/// as the conversion (`lemma_conversion_cert`) or the amend (`lemma_amend_cert`) at the running view; the log stays
/// certified and coupled to the view after the batch so far; the remaining keys are untouched; the step writes the locks,
/// their minima, the pessimistic marks, the conflict points and the pushes alone.
pub proof fn lemma_pp_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_pess(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts,
            txn_source, fut, states, outs),
        pp_premises(cfg, i, ms, start_ts, primary, ttl, min_commit_ts, fut),
        0 <= j <= ms.len(),
    ensures ({
        let l = pp_log(cfg, log, v, ms, start_ts.0 as int, states, j);
        &&& log_inv(cfg, i, l) && fully_closed(l) && extends(log, l)
        &&& couple(cfg, i, view_after(v, states[j]), replay(l))
        &&& view_ok(view_after(v, states[j]))
        &&& store_facts(cfg, i, replay(l))
        &&& forall|j2: int| j <= j2 < ms.len() ==> untouched(states[j], (#[trigger] ms[j2]).spec_key().0@)
        &&& replay(l) == (Proj { locks: replay(l).locks, lock_min: replay(l).lock_min, pess: replay(l).pess, cp: replay(l).cp,
            pushed: replay(l).pushed, ..replay(log) })
        // [T4c-H3k] an existing lock keeps its owner (a conversion keeps the lock, an amend locks a free key)
        &&& forall|k2: int| #[trigger] replay(log).locks.dom().contains(k2) ==> replay(l).locks.dom().contains(k2) && replay(l).locks[k2] == replay(log).locks[k2]
        // the log after the step's first segment, certified too (the composition admits the two in turn)
        &&& j >= 1 && pp_writes(states, j - 1) ==> log_inv(cfg, i, pp_mid(cfg, log, v, ms, start_ts.0 as int, states, j - 1))
            && fully_closed(pp_mid(cfg, log, v, ms, start_ts.0 as int, states, j - 1))
    }),
    decreases j,
{
    let t = start_ts.0 as int;
    if j == 0 {
        assert(view_after(v, states[0]) == v);
        lemma_extends_refl(log);
        assert forall|j2: int| 0 <= j2 < ms.len() implies untouched(states[0], (#[trigger] ms[j2]).spec_key().0@) by {}
    } else {
        lemma_pp_segments(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, states, outs, j - 1);
        let l = pp_log(cfg, log, v, ms, t, states, j - 1);
        let s = replay(l);
        let old = states[j - 1];
        let new = states[j];
        let m = ms[j - 1];
        let kb = m.spec_key().0@;
        let k = kid(kb);
        let vj = view_after(v, old);
        let r = outs[j - 1];
        assert((r is Ok && crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, None, old, new, r))
            || (r is Err && new == old));
        assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].keys.contains(k) && cfg.c[t].lockable.contains(k));
        assert(untouched(old, kb));
        lemma_untouched(v, old, kb);
        if pp_writes(states, j - 1) {
            assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, None, old, new, r));
            let lt = lock_type_of(m).unwrap();
            assert(crate::ports::tikv::storage::txn::lock_batch_p(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source));
            let b = pp_bytes(states, j - 1);
            assert(new[new.len() - 1] == new.last());
            let lk = lock_of(b).unwrap();
            assert(lk == crate::ports::tikv::storage::txn::batch_lock(old, new, m.spec_value()));
            // the record: a pessimistic transaction's prewrite record the widened view admits, of the mutation's kind, naming
            // the request's primary
            assert(lk.ts == start_ts && lk.primary@ == primary && lk.lock_type == lt);
            assert(is_data_lock(lk) <==> cfg.c[t].data_keys.contains(k));
            crate::ports::tikv::surface::codec::axiom_enc_dec(primary);
            if k == cfg.c[t].primary {
                crate::ports::tikv::surface::codec::axiom_kid(kb);
                crate::ports::tikv::surface::codec::axiom_kid(crate::ports::tikv::surface::codec::enc_key(primary));
                assert(kb == crate::ports::tikv::surface::codec::enc_key(primary));
            }
            lemma_lock_batch_p_view(v, old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source);
            let pv = crate::ports::tikv::surface::couple::prewrite_view(vj, kb, b);
            assert(view_after(v, new).lock == pv.lock);
            assert(view_after(v, new).write == pv.write);
            assert forall|j2: int| j <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {
                assert(ms[j2].spec_key().0@ != kb);
                crate::ports::tikv::storage::txn::commands::prewrite::lemma_lock_batch_p_keeps_untouched(old, new, kb, lt, primary, start_ts,
                    m.spec_value(), txn_size, txn_source, ms[j2].spec_key().0@);
            }
            if lock_at(v, kb) is Some {
                // the conversion of the transaction's own pessimistic lock
                let l0 = lock_at(v, kb).unwrap();
                assert(l0.ts == start_ts && l0.lock_type == LockType::Pessimistic);
                assert(lock_at(vj, kb) == Some(l0));
                assert(crate::ports::tikv::surface::couple::lock_record_pess_ok(lk));
                crate::ports::tikv::surface::couple::lemma_pess_floor(cfg, i, v, replay(log), kb); // [T4c-H3l] the lock's floor, the Couple's
                assert(lock_floor(lk) >= cfg.c[t].initial_floor);
                assert(k != cfg.c[t].primary ==> lock_floor(lk) == cfg.c[t].initial_floor);
                crate::ports::tikv::surface::couple::lemma_conversion_cert(cfg, i, vj, s, kb, lk, b);
                let label1 = crate::ports::tikv::surface::couple::prewrite_pess_label(k, t);
                let s1 = local_apply(cfg, s, crate::protocol::TiKV::ghost_log::no_ev(), Action::PrewritePessimistic { txn: t, key: k });
                lemma_action_seg(cfg, i, l, label1);
                let l1 = action_seg(cfg, l, label1);
                assert(replay(l1) == s1);
                crate::ports::tikv::surface::couple::lemma_prewrite_pess_keeps_facts(cfg, i, s, k, t);
                lemma_action_seg_extends(cfg, l, label1);
                lemma_extends_trans(log, l, l1);
                if crate::ports::tikv::surface::couple::conv_pushed(cfg, lk) {
                    let label2 = crate::ports::tikv::surface::abort::push_label(t, lock_floor(lk));
                    let s2 = local_apply(cfg, s1, label2.ev, Action::PushMin { txn: t, lower: lock_floor(lk) });
                    lemma_action_seg(cfg, i, l1, label2);
                    let l2 = action_seg(cfg, l1, label2);
                    assert(pp_log(cfg, log, v, ms, t, states, j) == l2);
                    assert(replay(l2) == s2);
                    crate::ports::tikv::surface::couple::lemma_push_keeps_facts(cfg, i, s1, label2.ev, t, lock_floor(lk));
                    lemma_action_seg_extends(cfg, l1, label2);
                    lemma_extends_trans(log, l1, l2);
                    lemma_couple_lock_write(cfg, i, pv, view_after(v, new), s2);
                } else {
                    assert(pp_log(cfg, log, v, ms, t, states, j) == l1);
                    lemma_couple_lock_write(cfg, i, pv, view_after(v, new), s1);
                }
                lemma_view_ok_lock_write(pv, view_after(v, new));
            } else {
                // the amend over a free key: every version below the start
                assert(lock_at(vj, kb) is None);
                assert forall|c: int| #[trigger] has_version(vj, kb, c) implies c < lk.ts.0 by {
                    assert(has_version(v, kb, c));
                }
                assert(crate::ports::tikv::surface::couple::lock_record_pess_ok(lk));
                assert(lock_floor(lk) == cfg.c[t].initial_floor);
                crate::ports::tikv::surface::couple::lemma_amend_cert(cfg, i, vj, s, kb, lk, b);
                let label1 = crate::ports::tikv::surface::couple::acquire_label(k, t, t);
                let s1 = local_apply(cfg, s, crate::ports::tikv::surface::couple::acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: t });
                lemma_action_seg(cfg, i, l, label1);
                let l1 = action_seg(cfg, l, label1);
                assert(replay(l1) == s1);
                crate::ports::tikv::surface::couple::lemma_acquire_keeps_facts(cfg, i, s, k, t, t);
                lemma_action_seg_extends(cfg, l, label1);
                let label2 = crate::ports::tikv::surface::couple::prewrite_pess_label(k, t);
                let s2 = local_apply(cfg, s1, crate::protocol::TiKV::ghost_log::no_ev(), Action::PrewritePessimistic { txn: t, key: k });
                lemma_action_seg(cfg, i, l1, label2);
                let l2 = action_seg(cfg, l1, label2);
                assert(pp_log(cfg, log, v, ms, t, states, j) == l2);
                assert(replay(l2) == s2);
                crate::ports::tikv::surface::couple::lemma_prewrite_pess_keeps_facts(cfg, i, s1, k, t);
                lemma_action_seg_extends(cfg, l1, label2);
                lemma_extends_trans(log, l, l1);
                lemma_extends_trans(log, l1, l2);
                lemma_couple_lock_write(cfg, i, pv, view_after(v, new), s2);
                lemma_view_ok_lock_write(pv, view_after(v, new));
            }
        } else {
            assert(new == old);
            assert(pp_log(cfg, log, v, ms, t, states, j) == l);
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
pub proof fn lemma_lock_shape_ok(l: crate::ports::tikv::txn_types::Lock, m: Mutation, primary: Seq<u8>, start_ts: TimeStamp, ttl: u64,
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
        coupled(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        prewrite_chain(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs),
        muts_hosted(cfg, i, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)] the request's primary is the transaction's (the client contract)
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        0 <= j <= ms.len(),
    ensures
        log_inv(cfg, i, prewrite_log(cfg, log, v, ms, start_ts, outs, j)),
        fully_closed(prewrite_log(cfg, log, v, ms, start_ts, outs, j)),
        coupled(cfg, i, view_after(v, states[j]), replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j))),
        store_facts(cfg, i, replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j))),
        forall|j2: int| j <= j2 < ms.len() ==> untouched(states[j], (#[trigger] ms[j2]).spec_key().0@),
        // a prewrite installs and rolls back nothing: every freshness fact survives
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).installed == replay(log).installed,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).fence == replay(log).fence, // [T3b-3] the frame on the fences
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).rollback == replay(log).rollback,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).commit_auth == replay(log).commit_auth,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).abort_auth == replay(log).abort_auth, // [T2-4g]
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).commits == replay(log).commits,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).aborted == replay(log).aborted,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).gave_up == replay(log).gave_up, // [PL-2]
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).pushed == replay(log).pushed,
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).mins == replay(log).mins, // [T3b-2] a classic prewrite records no minimum
        replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).decided == replay(log).decided, // [T3b-4 step 2b] the frame on the decisions
        crate::ports::tikv::surface::couple::mins_shrink(replay(log), replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j))), // [T3b-4 step 2b-3] no async lock appears
        // the locks: the written mutations' keys locked by the transaction, the others as before
        prewrite_locks_framed(log, prewrite_log(cfg, log, v, ms, start_ts, outs, j), ms, j),
        forall|j2: int| 0 <= j2 < j && prewrite_writes(v, (#[trigger] ms[j2]).spec_key().0@, ms[j2], start_ts, outs[j2]) ==>
            replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).locks.dom().contains(kid(ms[j2].spec_key().0@))
            && replay(prewrite_log(cfg, log, v, ms, start_ts, outs, j)).locks[kid(ms[j2].spec_key().0@)] == start_ts.0 as int,
    decreases j,
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let t = start_ts.0 as int;
    if j == 0 {
        assert(states[0].len() == 0);
        assert(view_after(v, states[0]) == v);
        assert(prewrite_log(cfg, log, v, ms, start_ts, outs, 0) == log);
        assert(crate::ports::tikv::surface::couple::mins_shrink(replay(log), replay(log))); // [T3b-4 step 2b-3]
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
            // [T3b-5 step 3c (C)] the lock names the request's primary, the transaction's: at the primary key it names the key
            assert(lk.primary@ == primary);
            crate::ports::tikv::surface::codec::axiom_enc_dec(primary);
            if kid(kb) == cfg.c[start_ts.0 as int].primary {
                crate::ports::tikv::surface::codec::axiom_kid(kb);
                crate::ports::tikv::surface::codec::axiom_kid(crate::ports::tikv::surface::codec::enc_key(primary));
                assert(kb == crate::ports::tikv::surface::codec::enc_key(primary));
            }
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
            assert(s_.fence == s.fence); // [T3b-3]
            assert(s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed);
            assert(s_.locks == s.locks.insert(k, t));
            // [T3b-4 step 2b-3] the minima frame: the key had no lock (the guard), the minima are as they were
            assert(!s.locks.dom().contains(k));
            assert(s_.mins == s.mins);
            assert(crate::ports::tikv::surface::couple::mins_shrink(s, s_)) by {
                assert forall|k2: int| #[trigger] s_.mins.dom().contains(k2) && s_.locks.dom().contains(k2) implies
                    s.mins.dom().contains(k2) && s.locks.dom().contains(k2) && s_.locks[k2] == s.locks[k2] by {
                    if k2 == k { assert(s.mins.dom().contains(k)); assert(s.locks.dom().contains(k)); }
                }
            }
            crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), s, s_);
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

/// [T4c-H3k] A pessimistic prewrite chain reads its keys only (the lock, the versions): it holds at any view agreeing
/// with the snapshot's on them (`key_same`: the latches on the keys).
pub proof fn lemma_prewrite_chain_pess_stable_same(v: MvccView, v2: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_pess(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, states, outs),
        forall|j: int| 0 <= j < ms.len() ==> key_same(v, v2, (#[trigger] ms[j]).spec_key().0@),
    ensures crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_pess(v2, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, states, outs),
{
    assert forall|j: int| 0 <= j < ms.len() implies
        (((#[trigger] outs[j]) is Ok && crate::ports::tikv::storage::txn::prewrite_step_pess(v2, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl,
            txn_size, min_commit_ts, txn_source, fut, None, states[j], states[j + 1], outs[j]))
        || (outs[j] is Err && states[j + 1] == states[j])) by {
        let kb = ms[j].spec_key().0@;
        assert(key_same(v, v2, kb));
        if outs[j] is Ok {
            assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
                fut, None, states[j], states[j + 1], outs[j]));
            assert(lock_at(v2, kb) == lock_at(v, kb));
            assert forall|c: int| #[trigger] has_version(v2, kb, c) == has_version(v, kb, c) by {}
        }
    }
}

/// [T4c-H3k] A pessimistic lock batch for `kb` adds entries of `kb` alone (as `lemma_lock_batch_held`).
pub proof fn lemma_lock_batch_p_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, value: Option<Value>, txn_size: u64, txn_source: u64, dom: ISet<u64>)
    requires
        crate::ports::tikv::storage::txn::lock_batch_p(old, new, kb, lock_type, primary, start_ts, value, txn_size, txn_source),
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

/// [T4c-H3k] A pessimistic prewrite chain's batch writes its keys' hashes alone: held when the command holds its keys'
/// tokens.
pub proof fn lemma_prewrite_chain_pess_held(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, dom: ISet<u64>, j: int)
    requires
        crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_pess(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, states, outs),
        forall|j2: int| 0 <= j2 < ms.len() ==> dom.contains(key_hash((#[trigger] ms[j2]).spec_key().0@)),
        0 <= j <= ms.len(),
    ensures batch_held(states[j], dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].len() == 0);
    } else {
        lemma_prewrite_chain_pess_held(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, states, outs, dom, j - 1);
        let m = ms[j - 1];
        let kb = m.spec_key().0@;
        let r = outs[j - 1];
        assert((r is Ok && crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts,
            txn_source, fut, None, states[j - 1], states[j], r)) || (r is Err && states[j] == states[j - 1]));
        if r is Ok && !(lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts && lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic) {
            lemma_lock_batch_p_held(states[j - 1], states[j], kb, lock_type_of(m).unwrap(), primary, start_ts, m.spec_value(), txn_size, txn_source, dom);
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
            if crate::ports::tikv::surface::couple::is_pess_lock(lock_at(v, kb).unwrap()) { // [T4c] a stale pessimistic lock: the unlock alone
                crate::ports::tikv::surface::couple::lemma_unlock_batch_held(states[j - 1], states[j], kb, dom);
            } else {
                lemma_commit_batch_held(states[j - 1].modifies@, states[j].modifies@, kb, cts.0 as int, dom);
            }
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
            if crate::ports::tikv::surface::couple::is_pess_lock(lock_at(v, kb).unwrap()) { // [T4c] a stale pessimistic lock: the unlock alone
                crate::ports::tikv::surface::couple::lemma_unlock_keeps_untouched(states[j - 1], states[j], kb, other);
            } else {
                lemma_commit_keeps_untouched(states[j - 1].modifies@, states[j].modifies@, kb, cts.0 as int, other);
            }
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
            let label = if outs[j - 1].unwrap().commit_ts.0 == 0 { // [T4c]
                crate::ports::tikv::surface::couple::pess_rollback_label(kid(keys[j - 1].0@), t)
            } else { commit_label(cfg, replay(l), kid(keys[j - 1].0@), t, cts) };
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

// ---------------------------------------------------------------------------------------------------
// [T3b-2] The async prewrite command: its chain as segments (the fallback step's classic record first)
// ---------------------------------------------------------------------------------------------------

/// [T3b-2] The async record a gated prewrite writes is one `view_ok` admits (`lock_record_async_ok`), with the computed
/// minimum as its floor and the mutation's kind.
proof fn lemma_lock_shape_async_ok(l: crate::ports::tikv::txn_types::Lock, m: Mutation, primary: Seq<u8>, start_ts: TimeStamp, ttl: u64,
    txn_size: u64, min: TimeStamp, txn_source: u64, secondaries: Seq<Seq<u8>>)
    requires
        !(m is CheckNotExists),
        lock_shape_async(l, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min, txn_source, secondaries),
        start_ts.0 > 0, ttl < TTL_BOUND, min.0 > start_ts.0,
    ensures
        lock_record_async_ok(l), l.ts == start_ts,
        lock_floor(l) == min.0 as int,
        is_data_lock(l) <==> is_data_mutation(m),
{
}

/// [T3b-2] An async lock batch's effect on the view (`lemma_lock_batch_view`).
pub proof fn lemma_lock_batch_async_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min: TimeStamp, txn_source: u64, secondaries: Seq<Seq<u8>>)
    requires lock_batch_async(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min, txn_source, secondaries),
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

/// [T3b-2] The store's facts across an async prewrite (`lemma_prewrite_keeps_facts`).
pub proof fn lemma_prewrite_async_keeps_facts(cfg: TCfg, i: int, s: Proj, k: int, t: int, min: int, fb: bool)
    requires
        store_facts(cfg, i, s), tx_known(cfg, t),
        local_guard(cfg, i, s, prewrite_async_ev(fb), Action::PrewriteAsync { txn: t, key: k, min }),
    ensures
        store_facts(cfg, i, local_apply(cfg, s, prewrite_async_ev(fb), Action::PrewriteAsync { txn: t, key: k, min })),
{
    // [T3b-4 step 2] as `lemma_prewrite_keeps_facts`
    let s_ = local_apply(cfg, s, prewrite_async_ev(fb), Action::PrewriteAsync { txn: t, key: k, min });
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s_.decided == s.decided);
        if !s.installed.dom().contains((t2, cfg.c[t2].primary)) { assert(cfg.c[t2].primary != k); }
    }
}

// ---- batches on distinct (CF, key) pairs commute on the view ----

/// [T3b-2] A plain entry (`Put` / `Delete`): the kinds `apply_modify` reads.
pub open spec fn plain(m: Modify) -> bool { m is Put || m is Delete || m is PessimisticLock } // [T4b] a pessimistic lock is a CF_LOCK put

pub open spec fn entry_cf(m: Modify) -> Seq<char> {
    match m { Modify::Put(cf, _, _) => cf@, Modify::Delete(cf, _) => cf@, Modify::PessimisticLock(_, _) => CF_LOCK@, _ => Seq::empty() } // [T4b]
}

pub open spec fn entry_key(m: Modify) -> Seq<u8> {
    match m { Modify::Put(_, k, _) => k.0@, Modify::Delete(_, k) => k.0@, Modify::PessimisticLock(k, _) => k.0@, _ => Seq::empty() } // [T4b]
}

/// [T3b-2] Two plain entries on different (CF, key) pairs commute.
proof fn lemma_apply_modify_commute(v: MvccView, m1: Modify, m2: Modify)
    requires plain(m1), plain(m2), !(entry_cf(m1) == entry_cf(m2) && entry_key(m1) == entry_key(m2)),
    ensures apply_modify(apply_modify(v, m1), m2) == apply_modify(apply_modify(v, m2), m1),
{
    let a = apply_modify(apply_modify(v, m1), m2);
    let b = apply_modify(apply_modify(v, m2), m1);
    assert(a.lock =~= b.lock);
    assert(a.write =~= b.write);
    assert(a.default =~= b.default);
}

/// [T3b-2] No entry of `a` is on an entry of `b`'s (CF, key) pair; all plain.
pub open spec fn disjoint_entries(a: Seq<Modify>, b: Seq<Modify>) -> bool {
    &&& forall|j: int| 0 <= j < a.len() ==> plain(#[trigger] a[j])
    &&& forall|j: int| 0 <= j < b.len() ==> plain(#[trigger] b[j])
    &&& forall|j: int, j2: int| 0 <= j < a.len() && 0 <= j2 < b.len() ==>
        !(entry_cf(#[trigger] a[j]) == entry_cf(#[trigger] b[j2]) && entry_key(a[j]) == entry_key(b[j2]))
}

/// [T3b-2] An entry on a pair no entry of `a` is on moves to the front of `a`.
proof fn lemma_view_after_front(v: MvccView, a: Seq<Modify>, m: Modify)
    requires disjoint_entries(a, seq![m]),
    ensures view_after(v, a.push(m)) == view_after(v, seq![m] + a),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(seq![m] + a =~= seq![m]);
        assert(a.push(m) =~= seq![m]);
        assert(seq![m].drop_last() =~= Seq::<Modify>::empty());
    } else {
        let a0 = a.drop_last();
        let x = a.last();
        assert(disjoint_entries(a0, seq![m])) by {
            assert forall|j: int| 0 <= j < a0.len() implies plain(#[trigger] a0[j]) by { assert(a0[j] == a[j]); }
            assert forall|j: int, j2: int| 0 <= j < a0.len() && 0 <= j2 < seq![m].len() implies
                !(entry_cf(#[trigger] a0[j]) == entry_cf(#[trigger] seq![m][j2]) && entry_key(a0[j]) == entry_key(seq![m][j2])) by { assert(a0[j] == a[j]); }
        }
        assert(plain(x) && !(entry_cf(x) == entry_cf(m) && entry_key(x) == entry_key(m))) by {
            assert(a[a.len() - 1] == x);
            assert(seq![m][0] == m);
        }
        // view_after(v, a.push(m)) = apply(apply(view_after(v, a0), x), m)
        assert(a.push(m).drop_last() =~= a);
        assert(a.push(m).last() == m);
        assert(view_after(v, a.push(m)) == apply_modify(view_after(v, a), m));
        assert(view_after(v, a) == apply_modify(view_after(v, a0), x));
        lemma_apply_modify_commute(view_after(v, a0), x, m);
        // = apply(view_after(v, a0.push(m)), x) = apply(view_after(v, [m] + a0), x) = view_after(v, [m] + a)
        assert(a0.push(m).drop_last() =~= a0);
        assert(a0.push(m).last() == m);
        assert(view_after(v, a0.push(m)) == apply_modify(view_after(v, a0), m));
        lemma_view_after_front(v, a0, m);
        assert((seq![m] + a).drop_last() =~= seq![m] + a0);
        assert((seq![m] + a).last() == x);
        assert(view_after(v, seq![m] + a) == apply_modify(view_after(v, seq![m] + a0), x));
    }
}

/// [T3b-2] Two batches on disjoint (CF, key) pairs commute on the view.
pub proof fn lemma_view_after_commute(v: MvccView, a: Seq<Modify>, b: Seq<Modify>)
    requires disjoint_entries(a, b),
    ensures view_after(v, a + b) == view_after(v, b + a),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(b + a =~= a);
    } else {
        let b0 = b.drop_last();
        let y = b.last();
        assert(disjoint_entries(a, b0)) by {
            assert forall|j: int| 0 <= j < b0.len() implies plain(#[trigger] b0[j]) by { assert(b0[j] == b[j]); }
            assert forall|j: int, j2: int| 0 <= j < a.len() && 0 <= j2 < b0.len() implies
                !(entry_cf(#[trigger] a[j]) == entry_cf(#[trigger] b0[j2]) && entry_key(a[j]) == entry_key(b0[j2])) by { assert(b0[j2] == b[j2]); }
        }
        assert(disjoint_entries(a, seq![y])) by {
            assert(b[b.len() - 1] == y);
            assert forall|j: int, j2: int| 0 <= j < a.len() && 0 <= j2 < seq![y].len() implies
                !(entry_cf(#[trigger] a[j]) == entry_cf(#[trigger] seq![y][j2]) && entry_key(a[j]) == entry_key(seq![y][j2])) by { assert(seq![y][j2] == y); }
        }
        // view_after(v, a + b) = apply(view_after(v, a + b0), y) = apply(view_after(v, b0 + a), y) = view_after(v, (b0 + a).push(y))
        assert((a + b).drop_last() =~= a + b0);
        assert((a + b).last() == y);
        lemma_view_after_commute(v, a, b0);
        assert((b0 + a).push(y).drop_last() =~= b0 + a);
        assert((b0 + a).push(y).last() == y);
        assert(view_after(v, a + b) == view_after(v, (b0 + a).push(y)));
        // = view_after(view_after(v, b0), a.push(y)) = view_after(view_after(v, b0), [y] + a) = view_after(v, b + a)
        assert((b0 + a).push(y) =~= b0 + a.push(y));
        crate::ports::tikv::surface::abort::lemma_view_after_append(v, b0, a.push(y));
        lemma_view_after_front(view_after(v, b0), a, y);
        crate::ports::tikv::surface::abort::lemma_view_after_append(v, b0, seq![y] + a);
        assert(b0 + (seq![y] + a) =~= b + a);
    }
}

/// [T3b-2] The entries a lock batch adds: plain, on `kb`'s lock pair or its value pair.
proof fn lemma_lock_batch_entries(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64)
    requires lock_batch(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source),
    ensures
        new == old + new.skip(old.len() as int),
        forall|j: int| 0 <= j < new.skip(old.len() as int).len() ==> plain(#[trigger] new.skip(old.len() as int)[j])
            && (entry_cf(new.skip(old.len() as int)[j]) == CF_LOCK@ && entry_key(new.skip(old.len() as int)[j]) == kb
                || entry_cf(new.skip(old.len() as int)[j]) == CF_DEFAULT@ && entry_key(new.skip(old.len() as int)[j]) == with_ts(kb, start_ts.0 as int)),
{
    let n = old.len() as int;
    let e = new.skip(n);
    assert(new =~= old + e);
    assert forall|j: int| 0 <= j < e.len() implies plain(#[trigger] e[j])
        && (entry_cf(e[j]) == CF_LOCK@ && entry_key(e[j]) == kb || entry_cf(e[j]) == CF_DEFAULT@ && entry_key(e[j]) == with_ts(kb, start_ts.0 as int)) by {
        assert(e[j] == new[n + j]);
    }
}

/// [T3b-2] A lock batch's entries commute with a batch untouched at its key: the view after `old + e` is the view after `e + old`.
proof fn lemma_lock_batch_commutes(v: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64)
    requires
        lock_batch(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source),
        untouched(old, kb),
    ensures view_after(v, new) == view_after(v, new.skip(old.len() as int) + old),
{
    let n = old.len() as int;
    let e = new.skip(n);
    lemma_lock_batch_entries(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source);
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert(disjoint_entries(old, e)) by {
        assert forall|j: int| 0 <= j < old.len() implies plain(#[trigger] old[j]) by { assert(!concerns(old[j], kb)); }
        assert forall|j: int, j2: int| 0 <= j < old.len() && 0 <= j2 < e.len() implies
            !(entry_cf(#[trigger] old[j]) == entry_cf(#[trigger] e[j2]) && entry_key(old[j]) == entry_key(e[j2])) by {
            assert(!concerns(old[j], kb));
            if entry_cf(old[j]) == CF_LOCK@ { assert(entry_key(old[j]) != kb); }
            else { assert(user_of(entry_key(old[j])) != kb); }
        }
    }
    lemma_view_after_commute(v, old, e);
}

/// [T3b-2] A lock batch's entries, taken alone, form a lock batch from the empty buffer.
proof fn lemma_lock_batch_alone(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64)
    requires lock_batch(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source),
    ensures
        lock_batch(Seq::<Modify>::empty(), new.skip(old.len() as int), kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source),
        new.skip(old.len() as int).last() == new.last(),
{
    let n = old.len() as int;
    let e = new.skip(n);
    if long_value(value) {
        assert(e =~= Seq::<Modify>::empty().push(new[n]).push(new[n + 1]));
        assert(e[0] == new[n] && e[1] == new[n + 1]);
    } else {
        assert(e =~= Seq::<Modify>::empty().push(new[n]));
        assert(e[0] == new[n]);
    }
}

/// [T3b-2] A lock batch's entries concern their key only.
proof fn lemma_lock_batch_entries_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, other: Seq<u8>)
    requires
        lock_batch(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source),
        other != kb,
    ensures untouched(new.skip(old.len() as int), other),
{
    let n = old.len() as int;
    let e = new.skip(n);
    lemma_lock_batch_entries(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source);
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < e.len() implies !concerns(#[trigger] e[j], other) by {}
}

// ---- the async chain's log ----

/// [T3b-2] Step `j` wrote an async record: it went through (no duplicate, no `CheckNotExists`) with the secondaries.
pub open spec fn async_writes(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, sk: Option<Vec<Vec<u8>>>, fb: int,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> bool
{
    prewrite_writes(v, ms[j].spec_key().0@, ms[j], start_ts, outs[j]) && sec_at(sk, primary, ms, fb, j) is Some
}

/// [T3b-6] An async record written at step `j` (`async_writes`): the batch's last entry is the lock the key guard
/// published (`guards_of`), with the step's minimum and the mutation's kind.
pub proof fn lemma_async_written_lock(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        0 <= j < ms.len(), async_writes(v, ms, start_ts, primary, sk, fb, outs, j), start_ts.0 > 0,
    ensures
        crate::ports::tikv::storage::txn::commands::prewrite::async_wrote(states, outs, j),
        lock_of(states[j + 1].last()->Put_2@) is Some,
        lock_of(states[j + 1].last()->Put_2@).unwrap().min_commit_ts == outs[j].unwrap().0,
        lock_of(states[j + 1].last()->Put_2@).unwrap().lock_type == crate::ports::tikv::storage::txn::lock_type_of(ms[j]).unwrap(),
{
    let kb = ms[j].spec_key().0@;
    let m = ms[j];
    let sec = sec_at(sk, primary, ms, fb, j);
    assert(crate::ports::tikv::storage::txn::prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec, states[j], states[j + 1], outs[j]));
    assert(prewrite_writes(v, kb, m, start_ts, outs[j]));
    assert(sec is Some);
    let lt = crate::ports::tikv::storage::txn::lock_type_of(m).unwrap();
    assert(crate::ports::tikv::storage::txn::lock_batch_async(states[j], states[j + 1], kb, lt, primary, start_ts, ttl, m.spec_value(), txn_size, outs[j].unwrap().0, txn_source, sec.unwrap()));
    let n = states[j].len() as int;
    let lk = if crate::ports::tikv::storage::txn::long_value(m.spec_value()) { n + 1 } else { n };
    assert(states[j + 1].len() == lk + 1);
    assert(states[j + 1].last() == states[j + 1][lk]);
    assert(outs[j].unwrap().0.0 > start_ts.0);
}

/// [T3b-2] Step `j` wrote a classic record: it went through after the fallback.
pub open spec fn classic_writes(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, sk: Option<Vec<Vec<u8>>>, fb: int,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> bool
{
    prewrite_writes(v, ms[j].spec_key().0@, ms[j], start_ts, outs[j]) && sec_at(sk, primary, ms, fb, j) is None
}

/// [T3b-2] The fallback step wrote its classic record (`CommitTsTooLarge` with the record).
pub open spec fn fb_writes(ms: Seq<Mutation>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool {
    fb < ms.len() && too_large(outs[fb]) && states[fb + 1].len() > states[fb].len()
}

/// [T3b-2] The fallback step's own entries (none without a fallback, or when it wrote nothing).
pub open spec fn fb_entries(ms: Seq<Mutation>, fb: int, states: Seq<Seq<Modify>>) -> Seq<Modify> {
    if fb < ms.len() { states[fb + 1].skip(states[fb].len() as int) } else { Seq::empty() }
}

/// [T3b-2] The log before the chain's steps: the fallback step's classic record, if it wrote one (first, so that the
/// async records written before it carry the `fallen_back` evidence).
pub open spec fn prewrite_log_async_base(cfg: TCfg, log: Seq<Entry>, ms: Seq<Mutation>, start_ts: TimeStamp, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> Seq<Entry>
{
    if fb_writes(ms, fb, states, outs) { action_seg(cfg, log, prewrite_label(kid(ms[fb].spec_key().0@), start_ts.0 as int)) } else { log }
}

/// [T3b-2] The log after the first `j` steps of an async chain: the base, then a segment per record written (the
/// fallback step's placed at the base).
pub open spec fn prewrite_log_async(cfg: TCfg, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { prewrite_log_async_base(cfg, log, ms, start_ts, fb, states, outs) } else {
        let l = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        if j - 1 == fb { l }
        else if async_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            action_seg(cfg, l, prewrite_async_label(kid(kb), start_ts.0 as int, outs[j - 1].unwrap().0.0 as int, fb < ms.len()))
        } else if classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            action_seg(cfg, l, prewrite_label(kid(kb), start_ts.0 as int))
        } else { l }
    }
}

/// [T3b-2] The view the log's prefix represents: before the fallback step, the fallback's entries first.
pub open spec fn async_base_view(v: MvccView, ms: Seq<Mutation>, fb: int, states: Seq<Seq<Modify>>, j: int) -> MvccView {
    if j <= fb { view_after(v, fb_entries(ms, fb, states)) } else { v }
}

pub open spec fn async_view(v: MvccView, ms: Seq<Mutation>, fb: int, states: Seq<Seq<Modify>>, j: int) -> MvccView {
    view_after(async_base_view(v, ms, fb, states, j), states[j])
}

/// [T3b-2] The fallback's witness in the projection: the key locked by the transaction without a minimum.
pub open spec fn fb_witness(s: Proj, k: int, t: int) -> bool {
    s.locks.dom().contains(k) && s.locks[k] == t && !s.mins.dom().contains(k)
}

/// [T3b-2] The locks and minima of the keys not written by the first `j` steps (nor the fallback step): as in `log`.
pub open spec fn async_framed(log: Seq<Entry>, l2: Seq<Entry>, ms: Seq<Mutation>, fb: int, j: int) -> bool {
    forall|k2: int| !(exists|j2: int| 0 <= j2 < ms.len() && (j2 < j || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k2) ==>
        #[trigger] locks_agree_at(replay(l2).locks, replay(log).locks, k2) && locks_agree_at(replay(l2).mins, replay(log).mins, k2)
}

pub proof fn lemma_async_framed_at(log: Seq<Entry>, l2: Seq<Entry>, ms: Seq<Mutation>, fb: int, j: int, k2: int) // [T3b-6c-2] pub: the effect's frame
    requires
        async_framed(log, l2, ms, fb, j),
        !(exists|j2: int| 0 <= j2 < ms.len() && (j2 < j || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k2),
    ensures locks_agree_at(replay(l2).locks, replay(log).locks, k2), locks_agree_at(replay(l2).mins, replay(log).mins, k2),
{
    assert(locks_agree_at(replay(l2).locks, replay(log).locks, k2) && locks_agree_at(replay(l2).mins, replay(log).mins, k2));
}

/// The frame of `j - 1` steps is a frame of `j` when the log is unchanged.
pub proof fn lemma_async_framed_mono(log: Seq<Entry>, l2: Seq<Entry>, ms: Seq<Mutation>, fb: int, j: int)
    requires j >= 1, async_framed(log, l2, ms, fb, j - 1),
    ensures async_framed(log, l2, ms, fb, j),
{
    assert forall|k2: int| !(exists|j2: int| 0 <= j2 < ms.len() && (j2 < j || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k2) implies
        #[trigger] locks_agree_at(replay(l2).locks, replay(log).locks, k2) && locks_agree_at(replay(l2).mins, replay(log).mins, k2) by {
        assert(!(exists|j2: int| 0 <= j2 < ms.len() && (j2 < j - 1 || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k2));
        lemma_async_framed_at(log, l2, ms, fb, j - 1, k2);
    }
}

/// The frame across the `j`-th step's record: the new log sets the step's key alone.
pub proof fn lemma_async_framed_step(log: Seq<Entry>, l: Seq<Entry>, l2: Seq<Entry>, ms: Seq<Mutation>, fb: int, j: int, t: int, min: Option<int>)
    requires
        j >= 1, j - 1 < ms.len(), async_framed(log, l, ms, fb, j - 1),
        replay(l2).locks == replay(l).locks.insert(kid(ms[j - 1].spec_key().0@), t),
        replay(l2).mins == (if min is Some { replay(l).mins.insert(kid(ms[j - 1].spec_key().0@), min.unwrap()) } else { replay(l).mins }),
    ensures async_framed(log, l2, ms, fb, j),
{
    let k = kid(ms[j - 1].spec_key().0@);
    assert forall|k2: int| !(exists|j2: int| 0 <= j2 < ms.len() && (j2 < j || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k2) implies
        #[trigger] locks_agree_at(replay(l2).locks, replay(log).locks, k2) && locks_agree_at(replay(l2).mins, replay(log).mins, k2) by {
        assert(!(exists|j2: int| 0 <= j2 < ms.len() && (j2 < j - 1 || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k2));
        lemma_async_framed_at(log, l, ms, fb, j - 1, k2);
        assert(k != k2);
    }
}

/// The frame at the base: the fallback step's key alone.
pub proof fn lemma_async_framed_base(log: Seq<Entry>, l2: Seq<Entry>, ms: Seq<Mutation>, fb: int, t: int)
    requires
        0 <= fb < ms.len(),
        replay(l2).locks == replay(log).locks.insert(kid(ms[fb].spec_key().0@), t),
        replay(l2).mins == replay(log).mins,
    ensures async_framed(log, l2, ms, fb, 0),
{
    let k = kid(ms[fb].spec_key().0@);
    assert forall|k2: int| !(exists|j2: int| 0 <= j2 < ms.len() && (j2 < 0 || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k2) implies
        #[trigger] locks_agree_at(replay(l2).locks, replay(log).locks, k2) && locks_agree_at(replay(l2).mins, replay(log).mins, k2) by {
        assert(k != k2);
    }
}

pub proof fn lemma_async_framed_refl(log: Seq<Entry>, ms: Seq<Mutation>, fb: int)
    ensures async_framed(log, log, ms, fb, 0),
{
    assert forall|k2: int| !(exists|j2: int| 0 <= j2 < ms.len() && (j2 < 0 || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k2) implies
        #[trigger] locks_agree_at(replay(log).locks, replay(log).locks, k2) && locks_agree_at(replay(log).mins, replay(log).mins, k2) by {}
}

/// [T3b-2] What the async chain's log after `j` steps satisfies (`lemma_prewrite_segments_async`'s postcondition).
pub open spec fn async_chain_inv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> bool
{
    let l2 = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j);
    let t = start_ts.0 as int;
        &&& log_inv(cfg, i, l2) && fully_closed(l2)
        &&& couple(cfg, i, async_view(v, ms, fb, states, j), replay(l2))
        &&& view_ok(async_view(v, ms, fb, states, j))
        &&& store_facts(cfg, i, replay(l2))
        &&& forall|j2: int| j <= j2 < ms.len() ==> untouched(states[j], (#[trigger] ms[j2]).spec_key().0@)
        &&& replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback
        &&& replay(l2).fence == replay(log).fence // [T3b-3]
        &&& replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth
        &&& replay(l2).decided == replay(log).decided // [T3b-4 step 2]
        &&& replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted
        &&& replay(l2).gave_up == replay(log).gave_up // [PL-2]
        &&& replay(l2).reads == replay(log).reads
        &&& forall|t2: int| t2 != t ==> (#[trigger] replay(l2).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
            && (replay(log).pushed.dom().contains(t2) ==> replay(l2).pushed[t2] == replay(log).pushed[t2])
        &&& async_framed(log, l2, ms, fb, j)
        &&& forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] async_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
            replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
            && replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int
        &&& forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
            replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
            && !replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@))
        &&& fb < ms.len() ==> fb_witness(replay(l2), kid(ms[fb].spec_key().0@), t)
}

/// [T3b-2] The async prewrite chain, folded into the log step by step (roadmap §5 T3b-2 step C): the fallback step's
/// classic record first, then a `PrewriteAsync{t, k, min}` segment per async record written (its evidence: the
/// transaction begun; `fallen_back` when a fallback happened, witnessed by the fallback step's record or the duplicate
/// classic lock it met) and a `Prewrite{t, k}` segment per classic record after the fallback. The fence — every read
/// the store recorded at an async record's key is below its minimum — is the host's premise when no fallback
/// happened (the manager's tokens, T3c); after one, the spec waives it. "The fallback step wrote its record" is a
/// premise too: the action's code does on `CommitTsTooLarge`, its contract states a disjunction (roadmap §5).
pub proof fn lemma_prewrite_segments_async(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        muts_hosted(cfg, i, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)] the request's primary is the transaction's (the client contract)
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        !cfg.one_pc.contains(start_ts.0 as int), // [1PC-3] an async request's transaction is not a one-phase one (the client contract)
        !cfg.pessimistic.contains(start_ts.0 as int), // [DS-W4] nor a pessimistic one: the fallback's classic lock is no pessimistic lock
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
        fb >= ms.len() ==> forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(v, ms, start_ts, primary, sk, fb, outs, j2)
            && cfg.c[start_ts.0 as int].data_keys.contains(kid(ms[j2].spec_key().0@)) // [T3b-6] the spec's fence is for data keys
            && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) ==> outs[j2].unwrap().0.0 as int > r.ts,
        0 <= j <= ms.len(),
    ensures async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
    decreases j,
{
    if j == 0 {
        lemma_prewrite_segments_async_base(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs);
        assert(async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, 0));
    } else {
        lemma_prewrite_segments_async(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j - 1);
        if j - 1 == fb {
            lemma_async_step_cross(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j);
        } else if async_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            lemma_async_step_async(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j);
        } else if classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            lemma_async_step_classic(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j);
        } else {
            lemma_async_step_none(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j);
        }
    }
}

/// [T3b-2] The step across the fallback: the log unchanged (its record is at the base), the view crossing.
#[verifier::spinoff_prover] // [GC-3] a query of its own (the projection grew a field)
#[verifier::rlimit(60)]
proof fn lemma_async_step_cross(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        muts_hosted(cfg, i, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)] the request's primary is the transaction's (the client contract)
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        !cfg.one_pc.contains(start_ts.0 as int), // [1PC-3] an async request's transaction is not a one-phase one (the client contract)
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
        fb >= ms.len() ==> forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(v, ms, start_ts, primary, sk, fb, outs, j2)
            && cfg.c[start_ts.0 as int].data_keys.contains(kid(ms[j2].spec_key().0@)) // [T3b-6] the spec's fence is for data keys
            && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) ==> outs[j2].unwrap().0.0 as int > r.ts,
        1 <= j <= ms.len(), j - 1 == fb,
        async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1),
    ensures async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
{
    let l = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
    lemma_prewrite_segments_async_cross(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs);
    lemma_async_framed_mono(log, l, ms, fb, j);
    // [GC-3] the fold spelled out (flaky as one query once the projection grew a field)
    let l2 = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j);
    let t = start_ts.0 as int;
    let vjn = async_view(v, ms, fb, states, j);
    assert(l2 == l);
    assert(log_inv(cfg, i, l2) && fully_closed(l2));
    assert(couple(cfg, i, vjn, replay(l2)));
    assert(view_ok(vjn));
    assert(store_facts(cfg, i, replay(l2)));
    assert(forall|j2: int| j <= j2 < ms.len() ==> untouched(states[j], (#[trigger] ms[j2]).spec_key().0@));
    assert(replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback && replay(l2).fence == replay(log).fence);
    assert(replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth);
    assert(replay(l2).decided == replay(log).decided);
    assert(replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted && replay(l2).reads == replay(log).reads); assert(replay(l2).gave_up == replay(log).gave_up); // [PL-2]
    assert(forall|t2: int| t2 != t ==> (#[trigger] replay(l2).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
        && (replay(log).pushed.dom().contains(t2) ==> replay(l2).pushed[t2] == replay(log).pushed[t2]));
    assert(async_framed(log, l2, ms, fb, j));
    assert(forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] async_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
        replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
        && replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int);
    assert(forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
        replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
        && !replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@)));
    assert(fb < ms.len() ==> fb_witness(replay(l2), kid(ms[fb].spec_key().0@), t));
    assert(async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j));
}

/// [T3b-2] One step of the async chain: an async record written (its certificate at the running view); [T3b-5] the
/// conjuncts of the core folded into the invariant in a query of their own.
#[verifier::spinoff_prover] // [T3b-6] a query of its own (the fold is brittle in the module's context)
proof fn lemma_async_step_async(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        muts_hosted(cfg, i, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)] the request's primary is the transaction's (the client contract)
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        !cfg.one_pc.contains(start_ts.0 as int), // [1PC-3] an async request's transaction is not a one-phase one (the client contract)
        !cfg.pessimistic.contains(start_ts.0 as int), // [DS-W4] nor a pessimistic one: the fallback's classic lock is no pessimistic lock
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
        fb >= ms.len() ==> forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(v, ms, start_ts, primary, sk, fb, outs, j2)
            && cfg.c[start_ts.0 as int].data_keys.contains(kid(ms[j2].spec_key().0@)) // [T3b-6] the spec's fence is for data keys
            && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) ==> outs[j2].unwrap().0.0 as int > r.ts,
        1 <= j <= ms.len(), j - 1 != fb,
        async_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1),
        async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1),
    ensures async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
{
    lemma_async_step_async_core(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j);
    // [T3b-5 step 3c (C)] the fold spelled out (the Couple grew: the single query became brittle)
    let l2 = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j);
    let t = start_ts.0 as int;
    let vjn = async_view(v, ms, fb, states, j);
    assert(log_inv(cfg, i, l2) && fully_closed(l2));
    assert(couple(cfg, i, vjn, replay(l2)));
    assert(view_ok(vjn));
    assert(store_facts(cfg, i, replay(l2)));
    assert(forall|j2: int| j <= j2 < ms.len() ==> untouched(states[j], (#[trigger] ms[j2]).spec_key().0@));
    assert(replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback && replay(l2).fence == replay(log).fence);
    assert(replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth);
    assert(replay(l2).decided == replay(log).decided);
    assert(replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted && replay(l2).reads == replay(log).reads); assert(replay(l2).gave_up == replay(log).gave_up); // [PL-2]
    assert(forall|t2: int| t2 != t ==> (#[trigger] replay(l2).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
        && (replay(log).pushed.dom().contains(t2) ==> replay(l2).pushed[t2] == replay(log).pushed[t2]));
    assert(async_framed(log, l2, ms, fb, j));
    assert(forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] async_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
        replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
        && replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int);
    assert(forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
        replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
        && !replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@)));
    assert(fb < ms.len() ==> fb_witness(replay(l2), kid(ms[fb].spec_key().0@), t));
    assert(async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j));
}

/// [T3b-2] One step of the async chain: an async record written (its certificate at the running view).
#[verifier::rlimit(600)] // [T3b-5] the view's lock clause grew (the marks); [T3b-5 step 3c (C)] the Couple's primary clause
proof fn lemma_async_step_async_core(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        muts_hosted(cfg, i, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)] the request's primary is the transaction's (the client contract)
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        !cfg.one_pc.contains(start_ts.0 as int), // [1PC-3] an async request's transaction is not a one-phase one (the client contract)
        !cfg.pessimistic.contains(start_ts.0 as int), // [DS-W4] nor a pessimistic one: the fallback's classic lock is no pessimistic lock
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
        fb >= ms.len() ==> forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(v, ms, start_ts, primary, sk, fb, outs, j2)
            && cfg.c[start_ts.0 as int].data_keys.contains(kid(ms[j2].spec_key().0@)) // [T3b-6] the spec's fence is for data keys
            && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) ==> outs[j2].unwrap().0.0 as int > r.ts,
        1 <= j <= ms.len(), j - 1 != fb,
        async_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1),
        async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1),
    ensures ({
        // [T3b-5] the invariant's conjuncts, ensured one by one (the single query over the whole body ran out once
        // the view's lock clause grew); the wrapper folds them
        let l2 = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j);
        let t = start_ts.0 as int;
        &&& log_inv(cfg, i, l2) && fully_closed(l2)
        &&& couple(cfg, i, async_view(v, ms, fb, states, j), replay(l2))
        &&& view_ok(async_view(v, ms, fb, states, j))
        &&& store_facts(cfg, i, replay(l2))
        &&& forall|j2: int| j <= j2 < ms.len() ==> untouched(states[j], (#[trigger] ms[j2]).spec_key().0@)
        &&& replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback
        &&& replay(l2).fence == replay(log).fence
        &&& replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth
        &&& replay(l2).decided == replay(log).decided // [T3b-4 step 2]
        &&& replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted
        &&& replay(l2).gave_up == replay(log).gave_up // [PL-2]
        &&& replay(l2).reads == replay(log).reads
        &&& forall|t2: int| t2 != t ==> (#[trigger] replay(l2).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
            && (replay(log).pushed.dom().contains(t2) ==> replay(l2).pushed[t2] == replay(log).pushed[t2])
        &&& async_framed(log, l2, ms, fb, j)
        &&& forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] async_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
            replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
            && replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int
        &&& forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
            replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
            && !replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@))
        &&& fb < ms.len() ==> fb_witness(replay(l2), kid(ms[fb].spec_key().0@), t)
    }),
{
    let t = start_ts.0 as int;
    let s0 = replay(log);
    let fbe = fb_entries(ms, fb, states);
    let l = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
    let s = replay(l);
    let old = states[j - 1];
    let new = states[j];
    let m = ms[j - 1];
    let kb = m.spec_key().0@;
    let k = kid(kb);
    let r = outs[j - 1];
    let sec = sec_at(sk, primary, ms, fb, j - 1);
    let base = async_base_view(v, ms, fb, states, j - 1);
    let vj = async_view(v, ms, fb, states, j - 1);
    assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec, old, new, r));
    assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].keys.contains(k));
    assert(untouched(old, kb));
        assert(j - 1 < fb) by { if j - 1 > fb { assert(sec is None); } }
        assert(base == view_after(v, fbe));
        assert(async_base_view(v, ms, fb, states, j) == base);
        assert(r is Ok && !(lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts) && !(m is CheckNotExists));
        let min = r.unwrap().0;
        assert(min.0 > start_ts.0 && min.0 >= min_commit_ts.0);
        assert(lock_batch_async(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min, txn_source, sec.unwrap()));
        // the facts at the running view: the key untouched by the fallback's entries and by the batch so far
        lemma_fb_entries_untouched(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, kb);
        lemma_untouched(v, fbe, kb);
        lemma_untouched(base, old, kb);
        assert(lock_at(vj, kb) is None);
        assert forall|c: int| #[trigger] has_version(vj, kb, c) implies c <= start_ts.0 by {}
        assert(rolls_back(vj, kb, t) == rolls_back(v, kb, t));
        let b = new[new.len() - 1]->Put_2@;
        let lk = lock_of(b).unwrap();
        lemma_lock_shape_async_ok(lk, m, primary, start_ts, ttl, txn_size, min, txn_source, sec.unwrap());
        assert(lock_floor(lk) == min.0 as int);
        let fbf = fb < ms.len();
        // the fence, or the waiver
        if cfg.c[t].data_keys.contains(k) && !fbf {
            assert forall|rd: Read| #[trigger] s.reads.contains(rd) && rd.key == k implies lock_floor(lk) > rd.ts by {
                assert(s0.reads.contains(rd));
                assert(async_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1));
            }
        }
        if k == cfg.c[t].primary { assert(lock_floor(lk) >= cfg.c[t].initial_floor); }
        // [T3b-5 step 3c (C)] the lock names the request's primary, the transaction's: at the primary key it names the key
        assert(lk.primary@ == primary);
        crate::ports::tikv::surface::codec::axiom_enc_dec(primary);
        if kid(kb) == cfg.c[start_ts.0 as int].primary {
            crate::ports::tikv::surface::codec::axiom_kid(kb);
            crate::ports::tikv::surface::codec::axiom_kid(crate::ports::tikv::surface::codec::enc_key(primary));
            assert(kb == crate::ports::tikv::surface::codec::enc_key(primary));
        }
        lemma_prewrite_async_cert(cfg, i, vj, s, kb, lk, start_ts, b, fbf);
        let label = prewrite_async_label(k, t, min.0 as int, fbf);
        let a = Action::PrewriteAsync { txn: t, key: k, min: min.0 as int };
        let s_ = local_apply(cfg, s, prewrite_async_ev(fbf), a);
        assert(local_cert(cfg, i, s, s_, label));
        // [DS-W4] the store's own check: after a fallback, the fallback step's classic lock stands (`fb_witness`), a key
        // of the transaction, and no pessimistic lock (an optimistic transaction's: `store_facts`)
        if fbf {
            let kw = kid(ms[fb].spec_key().0@);
            assert(fb_witness(s, kw, t) && cfg.c[t].keys.contains(kw));
            assert(s.locks.dom().contains(kw) && s.locks[kw] == t && !s.mins.dom().contains(kw) && !s.pess.dom().contains(kw));
        }
        lemma_action_seg(cfg, i, l, label);
        let l2 = action_seg(cfg, l, label);
        assert(prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == l2);
        assert(replay(l2) == s_);
        lemma_lock_batch_async_view(base, old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min, txn_source, sec.unwrap());
        let pv = prewrite_view(vj, kb, b);
        assert(view_after(base, new).lock == pv.lock);
        assert(view_after(base, new).write == pv.write);
        assert(async_view(v, ms, fb, states, j) == view_after(base, new));
        lemma_couple_lock_write(cfg, i, pv, view_after(base, new), s_);
        lemma_view_ok_lock_write(pv, view_after(base, new));
        lemma_prewrite_async_keeps_facts(cfg, i, s, k, t, min.0 as int, fbf);
        assert(s_.fence == s.fence && s_.reads == s.reads && s_.installed == s.installed && s_.rollback == s.rollback); // [T3b-3]
        lemma_async_framed_step(log, l, l2, ms, fb, j, t, Some(min.0 as int));
        assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] async_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
            s_.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s_.locks[kid(ms[j2].spec_key().0@)] == t
            && s_.mins.dom().contains(kid(ms[j2].spec_key().0@)) && s_.mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int by {
            if j2 < j - 1 { assert(ms[j2].spec_key().0@ != kb); lemma_kid_distinct(ms[j2].spec_key().0@, kb); }
        }
        assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
            s_.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s_.locks[kid(ms[j2].spec_key().0@)] == t
            && !s_.mins.dom().contains(kid(ms[j2].spec_key().0@)) by {
            assert(j2 < j - 1);
            assert(ms[j2].spec_key().0@ != kb); lemma_kid_distinct(ms[j2].spec_key().0@, kb);
        }
        if fb < ms.len() { assert(ms[fb].spec_key().0@ != kb); lemma_kid_distinct(ms[fb].spec_key().0@, kb); }
        assert forall|j2: int| j <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {
            assert(ms[j2].spec_key().0@ != kb);
            lemma_lock_batch_async_keeps_untouched(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size,
                min, txn_source, sec.unwrap(), ms[j2].spec_key().0@);
        }
        // [T3b-5] the invariant's conjuncts, one query each (the view's lock clause grew: the single query ran out)
        let vjn = async_view(v, ms, fb, states, j);
        assert(log_inv(cfg, i, l2) && fully_closed(l2));
        assert(couple(cfg, i, vjn, replay(l2)));
        assert(view_ok(vjn));
        assert(store_facts(cfg, i, replay(l2)));
        assert(replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback && replay(l2).fence == replay(log).fence);
        assert(replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth);
        assert(replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted && replay(l2).reads == replay(log).reads); assert(replay(l2).gave_up == replay(log).gave_up); // [PL-2]
        // [T3b-4 step 2b] the floor frame spelled out (the projection grew: the single query became brittle)
        assert forall|t2: int| t2 != t implies (#[trigger] s_.pushed.dom().contains(t2) == s.pushed.dom().contains(t2))
            && (s.pushed.dom().contains(t2) ==> s_.pushed[t2] == s.pushed[t2]) by {
            if k == cfg.c[t].primary { assert(s_.pushed == s.pushed.insert(t, crate::protocol::TiKV::ghost_log::pushed_raise(s, t, min.0 as int))); }
            else { assert(s_.pushed == s.pushed); }
        }
        assert forall|t2: int| t2 != t implies (#[trigger] replay(l2).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
            && (replay(log).pushed.dom().contains(t2) ==> replay(l2).pushed[t2] == replay(log).pushed[t2]) by {
            assert(replay(l2) == s_);
            assert(replay(l).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2));
        }
        assert(async_framed(log, l2, ms, fb, j));
        assert(fb < ms.len() ==> fb_witness(replay(l2), kid(ms[fb].spec_key().0@), t));
        // [T3b-5 step 3c (C)] the decisions' frame spelled out (the Couple grew: the single query became brittle)
        assert(s_.decided == s.decided);
        assert(replay(l2).decided == replay(log).decided);
}

/// [T3b-2] One step of the async chain: a classic record written after the fallback.
#[verifier::rlimit(300)] // [T3b-5] the view's lock clause grew (the marks)
proof fn lemma_async_step_classic(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        muts_hosted(cfg, i, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)] the request's primary is the transaction's (the client contract)
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        !cfg.one_pc.contains(start_ts.0 as int), // [1PC-3] an async request's transaction is not a one-phase one (the client contract)
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
        fb >= ms.len() ==> forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(v, ms, start_ts, primary, sk, fb, outs, j2)
            && cfg.c[start_ts.0 as int].data_keys.contains(kid(ms[j2].spec_key().0@)) // [T3b-6] the spec's fence is for data keys
            && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) ==> outs[j2].unwrap().0.0 as int > r.ts,
        1 <= j <= ms.len(), j - 1 != fb,
        classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1),
        async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1),
    ensures async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let t = start_ts.0 as int;
    let s0 = replay(log);
    let fbe = fb_entries(ms, fb, states);
    let l = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
    let s = replay(l);
    let old = states[j - 1];
    let new = states[j];
    let m = ms[j - 1];
    let kb = m.spec_key().0@;
    let k = kid(kb);
    let r = outs[j - 1];
    let sec = sec_at(sk, primary, ms, fb, j - 1);
    let base = async_base_view(v, ms, fb, states, j - 1);
    let vj = async_view(v, ms, fb, states, j - 1);
    assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec, old, new, r));
    assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].keys.contains(k));
    assert(untouched(old, kb));
        assert(j - 1 > fb);
        assert(base == v);
        assert(async_base_view(v, ms, fb, states, j) == v);
        assert(r is Ok && !(lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts) && !(m is CheckNotExists));
        assert(lock_batch(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source));
        lemma_untouched(v, old, kb);
        assert(lock_at(vj, kb) is None);
        assert(rolls_back(vj, kb, t) == rolls_back(v, kb, t));
        let b = new[new.len() - 1]->Put_2@;
        let lk = lock_of(b).unwrap();
        lemma_lock_shape_ok(lk, m, primary, start_ts, ttl, txn_size, min_commit_ts, txn_source);
        // [T3b-5 step 3c (C)] the lock names the request's primary, the transaction's: at the primary key it names the key
        assert(lk.primary@ == primary);
        crate::ports::tikv::surface::codec::axiom_enc_dec(primary);
        if kid(kb) == cfg.c[start_ts.0 as int].primary {
            crate::ports::tikv::surface::codec::axiom_kid(kb);
            crate::ports::tikv::surface::codec::axiom_kid(crate::ports::tikv::surface::codec::enc_key(primary));
            assert(kb == crate::ports::tikv::surface::codec::enc_key(primary));
        }
        lemma_prewrite_cert(cfg, i, vj, s, kb, lk, start_ts, b);
        let label = prewrite_label(k, t);
        let s_ = local_apply(cfg, s, prewrite_ev(), Action::Prewrite { txn: t, key: k });
        assert(local_cert(cfg, i, s, s_, label));
        lemma_action_seg(cfg, i, l, label);
        let l2 = action_seg(cfg, l, label);
        assert(prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == l2);
        assert(replay(l2) == s_);
        lemma_lock_batch_view(v, old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source);
        let pv = prewrite_view(vj, kb, b);
        assert(view_after(v, new).lock == pv.lock);
        assert(view_after(v, new).write == pv.write);
        assert(async_view(v, ms, fb, states, j) == view_after(v, new));
        lemma_couple_lock_write(cfg, i, pv, view_after(v, new), s_);
        lemma_view_ok_lock_write(pv, view_after(v, new));
        lemma_prewrite_keeps_facts(cfg, i, s, k, t);
        assert(s_.fence == s.fence); // [T3b-3]
        assert(s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.commits == s.commits && s_.aborted == s.aborted
            && s_.pushed == s.pushed && s_.reads == s.reads && s_.mins == s.mins);
        assert(s_.locks == s.locks.insert(k, t));
        // no minimum at the key: the record was absent (the Couple)
        assert(!s.mins.dom().contains(k)) by { if s.mins.dom().contains(k) { assert(lock_at(vj, kof(k)) is Some); } }
        lemma_async_framed_step(log, l, l2, ms, fb, j, t, None);
        assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] async_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
            s_.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s_.locks[kid(ms[j2].spec_key().0@)] == t
            && s_.mins.dom().contains(kid(ms[j2].spec_key().0@)) && s_.mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int by {
            assert(j2 < j - 1);
            assert(ms[j2].spec_key().0@ != kb); lemma_kid_distinct(ms[j2].spec_key().0@, kb);
        }
        assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
            s_.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s_.locks[kid(ms[j2].spec_key().0@)] == t
            && !s_.mins.dom().contains(kid(ms[j2].spec_key().0@)) by {
            if j2 < j - 1 { assert(ms[j2].spec_key().0@ != kb); lemma_kid_distinct(ms[j2].spec_key().0@, kb); }
        }
        if fb < ms.len() { assert(ms[fb].spec_key().0@ != kb); lemma_kid_distinct(ms[fb].spec_key().0@, kb); }
        assert forall|j2: int| j <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {
            assert(ms[j2].spec_key().0@ != kb);
            lemma_lock_batch_keeps_untouched(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size,
                min_commit_ts, txn_source, ms[j2].spec_key().0@);
        }
        // [T3b-5 step 3c (C)] the invariant's conjuncts, one query each (the Couple grew: the single query became brittle)
        let vjn = async_view(v, ms, fb, states, j);
        assert(log_inv(cfg, i, l2) && fully_closed(l2));
        assert(couple(cfg, i, vjn, replay(l2)));
        assert(view_ok(vjn));
        assert(store_facts(cfg, i, replay(l2)));
        assert(replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback && replay(l2).fence == replay(log).fence);
        assert(replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth);
        assert(replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted && replay(l2).reads == replay(log).reads); assert(replay(l2).gave_up == replay(log).gave_up); // [PL-2]
        assert(replay(l2).decided == replay(log).decided);
        assert forall|t2: int| t2 != t implies (#[trigger] replay(l2).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
            && (replay(log).pushed.dom().contains(t2) ==> replay(l2).pushed[t2] == replay(log).pushed[t2]) by {
            assert(replay(l2) == s_);
            assert(s_.pushed == s.pushed);
            assert(replay(l).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2));
        }
        assert(async_framed(log, l2, ms, fb, j));
        assert(fb < ms.len() ==> fb_witness(replay(l2), kid(ms[fb].spec_key().0@), t));
        assert(async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j));
}

/// [T3b-2] One step of the async chain that wrote nothing: a duplicate, a `CheckNotExists`, or a swallowed error.
proof fn lemma_async_step_none(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        muts_hosted(cfg, i, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)] the request's primary is the transaction's (the client contract)
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        !cfg.one_pc.contains(start_ts.0 as int), // [1PC-3] an async request's transaction is not a one-phase one (the client contract)
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
        fb >= ms.len() ==> forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(v, ms, start_ts, primary, sk, fb, outs, j2)
            && cfg.c[start_ts.0 as int].data_keys.contains(kid(ms[j2].spec_key().0@)) // [T3b-6] the spec's fence is for data keys
            && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) ==> outs[j2].unwrap().0.0 as int > r.ts,
        1 <= j <= ms.len(), j - 1 != fb,
        !async_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) && !classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1),
        async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1),
    ensures async_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let t = start_ts.0 as int;
    let s0 = replay(log);
    let fbe = fb_entries(ms, fb, states);
    let l = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
    let s = replay(l);
    let old = states[j - 1];
    let new = states[j];
    let m = ms[j - 1];
    let kb = m.spec_key().0@;
    let k = kid(kb);
    let r = outs[j - 1];
    let sec = sec_at(sk, primary, ms, fb, j - 1);
    let base = async_base_view(v, ms, fb, states, j - 1);
    let vj = async_view(v, ms, fb, states, j - 1);
    assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec, old, new, r));
    assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].keys.contains(k));
    assert(untouched(old, kb));
        // nothing written: a duplicate, a `CheckNotExists`, or an error the command swallowed
        assert(new == old) by {
            if r is Ok { assert(!prewrite_writes(v, kb, m, start_ts, r)); }
            else { if j - 1 < fb { assert(!too_large(r)); } else { assert(sec is None); } }
        }
        assert(prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == l);
        assert(async_base_view(v, ms, fb, states, j) == base);
        lemma_async_framed_mono(log, l, ms, fb, j);
        // the invariant at `j`, conjunct by conjunct (brittle as one query): the view, the untouched keys, the steps' clauses
        assert(async_view(v, ms, fb, states, j) == vj);
        assert forall|j2: int| j <= j2 < ms.len() implies untouched(states[j], (#[trigger] ms[j2]).spec_key().0@) by {
            assert(untouched(states[j - 1], ms[j2].spec_key().0@));
        }
        assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] async_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
            s.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s.locks[kid(ms[j2].spec_key().0@)] == t
            && s.mins.dom().contains(kid(ms[j2].spec_key().0@)) && s.mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int by {
            assert(j2 < j - 1);
        }
        assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
            s.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s.locks[kid(ms[j2].spec_key().0@)] == t
            && !s.mins.dom().contains(kid(ms[j2].spec_key().0@)) by {
            assert(j2 < j - 1);
        }
}

/// [T3b-2] An async request hands every step some secondaries (the list, or an empty one).
pub proof fn lemma_secs_for_some(sk: Option<Vec<Vec<u8>>>, primary: Seq<u8>, m: Mutation)
    requires sk is Some,
    ensures crate::ports::tikv::storage::txn::commands::prewrite::secs_for(sk, primary, m) is Some,
{
    let v = sk.unwrap();
    if v@.len() > 0 && m.spec_key().0@ == crate::ports::tikv::surface::codec::enc_key(primary) {
        assert(crate::ports::tikv::storage::txn::secs(sk) is Some);
    }
}

/// [T3b-2] The fallback step's entries concern its key only.
proof fn lemma_fb_entries_untouched(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, other: Seq<u8>)
    requires
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        fb < ms.len() ==> other != ms[fb].spec_key().0@,
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
    ensures untouched(fb_entries(ms, fb, states), other),
{
    if fb < ms.len() {
        let m = ms[fb];
        let kb = m.spec_key().0@;
        let old = states[fb];
        let new = states[fb + 1];
        let r = outs[fb];
        assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec_at(sk, primary, ms, fb, fb), old, new, r));
        if too_large(r) {
            assert(lock_batch(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source));
            lemma_lock_batch_entries_untouched(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source, other);
        } else {
            assert(r is Ok && r.unwrap().0.0 == 0);
            assert(new == old) by {
                let secf = sec_at(sk, primary, ms, fb, fb);
                lemma_secs_for_some(sk, primary, ms[fb]);
                assert(secf is Some);
                if !(lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts) {
                    if m is CheckNotExists { assert(r.unwrap().0.0 > start_ts.0); } else { assert(r.unwrap().0.0 > start_ts.0); }
                }
            }
            assert(new.skip(old.len() as int) =~= Seq::<Modify>::empty());
        }
    } else {
        assert(fb_entries(ms, fb, states) =~= Seq::<Modify>::empty());
    }
}

/// [T3b-2] The base of the async chain's log: the fallback's classic record (its certificate at the snapshot), or
/// nothing; the fallback's witness in either case (the record written, or the classic duplicate lock met).
proof fn lemma_prewrite_segments_async_base(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        muts_hosted(cfg, i, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)] the request's primary is the transaction's (the client contract)
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        !cfg.one_pc.contains(start_ts.0 as int), // [1PC-3] an async request's transaction is not a one-phase one (the client contract)
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
    ensures ({
        let l2 = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, 0);
        let t = start_ts.0 as int;
        &&& log_inv(cfg, i, l2) && fully_closed(l2)
        &&& couple(cfg, i, async_view(v, ms, fb, states, 0), replay(l2))
        &&& view_ok(async_view(v, ms, fb, states, 0))
        &&& store_facts(cfg, i, replay(l2))
        &&& forall|j2: int| 0 <= j2 < ms.len() ==> untouched(states[0], (#[trigger] ms[j2]).spec_key().0@)
        &&& replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback
        &&& replay(l2).fence == replay(log).fence // [T3b-3]
        &&& replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth
        &&& replay(l2).decided == replay(log).decided // [T3b-4 step 2]
        &&& replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted
        &&& replay(l2).gave_up == replay(log).gave_up // [PL-2]
        &&& replay(l2).reads == replay(log).reads
        &&& replay(l2).pushed == replay(log).pushed
        &&& replay(l2).mins == replay(log).mins
        &&& async_framed(log, l2, ms, fb, 0)
        &&& fb < ms.len() ==> fb_witness(replay(l2), kid(ms[fb].spec_key().0@), t)
    }),
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let t = start_ts.0 as int;
    let s = replay(log);
    assert(states[0].len() == 0);
    assert forall|j2: int| 0 <= j2 < ms.len() implies untouched(states[0], (#[trigger] ms[j2]).spec_key().0@) by {}
    if fb < ms.len() {
        let m = ms[fb];
        let kb = m.spec_key().0@;
        let k = kid(kb);
        let old = states[fb];
        let new = states[fb + 1];
        let r = outs[fb];
        assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].keys.contains(k));
        assert(kof(k) == kb);
        assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec_at(sk, primary, ms, fb, fb), old, new, r));
        if too_large(r) {
            // the fallback's classic record, certified at the snapshot
            assert(fb_writes(ms, fb, states, outs));
            assert(!(lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts) && !(m is CheckNotExists));
            assert(lock_at(v, kb) is None);
            assert(lock_batch(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source));
            let b = new[new.len() - 1]->Put_2@;
            let lk = lock_of(b).unwrap();
            lemma_lock_shape_ok(lk, m, primary, start_ts, ttl, txn_size, min_commit_ts, txn_source);
            // [T3b-5 step 3c (C)] the lock names the request's primary, the transaction's: at the primary key it names the key
            assert(lk.primary@ == primary);
            crate::ports::tikv::surface::codec::axiom_enc_dec(primary);
            if kid(kb) == cfg.c[start_ts.0 as int].primary {
                crate::ports::tikv::surface::codec::axiom_kid(kb);
                crate::ports::tikv::surface::codec::axiom_kid(crate::ports::tikv::surface::codec::enc_key(primary));
                assert(kb == crate::ports::tikv::surface::codec::enc_key(primary));
            }
            lemma_prewrite_cert(cfg, i, v, s, kb, lk, start_ts, b);
            let label = prewrite_label(k, t);
            let s_ = local_apply(cfg, s, prewrite_ev(), Action::Prewrite { txn: t, key: k });
            assert(local_cert(cfg, i, s, s_, label));
            lemma_action_seg(cfg, i, log, label);
            let l2 = action_seg(cfg, log, label);
            assert(prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, 0) == l2);
            assert(replay(l2) == s_);
            // the view: the fallback's entries alone, from the snapshot
            let e = fb_entries(ms, fb, states);
            lemma_lock_batch_alone(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source);
            lemma_lock_batch_view(v, Seq::<Modify>::empty(), e, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source);
            assert(view_after(v, Seq::<Modify>::empty()) == v);
            let pv = prewrite_view(v, kb, b);
            assert(e[e.len() - 1] == new[new.len() - 1]);
            assert(view_after(v, e).lock == pv.lock);
            assert(view_after(v, e).write == pv.write);
            assert(async_view(v, ms, fb, states, 0) == view_after(v, e)) by {
                assert(async_base_view(v, ms, fb, states, 0) == view_after(v, e));
                assert(view_after(view_after(v, e), states[0]) == view_after(v, e));
            }
            lemma_couple_lock_write(cfg, i, pv, view_after(v, e), s_);
            lemma_view_ok_lock_write(pv, view_after(v, e));
            lemma_prewrite_keeps_facts(cfg, i, s, k, t);
            assert(s_.fence == s.fence); // [T3b-3]
            assert(s_.locks == s.locks.insert(k, t) && s_.mins == s.mins);
            assert(!s.mins.dom().contains(k)) by { if s.mins.dom().contains(k) { assert(lock_at(v, kof(k)) is Some); } }
            lemma_async_framed_base(log, l2, ms, fb, t);
        } else {
            // a duplicate reporting no minimum: the lock met is the transaction's own, a classic one (the witness)
            assert(r is Ok && r.unwrap().0.0 == 0);
            assert(!fb_writes(ms, fb, states, outs));
            assert(prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, 0) == log);
            let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
            assert(own) by {
                let secf = sec_at(sk, primary, ms, fb, fb);
                lemma_secs_for_some(sk, primary, ms[fb]);
                assert(secf is Some);
                if !own { if m is CheckNotExists { assert(r.unwrap().0.0 > start_ts.0); } else { assert(r.unwrap().0.0 > start_ts.0); } }
            }
            assert(new == old);
            let lk = lock_at(v, kb).unwrap();
            assert(lock_at(v, kof(k)) == Some(lk));
            assert(r.unwrap().0 == (if lk.use_async_commit { lk.min_commit_ts } else { TimeStamp(0) }));
            assert(!lk.use_async_commit) by {
                if lk.use_async_commit { assert(v.lock.dom().contains(kb)); assert(lk.min_commit_ts.0 > lk.ts.0); assert(lk.ts.0 > 0); }
            }
            assert(mine(cfg, i, k)); // the Couple's lock clause at `k`, in steps (brittle as one)
            assert(s.locks.dom().contains(k));
            assert(s.locks[k] == lock_txn(lk));
            assert(lock_txn(lk) == t);
            assert(!crate::ports::tikv::surface::couple::raised_classic(cfg, k, lk)); // [1PC-3] not a one-phase transaction's
            assert(!s.mins.dom().contains(k));
            assert(fb_witness(s, k, t));
            let e = fb_entries(ms, fb, states);
            assert(e =~= Seq::<Modify>::empty());
            assert(async_view(v, ms, fb, states, 0) == v) by {
                assert(async_base_view(v, ms, fb, states, 0) == view_after(v, e));
                assert(view_after(v, e) == v);
                assert(view_after(v, states[0]) == v);
            }
            lemma_async_framed_refl(log, ms, fb);
        }
    } else {
        assert(prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, 0) == log);
        assert(async_view(v, ms, fb, states, 0) == v) by {
            assert(async_base_view(v, ms, fb, states, 0) == v);
            assert(view_after(v, states[0]) == v);
        }
        lemma_async_framed_refl(log, ms, fb);
    }
}

/// [T3b-2] Across the fallback step the log is unchanged (its record is at the base) and the running view crosses from
/// "the fallback's entries first" to the batch's order: the entries commute, the batch so far being untouched at the key.
proof fn lemma_prewrite_segments_async_cross(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        muts_hosted(cfg, i, ms, start_ts.0 as int),
        0 <= fb < ms.len(),
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
        forall|j2: int| fb <= j2 < ms.len() ==> untouched(states[fb], (#[trigger] ms[j2]).spec_key().0@),
    ensures
        prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, fb + 1) == prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, fb),
        async_view(v, ms, fb, states, fb + 1) == async_view(v, ms, fb, states, fb),
        forall|j2: int| fb + 1 <= j2 < ms.len() ==> untouched(states[fb + 1], (#[trigger] ms[j2]).spec_key().0@),
{
    let m = ms[fb];
    let kb = m.spec_key().0@;
    let old = states[fb];
    let new = states[fb + 1];
    let r = outs[fb];
    let e = fb_entries(ms, fb, states);
    assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec_at(sk, primary, ms, fb, fb), old, new, r));
    assert(untouched(old, kb));
    assert(async_base_view(v, ms, fb, states, fb) == view_after(v, e));
    assert(async_base_view(v, ms, fb, states, fb + 1) == v);
    if too_large(r) {
        assert(lock_batch(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source));
        lemma_lock_batch_commutes(v, old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source);
        assert(view_after(v, new) == view_after(v, e + old));
        crate::ports::tikv::surface::abort::lemma_view_after_append(v, e, old);
        assert(async_view(v, ms, fb, states, fb) == view_after(view_after(v, e), old));
        assert forall|j2: int| fb + 1 <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {
            assert(ms[j2].spec_key().0@ != kb);
            lemma_lock_batch_keeps_untouched(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size,
                min_commit_ts, txn_source, ms[j2].spec_key().0@);
        }
    } else {
        assert(r is Ok && r.unwrap().0.0 == 0);
        assert(new == old) by {
                let secf = sec_at(sk, primary, ms, fb, fb);
                lemma_secs_for_some(sk, primary, ms[fb]);
                assert(secf is Some);
                if !(lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts) {
                    if m is CheckNotExists { assert(r.unwrap().0.0 > start_ts.0); } else { assert(r.unwrap().0.0 > start_ts.0); }
                }
            }
        assert(e =~= Seq::<Modify>::empty());
        assert(view_after(v, e) == v);
        assert forall|j2: int| fb + 1 <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {}
    }
}

/// [T3b-2] The async chain's log extends the log.
pub proof fn lemma_prewrite_log_async_extends(cfg: TCfg, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires 0 <= j,
    ensures extends(log, prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j)),
    decreases j,
{
    if j == 0 {
        if fb_writes(ms, fb, states, outs) {
            lemma_action_seg_extends(cfg, log, prewrite_label(kid(ms[fb].spec_key().0@), start_ts.0 as int));
        } else {
            lemma_extends_refl(log);
        }
    } else {
        lemma_prewrite_log_async_extends(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let l = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        if j - 1 == fb {
        } else if async_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            let label = prewrite_async_label(kid(kb), start_ts.0 as int, outs[j - 1].unwrap().0.0 as int, fb < ms.len());
            lemma_action_seg_extends(cfg, l, label);
            lemma_extends_trans(log, l, action_seg(cfg, l, label));
        } else if classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            let label = prewrite_label(kid(kb), start_ts.0 as int);
            lemma_action_seg_extends(cfg, l, label);
            lemma_extends_trans(log, l, action_seg(cfg, l, label));
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// [T3b-6c-2] The async chain at a later view, under the latches, its keys left alone
// ---------------------------------------------------------------------------------------------------

/// [T3b-6c-2] An async prewrite chain reads its keys only (the lock, the versions, the rollbacks of each): it holds
/// at any view that agrees with the snapshot's on its keys (the latches: `key_same`). As
/// `lemma_prewrite_chain_stable_same`.
pub proof fn lemma_prewrite_chain_async_stable_same(v: MvccView, v2: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        forall|j: int| 0 <= j < ms.len() ==> key_same(v, v2, (#[trigger] ms[j]).spec_key().0@),
    ensures prewrite_chain_async(v2, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
{
    let t = start_ts.0 as int;
    assert forall|j: int| 0 <= j < ms.len() implies
        prewrite_step(v2, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            sec_at(sk, primary, ms, fb, j), states[j], states[j + 1], #[trigger] outs[j]) by {
        let kb = ms[j].spec_key().0@;
        assert(key_same(v, v2, kb));
        assert(prewrite_step(v, kb, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec_at(sk, primary, ms, fb, j), states[j], states[j + 1], outs[j]));
        assert(lock_at(v2, kb) == lock_at(v, kb));
        assert forall|c: int| #[trigger] has_version(v2, kb, c) == has_version(v, kb, c) by {}
        assert(rolls_back(v2, kb, t) == rolls_back(v, kb, t));
    }
}

/// [T3b-6c-2] An async record's batch for `kb` adds entries of `kb` alone (as `lemma_lock_batch_held`).
pub proof fn lemma_lock_batch_async_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min: TimeStamp, txn_source: u64, secondaries: Seq<Seq<u8>>, dom: ISet<u64>)
    requires
        lock_batch_async(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min, txn_source, secondaries),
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

/// [T3b-6c-2] An async prewrite chain's batch writes its keys' hashes alone: held when the command holds its keys'
/// tokens (as `lemma_prewrite_chain_held`, with the async records and the fallback's classic record).
pub proof fn lemma_prewrite_chain_async_held(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, dom: ISet<u64>, j: int)
    requires
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        forall|j2: int| 0 <= j2 < ms.len() ==> dom.contains(key_hash((#[trigger] ms[j2]).spec_key().0@)),
        0 <= j <= ms.len(),
    ensures batch_held(states[j], dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].len() == 0);
    } else {
        lemma_prewrite_chain_async_held(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, dom, j - 1);
        let m = ms[j - 1];
        let kb = m.spec_key().0@;
        let r = outs[j - 1];
        let sec = sec_at(sk, primary, ms, fb, j - 1);
        assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec, states[j - 1], states[j], r));
        let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
        if r is Ok {
            if own || m is CheckNotExists {
                assert(states[j] == states[j - 1]);
            } else if sec is None {
                lemma_lock_batch_held(states[j - 1], states[j], kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source, dom);
            } else {
                lemma_lock_batch_async_held(states[j - 1], states[j], kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, r.unwrap().0, txn_source, sec.unwrap(), dom);
            }
        } else if states[j] == states[j - 1] {
        } else {
            lemma_lock_batch_held(states[j - 1], states[j], kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source, dom);
        }
    }
}

/// [T3b-6c-2] A key of the chain whose step wrote nothing (a duplicate, a `CheckNotExists`, an error) is untouched by
/// the chain's batch: the other steps' records concern their own keys, and the request's keys are distinct.
pub proof fn lemma_prewrite_chain_async_untouched(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j0: int, j: int)
    requires
        prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        forall|a: int, b: int| 0 <= a < b < ms.len() ==> (#[trigger] ms[a]).spec_key().0@ != (#[trigger] ms[b]).spec_key().0@,
        0 <= j0 < ms.len(), states[j0 + 1] == states[j0],
        0 <= j <= ms.len(),
    ensures untouched(states[j], ms[j0].spec_key().0@),
    decreases j,
{
    let kb0 = ms[j0].spec_key().0@;
    if j == 0 {
        assert(states[0].len() == 0);
        assert(untouched(states[0], kb0));
    } else {
        lemma_prewrite_chain_async_untouched(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j0, j - 1);
        let m = ms[j - 1];
        let kb = m.spec_key().0@;
        let r = outs[j - 1];
        let sec = sec_at(sk, primary, ms, fb, j - 1);
        assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec, states[j - 1], states[j], r));
        if states[j] == states[j - 1] {
        } else {
            // the step wrote: it is not `j0`'s (which wrote nothing), so its key is another (the keys are distinct)
            assert(j - 1 != j0);
            assert(kb != kb0) by {
                if j - 1 < j0 { assert(ms[j - 1].spec_key().0@ != ms[j0].spec_key().0@); }
                else { assert(ms[j0].spec_key().0@ != ms[j - 1].spec_key().0@); }
            }
            let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
            if r is Ok && !(own || m is CheckNotExists) && sec is Some {
                lemma_lock_batch_async_keeps_untouched(states[j - 1], states[j], kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, r.unwrap().0, txn_source, sec.unwrap(), kb0);
            } else {
                lemma_lock_batch_keeps_untouched(states[j - 1], states[j], kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source, kb0);
            }
        }
    }
}

} // verus!

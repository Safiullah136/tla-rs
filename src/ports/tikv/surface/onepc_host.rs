//! [1PC-4c] What the concurrent host needs of a one-phase command's chain beyond the surface lemmas: the chain re-based
//! from the snapshot's view onto the effect's (its keys look the same at both: the latches), and its batch writing its
//! keys' hashes alone (held by the command's tokens).

use vstd::prelude::*;
use vstd::iset::ISet;
use crate::ports::tikv::surface::codec::{key_hash, axiom_with_ts, with_ts, user_of};
use crate::ports::tikv::surface::views::{MvccView, lock_at, has_version, key_same};
use crate::ports::tikv::surface::couple::{rolls_back, held, batch_held};
use crate::ports::tikv::surface::segments::lemma_lock_batch_held;
use crate::ports::tikv::storage::txn::{prewrite_step, prewrite_step_1pc, lock_type_of, long_value, too_large};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_1pc, prewrite_chain_1pc_to, classic_of_pending, records_of_pending};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Key, Lock, Mutation, OldValue, TimeStamp};
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_WRITE, CF_DEFAULT};

verus! {

broadcast use axiom_with_ts;

/// The one-phase chain at a view where its keys look as they did (`key_same`): the steps read their key alone.
pub proof fn lemma_prewrite_chain_1pc_stable_same(v: MvccView, v2: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        prewrite_chain_1pc(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
        forall|j: int| 0 <= j < ms.len() ==> key_same(v, v2, (#[trigger] ms[j]).spec_key().0@),
    ensures prewrite_chain_1pc(v2, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
{
    let t = start_ts.0 as int;
    let n = ms.len() as int;
    assert forall|j: int| 0 <= j < n implies lock_at(v2, (#[trigger] ms[j]).spec_key().0@) == lock_at(v, ms[j].spec_key().0@)
        && (forall|c: int| #[trigger] has_version(v2, ms[j].spec_key().0@, c) == has_version(v, ms[j].spec_key().0@, c))
        && rolls_back(v2, ms[j].spec_key().0@, t) == rolls_back(v, ms[j].spec_key().0@, t) by {
        assert(key_same(v, v2, ms[j].spec_key().0@));
    }
    assert forall|j: int| 0 <= j < fb implies
        prewrite_step_1pc(v2, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            states[j], states[j + 1], pends[j], pends[j + 1], #[trigger] outs[j])
        && !too_large(outs[j]) && (outs[j] is Ok ==> outs[j].unwrap().0.0 != 0) by {
        let kb = ms[j].spec_key().0@;
        assert(lock_at(v2, kb) == lock_at(v, kb));
        assert(rolls_back(v2, kb, t) == rolls_back(v, kb, t));
    }
    if fb < n {
        let kb = ms[fb].spec_key().0@;
        let mid = choose|mid: Seq<Modify>| #[trigger] prewrite_step_1pc(v, kb, ms[fb], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            states[fb], mid, pends[fb], pends[fb], outs[fb]) && classic_of_pending(mid, states[fb + 1], pends[fb]);
        assert(lock_at(v2, kb) == lock_at(v, kb));
        assert(rolls_back(v2, kb, t) == rolls_back(v, kb, t));
        assert(prewrite_step_1pc(v2, kb, ms[fb], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states[fb], mid, pends[fb], pends[fb], outs[fb]));
    }
    assert forall|j: int| fb < j < n implies
        prewrite_step(v2, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, states[j], states[j + 1], #[trigger] outs[j])
        && pends[j + 1].len() == 0 by {
        let kb = ms[j].spec_key().0@;
        assert(lock_at(v2, kb) == lock_at(v, kb));
        assert(rolls_back(v2, kb, t) == rolls_back(v, kb, t));
    }
    assert(prewrite_chain_1pc_to(v2, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n));
}

/// A long value's entry for `kb` is held with `kb`'s hash.
proof fn lemma_value_entry_held(m: Modify, kb: Seq<u8>, start_ts: TimeStamp, dom: ISet<u64>)
    requires m is Put, m->Put_0@ == CF_DEFAULT@, m->Put_1.0@ == with_ts(kb, start_ts.0 as int), dom.contains(key_hash(kb)),
    ensures held(m, dom),
{
    axiom_with_ts(kb, start_ts.0 as int);
    assert(user_of(with_ts(kb, start_ts.0 as int)) == kb);
    assert(CF_DEFAULT@ != CF_LOCK@);
}

/// The one-phase chain's batch writes its keys' hashes alone, and its pending locks are on its keys.
pub proof fn lemma_prewrite_chain_1pc_held(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, dom: ISet<u64>, j: int)
    requires
        prewrite_chain_1pc(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
        forall|j2: int| 0 <= j2 < ms.len() ==> dom.contains(key_hash((#[trigger] ms[j2]).spec_key().0@)),
        0 <= j <= ms.len(),
    ensures
        batch_held(states[j], dom),
        forall|q: int| 0 <= q < pends[j].len() ==> dom.contains(key_hash((#[trigger] pends[j][q]).0.0@)),
    decreases j,
{
    if j == 0 {
        assert(states[0].len() == 0 && pends[0].len() == 0);
    } else {
        lemma_prewrite_chain_1pc_held(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, dom, j - 1);
        let jj = j - 1;
        let m = ms[jj];
        let kb = m.spec_key().0@;
        let r = outs[jj];
        let old = states[jj];
        let new = states[j];
        let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
        assert(dom.contains(key_hash(kb)));
        if jj < fb {
            assert(prewrite_step_1pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, old, new, pends[jj], pends[j], r)
                && !too_large(r));
            if r is Ok && !(own || m is CheckNotExists) {
                // the long value alone; the lock pending at `kb`
                if long_value(m.spec_value()) {
                    let n0 = old.len() as int;
                    assert forall|x: int| 0 <= x < new.len() implies held(#[trigger] new[x], dom) by {
                        if x < n0 { assert(new[x] == old[x]); } else { lemma_value_entry_held(new[n0], kb, start_ts, dom); }
                    }
                }
                assert forall|q: int| 0 <= q < pends[j].len() implies dom.contains(key_hash((#[trigger] pends[j][q]).0.0@)) by {
                    if q < pends[jj].len() { assert(pends[j][q] == pends[jj][q]); }
                }
            } else {
                assert(new == old && pends[j] == pends[jj]);
            }
        } else if jj == fb {
            let mid = choose|mid: Seq<Modify>| #[trigger] prewrite_step_1pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
                old, mid, pends[fb], pends[fb], r) && classic_of_pending(mid, new, pends[fb]);
            if r is Ok {
                if !(own || m is CheckNotExists) { assert(pends[fb].len() == pends[fb].len() + 1); }
                assert(mid == old);
            } else if mid != old {
                lemma_lock_batch_held(old, mid, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source, dom);
            }
            assert(batch_held(mid, dom));
            let nm = mid.len() as int;
            assert(CF_LOCK@ == CF_LOCK@);
            assert forall|x: int| 0 <= x < new.len() implies held(#[trigger] new[x], dom) by {
                if x < nm { assert(new[x] == mid[x]); } else {
                    assert(new[x] == new[nm + (x - nm)]);
                    assert(dom.contains(key_hash(pends[fb][x - nm].0.0@)));
                }
            }
            assert(pends[j].len() == 0);
        } else {
            assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, old, new, r) && pends[j].len() == 0);
            if r is Ok && !(own || m is CheckNotExists) {
                lemma_lock_batch_held(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source, dom);
            } else {
                assert(new == old);
            }
        }
    }
}

/// The commit records of pending locks on held keys are held.
pub proof fn lemma_records_held(old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, c: int, dom: ISet<u64>)
    requires
        records_of_pending(old, new, pend, start_ts, c), batch_held(old, dom),
        forall|q: int| 0 <= q < pend.len() ==> dom.contains(key_hash((#[trigger] pend[q]).0.0@)),
    ensures batch_held(new, dom),
{
    let n = old.len() as int;
    assert(CF_WRITE@ != CF_LOCK@);
    assert forall|x: int| 0 <= x < new.len() implies held(#[trigger] new[x], dom) by {
        if x < n { assert(new[x] == old[x]); } else {
            assert(new[x] == new[n + (x - n)]);
            axiom_with_ts(pend[x - n].0.0@, c);
            assert(user_of(with_ts(pend[x - n].0.0@, c)) == pend[x - n].0.0@);
            assert(dom.contains(key_hash(pend[x - n].0.0@)));
        }
    }
}

} // verus!

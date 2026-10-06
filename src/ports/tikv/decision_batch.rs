//! Commit, BatchRollback and ResolveLockLite couple their actual source buffers.
//! Unique-key client intent permits a ghost-only primary-first linearization;
//! the runtime order and the exact staged/discarded prefix are never changed.
//! Authority comes from a prior authentic observation or the primary record
//! actually applied by this batch, never from its response/cache timestamp echo.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::storage::{self, Physical, Modify, Kind};
use super::types::{Error, TxnStatus};
use super::{commands, decision, coupling, abort_coupling, abort_image, prepare_image, framing};
use super::representation::{self, Values, corresponds};
use super::ghost_log::{self as log, Request, RequestKind, Reply, Outcome};
use super::certificate::{self, Closed};
use super::batch_coupling::{self, Path, touches_only, project_concat, extend_path};

verus! {

pub open spec fn unique_keys(keys: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < keys.len() ==> keys[i] != keys[j]
}

pub open spec fn key_set(keys: Seq<u64>) -> Set<u64>
    decreases keys.len(),
{
    if keys.len() == 0 { Set::empty() }
    else { key_set(keys.drop_last()).insert(keys.last()) }
}

pub open spec fn request_keys(keys: Seq<u64>) -> Set<int>
    decreases keys.len(),
{
    if keys.len() == 0 { Set::empty() }
    else { request_keys(keys.drop_last()).insert(keys.last() as int) }
}

pub proof fn key_membership(keys: Seq<u64>)
    ensures forall|key: u64| key_set(keys).contains(key) <==> keys.contains(key),
        forall|key: int| request_keys(keys).contains(key) <==>
            exists|i: int| 0 <= i < keys.len() && keys[i] as int == key,
    decreases keys.len(),
{
    if keys.len() == 0 {
        assert forall|key: u64| !keys.contains(key) by {
            assert(!(exists|i: int| 0 <= i < keys.len() && keys[i] == key));
        }
    } else {
        let prefix = keys.drop_last();
        let last = keys.len() as int - 1;
        key_membership(prefix);
        assert(prefix.len() == last);
        assert(keys.last() == keys[last]);
        assert forall|key: u64| key_set(keys).contains(key) <==> keys.contains(key) by {
            if keys.contains(key) {
                let i = choose|i: int| 0 <= i < keys.len() && keys[i] == key;
                if i < last {
                    assert(prefix[i] == key);
                    assert(prefix.contains(key));
                    assert(key_set(prefix).contains(key));
                } else { assert(key == keys.last()); }
            }
            if key_set(keys).contains(key) {
                if key_set(prefix).contains(key) {
                    assert(prefix.contains(key));
                    let i = choose|i: int| 0 <= i < prefix.len() && prefix[i] == key;
                    assert(keys[i] == key);
                } else { assert(keys[last] == key); }
                assert(keys.contains(key));
            }
        }
        assert forall|key: int| request_keys(keys).contains(key) <==>
            (exists|i: int| 0 <= i < keys.len() && keys[i] as int == key) by {
            if exists|i: int| 0 <= i < keys.len() && keys[i] as int == key {
                let i = choose|i: int| 0 <= i < keys.len() && keys[i] as int == key;
                if i < last {
                    assert(prefix[i] as int == key);
                    assert(request_keys(prefix).contains(key));
                } else { assert(keys.last() as int == key); }
            }
            if request_keys(keys).contains(key) {
                if request_keys(prefix).contains(key) {
                    let i = choose|i: int| 0 <= i < prefix.len() && prefix[i] as int == key;
                    assert(keys[i] as int == key);
                } else { assert(keys[last] as int == key); }
            }
        }
    }
}

/// This footprint includes rollback collapse and long-value deletion.
proof fn one_key_shape(p: Physical, start: u64, key: u64, commit_ts: u64)
    ensures touches_only(commands::key_plan(p,Seq::empty(),start,key,commit_ts).0,
        Set::empty().insert(key)),
        forall|i: int| #![trigger commands::key_plan(p,Seq::empty(),start,key,commit_ts).0[i]]
            0 <= i < commands::key_plan(p,Seq::empty(),start,key,commit_ts).0.len()
            ==> match commands::key_plan(p,Seq::empty(),start,key,commit_ts).0[i] {
                Modify::PutLock { .. } => false, _ => true,
            },
{
    hide(decision::effective_lock);
    hide(super::reader::txn_record);
    hide(storage::last_write);
    hide(decision::rollback_write);
    hide(decision::lock_not_found_result);
    reveal(decision::cleanup_plan);
    reveal(decision::rollback_plan);
    reveal(decision::missing_plan);
    reveal(decision::collapse_plan);
    reveal(decision::append_rollback);
    reveal(decision::commit_plan);
}

pub proof fn one_key_effects(p: Physical, start: u64, key: u64, commit_ts: u64)
    ensures touches_only(commands::key_plan(p,Seq::empty(),start,key,commit_ts).0,
        Set::empty().insert(key)),
{
    hide(commands::key_plan);
    one_key_shape(p,start,key,commit_ts);
}

pub open spec fn chunks(p: Physical, start: u64, keys: Seq<u64>, commit_ts: u64) -> Seq<Modify>
    decreases keys.len(),
{
    if keys.len() == 0 { Seq::empty() } else {
        chunks(p,start,keys.drop_last(),commit_ts)
            + commands::key_plan(p,Seq::empty(),start,keys.last(),commit_ts).0
    }
}

pub proof fn chunks_effects(p: Physical, start: u64, keys: Seq<u64>, commit_ts: u64)
    ensures touches_only(chunks(p,start,keys,commit_ts),key_set(keys)),
    decreases keys.len(),
{
    if keys.len() > 0 {
        chunks_effects(p,start,keys.drop_last(),commit_ts);
        one_key_effects(p,start,keys.last(),commit_ts);
        let a = chunks(p,start,keys.drop_last(),commit_ts);
        let b = commands::key_plan(p,Seq::empty(),start,keys.last(),commit_ts).0;
        assert forall|i: int| 0 <= i < (a+b).len() implies
            key_set(keys).contains(framing::modification_key((a+b)[i])) by {
            if i < a.len() { assert((a+b)[i] == a[i]); }
            else { assert((a+b)[i] == b[i-a.len()]); }
        }
    }
}

/// Even a stopped source loop touches only keys in its processed prefix.
/// A successful loop is exactly the concatenation of independent leaf chunks.
pub proof fn source_chunks(p: Physical, start: u64, keys: Seq<u64>, commit_ts: u64)
    requires unique_keys(keys),
    ensures touches_only(commands::batch_prefix(p,Seq::empty(),start,keys,commit_ts).mods,key_set(keys)),
        commands::batch_prefix(p,Seq::empty(),start,keys,commit_ts).result.is_ok() ==> {
            &&& commands::batch_prefix(p,Seq::empty(),start,keys,commit_ts).mods
                == chunks(p,start,keys,commit_ts)
            &&& forall|i: int| 0 <= i < keys.len() ==>
                commands::key_plan(p,Seq::empty(),start,keys[i],commit_ts).1.is_ok()
        },
    decreases keys.len(),
{
    hide(decision::cleanup_plan);
    hide(decision::commit_plan);
    if keys.len() > 0 {
        source_chunks(p,start,keys.drop_last(),commit_ts);
        key_membership(keys.drop_last());
        let prior = commands::batch_prefix(p,Seq::empty(),start,keys.drop_last(),commit_ts);
        let key = keys.last();
        assert forall|i: int| 0 <= i < prior.mods.len() implies
            framing::modification_key(prior.mods[i]) != key by {
            let k = framing::modification_key(prior.mods[i]);
            assert(key_set(keys.drop_last()).contains(k));
            assert(keys.drop_last().contains(k));
            let j = choose|j: int| 0 <= j < keys.drop_last().len() && keys.drop_last()[j] == k;
            assert(keys[j] == keys.drop_last()[j]);
            assert(0 <= j < keys.len()-1 < keys.len());
            assert(keys[j] != keys[keys.len()-1]);
        }
        if prior.result.is_ok() {
            if commit_ts == 0 {
                framing::cleanup_frame(p,p,prior.mods,key,start,0,false);
            } else {
                framing::commit_frame(p,p,prior.mods,key,start,commit_ts);
            }
            one_key_effects(p,start,key,commit_ts);
            let one = commands::key_plan(p,Seq::empty(),start,key,commit_ts);
            assert(commands::key_plan(p,prior.mods,start,key,commit_ts)
                == (prior.mods+one.0,one.1));
            assert forall|i: int| 0 <= i < keys.len() implies
                commands::key_plan(p,Seq::empty(),start,keys[i],commit_ts).1.is_ok()
                    || !commands::batch_prefix(p,Seq::empty(),start,keys,commit_ts).result.is_ok() by {
                if i < keys.len()-1 {
                    assert(keys[i] == keys.drop_last()[i]);
                } else { assert(keys[i] == key); }
            }
            assert forall|i: int| 0 <= i < (prior.mods+one.0).len() implies
                key_set(keys).contains(framing::modification_key((prior.mods+one.0)[i])) by {
                if i < prior.mods.len() { assert((prior.mods+one.0)[i] == prior.mods[i]); }
                else { assert((prior.mods+one.0)[i] == one.0[i-prior.mods.len()]); }
            }
        }
    }
}

/// Discharges the actual executable cleanup-loop domain, before any execution.
pub proof fn batch_domain(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, keys: Seq<u64>, commit_ts: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values), unique_keys(keys),
    ensures commands::batch_domain(p,Seq::empty(),start,keys,commit_ts),
{
    if commit_ts == 0 {
        assert forall|i: int| #![trigger keys[i]] 0 <= i < keys.len() implies {
            let prior = commands::batch_prefix(p,Seq::empty(),start,keys.subrange(0,i),commit_ts);
            prior.result.is_ok() ==> decision::cleanup_domain(p,prior.mods,keys[i],start)
        } by {
            let prefix = keys.subrange(0,i);
            source_chunks(p,start,prefix,commit_ts);
            key_membership(prefix);
            let mods = commands::batch_prefix(p,Seq::empty(),start,prefix,commit_ts).mods;
            assert forall|j: int| 0 <= j < mods.len() implies
                framing::modification_key(mods[j]) != keys[i] by {
                let k = framing::modification_key(mods[j]);
                assert(key_set(prefix).contains(k));
                assert(prefix.contains(k));
                let pos = choose|pos: int| 0 <= pos < prefix.len() && prefix[pos] == k;
                assert(prefix[pos] == keys[pos]);
                assert(0 <= pos < i < keys.len());
                assert(keys[pos] != keys[i]);
            }
            framing::disjoint_edits(p,mods,keys[i]);
            abort_coupling::cleanup_domain(c,s,p,values,keys[i],start);
        }
    }
}

/// A primary is an identity, not a request position. Two distinct physical
/// keys therefore cannot overwrite the same transaction's primary decision or
/// minimum. Other projection fields are disjoint map edits or set insertions.
pub proof fn project_modify_commutes(c: m::Config, s: m::State, a: Modify, b: Modify)
    requires framing::modification_key(a) != framing::modification_key(b),
    ensures log::project_modify(c,log::project_modify(c,s,a),b)
        == log::project_modify(c,log::project_modify(c,s,b),a),
{
    let ab = log::project_modify(c,log::project_modify(c,s,a),b);
    let ba = log::project_modify(c,log::project_modify(c,s,b),a);
    assert(framing::modification_key(a) as int != framing::modification_key(b) as int);
    assert(ab.locks =~= ba.locks);
    assert forall|t: int| ab.lower.dom().contains(t) == ba.lower.dom().contains(t)
        && (ab.lower.dom().contains(t) ==> ab.lower[t] == ba.lower[t]) by {
        match (a,b) {
            (Modify::PutLock { key: ka, lock: la }, Modify::PutLock { key: kb, lock: lb }) => {
                if la.start_ts == lb.start_ts {
                    assert(!(c[la.start_ts as int].primary == ka as int
                        && c[lb.start_ts as int].primary == kb as int));
                }
            },
            _ => {},
        }
    }
    assert(ab.lower =~= ba.lower);
    assert forall|t: int| ab.commits.dom().contains(t) == ba.commits.dom().contains(t)
        && (ab.commits.dom().contains(t) ==> ab.commits[t] == ba.commits[t]) by {
        match (a,b) {
            (Modify::PutWrite { key: ka, write: wa, .. }, Modify::PutWrite { key: kb, write: wb, .. }) => {
                if wa.start_ts == wb.start_ts {
                    assert(!(c[wa.start_ts as int].primary == ka as int
                        && c[wb.start_ts as int].primary == kb as int));
                }
            },
            _ => {},
        }
    }
    assert(ab.commits =~= ba.commits);
    assert(ab.installed =~= ba.installed);
    assert(ab.rollback =~= ba.rollback);
    assert(ab.aborted =~= ba.aborted);
}

pub open spec fn disjoint_chunks(a: Seq<Modify>, b: Seq<Modify>) -> bool {
    forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() ==>
        framing::modification_key(a[i]) != framing::modification_key(b[j])
}

proof fn move_one(c: m::Config, s: m::State, p: Physical, a: Modify, b: Seq<Modify>)
    requires forall|j: int| 0 <= j < b.len() ==>
        framing::modification_key(a) != framing::modification_key(b[j]),
    ensures storage::edits(storage::edit(p,a),b) == storage::edit(storage::edits(p,b),a),
        log::project_modifies(c,log::project_modify(c,s,a),b)
            == log::project_modify(c,log::project_modifies(c,s,b),a),
    decreases b.len(),
{
    if b.len() > 0 {
        move_one(c,s,p,a,b.drop_last());
        framing::physical_commute(storage::edits(p,b.drop_last()),a,b.last());
        project_modify_commutes(c,log::project_modifies(c,s,b.drop_last()),a,b.last());
    }
}

/// The two independent meanings of a CF batch both survive ghost reordering.
pub proof fn chunks_commute(c: m::Config, s: m::State, p: Physical,
    a: Seq<Modify>, b: Seq<Modify>)
    requires disjoint_chunks(a,b),
    ensures storage::edits(p,a+b) == storage::edits(p,b+a),
        log::project_modifies(c,s,a+b) == log::project_modifies(c,s,b+a),
    decreases a.len(),
{
    framing::edits_concat(p,a,b);
    framing::edits_concat(p,b,a);
    project_concat(c,s,a,b);
    project_concat(c,s,b,a);
    if a.len() > 0 {
        chunks_commute(c,s,p,a.drop_last(),b);
        move_one(c,log::project_modifies(c,s,a.drop_last()),
            storage::edits(p,a.drop_last()),a.last(),b);
        framing::edits_concat(p,a.drop_last(),b);
        framing::edits_concat(p,b,a.drop_last());
        project_concat(c,s,a.drop_last(),b);
        project_concat(c,s,b,a.drop_last());
    }
}

proof fn modify_evidence(c: m::Config, s: m::State, modification: Modify,
    evidence: Seq<(int,Outcome)>)
    ensures log::project_modify(c,certificate::add_evidence(s,evidence),modification)
        == certificate::add_evidence(log::project_modify(c,s,modification),evidence),
    decreases evidence.len(),
{
    if evidence.len() > 0 {
        modify_evidence(c,s,modification,evidence.drop_last());
    }
}

pub proof fn project_evidence(c: m::Config, s: m::State, mods: Seq<Modify>,
    evidence: Seq<(int,Outcome)>)
    ensures log::project_modifies(c,certificate::add_evidence(s,evidence),mods)
        == certificate::add_evidence(log::project_modifies(c,s,mods),evidence),
    decreases mods.len(),
{
    if mods.len() > 0 {
        project_evidence(c,s,mods.drop_last(),evidence);
        modify_evidence(c,log::project_modifies(c,s,mods.drop_last()),mods.last(),evidence);
    }
}

pub proof fn chunks_concat(p: Physical, start: u64, a: Seq<u64>, b: Seq<u64>, commit_ts: u64)
    ensures chunks(p,start,a+b,commit_ts) == chunks(p,start,a,commit_ts)+chunks(p,start,b,commit_ts),
    decreases b.len(),
{
    hide(commands::key_plan);
    if b.len() > 0 {
        assert((a+b).drop_last() =~= a+b.drop_last());
        chunks_concat(p,start,a,b.drop_last(),commit_ts);
    }
}

pub open spec fn except(keys: Seq<u64>, index: int) -> Seq<u64>
    recommends 0 <= index < keys.len(),
{
    keys.subrange(0,index)+keys.subrange(index+1,keys.len() as int)
}

pub proof fn except_facts(keys: Seq<u64>, index: int)
    requires unique_keys(keys), 0 <= index < keys.len(),
    ensures unique_keys(except(keys,index)),
        forall|j: int| 0 <= j < except(keys,index).len() ==>
            keys.contains(except(keys,index)[j]) && except(keys,index)[j] != keys[index],
{
    assert forall|j: int| 0 <= j < except(keys,index).len() implies
        keys.contains(except(keys,index)[j]) && except(keys,index)[j] != keys[index] by {
        if j < index { assert(except(keys,index)[j] == keys[j]); }
        else { assert(except(keys,index)[j] == keys[j+1]); }
    }
    assert forall|i: int, j: int| 0 <= i < j < except(keys,index).len() implies
        except(keys,index)[i] != except(keys,index)[j] by {
        let a = if i < index { i } else { i+1 };
        let b = if j < index { j } else { j+1 };
        assert(0 <= a < b < keys.len());
        assert(except(keys,index)[i] == keys[a]);
        assert(except(keys,index)[j] == keys[b]);
    }
}

pub proof fn primary_first(c: m::Config, s: m::State, p: Physical, start: u64,
    keys: Seq<u64>, commit_ts: u64, index: int)
    requires unique_keys(keys), 0 <= index < keys.len(),
    ensures storage::edits(p,chunks(p,start,keys,commit_ts)) == storage::edits(p,
            commands::key_plan(p,Seq::empty(),start,keys[index],commit_ts).0
                + chunks(p,start,except(keys,index),commit_ts)),
        log::project_modifies(c,s,chunks(p,start,keys,commit_ts)) == log::project_modifies(c,s,
            commands::key_plan(p,Seq::empty(),start,keys[index],commit_ts).0
                + chunks(p,start,except(keys,index),commit_ts)),
{
    hide(commands::key_plan);
    hide(storage::edits);
    hide(log::project_modifies);
    let left = keys.subrange(0,index);
    let right = keys.subrange(index+1,keys.len() as int);
    let a = chunks(p,start,left,commit_ts);
    let b = commands::key_plan(p,Seq::empty(),start,keys[index],commit_ts).0;
    let d = chunks(p,start,right,commit_ts);
    assert(keys =~= left+seq![keys[index]]+right);
    assert(chunks(p,start,seq![keys[index]],commit_ts) == b) by {
        reveal_with_fuel(chunks,2);
    }
    chunks_concat(p,start,left,seq![keys[index]],commit_ts);
    chunks_concat(p,start,left+seq![keys[index]],right,commit_ts);
    chunks_concat(p,start,left,right,commit_ts);
    chunks_effects(p,start,left,commit_ts);
    one_key_effects(p,start,keys[index],commit_ts);
    key_membership(left);
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() implies
        framing::modification_key(a[i]) != framing::modification_key(b[j]) by {
        let k = framing::modification_key(a[i]);
        assert(key_set(left).contains(k));
        assert(left.contains(k));
        assert(framing::modification_key(b[j]) == keys[index]);
        let pos = choose|pos: int| 0 <= pos < left.len() && left[pos] == k;
        assert(left[pos] == keys[pos]);
        assert(0 <= pos < index < keys.len());
        assert(keys[pos] != keys[index]);
    }
    chunks_commute(c,s,p,a,b);
    framing::edits_concat(p,a+b,d);
    framing::edits_concat(p,b+a,d);
    project_concat(c,s,a+b,d);
    project_concat(c,s,b+a,d);
    assert((b+a)+d =~= b+(a+d));
}

pub proof fn chunks_frame(p: Physical, q: Physical, start: u64, keys: Seq<u64>, commit_ts: u64)
    requires forall|i: int| 0 <= i < keys.len() ==> framing::same_key(p,q,keys[i]),
    ensures chunks(p,start,keys,commit_ts) == chunks(q,start,keys,commit_ts),
    decreases keys.len(),
{
    if keys.len() > 0 {
        chunks_frame(p,q,start,keys.drop_last(),commit_ts);
        if commit_ts == 0 { framing::cleanup_frame(p,q,Seq::empty(),keys.last(),start,0,false); }
        else { framing::commit_frame(p,q,Seq::empty(),keys.last(),start,commit_ts); }
    }
}

/// Immutable client intent, not a runtime validation or an assumed model step.
/// A batch containing its primary may carry a current or already-fenced ticket,
/// including an older in-flight request after the client has reissued a ticket.
pub open spec fn batch_authority(c: m::Config, s: m::State, start: u64,
    keys: Seq<u64>, commit_ts: u64) -> bool {
    let t = start as int;
    &&& s.lower.dom().contains(t)
    &&& forall|i: int| #![trigger keys[i]] 0 <= i < keys.len() ==> {
        let k = keys[i] as int;
        &&& c[t].keys.contains(k)
        &&& if commit_ts == 0 { coupling::abort_authority(c,s,t,k) }
            else if k == c[t].primary { coupling::commit_authority(c,s,t,k,commit_ts as int) }
            else { m::owns(s,t,k) ==> (
                (s.commit_auth.dom().contains(t) && s.commit_auth[t] == commit_ts as int)
                || (coupling::commit_authority(c,s,t,c[t].primary,commit_ts as int)
                    && m::owns(s,t,c[t].primary)
                    && exists|j: int| #![trigger keys[j]] 0 <= j < keys.len() && keys[j] as int == c[t].primary)) }
    }
}

pub open spec fn stable(s: m::State, n: m::State) -> bool {
    &&& n.lower == s.lower && n.tickets == s.tickets
    &&& n.commit_auth == s.commit_auth && n.abort_auth == s.abort_auth
    &&& n.cancelled == s.cancelled
    &&& forall|k: int| #[trigger] n.locks.dom().contains(k) ==>
        s.locks.dom().contains(k) && n.locks[k] == s.locks[k]
}

/// Compose the lock-subset frame with explicit indexing facts. Domain
/// membership alone need not instantiate a quantifier about map values.
proof fn stable_transitive(s: m::State, prior: m::State, next: m::State)
    requires stable(s,prior), stable(prior,next),
    ensures stable(s,next),
{
    assert forall|k: int| #[trigger] next.locks.dom().contains(k) implies
        s.locks.dom().contains(k) && next.locks[k] == s.locks[k] by {
        assert(prior.locks.dom().contains(k));
        assert(next.locks[k] == prior.locks[k]);
        assert(s.locks.dom().contains(k));
        assert(prior.locks[k] == s.locks[k]);
    }
}

proof fn nonlocking_modify_stable(c: m::Config, s: m::State, modification: Modify)
    requires !matches!(modification,Modify::PutLock { .. }),
    ensures stable(s,log::project_modify(c,s,modification)),
{
    let next = log::project_modify(c,s,modification);
    assert forall|k: int| #[trigger] next.locks.dom().contains(k) implies
        s.locks.dom().contains(k) && next.locks[k] == s.locks[k] by {
        match modification {
            Modify::DeleteLock { key } => {
                assert(k != key as int);
                assert(next.locks[k] == s.locks[k]);
            },
            _ => { assert(next.locks == s.locks); },
        }
    }
}

/// Non-lock-inserting CF edits preserve the authority and lock-subset frame.
proof fn nonlocking_stable(c: m::Config, s: m::State, mods: Seq<Modify>)
    requires forall|i: int| #![trigger mods[i]] 0 <= i < mods.len() ==> match mods[i] {
        Modify::PutLock { .. } => false, _ => true,
    },
    ensures stable(s,log::project_modifies(c,s,mods)),
    decreases mods.len(),
{
    hide(log::project_modify);
    hide(log::project_modifies);
    if mods.len() > 0 {
        let prefix = mods.drop_last();
        assert forall|i: int| #![trigger prefix[i]] 0 <= i < prefix.len() implies
            match prefix[i] { Modify::PutLock { .. } => false, _ => true } by {
            assert(prefix[i] == mods[i]);
        }
        nonlocking_stable(c,s,prefix);
        let prior = log::project_modifies(c,s,prefix);
        let next = log::project_modify(c,prior,mods.last());
        assert(mods.last() == mods[mods.len() as int-1]);
        assert(!matches!(mods.last(),Modify::PutLock { .. }));
        nonlocking_modify_stable(c,prior,mods.last());
        stable_transitive(s,prior,next);
        assert(log::project_modifies(c,s,mods) == next) by {
            reveal(log::project_modifies);
        }
    } else {
        assert(log::project_modifies(c,s,mods) == s) by {
            reveal(log::project_modifies);
        }
    }
}

proof fn one_key_stable(c: m::Config, s: m::State, p: Physical, start: u64,
    key: u64, commit_ts: u64)
    ensures stable(s,log::project_modifies(c,s,
        commands::key_plan(p,Seq::empty(),start,key,commit_ts).0)),
{
    hide(commands::key_plan);
    hide(log::project_modifies);
    one_key_shape(p,start,key,commit_ts);
    nonlocking_stable(c,s,commands::key_plan(p,Seq::empty(),start,key,commit_ts).0);
}

pub open spec fn leaf_authorities(c: m::Config, s: m::State, start: u64,
    keys: Seq<u64>, commit_ts: u64) -> bool {
    forall|i: int| #![trigger keys[i]] 0 <= i < keys.len() ==> if commit_ts == 0 {
        coupling::abort_authority(c,s,start as int,keys[i] as int)
    } else { coupling::commit_authority(c,s,start as int,keys[i] as int,commit_ts as int) }
}

/// Removing locks cannot create new authority obligations for a leaf.
proof fn stable_authority(c: m::Config, s: m::State, next: m::State,
    start: u64, key: u64, commit_ts: u64)
    requires stable(s,next),
        if commit_ts == 0 { coupling::abort_authority(c,s,start as int,key as int) }
        else { coupling::commit_authority(c,s,start as int,key as int,commit_ts as int) },
    ensures if commit_ts == 0 { coupling::abort_authority(c,next,start as int,key as int) }
        else { coupling::commit_authority(c,next,start as int,key as int,commit_ts as int) },
{
    if m::owns(next,start as int,key as int) {
        assert(s.locks.dom().contains(key as int));
        assert(next.locks[key as int] == s.locks[key as int]);
        assert(m::owns(s,start as int,key as int));
    }
}

proof fn empty_path(c: m::Config, s: m::State) -> (out: Path)
    ensures log::path(c,out.states,out.actions), out.states[0] == s,
        out.states.last() == s, out.reads.len() == 0, out.evidence.len() == 0,
{
    Path { states: seq![s], actions: Seq::empty(), reads: Seq::empty(), evidence: Seq::empty() }
}

/// Ordinary source order suffices once commit evidence is available. Rollback
/// uses cancellation or already authentic abort evidence, so needs no reorder.
pub proof fn linear_path(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, keys: Seq<u64>, commit_ts: u64) -> (out: Path)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values), unique_keys(keys),
        leaf_authorities(c,s,start,keys,commit_ts),
    ensures log::path(c,out.states,out.actions), out.states[0] == s,
        out.reads.len() == 0, out.evidence.len() == 0,
        out.states.last() == log::project_modifies(c,s,chunks(p,start,keys,commit_ts)),
        m::inv(c,out.states.last()), stable(s,out.states.last()),
        corresponds(c,out.states.last(),storage::edits(p,chunks(p,start,keys,commit_ts)),values),
    decreases keys.len(),
{
    hide(m::inv);
    hide(corresponds);
    hide(log::path);
    hide(m::enabled);
    hide(m::apply);
    hide(log::project_modify);
    hide(log::project_modifies);
    hide(storage::edit);
    hide(storage::edits);
    hide(chunks);
    hide(commands::key_plan);
    hide(decision::cleanup_plan);
    hide(decision::commit_plan);
    if keys.len() == 0 {
        assert(chunks(p,start,keys,commit_ts) == Seq::<Modify>::empty()) by {
            reveal(chunks);
        }
        assert(log::project_modifies(c,s,Seq::empty()) == s) by {
            reveal(log::project_modifies);
        }
        assert(storage::edits(p,Seq::empty()) == p) by { reveal(storage::edits); }
        empty_path(c,s)
    } else {
        let prefix = keys.drop_last();
        assert(unique_keys(prefix));
        assert forall|i: int| #![trigger prefix[i]] 0 <= i < prefix.len() implies
            if commit_ts == 0 { coupling::abort_authority(c,s,start as int,prefix[i] as int) }
            else { coupling::commit_authority(c,s,start as int,prefix[i] as int,commit_ts as int) } by {
            assert(prefix[i] == keys[i]);
        }
        let prior = linear_path(c,s,p,values,start,prefix,commit_ts);
        let mods = chunks(p,start,prefix,commit_ts);
        let current = prior.states.last();
        let physical = storage::edits(p,mods);
        let key = keys.last();
        chunks_effects(p,start,prefix,commit_ts);
        key_membership(prefix);
        assert forall|i: int| 0 <= i < mods.len() implies
            framing::modification_key(mods[i]) != key by {
            let k = framing::modification_key(mods[i]);
            assert(key_set(prefix).contains(k));
            assert(prefix.contains(k));
            let j = choose|j: int| 0 <= j < prefix.len() && prefix[j] == k;
            assert(prefix[j] == keys[j]);
            assert(0 <= j < keys.len()-1 < keys.len());
            assert(keys[j] != keys[keys.len()-1]);
        }
        framing::disjoint_edits(p,mods,key);
        let one = commands::key_plan(p,Seq::empty(),start,key,commit_ts);
        assert(key == keys[keys.len() as int-1]);
        stable_authority(c,s,current,start,key,commit_ts);
        let action = if commit_ts == 0 {
            framing::cleanup_frame(p,physical,Seq::empty(),key,start,0,false);
            assert(one == decision::cleanup_plan(physical,Seq::empty(),key,start,0,false)) by {
                reveal(commands::key_plan);
            }
            assert(coupling::abort_authority(c,current,start as int,key as int));
            abort_image::cleanup_preserves(c,current,physical,values,start,key,0,false,one.0,one.1)
        } else {
            framing::commit_frame(p,physical,Seq::empty(),key,start,commit_ts);
            assert(one == decision::commit_plan(physical,Seq::empty(),start,key,commit_ts)) by {
                reveal(commands::key_plan);
            }
            assert(coupling::commit_authority(c,current,start as int,key as int,commit_ts as int));
            prepare_image::commit_preserves(c,current,physical,values,start,key,commit_ts,one.0,one.1)
        };
        one_key_stable(c,current,p,start,key,commit_ts);
        let next = extend_path(c,prior,action);
        stable_transitive(s,current,next.states.last());
        framing::edits_concat(p,mods,one.0);
        project_concat(c,s,mods,one.0);
        assert(chunks(p,start,keys,commit_ts) == mods+one.0) by { reveal(chunks); }
        next
    }
}

proof fn join_paths(c: m::Config, a: Path, b: Path) -> (out: Path)
    requires log::path(c,a.states,a.actions), log::path(c,b.states,b.actions),
        a.states.last() == b.states[0], b.reads.len() == 0, b.evidence.len() == 0,
    ensures log::path(c,out.states,out.actions), out.states[0] == a.states[0],
        out.states.last() == b.states.last(), out.reads == a.reads, out.evidence == a.evidence,
{
    let states = a.states + b.states.subrange(1,b.states.len() as int);
    let actions = a.actions + b.actions;
    assert forall|i: int| 0 <= i < actions.len() implies m::step(c,states[i],states[i+1],actions[i]) by {
        if i < a.actions.len() {
            assert(states[i] == a.states[i]);
            assert(states[i+1] == a.states[i+1]);
        } else {
            let j = i-a.actions.len();
            assert(states[i] == b.states[j]);
            assert(states[i+1] == b.states[j+1]);
            assert(actions[i] == b.actions[j]);
        }
    }
    Path { states, actions, reads: a.reads, evidence: a.evidence }
}

/// Evidence is licensed by an actual applied local primary CF_WRITE record.
/// Its timestamp is independently recovered from that record/correspondence.
pub proof fn observe_primary(c: m::Config, path: Path, p: Physical, values: Values,
    start: u64, key: u64, timestamp: u64) -> (out: Path)
    requires m::config_ok(c), log::path(c,path.states,path.actions), m::inv(c,path.states.last()),
        corresponds(c,path.states.last(),p,values), key as int == c[start as int].primary,
        p.writes.contains_key((key,timestamp)), p.writes[(key,timestamp)].start_ts == start,
        p.writes[(key,timestamp)].kind != Kind::Rollback,
    ensures log::path(c,out.states,out.actions), out.states[0] == path.states[0],
        out.states.last() == certificate::add_evidence(path.states.last(),
            seq![(start as int,Outcome::Committed { timestamp: timestamp as int })]),
        out.reads == path.reads,
        out.evidence == path.evidence.push((start as int,Outcome::Committed { timestamp: timestamp as int })),
        m::inv(c,out.states.last()), corresponds(c,out.states.last(),p,values),
{
    reveal_with_fuel(certificate::add_evidence,2);
    let s = path.states.last();
    assert(s.commits.dom().contains(start as int));
    assert(s.commits[start as int] == timestamp as int);
    let action = m::Action::ObserveStatus { txn: start as int };
    safety::step_safe(c,s,action);
    let mut next = extend_path(c,path,action);
    next.evidence = path.evidence.push((start as int,Outcome::Committed { timestamp: timestamp as int }));
    assert(next.states.last() == m::apply(c,s,action));
    assert(next.states.last() == (m::State {
        commit_auth: s.commit_auth.insert(start as int,timestamp as int), ..s
    }));
    super::certified::observation_frame(c,s,p,values,next.states.last());
    assert(corresponds(c,next.states.last(),p,values));
    next
}

/// A successful owned-primary source plan rules out the fenced alternative
/// in commit_authority. In particular, an older reticketed request cannot
/// manufacture a primary write: the physical minimum rejects it first.
proof fn successful_primary(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, commit_ts: u64)
    requires corresponds(c,s,p,values), commit_ts != 0,
        key as int == c[start as int].primary, m::owns(s,start as int,key as int),
        coupling::commit_authority(c,s,start as int,key as int,commit_ts as int),
        commands::key_plan(p,Seq::empty(),start,key,commit_ts).1.is_ok(),
    ensures commands::key_plan(p,Seq::empty(),start,key,commit_ts)
            == decision::commit_plan(p,Seq::empty(),start,key,commit_ts),
        commands::key_plan(p,Seq::empty(),start,key,commit_ts).0
            == seq![Modify::PutWrite { key, ts: commit_ts,
                write: decision::commit_write(p.locks[key],start) },Modify::DeleteLock { key }],
        p.locks.contains_key(key), p.locks[key].start_ts == start,
        p.locks[key].kind != Kind::Rollback,
        commit_ts as int >= s.lower[start as int],
        commit_ts as int == s.tickets[start as int],
{
    hide(corresponds);
    hide(representation::lock_image);
    hide(representation::write_image);
    hide(super::reader::records_ok);
    hide(super::reader::metadata_ok);
    hide(commands::key_plan);
    hide(decision::commit_plan);
    hide(decision::lock_not_found_result);
    let t = start as int;
    let one = commands::key_plan(p,Seq::empty(),start,key,commit_ts);
    representation::lock_owner(c,s,p,values,key,t);
    assert(p.locks.contains_key(key) && p.locks[key].start_ts == start);
    assert(one == decision::commit_plan(p,Seq::empty(),start,key,commit_ts)) by {
        reveal(commands::key_plan);
    }
    assert(commit_ts >= p.locks[key].min_commit_ts
        && one.0 == seq![Modify::PutWrite { key, ts: commit_ts,
            write: decision::commit_write(p.locks[key],start) },Modify::DeleteLock { key }]) by {
        reveal(decision::commit_plan);
    }
    assert(p.locks[key].kind != Kind::Rollback
        && s.lower[t] == if (p.locks[key].min_commit_ts as int) > c[t].initial_floor {
            p.locks[key].min_commit_ts as int
        } else { c[t].initial_floor }) by {
        reveal(corresponds);
        reveal(representation::lock_image);
    }
    assert(commit_ts as int >= c[t].initial_floor);
    assert(commit_ts as int >= s.lower[t]);
    assert(commit_ts as int == s.tickets[t]);
}

pub proof fn batch_path(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, keys: Seq<u64>, commit_ts: u64) -> (out: Path)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values), unique_keys(keys),
        batch_authority(c,s,start,keys,commit_ts),
        commands::batch_prefix(p,Seq::empty(),start,keys,commit_ts).result.is_ok(),
    ensures log::path(c,out.states,out.actions), out.states[0] == s, out.reads.len() == 0,
        out.states.last() == certificate::add_evidence(
            log::project_modifies(c,s,chunks(p,start,keys,commit_ts)),out.evidence),
        m::inv(c,out.states.last()),
        corresponds(c,out.states.last(),storage::edits(p,chunks(p,start,keys,commit_ts)),values),
{
    hide(m::inv);
    hide(corresponds);
    hide(log::path);
    hide(m::enabled);
    hide(m::apply);
    hide(log::project_modify);
    hide(log::project_modifies);
    hide(storage::edit);
    hide(storage::edits);
    hide(chunks);
    hide(commands::batch_prefix);
    hide(commands::key_plan);
    hide(certificate::add_evidence);
    hide(decision::cleanup_plan);
    hide(decision::rollback_plan);
    hide(decision::missing_plan);
    hide(decision::collapse_plan);
    hide(decision::append_rollback);
    hide(decision::commit_plan);
    source_chunks(p,start,keys,commit_ts);
    let t = start as int;
    if commit_ts != 0 && m::owns(s,t,c[t].primary)
        && exists|i: int| 0 <= i < keys.len() && keys[i] as int == c[t].primary {
        let index = choose|i: int| 0 <= i < keys.len() && keys[i] as int == c[t].primary;
        let key = keys[index];
        let rest = except(keys,index);
        except_facts(keys,index);
        let one = commands::key_plan(p,Seq::empty(),start,key,commit_ts);
        assert(one.1.is_ok());
        assert(coupling::commit_authority(c,s,t,key as int,commit_ts as int));
        successful_primary(c,s,p,values,start,key,commit_ts);
        let action = prepare_image::commit_preserves(c,s,p,values,start,key,commit_ts,one.0,one.1);
        let empty = empty_path(c,s);
        let primary = extend_path(c,empty,action);
        let physical = storage::edits(p,one.0);
        assert(physical.writes.contains_key((key,commit_ts))
            && physical.writes[(key,commit_ts)].start_ts == start
            && physical.writes[(key,commit_ts)].kind != Kind::Rollback) by {
            reveal_with_fuel(storage::edits,3);
            reveal(storage::edit);
        }
        let observed = observe_primary(c,primary,physical,values,start,key,commit_ts);
        let current = observed.states.last();
        one_key_stable(c,s,p,start,key,commit_ts);
        assert(observed.evidence == seq![(t,Outcome::Committed { timestamp: commit_ts as int })]);
        assert(current == (m::State {
            commit_auth: primary.states.last().commit_auth.insert(t,commit_ts as int),
            ..primary.states.last()
        })) by {
            reveal_with_fuel(certificate::add_evidence,2);
        }
        assert(current.lower == s.lower);
        assert(current.commit_auth.dom().contains(t) && current.commit_auth[t] == commit_ts as int);
        assert forall|j: int| #![trigger rest[j]] 0 <= j < rest.len() implies
            coupling::commit_authority(c,current,t,rest[j] as int,commit_ts as int) by {
            assert(keys.contains(rest[j]));
            let pos = choose|pos: int| 0 <= pos < keys.len() && keys[pos] == rest[j];
            assert(keys[pos] == rest[j]);
            assert(rest[j] as int != c[t].primary);
            assert(c[t].keys.contains(rest[j] as int));
        }
        one_key_effects(p,start,key,commit_ts);
        assert forall|j: int| 0 <= j < rest.len() implies framing::same_key(p,physical,rest[j]) by {
            assert(framing::untouched(one.0,rest[j]));
            framing::disjoint_edits(p,one.0,rest[j]);
        }
        chunks_frame(p,physical,start,rest,commit_ts);
        let remaining = linear_path(c,current,physical,values,start,rest,commit_ts);
        let path = join_paths(c,observed,remaining);
        primary_first(c,s,p,start,keys,commit_ts,index);
        let suffix = chunks(p,start,rest,commit_ts);
        framing::edits_concat(p,one.0,suffix);
        project_concat(c,s,one.0,suffix);
        project_evidence(c,primary.states.last(),suffix,observed.evidence);
        assert(path.evidence == observed.evidence);
        assert(path.states.last() == certificate::add_evidence(
            log::project_modifies(c,s,one.0+suffix),path.evidence));
        path
    } else {
        assert forall|i: int| #![trigger keys[i]] 0 <= i < keys.len() implies
            if commit_ts == 0 { coupling::abort_authority(c,s,t,keys[i] as int) }
            else { coupling::commit_authority(c,s,t,keys[i] as int,commit_ts as int) } by {
            if commit_ts != 0 && keys[i] as int != c[t].primary
                && m::owns(s,t,keys[i] as int) {
                assert(!(m::owns(s,t,c[t].primary)
                    && exists|j: int| #![trigger keys[j]]
                        0 <= j < keys.len() && keys[j] as int == c[t].primary));
                assert(s.commit_auth.dom().contains(t) && s.commit_auth[t] == commit_ts as int);
            }
        }
        let path = linear_path(c,s,p,values,start,keys,commit_ts);
        assert(certificate::add_evidence(
            log::project_modifies(c,s,chunks(p,start,keys,commit_ts)),path.evidence)
                == path.states.last()) by {
            reveal(certificate::add_evidence);
        }
        path
    }
}

/// Exactly the source wrapper contract, including Commit's early timestamp
/// rejection and ResolveLockLite's deliberately absent timestamp validation.
pub open spec fn source_result(p: Physical, start: u64, keys: Seq<u64>, commit_ts: u64,
    flavor: RequestKind, mods: Seq<Modify>, out: commands::BatchOutput) -> bool {
    &&& matches!(flavor,RequestKind::Commit | RequestKind::Rollback | RequestKind::Resolve)
    &&& (matches!(flavor,RequestKind::Rollback) ==> commit_ts == 0)
    &&& if matches!(flavor,RequestKind::Commit) && commit_ts <= start {
        mods.len() == 0 && !out.publish && out.processed == 0 && out.released@.len() == 0
            && out.known_status.is_none()
            && out.result == Err(Error::InvalidTxnTso { start_ts: start, commit_ts })
    } else { commands::batch_result(p,Seq::empty(),mods,start,keys,commit_ts,out) }
    &&& out.wire_status == if matches!(flavor,RequestKind::Commit) && out.publish {
        Some(TxnStatus::Committed { commit_ts })
    } else { None }
}

/// Failed prefixes remain bound to the actual staged buffer but are wholly
/// discarded. No authority is demanded for a rejected or no-effect retry.
pub proof fn batch_certificate(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, keys: Seq<u64>, commit_ts: u64, flavor: RequestKind,
    mods: Seq<Modify>, out: commands::BatchOutput) -> (closed: Closed)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values), unique_keys(keys),
        source_result(p,start,keys,commit_ts,flavor,mods,out),
        out.publish ==> batch_authority(c,s,start,keys,commit_ts),
    ensures certificate::valid(c,closed), closed.before == s, closed.physical_before == p,
        closed.staged == mods, closed.applied == out.publish,
        closed.origin == (certificate::Origin::Command { request: Request {
            kind: flavor, txn: start as int, keys: request_keys(keys), timestamp: commit_ts as int } }),
        closed.physical_after == if out.publish { storage::edits(p,mods) } else { p },
        corresponds(c,closed.after,closed.physical_after,values), m::inv(c,closed.after),
        !out.publish ==> closed.after == s && closed.evidence.len() == 0
            && closed.actions == seq![m::Action::Stutter],
{
    let request = Request { kind: flavor, txn: start as int,
        keys: request_keys(keys), timestamp: commit_ts as int };
    if !out.publish {
        certificate::command(c,request,s,p,mods,false,Seq::empty(),Seq::empty(),Some(Reply::Failed),
            seq![s,s],seq![m::Action::Stutter])
    } else {
        assert(commands::batch_result(p,Seq::empty(),mods,start,keys,commit_ts,out));
        assert(keys.subrange(0,out.processed as int) =~= keys);
        source_chunks(p,start,keys,commit_ts);
        let path = batch_path(c,s,p,values,start,keys,commit_ts);
        let reply = if matches!(flavor,RequestKind::Commit) {
            Reply::CommitAck { txn: start as int, requested: commit_ts as int }
        } else { Reply::Done };
        certificate::command(c,request,s,p,mods,true,path.reads,path.evidence,Some(reply),
            path.states,path.actions)
    }
}

} // verus!

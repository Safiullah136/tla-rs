//! Decoded classic command loops at pinned TiKV a1fdd6a59bb9c8a282c15677e1894501a52425cf.
//! These wrappers stage only: the caller applies exactly when `publish` is true.
//! Failed batches retain their staged prefix for the Stage/Discarded proof;
//! shared concurrency-manager updates are never undone. Scalar identities do
//! not supply encoded ordering, range scans, or byte-size measurements.
use vstd::prelude::*;
use super::storage::{Kind, Lock, Modify, MvccTxn, Physical, Store};
use super::types::{Error, Mutation, MutationKind, OldValue, ReleasedLock, TransactionProperties,
    TxnCommitRecord, TxnStatus};
use super::{decision, prewrite, reader};
use std::collections::HashMap;

verus! {

/// Codec-owned facts: source encoded-key sorting and the identities in its
/// inclusive first/last-key CF_WRITE range. The range includes gap keys, not
/// merely mutation keys. Neither fact is inferred from scalar ID ordering.
pub struct PrewriteRangeEvidence {
    pub sorted: bool,
    pub range_keys: Set<u64>,
}

pub open spec fn prewrite_range_fact(p: Physical, props: TransactionProperties,
    mutations: Seq<Mutation>, evidence: PrewriteRangeEvidence) -> bool {
    if mutations.len() > 12 {
        &&& evidence.sorted
        &&& forall|i: int| 0 <= i < mutations.len()
            ==> evidence.range_keys.contains(mutations[i].key)
        &&& props.skip_constraint_check == (forall|key: u64, ts: u64|
            evidence.range_keys.contains(key) ==> !p.writes.contains_key((key,ts)))
    } else { !props.skip_constraint_check }
}

pub struct PrewriteObservation {
    pub before: Seq<Modify>,
    pub after: Seq<Modify>,
    pub result: Result<(u64, OldValue), Error>,
}

pub struct PrewriteState {
    pub mods: Seq<Modify>,
    pub locks: Seq<Error>,
    pub assertion: Option<Error>,
    pub done: bool,
    pub result: Result<(), Error>,
    pub actual_commit_ts: Option<u64>,
}

pub open spec fn committed_record(p: Physical, key: u64, start: u64) -> Option<u64> {
    match reader::txn_record(p,key,start) {
        TxnCommitRecord::SingleRecord { commit_ts, write } if write.kind != Kind::Rollback
            => Some(commit_ts),
        _ => None,
    }
}

pub open spec fn retry_lookup(e: Error) -> bool {
    match e {
        Error::KeyIsLocked { .. } => true,
        Error::WriteConflict { start_ts, conflict_commit_ts, .. } => conflict_commit_ts > start_ts,
        _ => false,
    }
}

pub open spec fn prewrite_step(p: Physical, props: TransactionProperties, key: u64,
    prior: PrewriteState, observation: PrewriteObservation) -> PrewriteState {
    let next = PrewriteState { mods: observation.after, ..prior };
    match observation.result {
        Ok(_) => next,
        Err(e) => {
            if retry_lookup(e) && committed_record(p,key,props.start_ts).is_some() {
                PrewriteState { mods: Seq::empty(), locks: Seq::empty(), done: true,
                    result: Ok(()), actual_commit_ts: committed_record(p,key,props.start_ts), ..next }
            } else {
                match e {
                    Error::KeyIsLocked { .. } => PrewriteState { locks: next.locks.push(e), ..next },
                    Error::AssertionFailed { .. } => PrewriteState {
                        assertion: if next.assertion.is_none() { Some(e) } else { next.assertion }, ..next },
                    _ => PrewriteState { done: true, result: Err(e), ..next },
                }
            }
        },
    }
}

pub open spec fn prewrite_prefix(p: Physical, initial: Seq<Modify>,
    props: TransactionProperties, mutations: Seq<Mutation>, observations: Seq<PrewriteObservation>)
    -> PrewriteState
    recommends observations.len() <= mutations.len(),
    decreases observations.len(),
{
    if observations.len() == 0 {
        PrewriteState { mods: initial, locks: Seq::empty(), assertion: None,
            done: false, result: Ok(()), actual_commit_ts: None }
    } else {
        prewrite_step(p,props,mutations[observations.len()-1].key,
            prewrite_prefix(p,initial,props,mutations,observations.drop_last()),observations.last())
    }
}

pub open spec fn prewrite_observations(p: Physical, initial: Seq<Modify>,
    props: TransactionProperties, mutations: Seq<Mutation>, observations: Seq<PrewriteObservation>) -> bool {
    observations.len() <= mutations.len() && forall|i: int| #![trigger observations[i]] 0 <= i < observations.len() ==> {
        let prior = prewrite_prefix(p,initial,props,mutations,observations.subrange(0,i));
        let o = observations[i];
        &&& !prior.done
        &&& o.before == prior.mods
        &&& match o.result {
            Err(_) => o.after == o.before,
            Ok((minimum,value)) => minimum == 0
                && prewrite::success_effect(p,o.before,o.after,props,mutations[i],value),
        }
    }
}

proof fn append_prewrite_observation(p: Physical, initial: Seq<Modify>,
    props: TransactionProperties, mutations: Seq<Mutation>,
    observations: Seq<PrewriteObservation>, o: PrewriteObservation)
    requires prewrite_observations(p,initial,props,mutations,observations),
        observations.len() < mutations.len(),
        !prewrite_prefix(p,initial,props,mutations,observations).done,
        o.before == prewrite_prefix(p,initial,props,mutations,observations).mods,
        match o.result {
            Err(_) => o.after == o.before,
            Ok((minimum,value)) => minimum == 0 && prewrite::success_effect(
                p,o.before,o.after,props,mutations[observations.len() as int],value),
        },
    ensures prewrite_observations(p,initial,props,mutations,observations.push(o)),
        prewrite_prefix(p,initial,props,mutations,observations.push(o))
            == prewrite_step(p,props,mutations[observations.len() as int].key,
                prewrite_prefix(p,initial,props,mutations,observations),o),
        old_values_prefix(props.start_ts,mutations,observations.push(o)) ==
            match o.result {
                Ok((_,value)) if value != OldValue::Unspecified =>
                    old_values_prefix(props.start_ts,mutations,observations)
                        .insert((mutations[observations.len() as int].key,props.start_ts),
                            (value,mutations[observations.len() as int].kind)),
                _ => old_values_prefix(props.start_ts,mutations,observations),
            },
{
    hide(prewrite::success_effect);
    hide(prewrite_prefix);
    hide(prewrite_step);
    hide(old_values_prefix);
    assert(observations.push(o).drop_last() =~= observations);
    assert forall|i: int| #![trigger observations.push(o)[i]] 0 <= i < observations.push(o).len() implies {
        let prior = prewrite_prefix(p,initial,props,mutations,observations.push(o).subrange(0,i));
        let item = observations.push(o)[i];
        &&& !prior.done
        &&& item.before == prior.mods
        &&& match item.result {
            Err(_) => item.after == item.before,
            Ok((minimum,value)) => minimum == 0
                && prewrite::success_effect(p,item.before,item.after,props,mutations[i],value),
        }
    } by {
        if i < observations.len() {
            assert(observations.push(o).subrange(0,i) =~= observations.subrange(0,i));
            assert(observations.push(o)[i] == observations[i]);
            assert({
                let prior = prewrite_prefix(p,initial,props,mutations,observations.subrange(0,i));
                let item = observations[i];
                &&& !prior.done
                &&& item.before == prior.mods
                &&& match item.result {
                    Err(_) => item.after == item.before,
                    Ok((minimum,value)) => minimum == 0
                        && prewrite::success_effect(p,item.before,item.after,props,mutations[i],value),
                }
            });
        } else {
            assert(i == observations.len());
            assert(observations.push(o)[i] == o);
            assert(observations.push(o).subrange(0,i) =~= observations);
        }
    }
    assert(prewrite_prefix(p,initial,props,mutations,observations.push(o))
        == prewrite_step(p,props,mutations[observations.len() as int].key,
            prewrite_prefix(p,initial,props,mutations,observations),o)) by {
        reveal(prewrite_prefix);
    }
    assert(old_values_prefix(props.start_ts,mutations,observations.push(o)) ==
        match o.result {
            Ok((_,value)) if value != OldValue::Unspecified =>
                old_values_prefix(props.start_ts,mutations,observations)
                    .insert((mutations[observations.len() as int].key,props.start_ts),
                        (value,mutations[observations.len() as int].kind)),
            _ => old_values_prefix(props.start_ts,mutations,observations),
        }) by {
        reveal(old_values_prefix);
    }
}

pub open spec fn prewrite_reply(state: PrewriteState) -> Result<(),Error> {
    if state.done { state.result }
    else { match state.assertion { Some(e) => Err(e), None => Ok(()) } }
}

/// Primitive container boundary only. Keys are decoded key/start identities,
/// corresponding to the source's key.append_ts(start) encoding.
#[verifier::external_body]
pub struct OldValues {
    entries: HashMap<(u64,u64),(OldValue,MutationKind)>,
}

impl OldValues {
    pub uninterp spec fn view(&self) -> Map<(u64,u64),(OldValue,MutationKind)>;

    #[verifier::external_body]
    pub fn new() -> (out: Self)
        ensures out.view() == Map::<(u64,u64),(OldValue,MutationKind)>::empty(),
    {
        Self { entries: HashMap::new() }
    }

    #[verifier::external_body]
    pub fn insert(&mut self, key: (u64,u64), value: (OldValue,MutationKind))
        ensures final(self).view() == old(self).view().insert(key,value),
    {
        self.entries.insert(key,value);
    }

    #[verifier::external_body]
    pub fn get(&self, key: (u64,u64)) -> (out: Option<(OldValue,MutationKind)>)
        ensures out == if self.view().contains_key(key) { Some(self.view()[key]) } else { None },
    {
        self.entries.get(&key).copied()
    }
}

/// Exact source auxiliary inserts in successful-leaf order. This collection
/// is not cleared by the committed-record fallback's MvccTxn::clear.
pub open spec fn old_values_prefix(start: u64, mutations: Seq<Mutation>,
    observations: Seq<PrewriteObservation>) -> Map<(u64,u64),(OldValue,MutationKind)>
    recommends observations.len() <= mutations.len(),
    decreases observations.len(),
{
    if observations.len() == 0 { Map::empty() }
    else {
        let prior = old_values_prefix(start,mutations,observations.drop_last());
        let m = mutations[observations.len()-1];
        match observations.last().result {
            Ok((_,value)) if value != OldValue::Unspecified => prior.insert((m.key,start),(value,m.kind)),
            _ => prior,
        }
    }
}

pub struct PrewriteOutput {
    pub publish: bool,
    pub result: Result<(), Error>,
    pub lock_errors: Vec<Error>,
    /// Classic wire response stays zero even after an actual committed lookup.
    pub min_commit_ts: u64,
    pub actual_commit_ts: Option<u64>,
    pub observations: Ghost<Seq<PrewriteObservation>>,
    /// Staged TxnExtra metadata: exported only when publish is true.
    pub old_values: OldValues,
}

/// Source commands/prewrite.rs:581-806; common.rs committed-record fallback.
/// Range evidence records external source sorting, never a runtime guard.
/// The loop deliberately has no primary-first condition.
pub fn command_prewrite(txn: &mut MvccTxn, store: &Store, props: TransactionProperties,
    mutations: &Vec<Mutation>, Ghost(range): Ghost<PrewriteRangeEvidence>) -> (out: PrewriteOutput)
    requires old(txn).start_ts == props.start_ts, props.start_ts > 0,
        old(txn).trace@ == old(txn).modifies@,
        reader::records_ok(store.view()), reader::metadata_ok(store.view()),
        prewrite_range_fact(store.view(),props,mutations@,range),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        final(txn).trace@ == final(txn).modifies@,
        prewrite_observations(store.view(),old(txn).modifies@,props,mutations@,out.observations@),
        ({ let s = prewrite_prefix(store.view(),old(txn).modifies@,props,mutations@,out.observations@);
            &&& s.done || out.observations@.len() == mutations.len()
            &&& final(txn).modifies@ == s.mods
            &&& out.result == prewrite_reply(s)
            &&& out.lock_errors@ == s.locks
            &&& out.actual_commit_ts == s.actual_commit_ts
        }),
        out.min_commit_ts == 0,
        out.publish == (out.result.is_ok() && out.lock_errors.len() == 0),
        out.old_values.view() == old_values_prefix(props.start_ts,mutations@,out.observations@),
{
    hide(prewrite::success_effect);
    hide(prewrite_prefix);
    hide(prewrite_observations);
    hide(old_values_prefix);
    hide(reader::txn_record);
    hide(reader::records_ok);
    hide(reader::metadata_ok);
    hide(prewrite_range_fact);
    let ghost initial = txn.modifies@;
    let mut observations: Ghost<Seq<PrewriteObservation>> = Ghost(Seq::empty());
    let mut locks = Vec::new();
    let mut old_values = OldValues::new();
    let mut assertion = None;
    let mut result = Ok(());
    let mut actual_commit_ts = None;
    let mut done = false;
    let mut i = 0usize;
    proof {
        assert(prewrite_observations(store.view(),initial,props,mutations@,observations@)) by {
            reveal(prewrite_observations);
        }
        assert(prewrite_prefix(store.view(),initial,props,mutations@,observations@)
            == PrewriteState { mods: initial, locks: Seq::empty(), assertion: None,
                done: false, result: Ok(()), actual_commit_ts: None }) by {
            reveal(prewrite_prefix);
        }
        assert(old_values_prefix(props.start_ts,mutations@,observations@) == Map::empty()) by {
            reveal(old_values_prefix);
        }
    }
    while i < mutations.len() && !done
        invariant i <= mutations.len(), observations@.len() == i,
            initial == old(txn).modifies@, props.start_ts > 0,
            old(txn).start_ts == props.start_ts,
            reader::records_ok(store.view()), reader::metadata_ok(store.view()),
            prewrite_range_fact(store.view(),props,mutations@,range),
            txn.start_ts == props.start_ts,
            txn.concurrency_manager == old(txn).concurrency_manager,
            txn.trace@ == txn.modifies@,
            !done ==> result == Ok(()),
            prewrite_observations(store.view(),initial,props,mutations@,observations@),
            old_values.view() == old_values_prefix(props.start_ts,mutations@,observations@),
            ({ let s = prewrite_prefix(store.view(),initial,props,mutations@,observations@);
                s.mods == txn.modifies@ && s.locks == locks@ && s.assertion == assertion
                    && s.done == done && s.result == result && s.actual_commit_ts == actual_commit_ts }),
        decreases mutations.len() - i,
    {
        let m = mutations[i];
        let ghost before = txn.modifies@;
        let ghost prior = prewrite_prefix(store.view(),initial,props,mutations@,observations@);
        let leaf = prewrite::prewrite(txn,store,props,m);
        let ghost observation = PrewriteObservation { before, after: txn.modifies@, result: leaf };
        proof {
            append_prewrite_observation(store.view(),initial,props,mutations@,observations@,observation);
        }
        observations = Ghost(observations@.push(observation));
        match leaf {
            Ok((_,value)) => {
                if value != OldValue::Unspecified {
                    old_values.insert((m.key,props.start_ts),(value,m.kind));
                }
            },
            Err(e) => {
                let lookup = match e {
                    Error::KeyIsLocked { .. } => true,
                    Error::WriteConflict { start_ts, conflict_commit_ts, .. } => conflict_commit_ts > start_ts,
                    _ => false,
                };
                if lookup {
                    match reader::get_txn_commit_record(store,m.key,props.start_ts) {
                        TxnCommitRecord::SingleRecord { commit_ts, write } if write.kind != Kind::Rollback => {
                            txn.clear();
                            locks.clear();
                            actual_commit_ts = Some(commit_ts);
                            done = true;
                        },
                        _ => {},
                    }
                }
                if !done {
                    match e {
                        Error::KeyIsLocked { .. } => locks.push(e),
                        Error::AssertionFailed { .. } => {
                            if assertion.is_none() { assertion = Some(e); }
                        },
                        _ => { result = Err(e); done = true; },
                    }
                }
            },
        }
        proof {
            assert(prewrite_prefix(store.view(),initial,props,mutations@,observations@)
                == prewrite_step(store.view(),props,m.key,prior,observation));
            let next = prewrite_step(store.view(),props,m.key,prior,observation);
            assert(next.mods == txn.modifies@);
            assert(next.locks == locks@);
            assert(next.assertion == assertion);
            assert(next.done == done);
            assert(next.result == result);
            assert(next.actual_commit_ts == actual_commit_ts);
        }
        i = i + 1;
    }
    assert(done || observations@.len() == mutations@.len());
    if !done { if let Some(e) = assertion { result = Err(e); } }
    let publish = result.is_ok() && locks.len() == 0;
    PrewriteOutput { publish, result, lock_errors: locks, min_commit_ts: 0,
        actual_commit_ts, observations, old_values }
}

/// Commit and rollback share a source loop, not a model-enabled predicate.
pub open spec fn key_plan(p: Physical, mods: Seq<Modify>, start: u64, key: u64,
    commit_ts: u64) -> (Seq<Modify>,Result<Option<ReleasedLock>,Error>) {
    if commit_ts == 0 { decision::cleanup_plan(p,mods,key,start,0,false) }
    else { decision::commit_plan(p,mods,start,key,commit_ts) }
}

pub struct BatchState {
    pub mods: Seq<Modify>,
    pub result: Result<(),Error>,
    pub released: Seq<ReleasedLock>,
}

pub open spec fn batch_prefix(p: Physical, initial: Seq<Modify>, start: u64,
    keys: Seq<u64>, commit_ts: u64) -> BatchState
    decreases keys.len(),
{
    if keys.len() == 0 {
        BatchState { mods: initial, result: Ok(()), released: Seq::empty() }
    } else {
        let prior = batch_prefix(p,initial,start,keys.drop_last(),commit_ts);
        if prior.result.is_err() { prior }
        else {
            let step = key_plan(p,prior.mods,start,keys.last(),commit_ts);
            BatchState { mods: step.0,
                result: match step.1 { Ok(_) => Ok(()), Err(e) => Err(e) },
                released: match step.1 { Ok(Some(r)) => prior.released.push(r), _ => prior.released } }
        }
    }
}

pub open spec fn batch_domain(p: Physical, initial: Seq<Modify>, start: u64,
    keys: Seq<u64>, commit_ts: u64) -> bool {
    commit_ts != 0 || forall|i: int| #![trigger keys[i]] 0 <= i < keys.len() ==> {
        let prior = batch_prefix(p,initial,start,keys.subrange(0,i),commit_ts);
        prior.result.is_ok() ==> decision::cleanup_domain(p,prior.mods,keys[i],start)
    }
}

pub struct BatchOutput {
    pub publish: bool,
    pub result: Result<(),Error>,
    pub released: Vec<ReleasedLock>,
    pub processed: usize,
    /// Cache echo, not evidence of the actual timestamp stored on every key.
    pub known_status: Option<(u64,u64)>,
    pub wire_status: Option<TxnStatus>,
}

pub open spec fn batch_result(p: Physical, initial: Seq<Modify>, after: Seq<Modify>,
    start: u64, keys: Seq<u64>, commit_ts: u64, out: BatchOutput) -> bool {
    &&& out.processed <= keys.len()
    &&& out.result.is_ok() ==> out.processed == keys.len()
    &&& out.result.is_err() ==> out.processed > 0
    &&& ({ let s = batch_prefix(p,initial,start,keys.subrange(0,out.processed as int),commit_ts);
        s.mods == after && s.result == out.result && s.released == out.released@ })
    &&& out.publish == out.result.is_ok()
    &&& out.known_status == if out.publish && commit_ts != 0 { Some((start,commit_ts)) } else { None }
}

/// ResolveLockLite intentionally does NOT validate commit_ts > start_ts.
pub fn command_resolve_lite(txn: &mut MvccTxn, store: &Store, keys: &Vec<u64>,
    commit_ts: u64) -> (out: BatchOutput)
    requires old(txn).start_ts > 0, old(txn).trace@ == old(txn).modifies@,
        reader::records_ok(store.view()),
        batch_domain(store.view(),old(txn).modifies@,old(txn).start_ts,keys@,commit_ts),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        final(txn).trace@ == final(txn).modifies@,
        batch_result(store.view(),old(txn).modifies@,final(txn).modifies@,old(txn).start_ts,keys@,commit_ts,out),
        out.wire_status.is_none(),
{
    hide(reader::records_ok);
    hide(decision::commit_plan);
    hide(decision::cleanup_plan);
    hide(decision::cleanup_domain);
    let ghost initial = txn.modifies@;
    let start = txn.start_ts;
    let mut released = Vec::new();
    let mut result = Ok(());
    let mut i = 0usize;
    while i < keys.len() && result.is_ok()
        invariant i <= keys.len(), txn.start_ts == start, start == old(txn).start_ts,
            initial == old(txn).modifies@, start > 0,
            reader::records_ok(store.view()),
            batch_domain(store.view(),initial,start,keys@,commit_ts),
            txn.concurrency_manager == old(txn).concurrency_manager,
            txn.trace@ == txn.modifies@,
            result.is_err() ==> i > 0,
            ({ let s = batch_prefix(store.view(),initial,start,keys@.subrange(0,i as int),commit_ts);
                s.mods == txn.modifies@ && s.result == result && s.released == released@ }),
        decreases keys.len() - i,
    {
        let key = keys[i];
        proof {
            if commit_ts == 0 {
                assert(decision::cleanup_domain(store.view(),txn.modifies@,key,start));
            }
        }
        let step = if commit_ts == 0 { decision::cleanup(txn,store,key,0,false) }
            else { decision::commit(txn,store,key,commit_ts) };
        match step {
            Ok(Some(r)) => released.push(r),
            Ok(None) => {},
            Err(e) => result = Err(e),
        }
        proof {
            assert(keys@.subrange(0,i as int + 1).drop_last() =~= keys@.subrange(0,i as int));
            assert(keys@.subrange(0,i as int + 1).last() == key);
        }
        i = i + 1;
    }
    let publish = result.is_ok();
    let known_status = if publish && commit_ts != 0 { Some((start,commit_ts)) } else { None };
    BatchOutput { publish, result, released, processed: i, known_status, wire_status: None }
}

pub fn command_batch_rollback(txn: &mut MvccTxn, store: &Store, keys: &Vec<u64>) -> (out: BatchOutput)
    requires old(txn).start_ts > 0, old(txn).trace@ == old(txn).modifies@,
        reader::records_ok(store.view()),
        batch_domain(store.view(),old(txn).modifies@,old(txn).start_ts,keys@,0),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        final(txn).trace@ == final(txn).modifies@,
        batch_result(store.view(),old(txn).modifies@,final(txn).modifies@,old(txn).start_ts,keys@,0,out),
        out.wire_status.is_none(),
{
    command_resolve_lite(txn,store,keys,0)
}

pub fn command_commit(txn: &mut MvccTxn, store: &Store, keys: &Vec<u64>,
    commit_ts: u64) -> (out: BatchOutput)
    requires old(txn).start_ts > 0, old(txn).trace@ == old(txn).modifies@,
        reader::records_ok(store.view()),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        final(txn).trace@ == final(txn).modifies@,
        commit_ts > old(txn).start_ts ==> batch_result(store.view(),old(txn).modifies@,
            final(txn).modifies@,old(txn).start_ts,keys@,commit_ts,out),
        commit_ts <= old(txn).start_ts ==> final(txn).modifies@ == old(txn).modifies@
            && out.result == Err(Error::InvalidTxnTso { start_ts: old(txn).start_ts, commit_ts })
            && !out.publish && out.processed == 0 && out.released@.len() == 0 && out.known_status.is_none(),
        out.wire_status == if out.publish { Some(TxnStatus::Committed { commit_ts }) } else { None },
{
    if commit_ts <= txn.start_ts {
        return BatchOutput { publish: false,
            result: Err(Error::InvalidTxnTso { start_ts: txn.start_ts, commit_ts }),
            released: Vec::new(), processed: 0, known_status: None, wire_status: None };
    }
    let mut out = command_resolve_lite(txn,store,keys,commit_ts);
    if out.publish { out.wire_status = Some(TxnStatus::Committed { commit_ts }); }
    out
}

pub struct SingleOutput {
    pub publish: bool,
    pub result: Result<Option<ReleasedLock>,Error>,
    pub cm_update: Result<(),Error>,
}

pub fn command_cleanup(txn: &mut MvccTxn, store: &Store, key: u64,
    current: u64) -> (out: SingleOutput)
    requires old(txn).start_ts > 0, old(txn).trace@ == old(txn).modifies@,
        reader::records_ok(store.view()),
        decision::cleanup_domain(store.view(),old(txn).modifies@,key,old(txn).start_ts),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        final(txn).trace@ == final(txn).modifies@,
        out.publish == out.result.is_ok(),
        match out.cm_update {
            Ok(()) => (final(txn).modifies@,out.result) == decision::cleanup_plan(store.view(),
                old(txn).modifies@,key,old(txn).start_ts,current,true),
            Err(e) => final(txn).modifies@ == old(txn).modifies@ && out.result == Err(e),
        },
{
    let cm_update = txn.concurrency_manager.update_max_ts(txn.start_ts);
    let result = match cm_update {
        Ok(()) => decision::cleanup(txn,store,key,current,true),
        Err(e) => Err(e),
    };
    SingleOutput { publish: result.is_ok(), result, cm_update }
}

pub open spec fn status_max_ts(start: u64, current: u64, caller: u64) -> u64 {
    let a = if current != u64::MAX && current > start { current } else { start };
    if caller != u64::MAX && caller > a { caller } else { a }
}

pub struct StatusOutput {
    pub publish: bool,
    pub result: Result<(TxnStatus,Option<ReleasedLock>),Error>,
    pub known_status: Option<(u64,u64)>,
    pub cm_update: Result<(),Error>,
    pub cm_update_ts: u64,
}

pub fn command_check_txn_status(txn: &mut MvccTxn, store: &Store, key: u64,
    current: u64, caller: u64, verify: bool, rollback: bool) -> (out: StatusOutput)
    requires old(txn).start_ts > 0, old(txn).trace@ == old(txn).modifies@,
        reader::records_ok(store.view()), decision::status_domain(store.view(),key,old(txn).start_ts),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        final(txn).trace@ == final(txn).modifies@,
        out.publish == out.result.is_ok(),
        out.cm_update_ts == status_max_ts(old(txn).start_ts,current,caller),
        match out.cm_update {
            Ok(()) => (final(txn).modifies@,out.result) == decision::status_plan(store.view(),
                old(txn).modifies@,key,old(txn).start_ts,current,caller,verify,rollback),
            Err(e) => final(txn).modifies@ == old(txn).modifies@ && out.result == Err(e),
        },
        out.known_status == match out.result {
            Ok((TxnStatus::Committed { commit_ts },_)) => Some((old(txn).start_ts,commit_ts)),
            _ => None,
        },
{
    let mut max_ts = txn.start_ts;
    if current != u64::MAX && current > max_ts { max_ts = current; }
    if caller != u64::MAX && caller > max_ts { max_ts = caller; }
    let cm_update = txn.concurrency_manager.update_max_ts(max_ts);
    let result = match cm_update {
        Ok(()) => decision::check_txn_status(txn,store,key,current,caller,verify,rollback),
        Err(e) => Err(e),
    };
    let known_status = match result {
        Ok((TxnStatus::Committed { commit_ts },_)) => Some((txn.start_ts,commit_ts)),
        _ => None,
    };
    StatusOutput { publish: result.is_ok(), result, known_status, cm_update, cm_update_ts: max_ts }
}

/// The externally decoded status map is borrowed, not copied. An item carries
/// its decoder-established map slot, making each lookup constant time.
#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct ResolveItem {
    pub key: u64,
    pub lock: Lock,
    pub status_index: usize,
}

pub open spec fn resolve_inputs(items: Seq<ResolveItem>, status: Seq<(u64,u64)>) -> bool {
    &&& forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==> items[i].lock.start_ts > 0
        && items[i].status_index < status.len()
        && status[items[i].status_index as int].0 == items[i].lock.start_ts
    &&& forall|i: int, j: int| #![trigger status[i], status[j]]
        0 <= i < j < status.len() ==> status[i].0 != status[j].0
}

proof fn resolve_inputs_prefix(items: Seq<ResolveItem>, status: Seq<(u64,u64)>, n: int)
    requires resolve_inputs(items,status), 0 <= n <= items.len(),
    ensures resolve_inputs(items.subrange(0,n),status),
{
    assert forall|i: int| #![trigger items.subrange(0,n)[i]] 0 <= i < n implies
        items.subrange(0,n)[i].lock.start_ts > 0
            && items.subrange(0,n)[i].status_index < status.len()
            && status[items.subrange(0,n)[i].status_index as int].0
                == items.subrange(0,n)[i].lock.start_ts by {
        assert(items.subrange(0,n)[i] == items[i]);
    }
}

pub open spec fn pair_less(a: (u64,u64), b: (u64,u64)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
}

/// Canonical source sort/dedup result, built incrementally without a second
/// allocation. These entries are cache hints, not authentic per-key statuses.
pub open spec fn known_insert(s: Seq<(u64,u64)>, pair: (u64,u64)) -> Seq<(u64,u64)>
    decreases s.len(),
{
    if s.len() == 0 { seq![pair] }
    else if pair_less(s.last(),pair) { s.push(pair) }
    else if s.last() == pair { s }
    else { known_insert(s.drop_last(),pair).push(s.last()) }
}

fn insert_known(s: &mut Vec<(u64,u64)>, pair: (u64,u64))
    ensures final(s)@ == known_insert(old(s)@,pair),
    decreases old(s).len(),
{
    if s.len() == 0 {
        s.push(pair);
        return;
    }
    let last = s[s.len()-1];
    if last.0 < pair.0 || (last.0 == pair.0 && last.1 < pair.1) {
        s.push(pair);
    } else if last != pair {
        let removed = s.pop();
        insert_known(s,pair);
        s.push(last);
    }
}

pub struct ResolveState {
    pub mods: Seq<Modify>,
    pub start: u64,
    pub result: Result<(),Error>,
    pub released: Seq<ReleasedLock>,
    pub known: Seq<(u64,u64)>,
}

pub open spec fn resolve_prefix(p: Physical, initial: Seq<Modify>, initial_start: u64,
    items: Seq<ResolveItem>, status: Seq<(u64,u64)>) -> ResolveState
    recommends resolve_inputs(items,status),
    decreases items.len(),
{
    if items.len() == 0 {
        ResolveState { mods: initial, start: initial_start, result: Ok(()),
            released: Seq::empty(), known: Seq::empty() }
    } else {
        let prior = resolve_prefix(p,initial,initial_start,items.drop_last(),status);
        if prior.result.is_err() { prior }
        else {
            let item = items.last();
            let start = item.lock.start_ts;
            let c = status[item.status_index as int].1;
            if c != 0 && c <= start {
                ResolveState { start, result: Err(Error::InvalidTxnTso { start_ts: start, commit_ts: c }), ..prior }
            } else {
                let step = key_plan(p,prior.mods,start,item.key,c);
                ResolveState { mods: step.0, start,
                    result: match step.1 { Ok(_) => Ok(()), Err(e) => Err(e) },
                    released: match step.1 { Ok(Some(r)) => prior.released.push(r), _ => prior.released },
                    known: if c != 0 && step.1.is_ok() { known_insert(prior.known,(start,c)) }
                        else { prior.known } }
            }
        }
    }
}

pub open spec fn resolve_domain(p: Physical, initial: Seq<Modify>, initial_start: u64,
    items: Seq<ResolveItem>, status: Seq<(u64,u64)>) -> bool {
    resolve_inputs(items,status) && forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==> {
        let prior = resolve_prefix(p,initial,initial_start,items.subrange(0,i),status);
        prior.result.is_ok() && status[items[i].status_index as int].1 == 0
            ==> decision::cleanup_domain(p,prior.mods,items[i].key,items[i].lock.start_ts)
    }
}

/// Codec-owned boundary of the first source write_size() >= limit observation.
/// `sizes[i]` is the externally measured encoded buffer size after item i; it
/// is NOT the count of scalar edits. Its connection to raw bytes belongs to
/// the codec contract, not this decoded command proof.
pub open spec fn byte_cut_fact(rows: nat, cut_after: usize, cut: bool,
    sizes: Seq<nat>, limit: nat) -> bool {
    &&& limit == 32 * 1024
    &&& sizes.len() == rows
    &&& cut_after <= rows
    &&& cut ==> 0 < cut_after && sizes[cut_after as int - 1] >= limit
    &&& !cut ==> cut_after == rows
    &&& forall|i: int| 0 <= i < cut_after && (!cut || i < cut_after - 1)
        ==> sizes[i] < limit
}

pub struct ResolveOutput {
    pub publish: bool,
    pub result: Result<(),Error>,
    pub released: Vec<ReleasedLock>,
    pub known_status: Vec<(u64,u64)>,
    pub processed: usize,
    /// Borrowed input status is unchanged; continuation reuses that whole map.
    pub continuation: Option<u64>,
}

/// Full ResolveLock's decoded read-phase slice and source byte-limit boundary.
/// Ordinary scan slices have one lock/key; the runtime nevertheless calls the
/// same pending-lock-aware helpers as the generic lite/batch wrappers.
pub fn command_resolve(txn: &mut MvccTxn, store: &Store, items: &Vec<ResolveItem>,
    status: &Vec<(u64,u64)>, scan_end: Option<u64>, cut_after: usize, cut: bool,
    Ghost(sizes): Ghost<Seq<nat>>, Ghost(limit): Ghost<nat>) -> (out: ResolveOutput)
    requires old(txn).trace@ == old(txn).modifies@, reader::records_ok(store.view()),
        resolve_domain(store.view(),old(txn).modifies@,old(txn).start_ts,items@,status@),
        byte_cut_fact(items@.len(),cut_after,cut,sizes,limit),
    ensures final(txn).concurrency_manager == old(txn).concurrency_manager,
        final(txn).trace@ == final(txn).modifies@,
        out.processed <= cut_after,
        out.result.is_ok() ==> out.processed == cut_after,
        out.result.is_err() ==> out.processed > 0,
        out.publish == out.result.is_ok(),
        ({ let s = resolve_prefix(store.view(),old(txn).modifies@,old(txn).start_ts,
                items@.subrange(0,out.processed as int),status@);
            &&& final(txn).start_ts == s.start
            &&& final(txn).modifies@ == s.mods
            &&& out.result == s.result
            &&& out.released@ == s.released
            &&& out.known_status@ == if out.publish { s.known } else { Seq::empty() }
        }),
        out.continuation == if !out.publish { None }
            else if cut { Some(items@[cut_after as int - 1].key) } else { scan_end },
{
    hide(reader::records_ok);
    hide(decision::commit_plan);
    hide(decision::cleanup_plan);
    hide(decision::cleanup_domain);
    hide(known_insert);
    let ghost initial = txn.modifies@;
    let ghost initial_start = txn.start_ts;
    let mut released = Vec::new();
    let mut known = Vec::new();
    let mut result = Ok(());
    let mut i = 0usize;
    proof { resolve_inputs_prefix(items@,status@,0); }
    while i < cut_after && result.is_ok()
        invariant i <= cut_after, cut_after <= items.len(),
            initial == old(txn).modifies@, initial_start == old(txn).start_ts,
            reader::records_ok(store.view()),
            resolve_domain(store.view(),initial,initial_start,items@,status@),
            resolve_inputs(items@,status@),
            resolve_inputs(items@.subrange(0,i as int),status@),
            byte_cut_fact(items@.len(),cut_after,cut,sizes,limit),
            txn.concurrency_manager == old(txn).concurrency_manager,
            txn.trace@ == txn.modifies@,
            result.is_err() ==> i > 0,
            ({ let s = resolve_prefix(store.view(),initial,initial_start,items@.subrange(0,i as int),status@);
                s.mods == txn.modifies@ && s.start == txn.start_ts && s.result == result
                    && s.released == released@ && s.known == known@ }),
        decreases cut_after - i,
    {
        let item = items[i];
        assert(item.lock.start_ts > 0);
        assert(item.status_index < status.len());
        txn.start_ts = item.lock.start_ts;
        let c = status[item.status_index].1;
        if c != 0 && c <= txn.start_ts {
            result = Err(Error::InvalidTxnTso { start_ts: txn.start_ts, commit_ts: c });
        } else {
            proof {
                if c == 0 {
                    assert(decision::cleanup_domain(store.view(),txn.modifies@,
                        item.key,item.lock.start_ts));
                }
            }
            let step = if c == 0 { decision::cleanup(txn,store,item.key,0,false) }
                else { decision::commit(txn,store,item.key,c) };
            match step {
                Err(e) => result = Err(e),
                Ok(r) => {
                    if c != 0 { insert_known(&mut known,(txn.start_ts,c)); }
                    if let Some(lock) = r { released.push(lock); }
                },
            }
        }
        proof {
            assert(items@.subrange(0,i as int + 1).drop_last() =~= items@.subrange(0,i as int));
            assert(items@.subrange(0,i as int + 1).last() == item);
            resolve_inputs_prefix(items@,status@,i as int + 1);
        }
        i = i + 1;
    }
    let publish = result.is_ok();
    let continuation = if !publish { None }
        else if cut { Some(items[cut_after-1].key) } else { scan_end };
    if !publish { known.clear(); }
    ResolveOutput { publish, result, released, known_status: known, processed: i, continuation }
}

} // verus!

//! Command-loop coupling. Model paths are derived from captured source results;
//! they are never supplied as command preconditions. All CF staging stays local
//! until the command's actual publication decision.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::storage::{self, Physical, Modify};
use super::types::*;
use super::{commands, prewrite, coupling, read_coupling, prepare_image, framing};
use super::representation::{self, Values, corresponds};
use super::ghost_log::{self as log, Request, RequestKind, Reply, Outcome};
use super::certificate::{self, Closed};

verus! {

pub struct Path {
    pub states: Seq<m::State>,
    pub actions: Seq<m::Action>,
    pub reads: Seq<m::Read>,
    pub evidence: Seq<(int,Outcome)>,
}

pub open spec fn keys(mutations: Seq<Mutation>) -> Set<u64> {
    mutations.map(|i: int, mutation: Mutation| mutation.key).to_set()
}

pub open spec fn unique_mutations(mutations: Seq<Mutation>) -> bool {
    forall|i: int, j: int| 0 <= i < j < mutations.len() ==> mutations[i].key != mutations[j].key
}

pub open spec fn touches_only(mods: Seq<Modify>, allowed: Set<u64>) -> bool {
    forall|i: int| 0 <= i < mods.len() ==> allowed.contains(framing::modification_key(mods[i]))
}

pub open spec fn prepare_frame(before: m::State, after: m::State) -> bool {
    after == m::State { locks: after.locks, reads: after.reads, ..before }
}

pub proof fn project_concat(c: m::Config, s: m::State, a: Seq<Modify>, b: Seq<Modify>)
    ensures log::project_modifies(c,s,a+b) == log::project_modifies(c,log::project_modifies(c,s,a),b),
    decreases b.len(),
{
    if b.len() > 0 {
        assert((a+b).drop_last() =~= a+b.drop_last());
        project_concat(c,s,a,b.drop_last());
    }
}

proof fn modify_reads(c: m::Config, s: m::State, modification: Modify, reads: Seq<m::Read>)
    ensures log::project_modify(c,certificate::add_reads(s,reads),modification)
        == certificate::add_reads(log::project_modify(c,s,modification),reads),
    decreases reads.len(),
{
    if reads.len() > 0 {
        modify_reads(c,s,modification,reads.drop_last());
        let prior = certificate::add_reads(s,reads.drop_last());
        let projected = log::project_modify(c,prior,modification);
        assert(log::project_modify(c,m::State {
            reads: prior.reads.insert(reads.last()), ..prior },modification)
            == (m::State { reads: projected.reads.insert(reads.last()), ..projected }));
    }
}

pub proof fn project_reads(c: m::Config, s: m::State, mods: Seq<Modify>, reads: Seq<m::Read>)
    ensures log::project_modifies(c,certificate::add_reads(s,reads),mods)
        == certificate::add_reads(log::project_modifies(c,s,mods),reads),
    decreases mods.len(), reads.len(),
{
    hide(log::project_modify);
    hide(certificate::add_reads);
    if mods.len() > 0 {
        project_reads(c,s,mods.drop_last(),reads);
        modify_reads(c,log::project_modifies(c,s,mods.drop_last()),mods.last(),reads);
    } else {
        reveal(certificate::add_reads);
    }
}

pub proof fn extend_path(c: m::Config, p: Path, action: m::Action) -> (out: Path)
    requires log::path(c,p.states,p.actions), m::enabled(c,p.states.last(),action),
    ensures log::path(c,out.states,out.actions), out.states[0] == p.states[0],
        out.states.last() == m::apply(c,p.states.last(),action),
        out.states == p.states.push(m::apply(c,p.states.last(),action)),
        out.actions == p.actions.push(action), out.reads == p.reads, out.evidence == p.evidence,
{
    let states = p.states.push(m::apply(c,p.states.last(),action));
    let actions = p.actions.push(action);
    assert forall|i: int| 0 <= i < actions.len() implies
        m::step(c,states[i],states[i+1],actions[i]) by {
        if i == p.actions.len() { assert(i + 1 == p.states.len()); }
    }
    Path { states, actions, ..p }
}

pub proof fn observation_prefix(p: Physical, props: TransactionProperties,
    mutations: Seq<Mutation>, observations: Seq<commands::PrewriteObservation>)
    requires observations.len() > 0,
        commands::prewrite_observations(p,Seq::empty(),props,mutations,observations),
    ensures commands::prewrite_observations(p,Seq::empty(),props,mutations,observations.drop_last()),
{
    hide(prewrite::success_effect);
    hide(commands::prewrite_prefix);
    hide(commands::prewrite_step);
    hide(super::reader::txn_record);
    assert forall|i: int| #![trigger observations.drop_last()[i]] 0 <= i < observations.drop_last().len() implies {
        let prior = commands::prewrite_prefix(p,Seq::empty(),props,mutations,
            observations.drop_last().subrange(0,i));
        let o = observations.drop_last()[i];
        &&& !prior.done && o.before == prior.mods
        &&& match o.result {
            Err(_) => o.after == o.before,
            Ok((minimum,value)) => minimum == 0
                && prewrite::success_effect(p,o.before,o.after,props,mutations[i],value),
        }
    } by {
        assert(observations.drop_last().subrange(0,i) =~= observations.subrange(0,i));
    }
}

// This is a fact about the source accumulator, not a model success premise.
proof fn successful_step(p: Physical, props: TransactionProperties, key: u64,
    prior: commands::PrewriteState, observation: commands::PrewriteObservation)
    requires !commands::prewrite_step(p,props,key,prior,observation).done,
        commands::prewrite_step(p,props,key,prior,observation).locks.len() == 0,
        commands::prewrite_step(p,props,key,prior,observation).assertion.is_none(),
    ensures !prior.done, prior.locks.len() == 0, prior.assertion.is_none(),
        observation.result.is_ok(),
{
    hide(commands::committed_record);
    match observation.result {
        Ok(_) => {},
        Err(e) => {
            if commands::retry_lookup(e)
                && commands::committed_record(p,key,props.start_ts).is_some() {
                assert(commands::prewrite_step(p,props,key,prior,observation).done);
            } else {
                match e {
                    Error::KeyIsLocked { .. } => {
                        assert(commands::prewrite_step(p,props,key,prior,observation).locks.len() > 0);
                    },
                    Error::AssertionFailed { .. } => {
                        assert(commands::prewrite_step(p,props,key,prior,observation).assertion.is_some());
                    },
                    _ => {
                        assert(commands::prewrite_step(p,props,key,prior,observation).done);
                    },
                }
            }
        },
    }
}

pub proof fn successful_observations(p: Physical, props: TransactionProperties,
    mutations: Seq<Mutation>, observations: Seq<commands::PrewriteObservation>)
    requires commands::prewrite_observations(p,Seq::empty(),props,mutations,observations),
        !commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations).done,
        commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations).locks.len() == 0,
        commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations).assertion.is_none(),
    ensures forall|i: int| 0 <= i < observations.len() ==> observations[i].result.is_ok(),
    decreases observations.len(),
{
    hide(commands::prewrite_observations);
    hide(commands::prewrite_step);
    if observations.len() > 0 {
        observation_prefix(p,props,mutations,observations);
        last_observation(p,props,mutations,observations);
        let prefix = observations.drop_last();
        let prior = commands::prewrite_prefix(p,Seq::empty(),props,mutations,prefix);
        successful_step(p,props,mutations[observations.len()-1].key,prior,observations.last());
        successful_observations(p,props,mutations,prefix);
        assert forall|i: int| #![trigger observations[i]] 0 <= i < observations.len()
            implies observations[i].result.is_ok() by {
            if i < prefix.len() { assert(observations[i] == prefix[i]); }
            else { assert(observations[i] == observations.last()); }
        }
    }
}

pub proof fn strip_prepare(p: Physical, props: TransactionProperties, mutation: Mutation,
    before: Seq<Modify>, after: Seq<Modify>, result: Result<(u64,OldValue),Error>)
    -> (delta: Seq<Modify>)
    requires match result {
        Err(_) => after == before,
        Ok((minimum,value)) => minimum == 0
            && prewrite::success_effect(p,before,after,props,mutation,value),
    },
    ensures after == before+delta, touches_only(delta,Set::empty().insert(mutation.key)),
        match result {
            Err(_) => delta.len() == 0,
            Ok((minimum,value)) => minimum == 0
                && prewrite::success_effect(p,Seq::empty(),delta,props,mutation,value),
        },
{
    hide(prewrite::versions_conflict_free);
    hide(prewrite::observed_constraint);
    hide(prewrite::success_observation);
    hide(prewrite::preparation_change);
    if result.is_err() || p.locks.contains_key(mutation.key) { Seq::empty() }
    else { prewrite::fresh_mods(props,mutation,prewrite::preparation_change(p,props,mutation.key)) }
}

proof fn last_observation(p: Physical, props: TransactionProperties,
    mutations: Seq<Mutation>, observations: Seq<commands::PrewriteObservation>)
    requires observations.len() > 0,
        commands::prewrite_observations(p,Seq::empty(),props,mutations,observations),
    ensures observations.len() <= mutations.len(),
        !commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations.drop_last()).done,
        observations.last().before
            == commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations.drop_last()).mods,
        match observations.last().result {
            Err(_) => observations.last().after == observations.last().before,
            Ok((minimum,value)) => minimum == 0 && prewrite::success_effect(p,
                observations.last().before,observations.last().after,props,
                mutations[observations.len()-1],value),
        },
        observations.last().result.is_ok() ==>
            commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations).mods
                == observations.last().after,
{
    hide(prewrite::success_effect);
    hide(commands::committed_record);
    let i = observations.len() as int - 1;
    assert(observations[i] == observations.last());
    assert(observations.subrange(0,i) =~= observations.drop_last());
}

proof fn mutation_membership(mutations: Seq<Mutation>, key: u64)
    ensures keys(mutations).contains(key) <==>
        exists|i: int| 0 <= i < mutations.len() && mutations[i].key == key,
{
    let mapped = mutations.map(|i: int, mutation: Mutation| mutation.key);
    if keys(mutations).contains(key) {
        assert(mapped.contains(key));
        let i = choose|i: int| 0 <= i < mapped.len() && mapped[i] == key;
        assert(mutations[i].key == key);
    }
    if exists|i: int| 0 <= i < mutations.len() && mutations[i].key == key {
        let i = choose|i: int| 0 <= i < mutations.len() && mutations[i].key == key;
        assert(mapped[i] == key);
        assert(mapped.contains(key));
    }
}

proof fn prepare_untouched(mutations: Seq<Mutation>, n: int, mods: Seq<Modify>)
    requires unique_mutations(mutations), 0 <= n < mutations.len(),
        touches_only(mods,keys(mutations.subrange(0,n))),
    ensures framing::untouched(mods,mutations[n].key),
{
    assert forall|i: int| #![trigger mods[i]] 0 <= i < mods.len()
        implies framing::modification_key(mods[i]) != mutations[n].key by {
        if 0 <= i < mods.len() {
            let key = framing::modification_key(mods[i]);
            mutation_membership(mutations.subrange(0,n),key);
            let j = choose|j: int| 0 <= j < n && mutations.subrange(0,n)[j].key == key;
            assert(mutations[j].key != mutations[n].key);
        }
    }
}

proof fn prepare_footprint(mutations: Seq<Mutation>, n: int, before: Seq<Modify>, delta: Seq<Modify>)
    requires 0 <= n < mutations.len(), touches_only(before,keys(mutations.subrange(0,n))),
        touches_only(delta,Set::empty().insert(mutations[n].key)),
    ensures touches_only(before+delta,keys(mutations.subrange(0,n+1))),
{
    assert forall|i: int| 0 <= i < (before+delta).len() implies
        keys(mutations.subrange(0,n+1)).contains(
            #[trigger] framing::modification_key((before+delta)[i])) by {
        let key = framing::modification_key((before+delta)[i]);
        if i < before.len() {
            assert((before+delta)[i] == before[i]);
            mutation_membership(mutations.subrange(0,n),key);
            let j = choose|j: int| 0 <= j < n && mutations.subrange(0,n)[j].key == key;
            assert(mutations.subrange(0,n+1)[j].key == key);
        } else {
            assert((before+delta)[i] == delta[i-before.len()]);
            assert(mutations.subrange(0,n+1)[n].key == key);
        }
        mutation_membership(mutations.subrange(0,n+1),key);
    }
}

proof fn prepare_request_frame(c: m::Config, s: m::State, current: m::State,
    p: Physical, physical: Physical, values: Values, props: TransactionProperties, mutation: Mutation)
    requires prepare_frame(s,current), framing::same_key(p,physical,mutation.key),
        coupling::prewrite_request(c,s,values,props,mutation),
        coupling::constraint_skip_justified(p,props,mutation),
    ensures coupling::prewrite_request(c,current,values,props,mutation),
        coupling::constraint_skip_justified(physical,props,mutation),
{
    assert forall|ts: u64| #![trigger physical.writes.contains_key((mutation.key,ts))]
        props.skip_constraint_check implies !physical.writes.contains_key((mutation.key,ts)) by {
        assert(p.writes.contains_key((mutation.key,ts))
            == physical.writes.contains_key((mutation.key,ts)));
    }
}

// Isolate the source leaf and its image from the batch induction. In particular,
// a CheckNotExists contributes an actual read, not a fabricated prepare action.
proof fn prepare_leaf(c: m::Config, s: m::State, p: Physical, values: Values,
    props: TransactionProperties, mutation: Mutation, delta: Seq<Modify>,
    result: Result<(u64,OldValue),Error>) -> (closed: (m::Action,Option<m::Read>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        coupling::prewrite_request(c,s,values,props,mutation),
        coupling::constraint_skip_justified(p,props,mutation), result.is_ok(),
        result->Ok_0.0 == 0,
        prewrite::success_effect(p,Seq::empty(),delta,props,mutation,result->Ok_0.1),
    ensures m::enabled(c,s,closed.0), m::inv(c,m::apply(c,s,closed.0)),
        prepare_frame(s,m::apply(c,s,closed.0)),
        corresponds(c,m::apply(c,s,closed.0),storage::edits(p,delta),values),
        m::apply(c,s,closed.0) == match closed.1 {
            None => log::project_modifies(c,s,delta),
            Some(read) => m::State {
                reads: log::project_modifies(c,s,delta).reads.insert(read),
                ..log::project_modifies(c,s,delta) },
        },
{
    hide(corresponds);
    hide(m::inv);
    hide(m::config_ok);
    hide(m::enabled);
    hide(prewrite::success_observation);
    if mutation.kind == MutationKind::CheckNotExists {
        let closed = read_coupling::check_not_exists_closes(c,s,p,values,props,mutation,delta,result);
        super::certified::observation_frame(c,s,p,values,m::apply(c,s,closed.0));
        closed
    } else {
        let action = prepare_image::prewrite_preserves(c,s,p,values,props,mutation,delta,result);
        if p.locks.contains_key(mutation.key) {
            assert(delta =~= Seq::<Modify>::empty());
        } else {
            let change = prewrite::preparation_change(p,props,mutation.key);
            assert(delta == prewrite::fresh_mods(props,mutation,change));
            coupling::project_prewrite(c,s,values,props,mutation,change);
            assert(m::apply(c,s,action)
                == m::apply(c,s,m::Action::Prewrite { txn: props.start_ts as int, key: mutation.key as int }));
        }
        (action,None)
    }
}

pub proof fn prewrite_path(c: m::Config, s: m::State, p: Physical, values: Values,
    props: TransactionProperties, mutations: Seq<Mutation>,
    observations: Seq<commands::PrewriteObservation>) -> (out: Path)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values), unique_mutations(mutations),
        commands::prewrite_observations(p,Seq::empty(),props,mutations,observations),
        forall|i: int| 0 <= i < observations.len() ==> observations[i].result.is_ok(),
        forall|i: int| 0 <= i < mutations.len() ==>
            coupling::prewrite_request(c,s,values,props,mutations[i])
                && coupling::constraint_skip_justified(p,props,mutations[i]),
    ensures log::path(c,out.states,out.actions), out.states[0] == s,
        m::inv(c,out.states.last()), out.evidence.len() == 0,
        prepare_frame(s,out.states.last()),
        ({ let mods = commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations).mods;
            &&& out.states.last() == certificate::add_reads(log::project_modifies(c,s,mods),out.reads)
            &&& corresponds(c,out.states.last(),storage::edits(p,mods),values)
            &&& touches_only(mods,keys(mutations.subrange(0,observations.len() as int))) }),
    decreases observations.len(),
{
    hide(m::config_ok);
    hide(m::inv);
    hide(corresponds);
    hide(commands::prewrite_observations);
    hide(commands::prewrite_step);
    hide(prewrite::success_effect);
    hide(coupling::prewrite_request);
    hide(coupling::constraint_skip_justified);
    hide(log::project_modify);
    hide(m::enabled);
    hide(m::apply);
    hide(commands::prewrite_prefix);
    hide(log::project_modifies);
    hide(storage::edits);
    hide(certificate::add_reads);
    if observations.len() == 0 {
        reveal_with_fuel(commands::prewrite_prefix,1);
        reveal_with_fuel(log::project_modifies,1);
        reveal_with_fuel(storage::edits,1);
        reveal_with_fuel(certificate::add_reads,1);
        Path { states: seq![s], actions: Seq::empty(), reads: Seq::empty(), evidence: Seq::empty() }
    } else {
        observation_prefix(p,props,mutations,observations);
        last_observation(p,props,mutations,observations);
        assert forall|i: int| #![trigger observations.drop_last()[i]]
            0 <= i < observations.drop_last().len()
            implies observations.drop_last()[i].result.is_ok() by {
            assert(observations.drop_last()[i] == observations[i]);
        }
        let prior = prewrite_path(c,s,p,values,props,mutations,observations.drop_last());
        let index = observations.len() as int - 1;
        let mutation = mutations[index];
        let o = observations.last();
        assert(observations.subrange(0,index) =~= observations.drop_last());
        let before = commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations.drop_last()).mods;
        let current = prior.states.last();
        let physical = storage::edits(p,before);
        prepare_untouched(mutations,index,before);
        framing::disjoint_edits(p,before,mutation.key);
        let delta = strip_prepare(p,props,mutation,o.before,o.after,o.result);
        let value = o.result->Ok_0.1;
        framing::prewrite_frame(p,physical,props,mutation,Seq::empty(),delta,value);
        prepare_request_frame(c,s,current,p,physical,values,props,mutation);
        let (action,read) = prepare_leaf(c,current,physical,values,props,mutation,delta,o.result);
        let mut next = extend_path(c,prior,action);
        if let Some(observation) = read { next.reads = prior.reads.push(observation); }
        let after = m::apply(c,current,action);
        assert(prepare_frame(current,after));
        assert(corresponds(c,after,storage::edits(physical,delta),values));
        assert(commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations).mods == before+delta) by {
            reveal_with_fuel(commands::prewrite_prefix,1);
            reveal(commands::prewrite_step);
        }
        framing::edits_concat(p,before,delta);
        project_concat(c,s,before,delta);
        project_reads(c,log::project_modifies(c,s,before),delta,prior.reads);
        if let Some(observation) = read {
            certificate::add_reads_push(log::project_modifies(c,s,before+delta),prior.reads,observation);
        }
        prepare_footprint(mutations,index,before,delta);
        next
    }
}

proof fn prewrite_outcome_step(p: Physical, props: TransactionProperties, key: u64,
    prior: commands::PrewriteState, observation: commands::PrewriteObservation)
    requires !prior.done, prior.actual_commit_ts.is_none(),
    ensures ({
        let next = commands::prewrite_step(p,props,key,prior,observation);
        &&& next.actual_commit_ts.is_some() ==> next.done && next.mods.len() == 0
        &&& next.done && next.result.is_ok() ==> next.actual_commit_ts.is_some()
    }),
{
    hide(commands::committed_record);
    match observation.result {
        Ok(_) => {},
        Err(e) => {
            if commands::retry_lookup(e)
                && commands::committed_record(p,key,props.start_ts).is_some() {
                assert(commands::prewrite_step(p,props,key,prior,observation).mods.len() == 0);
            } else {
                match e {
                    Error::KeyIsLocked { .. } | Error::AssertionFailed { .. } => {},
                    _ => {
                        assert(commands::prewrite_step(p,props,key,prior,observation).result.is_err());
                    },
                }
            }
        },
    }
}

// A retry hit is the only successful early stop, and its source buffer is
// discarded. The observation contract forbids processing another item afterward.
proof fn prewrite_outcome(p: Physical, props: TransactionProperties,
    mutations: Seq<Mutation>, observations: Seq<commands::PrewriteObservation>)
    requires commands::prewrite_observations(p,Seq::empty(),props,mutations,observations),
    ensures ({
        let state = commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations);
        &&& state.actual_commit_ts.is_some() ==> state.done && state.mods.len() == 0
        &&& state.done && state.result.is_ok() ==> state.actual_commit_ts.is_some()
    }),
    decreases observations.len(),
{
    hide(commands::prewrite_observations);
    hide(commands::prewrite_step);
    if observations.len() > 0 {
        observation_prefix(p,props,mutations,observations);
        last_observation(p,props,mutations,observations);
        prewrite_outcome(p,props,mutations,observations.drop_last());
        let prior = commands::prewrite_prefix(p,Seq::empty(),props,mutations,observations.drop_last());
        assert(prior.actual_commit_ts.is_none());
        prewrite_outcome_step(p,props,mutations[observations.len()-1].key,prior,observations.last());
    }
}

pub proof fn prewrite_certificate(c: m::Config, s: m::State, p: Physical, values: Values,
    props: TransactionProperties, mutations: Seq<Mutation>, mods: Seq<Modify>,
    out: commands::PrewriteOutput) -> (closed: Closed)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values), unique_mutations(mutations),
        commands::prewrite_observations(p,Seq::empty(),props,mutations,out.observations@),
        ({ let state = commands::prewrite_prefix(p,Seq::empty(),props,mutations,out.observations@);
            &&& state.done || out.observations@.len() == mutations.len()
            &&& mods == state.mods && out.result == commands::prewrite_reply(state)
            &&& out.lock_errors@ == state.locks && out.actual_commit_ts == state.actual_commit_ts }),
        out.publish == (out.result.is_ok() && out.lock_errors.len() == 0),
        forall|i: int| 0 <= i < mutations.len() ==>
            coupling::prewrite_request(c,s,values,props,mutations[i])
                && coupling::constraint_skip_justified(p,props,mutations[i]),
    ensures certificate::valid(c,closed), closed.before == s, closed.physical_before == p,
        closed.staged == mods, closed.applied == out.publish,
        corresponds(c,closed.after,closed.physical_after,values), m::inv(c,closed.after),
{
    hide(m::config_ok);
    hide(m::inv);
    hide(corresponds);
    hide(commands::prewrite_observations);
    hide(commands::prewrite_prefix);
    hide(coupling::prewrite_request);
    hide(coupling::constraint_skip_justified);
    hide(log::project_modify);
    prewrite_outcome(p,props,mutations,out.observations@);
    let request = Request { kind: RequestKind::Prewrite, txn: props.start_ts as int,
        keys: mutations.map(|i: int, mutation: Mutation| mutation.key as int).to_set(), timestamp: 0 };
    if !out.publish || out.actual_commit_ts.is_some() {
        if out.actual_commit_ts.is_some() { assert(mods.len() == 0); }
        let reply = if out.publish { Reply::Prepared { txn: props.start_ts as int, keys: request.keys } }
            else { Reply::Failed };
        certificate::command(c,request,s,p,mods,out.publish,Seq::empty(),Seq::empty(),Some(reply),
            seq![s,s],seq![m::Action::Stutter])
    } else {
        let state = commands::prewrite_prefix(p,Seq::empty(),props,mutations,out.observations@);
        assert(!state.done && state.assertion.is_none());
        successful_observations(p,props,mutations,out.observations@);
        let path = prewrite_path(c,s,p,values,props,mutations,out.observations@);
        certificate::command(c,request,s,p,mods,true,path.reads,path.evidence,
            Some(Reply::Prepared { txn: props.start_ts as int, keys: request.keys }),path.states,path.actions)
    }
}

} // verus!

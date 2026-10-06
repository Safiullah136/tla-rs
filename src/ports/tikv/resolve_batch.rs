//! Full ResolveLock coupling for the actual heterogeneous scanned prefix.
//! The ordinary scan has unique keys, not a primary-first order. Status-map
//! authority and codec-measured byte cuts are input contracts, not new checks.
use vstd::prelude::*;
use crate::protocol::TiKV::model as m;
use super::storage::{self, Physical, Modify};
use super::{commands, decision, decision_batch, framing, batch_coupling,
    coupling, prepare_image, abort_image, abort_coupling};
use super::representation::{Values, corresponds};
use super::ghost_log::{self as log, Request, RequestKind, Reply};
use super::certificate::{self, Closed};
use super::batch_coupling::Path;

verus! {

pub open spec fn keys(items: Seq<commands::ResolveItem>) -> Set<u64>
    decreases items.len(),
{
    if items.len() == 0 { Set::empty() }
    else { keys(items.drop_last()).insert(items.last().key) }
}

pub open spec fn unique_keys(items: Seq<commands::ResolveItem>) -> bool {
    forall|i: int, j: int| 0 <= i < j < items.len() ==> items[i].key != items[j].key
}

/// Every slot is an authentic decision, including unused slots retained for
/// continuation. A scanned lock supplies the source start timestamp, not proof
/// that the current snapshot still contains that lock.
pub open spec fn resolve_authority(c: m::Config, s: m::State,
    items: Seq<commands::ResolveItem>, status: Seq<(u64,u64)>) -> bool {
    &&& commands::resolve_inputs(items,status)
    &&& unique_keys(items)
    &&& forall|i: int| #![trigger status[i]] 0 <= i < status.len() ==> {
        let t = status[i].0 as int;
        &&& s.lower.dom().contains(t)
        &&& if status[i].1 == 0 { s.abort_auth.contains(t) }
            else { s.commit_auth.dom().contains(t) && s.commit_auth[t] == status[i].1 as int }
    }
    &&& forall|i: int| 0 <= i < items.len() ==>
        c[items[i].lock.start_ts as int].keys.contains(items[i].key as int)
}

pub proof fn keys_membership(items: Seq<commands::ResolveItem>, key: u64)
    ensures keys(items).contains(key) <==>
        exists|i: int| 0 <= i < items.len() && items[i].key == key,
    decreases items.len(),
{
    if items.len() > 0 {
        keys_membership(items.drop_last(),key);
        if items.last().key == key { assert(items[items.len()-1].key == key); }
        if exists|i: int| 0 <= i < items.len() && items[i].key == key {
            let i = choose|i: int| 0 <= i < items.len() && items[i].key == key;
            if i < items.len()-1 { assert(items.drop_last()[i].key == key); }
        }
    }
}

pub proof fn input_prefix(items: Seq<commands::ResolveItem>, status: Seq<(u64,u64)>, n: int)
    requires commands::resolve_inputs(items,status), unique_keys(items), 0 <= n <= items.len(),
    ensures commands::resolve_inputs(items.subrange(0,n),status), unique_keys(items.subrange(0,n)),
{
    assert forall|i: int| 0 <= i < items.subrange(0,n).len() implies
        items.subrange(0,n)[i].lock.start_ts > 0
            && items.subrange(0,n)[i].status_index < status.len()
            && status[items.subrange(0,n)[i].status_index as int].0
                == items.subrange(0,n)[i].lock.start_ts by {
        assert(items.subrange(0,n)[i] == items[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < items.subrange(0,n).len() implies
        items.subrange(0,n)[i].key != items.subrange(0,n)[j].key by {
        assert(items[i].key != items[j].key);
    }
}

pub proof fn authority_prefix(c: m::Config, s: m::State,
    items: Seq<commands::ResolveItem>, status: Seq<(u64,u64)>, n: int)
    requires resolve_authority(c,s,items,status), 0 <= n <= items.len(),
    ensures resolve_authority(c,s,items.subrange(0,n),status),
{
    input_prefix(items,status,n);
    assert forall|i: int| 0 <= i < n implies
        c[items.subrange(0,n)[i].lock.start_ts as int].keys.contains(
            items.subrange(0,n)[i].key as int) by {
        assert(items.subrange(0,n)[i] == items[i]);
    }
}

pub proof fn prefix_untouched(items: Seq<commands::ResolveItem>, n: int, mods: Seq<Modify>)
    requires unique_keys(items), 0 <= n < items.len(),
        batch_coupling::touches_only(mods,keys(items.subrange(0,n))),
    ensures framing::untouched(mods,items[n].key),
{
    assert forall|i: int| 0 <= i < mods.len() implies
        framing::modification_key(mods[i]) != items[n].key by {
        let key = framing::modification_key(mods[i]);
        keys_membership(items.subrange(0,n),key);
        let j = choose|j: int| 0 <= j < n && items.subrange(0,n)[j].key == key;
        assert(items[j].key != items[n].key);
    }
}

/// This footprint also covers failed and invalid-timestamp prefixes. It does
/// not assume their staged changes were applied or their model path exists.
pub proof fn prefix_effects(p: Physical, initial_start: u64,
    items: Seq<commands::ResolveItem>, status: Seq<(u64,u64)>)
    requires commands::resolve_inputs(items,status), unique_keys(items),
    ensures batch_coupling::touches_only(
        commands::resolve_prefix(p,Seq::empty(),initial_start,items,status).mods,keys(items)),
    decreases items.len(),
{
    if items.len() > 0 {
        let n = items.len() as int - 1;
        input_prefix(items,status,n);
        assert(items.subrange(0,n) =~= items.drop_last());
        prefix_effects(p,initial_start,items.drop_last(),status);
        let prior = commands::resolve_prefix(p,Seq::empty(),initial_start,items.drop_last(),status);
        let item = items.last();
        let timestamp = status[item.status_index as int].1;
        let after = commands::resolve_prefix(p,Seq::empty(),initial_start,items,status);
        if prior.result.is_ok() && (timestamp == 0 || timestamp > item.lock.start_ts) {
            prefix_untouched(items,n,prior.mods);
            if timestamp == 0 {
                framing::cleanup_frame(p,p,prior.mods,item.key,item.lock.start_ts,0,false);
            } else {
                framing::commit_frame(p,p,prior.mods,item.key,item.lock.start_ts,timestamp);
            }
            decision_batch::one_key_effects(p,item.lock.start_ts,item.key,timestamp);
            let delta = commands::key_plan(p,Seq::empty(),item.lock.start_ts,item.key,timestamp).0;
            assert(after.mods == prior.mods + delta);
            assert forall|i: int| 0 <= i < after.mods.len() implies
                keys(items).contains(framing::modification_key(after.mods[i])) by {
                if i < prior.mods.len() {
                    assert(after.mods[i] == prior.mods[i]);
                } else {
                    assert(after.mods[i] == delta[i-prior.mods.len()]);
                }
            }
        } else {
            assert(after.mods == prior.mods);
        }
    }
}

/// Prior distinct-key staging cannot replace the current key's snapshot lock.
/// Thus the leaf arithmetic/rollback domain comes from the old image even
/// before any successful prefix has been coupled to the model.
pub proof fn resolve_domain_from_image(c: m::Config, s: m::State, p: Physical,
    values: Values, initial_start: u64, items: Seq<commands::ResolveItem>,
    status: Seq<(u64,u64)>)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        resolve_authority(c,s,items,status),
    ensures commands::resolve_domain(p,Seq::empty(),initial_start,items,status),
{
    assert forall|i: int| #![trigger items[i]] 0 <= i < items.len() implies {
        let prior = commands::resolve_prefix(p,Seq::empty(),initial_start,items.subrange(0,i),status);
        prior.result.is_ok() && status[items[i].status_index as int].1 == 0
            ==> decision::cleanup_domain(p,prior.mods,items[i].key,items[i].lock.start_ts)
    } by {
        input_prefix(items,status,i);
        prefix_effects(p,initial_start,items.subrange(0,i),status);
        let prior = commands::resolve_prefix(p,Seq::empty(),initial_start,items.subrange(0,i),status);
        prefix_untouched(items,i,prior.mods);
        framing::disjoint_edits(p,prior.mods,items[i].key);
        abort_coupling::cleanup_domain(c,s,p,values,items[i].key,items[i].lock.start_ts);
        assert(storage::pending_lock(Seq::empty(),items[i].key).is_none());
        assert(decision::effective_lock(p,prior.mods,items[i].key)
            == decision::effective_lock(p,Seq::empty(),items[i].key));
    }
}

/// Raw CF projection never creates authority, and it cannot issue a new txn.
pub proof fn projection_authority_frame(c: m::Config, s: m::State, mods: Seq<Modify>)
    ensures log::project_modifies(c,s,mods).lower.dom() == s.lower.dom(),
        log::project_modifies(c,s,mods).commit_auth == s.commit_auth,
        log::project_modifies(c,s,mods).abort_auth == s.abort_auth,
    decreases mods.len(),
{
    if mods.len() > 0 { projection_authority_frame(c,s,mods.drop_last()); }
}

pub proof fn leaf_authority(c: m::Config, s: m::State,
    items: Seq<commands::ResolveItem>, status: Seq<(u64,u64)>, i: int)
    requires m::inv(c,s), resolve_authority(c,s,items,status), 0 <= i < items.len(),
    ensures ({ let item = items[i]; let timestamp = status[item.status_index as int].1;
        if timestamp == 0 { coupling::abort_authority(c,s,item.lock.start_ts as int,item.key as int) }
        else { coupling::commit_authority(c,s,item.lock.start_ts as int,item.key as int,timestamp as int) }
    }),
{
    let item = items[i];
    let t = item.lock.start_ts as int;
    let k = item.key as int;
    let slot = item.status_index as int;
    assert(status[slot].0 as int == t);
    if status[slot].1 != 0 {
        assert(s.commit_auth.dom().contains(t));
        assert(s.commits.dom().contains(t));
        if k == c[t].primary {
            assert(s.installed.contains((t,k)));
            assert(!m::owns(s,t,k));
        }
    }
}

/// Fold exactly the successful published source prefix. Every leaf uses its
/// own item.lock.start_ts, and is rerooted only across distinct-key edits.
pub proof fn resolve_path(c: m::Config, s: m::State, p: Physical, values: Values,
    initial_start: u64, items: Seq<commands::ResolveItem>, status: Seq<(u64,u64)>) -> (out: Path)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        resolve_authority(c,s,items,status),
        commands::resolve_prefix(p,Seq::empty(),initial_start,items,status).result.is_ok(),
    ensures log::path(c,out.states,out.actions), out.states[0] == s,
        out.reads.len() == 0, out.evidence.len() == 0, m::inv(c,out.states.last()),
        ({ let mods = commands::resolve_prefix(p,Seq::empty(),initial_start,items,status).mods;
            out.states.last() == log::project_modifies(c,s,mods)
                && corresponds(c,out.states.last(),storage::edits(p,mods),values) }),
    decreases items.len(),
{
    if items.len() == 0 {
        Path { states: seq![s], actions: Seq::empty(), reads: Seq::empty(), evidence: Seq::empty() }
    } else {
        let n = items.len() as int - 1;
        authority_prefix(c,s,items,status,n);
        assert(items.subrange(0,n) =~= items.drop_last());
        let prior = commands::resolve_prefix(p,Seq::empty(),initial_start,items.drop_last(),status);
        assert(prior.result.is_ok());
        let path = resolve_path(c,s,p,values,initial_start,items.drop_last(),status);
        let current = path.states.last();
        let physical = storage::edits(p,prior.mods);
        let item = items.last();
        let start = item.lock.start_ts;
        let timestamp = status[item.status_index as int].1;
        prefix_effects(p,initial_start,items.drop_last(),status);
        prefix_untouched(items,n,prior.mods);
        framing::disjoint_edits(p,prior.mods,item.key);
        projection_authority_frame(c,s,prior.mods);
        assert(resolve_authority(c,current,items,status));
        leaf_authority(c,current,items,status,n);
        let one = commands::key_plan(physical,Seq::empty(),start,item.key,timestamp);
        let action = if timestamp == 0 {
            framing::cleanup_frame(p,physical,prior.mods,item.key,start,0,false);
            abort_image::cleanup_preserves(c,current,physical,values,start,item.key,0,false,one.0,one.1)
        } else {
            assert(timestamp > start);
            framing::commit_frame(p,physical,prior.mods,item.key,start,timestamp);
            prepare_image::commit_preserves(c,current,physical,values,start,item.key,timestamp,one.0,one.1)
        };
        assert(one.1.is_ok());
        assert(commands::resolve_prefix(p,Seq::empty(),initial_start,items,status).mods == prior.mods+one.0);
        framing::edits_concat(p,prior.mods,one.0);
        batch_coupling::project_concat(c,s,prior.mods,one.0);
        batch_coupling::extend_path(c,path,action)
    }
}

/// Exact observable fields of command_resolve, including changed txn.start_ts,
/// released locks, cache echoes, and the codec-selected continuation boundary.
pub open spec fn resolve_result(p: Physical, initial_start: u64,
    items: Seq<commands::ResolveItem>, status: Seq<(u64,u64)>, scan_end: Option<u64>,
    cut_after: usize, cut: bool, final_start: u64, mods: Seq<Modify>, out: commands::ResolveOutput) -> bool {
    &&& out.processed <= cut_after
    &&& out.result.is_ok() ==> out.processed == cut_after
    &&& out.result.is_err() ==> out.processed > 0
    &&& out.publish == out.result.is_ok()
    &&& ({ let state = commands::resolve_prefix(p,Seq::empty(),initial_start,
            items.subrange(0,out.processed as int),status);
        &&& final_start == state.start
        &&& mods == state.mods
        &&& out.result == state.result
        &&& out.released@ == state.released
        &&& out.known_status@ == if out.publish { state.known } else { Seq::empty() }
    })
    &&& out.continuation == if !out.publish { None }
        else if cut { Some(items[cut_after as int - 1].key) } else { scan_end }
}

pub proof fn resolve_certificate(c: m::Config, s: m::State, p: Physical, values: Values,
    initial_start: u64, items: Seq<commands::ResolveItem>, status: Seq<(u64,u64)>,
    scan_end: Option<u64>, cut_after: usize, cut: bool, measured_sizes: Seq<nat>, limit: nat,
    final_start: u64, mods: Seq<Modify>, out: commands::ResolveOutput) -> (closed: Closed)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        resolve_authority(c,s,items,status),
        commands::byte_cut_fact(items.len(),cut_after,cut,measured_sizes,limit),
        resolve_result(p,initial_start,items,status,scan_end,cut_after,cut,final_start,mods,out),
    ensures certificate::valid(c,closed), closed.before == s, closed.physical_before == p,
        closed.staged == mods, closed.applied == out.publish,
        closed.physical_after == if out.publish { storage::edits(p,mods) } else { p },
        corresponds(c,closed.after,closed.physical_after,values), m::inv(c,closed.after),
        closed.read.len() == 0, closed.evidence.len() == 0,
        closed.reply == Some(if out.publish { Reply::Done } else { Reply::Failed }),
        !out.publish ==> closed.after == s,
{
    hide(m::inv);
    hide(corresponds);
    hide(commands::resolve_prefix);
    hide(log::project_modifies);
    hide(storage::edits);
    // The envelope start is not used as a transaction identity for any leaf.
    let request = Request { kind: RequestKind::Resolve, txn: initial_start as int,
        keys: items.map(|i: int, item: commands::ResolveItem| item.key as int).to_set(), timestamp: 0 };
    if !out.publish {
        // A later error discards ALL earlier staged CF writes and observations.
        certificate::command(c,request,s,p,mods,false,Seq::empty(),Seq::empty(),Some(Reply::Failed),
            seq![s,s],seq![m::Action::Stutter])
    } else {
        authority_prefix(c,s,items,status,out.processed as int);
        let path = resolve_path(c,s,p,values,initial_start,items.subrange(0,out.processed as int),status);
        // known_status is a request echo, never a new Evidence event.
        certificate::command(c,request,s,p,mods,true,Seq::empty(),Seq::empty(),Some(Reply::Done),
            path.states,path.actions)
    }
}

} // verus!

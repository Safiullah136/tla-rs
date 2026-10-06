//! Executable application callsites, not a specification-only transition oracle.
//! The host supplies fixed client intent, authentic resolver inputs, and engine
//! exclusion. Every certificate is derived after running the actual source loop.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::storage::{self, Store, Physical, MvccTxn, ConcurrencyManager};
use super::types::*;
use super::{commands, coupling, abort_coupling, abort_image, read_coupling, reader};
use super::{batch_coupling, decision_batch, resolve_batch, certificate};
use super::{gc, gc_coupling};
use super::representation::{Values, corresponds};
use super::ghost_log::{self as log, Request, RequestKind, Reply, Outcome};
use super::certificate::Closed;

verus! {

fn publish(store: &mut Store, txn: &MvccTxn, accepted: bool)
    ensures final(store).view() == if accepted {
        storage::edits(old(store).view(),txn.modifies@)
    } else { old(store).view() },
{
    if accepted { store.apply_atomically(&txn.modifies); }
}

pub proof fn observation_frame(c: m::Config, s: m::State, p: Physical, values: Values, n: m::State)
    requires corresponds(c,s,p,values),
        n == (m::State { reads: n.reads, commit_auth: n.commit_auth,
            abort_auth: n.abort_auth, bypass: n.bypass, ..s }),
    ensures corresponds(c,n,p,values),
{
    assert forall|t: int| m::pending(n,t) && !m::owns(n,t,c[t].primary)
        implies n.lower[t] == c[t].initial_floor by {
        assert(m::pending(s,t) && !m::owns(s,t,c[t].primary));
    }
    assert(super::representation::floor_provenance(c,n));
    assert(super::representation::lock_image(c,n,p,values));
    assert(super::representation::write_image(c,n,p,values));
}

pub fn run_prewrite(store: &mut Store, cm: ConcurrencyManager,
    props: TransactionProperties, mutations: &Vec<Mutation>,
    Ghost(range): Ghost<commands::PrewriteRangeEvidence>,
    Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>)
    -> (out: (commands::PrewriteOutput,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,old(store).view(),values),
        props.start_ts > 0, batch_coupling::unique_mutations(mutations@),
        commands::prewrite_range_fact(old(store).view(),props,mutations@,range),
        forall|i: int| 0 <= i < mutations.len() ==>
            coupling::prewrite_request(c,s,values,props,mutations@[i]),
    ensures certificate::valid(c,out.1@), out.1@.before == s,
        out.1@.physical_before == old(store).view(), out.1@.physical_after == final(store).view(),
        out.1@.applied == out.0.publish, m::inv(c,out.1@.after),
        corresponds(c,out.1@.after,final(store).view(),values),
{
    let ghost p = store.view();
    let mut txn = MvccTxn::new(props.start_ts,cm);
    let result = commands::command_prewrite(&mut txn,store,props,mutations,Ghost(range));
    let ghost closed;
    proof {
        assert forall|i: int| 0 <= i < mutations.len() implies
            coupling::constraint_skip_justified(p,props,mutations@[i]) by {
            assert(range.range_keys.contains(mutations@[i].key) || !props.skip_constraint_check);
        }
        closed = batch_coupling::prewrite_certificate(c,s,p,values,props,mutations@,txn.trace@,result);
    }
    publish(store,&txn,result.publish);
    (result,Ghost(closed))
}

pub fn run_commit(store: &mut Store, cm: ConcurrencyManager, start: u64,
    keys: &Vec<u64>, timestamp: u64,
    Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>)
    -> (out: (commands::BatchOutput,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,old(store).view(),values),
        start > 0, decision_batch::unique_keys(keys@),
        timestamp > start ==> decision_batch::batch_authority(c,s,start,keys@,timestamp),
    ensures certificate::valid(c,out.1@), out.1@.before == s,
        out.1@.physical_before == old(store).view(), out.1@.physical_after == final(store).view(),
        out.1@.applied == out.0.publish, m::inv(c,out.1@.after),
        corresponds(c,out.1@.after,final(store).view(),values),
{
    let ghost p = store.view();
    let mut txn = MvccTxn::new(start,cm);
    let result = commands::command_commit(&mut txn,store,keys,timestamp);
    let ghost closed = decision_batch::batch_certificate(c,s,p,values,start,keys@,timestamp,
        RequestKind::Commit,txn.trace@,result);
    publish(store,&txn,result.publish);
    (result,Ghost(closed))
}

pub fn run_batch_rollback(store: &mut Store, cm: ConcurrencyManager, start: u64,
    keys: &Vec<u64>, Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>)
    -> (out: (commands::BatchOutput,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,old(store).view(),values),
        start > 0, decision_batch::unique_keys(keys@),
        decision_batch::batch_authority(c,s,start,keys@,0),
    ensures certificate::valid(c,out.1@), out.1@.before == s,
        out.1@.physical_before == old(store).view(), out.1@.physical_after == final(store).view(),
        out.1@.applied == out.0.publish, m::inv(c,out.1@.after),
        corresponds(c,out.1@.after,final(store).view(),values),
{
    let ghost p = store.view();
    proof { decision_batch::batch_domain(c,s,p,values,start,keys@,0); }
    let mut txn = MvccTxn::new(start,cm);
    let result = commands::command_batch_rollback(&mut txn,store,keys);
    let ghost closed = decision_batch::batch_certificate(c,s,p,values,start,keys@,0,
        RequestKind::Rollback,txn.trace@,result);
    publish(store,&txn,result.publish);
    (result,Ghost(closed))
}

pub fn run_resolve_lite(store: &mut Store, cm: ConcurrencyManager, start: u64,
    keys: &Vec<u64>, timestamp: u64,
    Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>)
    -> (out: (commands::BatchOutput,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,old(store).view(),values),
        start > 0, decision_batch::unique_keys(keys@),
        decision_batch::batch_authority(c,s,start,keys@,timestamp),
    ensures certificate::valid(c,out.1@), out.1@.before == s,
        out.1@.physical_before == old(store).view(), out.1@.physical_after == final(store).view(),
        out.1@.applied == out.0.publish, m::inv(c,out.1@.after),
        corresponds(c,out.1@.after,final(store).view(),values),
{
    let ghost p = store.view();
    proof { decision_batch::batch_domain(c,s,p,values,start,keys@,timestamp); }
    let mut txn = MvccTxn::new(start,cm);
    let result = commands::command_resolve_lite(&mut txn,store,keys,timestamp);
    let ghost closed = decision_batch::batch_certificate(c,s,p,values,start,keys@,timestamp,
        RequestKind::Resolve,txn.trace@,result);
    publish(store,&txn,result.publish);
    (result,Ghost(closed))
}

pub fn run_cleanup(store: &mut Store, cm: ConcurrencyManager, start: u64, key: u64, current: u64,
    Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>)
    -> (out: (commands::SingleOutput,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,old(store).view(),values),
        coupling::abort_authority(c,s,start as int,key as int),
    ensures certificate::valid(c,out.1@), out.1@.before == s,
        out.1@.physical_before == old(store).view(), out.1@.physical_after == final(store).view(),
        out.1@.applied == out.0.publish, m::inv(c,out.1@.after),
        corresponds(c,out.1@.after,final(store).view(),values),
{
    let ghost p = store.view();
    proof { abort_coupling::cleanup_domain(c,s,p,values,key,start); }
    let mut txn = MvccTxn::new(start,cm);
    let result = commands::command_cleanup(&mut txn,store,key,current);
    let ghost action = match result.cm_update {
        Ok(()) => abort_image::cleanup_preserves(c,s,p,values,start,key,current,true,txn.trace@,result.result),
        Err(_) => m::Action::Stutter,
    };
    proof { if result.result.is_err() { assert(txn.modifies@.len() == 0); } }
    publish(store,&txn,result.publish);
    let ghost after = m::apply(c,s,action);
    let ghost request = Request { kind: RequestKind::Cleanup, txn: start as int,
        keys: Set::empty().insert(key as int), timestamp: current as int };
    let ghost reply = if result.publish { Reply::Done } else { Reply::Failed };
    let ghost closed = certificate::command(c,request,s,p,txn.trace@,result.publish,
        Seq::empty(),Seq::empty(),Some(reply),seq![s,after],seq![action]);
    (result,Ghost(closed))
}

/// Observe only the decision returned by the source. In particular, rollback
/// evidence selects the model's abort branch only after excluding a commit.
proof fn status_observation(c: m::Config, s: m::State, start: u64, key: u64,
    caller: u64, result: Result<(TxnStatus,Option<ReleasedLock>),Error>,
    evidence: Seq<(int,Outcome)>)
    requires m::config_ok(c), m::inv(c,s),
        abort_coupling::status_reply(c,s,start,key,caller,result),
        evidence.len() > 0,
        evidence == match result {
            Ok((TxnStatus::Committed { commit_ts },_)) =>
                seq![(start as int,Outcome::Committed { timestamp: commit_ts as int })],
            Ok((TxnStatus::RolledBack | TxnStatus::LockNotExist | TxnStatus::TtlExpire,_)) =>
                seq![(start as int,Outcome::RolledBack)],
            _ => Seq::empty(),
        },
    ensures m::enabled(c,s,m::Action::ObserveStatus { txn: start as int }),
        m::apply(c,s,m::Action::ObserveStatus { txn: start as int })
            == certificate::add_evidence(s,evidence),
        m::inv(c,m::apply(c,s,m::Action::ObserveStatus { txn: start as int })),
        abort_coupling::status_reply(c,
            m::apply(c,s,m::Action::ObserveStatus { txn: start as int }),
            start,key,caller,result),
{
    hide(m::inv);
    hide(abort_coupling::status_reply);
    let t = start as int;
    assert(s.commits.dom().contains(t) || s.aborted.contains(t)) by {
        reveal(abort_coupling::status_reply);
    }
    assert(s.lower.dom().contains(t)
        && (s.aborted.contains(t) ==> !s.commits.dom().contains(t))) by {
        reveal(m::inv);
        if s.commits.dom().contains(t) {
            assert(s.tickets.dom().contains(t));
        }
    }
    let observe = m::Action::ObserveStatus { txn: t };
    let after = m::apply(c,s,observe);
    assert(after == certificate::add_evidence(s,evidence)) by {
        reveal(abort_coupling::status_reply);
        reveal_with_fuel(certificate::add_evidence,2);
        assert(evidence.drop_last() =~= Seq::<(int,Outcome)>::empty());
    }
    safety::step_safe(c,s,observe);
    assert(abort_coupling::status_reply(c,after,start,key,caller,result)) by {
        reveal(abort_coupling::status_reply);
    }
}

pub fn run_status(store: &mut Store, cm: ConcurrencyManager, start: u64, key: u64,
    current: u64, caller: u64, verify: bool, rollback_if_not_exist: bool,
    Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>)
    -> (out: (commands::StatusOutput,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,old(store).view(),values),
        abort_coupling::status_request(c,s,start,key),
    ensures certificate::valid(c,out.1@), out.1@.before == s,
        out.1@.physical_before == old(store).view(), out.1@.physical_after == final(store).view(),
        out.1@.applied == out.0.publish, m::inv(c,out.1@.after),
        corresponds(c,out.1@.after,final(store).view(),values),
        abort_coupling::status_reply(c,out.1@.after,start,key,caller,out.0.result),
{
    hide(m::inv);
    hide(corresponds);
    hide(reader::records_ok);
    hide(super::decision::status_plan);
    hide(abort_coupling::status_reply);
    let ghost p = store.view();
    proof { assert(reader::records_ok(p)) by { reveal(corresponds); } }
    proof {
        assert(start > 0) by {
            reveal(m::inv);
            assert(s.lower.dom().contains(start as int));
            assert(c.dom().contains(start as int));
        }
    }
    proof { abort_coupling::status_domain(c,s,p,values,key,start); }
    let mut txn = MvccTxn::new(start,cm);
    let result = commands::command_check_txn_status(&mut txn,store,key,current,caller,verify,rollback_if_not_exist);
    let ghost action = match result.cm_update {
        Ok(()) => abort_image::status_preserves(c,s,p,values,start,key,current,caller,verify,
            rollback_if_not_exist,txn.trace@,result.result),
        Err(_) => m::Action::Stutter,
    };
    proof {
        if result.result.is_err() {
            assert(txn.modifies@.len() == 0) by {
                reveal(super::decision::status_plan);
            }
        }
    }
    publish(store,&txn,result.publish);
    let ghost middle = m::apply(c,s,action);
    let ghost (evidence,reply) = match result.result {
        Ok((TxnStatus::Committed { commit_ts },_)) => {
            let outcome = Outcome::Committed { timestamp: commit_ts as int };
            (seq![(start as int,outcome)],Reply::Status { txn: start as int, outcome })
        },
        Ok((TxnStatus::RolledBack | TxnStatus::LockNotExist | TxnStatus::TtlExpire,_)) =>
            (seq![(start as int,Outcome::RolledBack)],Reply::Status { txn: start as int, outcome: Outcome::RolledBack }),
        Ok((TxnStatus::Uncommitted { lock, min_commit_ts_pushed },_)) =>
            (Seq::empty(),Reply::Uncommitted { txn: start as int,
                minimum: lock.min_commit_ts as int, bypass: min_commit_ts_pushed }),
        Err(_) => (Seq::empty(),Reply::Failed),
    };
    let ghost mut states = seq![s,middle];
    let ghost mut actions = seq![action];
    proof {
        assert(abort_coupling::status_reply(c,middle,start,key,caller,result.result)) by {
            if result.cm_update.is_err() {
                reveal(abort_coupling::status_reply);
            }
        }
        reveal_with_fuel(certificate::add_reads,2);
        assert(middle == log::project_modifies(c,s,txn.trace@));
        assert(middle == if result.publish { log::project_modifies(c,s,txn.trace@) } else { s });
        if evidence.len() > 0 {
            status_observation(c,middle,start,key,caller,result.result,evidence);
            let observe = m::Action::ObserveStatus { txn: start as int };
            let after = m::apply(c,middle,observe);
            assert(after == certificate::add_evidence(middle,evidence));
            states = states.push(after);
            actions = actions.push(observe);
            observation_frame(c,middle,store.view(),values,after);
        } else {
            assert(middle == certificate::add_evidence(middle,evidence)) by {
                reveal_with_fuel(certificate::add_evidence,1);
            }
        }
        assert(abort_coupling::status_reply(c,states.last(),start,key,caller,result.result));
    }
    let ghost request = Request { kind: RequestKind::CheckStatus, txn: start as int,
        keys: Set::empty().insert(key as int), timestamp: caller as int };
    let ghost closed = certificate::command(c,request,s,p,txn.trace@,result.publish,
        Seq::empty(),evidence,Some(reply),states,actions);
    (result,Ghost(closed))
}

pub fn run_get(store: &Store, key: u64, snapshot: u64, bypass: &Vec<u64>, access: &Vec<u64>,
    load_commit_ts: bool, omit_value: bool,
    Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>)
    -> (out: (Result<Option<ValueEntry>,Error>,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,store.view(),values),
        snapshot < u64::MAX, s.snapshots.contains(snapshot as int),
        read_coupling::reader_authority(s,snapshot,bypass@,access@),
    ensures certificate::valid(c,out.1@), out.1@.before == s,
        out.1@.physical_before == store.view(), out.1@.physical_after == store.view(),
        m::inv(c,out.1@.after), corresponds(c,out.1@.after,store.view(),values),
        out.0 == reader::get_result(store.view(),key,snapshot,bypass@,access@,load_commit_ts,omit_value),
        match out.0 { Ok(value) => out.1@.read.len() == 1
            && read_coupling::output_matches(s,values,out.1@.read[0],load_commit_ts,omit_value,value),
            Err(_) => out.1@.read.len() == 0 },
{
    hide(m::inv);
    hide(corresponds);
    hide(reader::get_result);
    hide(read_coupling::output_matches);
    proof {
        assert(reader::records_ok(store.view()) && reader::metadata_ok(store.view())) by {
            reveal(corresponds);
        }
        if store.view().locks.contains_key(key)
            && reader::lock_conflicts(store.view().locks[key],snapshot,bypass@)
            && !load_commit_ts && access@.contains(store.view().locks[key].start_ts) {
            let t = store.view().locks[key].start_ts as int;
            assert(s.commit_auth.dom().contains(t));
            assert(t < s.commits[t] && s.commits[t] <= snapshot as int) by { reveal(m::inv); }
        }
    }
    let result = reader::get(store,key,snapshot,bypass,access,load_commit_ts,omit_value);
    let ghost (action,read) = read_coupling::read_closes(c,s,store.view(),values,key,snapshot,
        bypass@,access@,load_commit_ts,omit_value,result);
    let ghost reads = match read { Some(r) => seq![r], None => Seq::empty() };
    let ghost after = m::apply(c,s,action);
    proof {
        reveal_with_fuel(certificate::add_reads,2);
        reveal_with_fuel(certificate::add_evidence,2);
        assert(after == certificate::add_reads(s,reads));
        assert(certificate::add_evidence(after,Seq::empty()) == after);
    }
    proof { observation_frame(c,s,store.view(),values,after); }
    let ghost reply = match result {
        Ok(value) => Reply::Value { snapshot: snapshot as int, key: key as int,
            value: match value { Some(entry) => Some(entry.value as int), None => None } },
        Err(_) => Reply::Failed,
    };
    let ghost request = Request { kind: RequestKind::Read, txn: 0,
        keys: Set::empty().insert(key as int), timestamp: snapshot as int };
    let ghost closed = certificate::command(c,request,s,store.view(),Seq::empty(),false,
        reads,Seq::empty(),Some(reply),seq![s,after],seq![action]);
    (result,Ghost(closed))
}

pub fn run_resolve(store: &mut Store, cm: ConcurrencyManager,
    items: &Vec<commands::ResolveItem>, status: &Vec<(u64,u64)>, scan_end: Option<u64>,
    cut_after: usize, cut: bool, Ghost(measured_sizes): Ghost<Seq<nat>>, Ghost(limit): Ghost<nat>,
    Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>)
    -> (out: (commands::ResolveOutput,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,old(store).view(),values),
        resolve_batch::resolve_authority(c,s,items@,status@),
        commands::byte_cut_fact(items@.len(),cut_after,cut,measured_sizes,limit),
    ensures certificate::valid(c,out.1@), out.1@.before == s,
        out.1@.physical_before == old(store).view(), out.1@.physical_after == final(store).view(),
        out.1@.applied == out.0.publish, m::inv(c,out.1@.after),
        corresponds(c,out.1@.after,final(store).view(),values),
{
    let ghost p = store.view();
    proof { resolve_batch::resolve_domain_from_image(c,s,p,values,0,items@,status@); }
    let mut txn = MvccTxn::new(0,cm);
    let result = commands::command_resolve(&mut txn,store,items,status,scan_end,cut_after,cut,
        Ghost(measured_sizes),Ghost(limit));
    let ghost closed = resolve_batch::resolve_certificate(c,s,p,values,0,items@,status@,
        scan_end,cut_after,cut,measured_sizes,limit,txn.start_ts,txn.trace@,result);
    publish(store,&txn,result.publish);
    (result,Ghost(closed))
}

/// Publish key-mode GC without pretending its retired CF image still satisfies
/// the full transaction relation. The source-derived read epoch is preserved.
pub fn run_gc(store: &mut Store, cm: ConcurrencyManager, key: u64, safe: u64,
    encoded_key_len: usize, Ghost(old_safe): Ghost<u64>,
    Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>,
    Ghost(reference): Ghost<Physical>) -> (out: (gc::GcInfo,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s),
        gc::admitted(old(store).view(),key,encoded_key_len,0),
        gc_coupling::read_relation(c,s,reference,old(store).view(),values,old_safe),
    ensures certificate::valid(c,out.1@), out.1@.before == s, out.1@.after == s,
        out.1@.physical_before == old(store).view(), out.1@.physical_after == final(store).view(),
        out.1@.applied, m::inv(c,out.1@.after),
        gc_coupling::read_relation(c,s,reference,final(store).view(),values,
            if old_safe > safe { old_safe } else { safe }),
        ({ let run = gc::execution(old(store).view(),key,encoded_key_len,u64::MAX,
                gc::State::Rewind(safe),0);
            &&& out.1@.staged == run.modifies
            &&& out.0.found_versions as nat == run.found
            &&& out.0.deleted_versions as nat == run.deleted
            &&& out.0.is_completed == run.completed
            &&& out.0.write_size as nat == run.size }),
{
    hide(m::inv);
    hide(gc::execution);
    hide(log::project_modifies);
    hide(gc_coupling::collected);
    hide(reader::get_result);
    hide(corresponds);
    hide(gc_coupling::read_relation);
    hide(gc::admitted);
    hide(certificate::valid);
    let ghost p = store.view();
    let ghost floor = if old_safe > safe { old_safe } else { safe };
    let mut txn = MvccTxn::new(0,cm);
    let result = gc::collect(&mut txn,store,key,safe,encoded_key_len,0);
    proof {
        gc_coupling::projection_stutters(c,s,p,key,encoded_key_len,u64::MAX,
            gc::State::Rewind(safe),0);
        gc_coupling::relation_collect(c,s,reference,p,values,old_safe,key,safe,encoded_key_len,0,floor);
        assert(gc_coupling::collected(p,key,safe,encoded_key_len,0)
            == storage::edits(p,txn.trace@)) by { reveal(gc_coupling::collected); }
        reveal_with_fuel(certificate::add_reads,1);
        reveal_with_fuel(certificate::add_evidence,1);
    }
    publish(store,&txn,true);
    let ghost request = Request { kind: RequestKind::Gc, txn: 0,
        keys: Set::empty().insert(key as int), timestamp: safe as int };
    let ghost closed = certificate::command(c,request,s,p,txn.trace@,true,
        Seq::empty(),Seq::empty(),Some(Reply::Done),seq![s,s],seq![m::Action::Stutter]);
    (result,Ghost(closed))
}

/// Point Get after actual GC. The old full image remains a logical reference,
/// not the current engine image; the source reader still runs on current CFs.
pub fn run_get_after_gc(store: &Store, key: u64, snapshot: u64,
    bypass: &Vec<u64>, access: &Vec<u64>, load_commit_ts: bool, omit_value: bool,
    Ghost(c): Ghost<m::Config>, Ghost(s): Ghost<m::State>, Ghost(values): Ghost<Values>,
    Ghost(reference): Ghost<Physical>, Ghost(safe): Ghost<u64>)
    -> (out: (Result<Option<ValueEntry>,Error>,Ghost<Closed>))
    requires m::config_ok(c), m::inv(c,s),
        gc_coupling::read_relation(c,s,reference,store.view(),values,safe),
        safe <= snapshot < u64::MAX, s.snapshots.contains(snapshot as int),
        read_coupling::reader_authority(s,snapshot,bypass@,access@),
    ensures certificate::valid(c,out.1@), out.1@.before == s,
        out.1@.physical_before == store.view(), out.1@.physical_after == store.view(),
        m::inv(c,out.1@.after),
        gc_coupling::read_relation(c,out.1@.after,reference,store.view(),values,safe),
        out.0 == reader::get_result(store.view(),key,snapshot,bypass@,access@,load_commit_ts,omit_value),
        match out.0 { Ok(value) => out.1@.read.len() == 1
            && read_coupling::output_matches(s,values,out.1@.read[0],load_commit_ts,omit_value,value),
            Err(_) => out.1@.read.len() == 0 },
{
    hide(m::inv);
    hide(gc_coupling::read_relation);
    hide(reader::get_result);
    hide(read_coupling::output_matches);
    proof {
        assert(reader::records_ok(store.view()) && reader::metadata_ok(store.view())) by {
            reveal(gc_coupling::read_relation);
            reveal(gc_coupling::valid_history);
        }
        if store.view().locks.contains_key(key)
            && reader::lock_conflicts(store.view().locks[key],snapshot,bypass@)
            && !load_commit_ts && access@.contains(store.view().locks[key].start_ts) {
            let t = store.view().locks[key].start_ts as int;
            assert(s.commit_auth.dom().contains(t));
            assert(t < s.commits[t] && s.commits[t] <= snapshot as int) by { reveal(m::inv); }
        }
    }
    let result = reader::get(store,key,snapshot,bypass,access,load_commit_ts,omit_value);
    let ghost (action,read) = gc_coupling::read_closes_after_gc(c,s,reference,store.view(),values,
        safe,key,snapshot,bypass@,access@,load_commit_ts,omit_value,result);
    let ghost reads = match read { Some(r) => seq![r], None => Seq::empty() };
    let ghost after = m::apply(c,s,action);
    proof {
        reveal_with_fuel(certificate::add_reads,2);
        reveal_with_fuel(certificate::add_evidence,1);
        assert(after == certificate::add_reads(s,reads));
        gc_coupling::read_relation_frame(c,s,after,reference,store.view(),values,safe);
    }
    let ghost reply = match result {
        Ok(value) => Reply::Value { snapshot: snapshot as int, key: key as int,
            value: match value { Some(entry) => Some(entry.value as int), None => None } },
        Err(_) => Reply::Failed,
    };
    let ghost request = Request { kind: RequestKind::Read, txn: 0,
        keys: Set::empty().insert(key as int), timestamp: snapshot as int };
    let ghost closed = certificate::command(c,request,s,store.view(),Seq::empty(),false,
        reads,Seq::empty(),Some(reply),seq![s,after],seq![action]);
    (result,Ghost(closed))
}

} // verus!

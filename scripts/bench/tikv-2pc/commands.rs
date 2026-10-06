//! Runtime regressions for source command envelopes. Proof arguments are erased;
//! this executable checks concrete behavior, not admissibility of a client trace.
#![allow(non_snake_case, dead_code, unused_imports)]
#[path = "../../../src/protocol/TiKV/mod.rs"]
pub mod tikv_protocol;
#[path = "../../../src/ports/tikv/mod.rs"]
pub mod tikv_port;
pub mod protocol { pub use crate::tikv_protocol as TiKV; }
pub mod ports { pub use crate::tikv_port as tikv; }
use vstd::prelude::Ghost;
use ports::tikv::{certified, commands, reader};
use ports::tikv::storage::{ConcurrencyManager, Kind, MvccTxn, Store};
use ports::tikv::types::*;

fn g<T>() -> Ghost<T> { Ghost::assume_new() }
fn props(start: u64, primary: u64, minimum: u64) -> TransactionProperties {
    TransactionProperties { start_ts: start, primary, txn_size: 2, lock_ttl: 0,
        min_commit_ts: minimum, need_old_value: false, is_retry_request: false,
        assertion_level: AssertionLevel::Strict, txn_source: 0,
        skip_constraint_check: false, last_change_enabled: true }
}
fn put(key: u64, value: u64, short: bool) -> Mutation {
    Mutation { key, kind: MutationKind::Put, value, short, assertion: Assertion::None }
}
fn prepare(store: &mut Store, cm: &ConcurrencyManager, p: TransactionProperties,
    mutations: Vec<Mutation>) -> commands::PrewriteOutput {
    certified::run_prewrite(store,cm.clone_handle(),p,&mutations,g(),g(),g(),g()).0
}
fn commit(store: &mut Store, cm: &ConcurrencyManager, start: u64, keys: Vec<u64>, ts: u64)
    -> commands::BatchOutput {
    certified::run_commit(store,cm.clone_handle(),start,&keys,ts,g(),g(),g()).0
}
fn status(store: &mut Store, cm: &ConcurrencyManager, start: u64, key: u64,
    current: u64, caller: u64, rollback: bool) -> commands::StatusOutput {
    certified::run_status(store,cm.clone_handle(),start,key,current,caller,true,rollback,g(),g(),g()).0
}
fn value(store: &Store, key: u64, ts: u64) -> Option<u64> {
    let out = certified::run_get(store,key,ts,&vec![],&vec![],false,false,g(),g(),g()).0;
    match out { Ok(v) => v.map(|e| e.value), Err(_) => panic!("unexpected read failure") }
}

fn discarded_prewrite_and_shared_cm() {
    let mut store = Store::new();
    let cm = ConcurrencyManager::new(0);
    assert!(prepare(&mut store,&cm,props(5,2,0),vec![put(2,20,true)]).publish);
    let check = Mutation { key: 3, kind: MutationKind::CheckNotExists,
        value: 0, short: true, assertion: Assertion::None };
    let mutations = vec![put(1,10,false),put(2,22,true),check];
    let mut txn = MvccTxn::new(10,cm.clone_handle());
    let source = commands::command_prewrite(&mut txn,&store,props(10,1,0),&mutations,g());
    assert!(!source.publish && source.result.is_ok() && source.lock_errors.len() == 1);
    assert!(matches!(source.lock_errors[0],Error::KeyIsLocked { key: 2, .. }));
    assert!(txn.modifies.len() == 2, "earlier long value and lock must remain staged, not applied");
    assert!(store.get_lock(1).is_none() && store.get_value(1,10).is_none());
    assert!(store.get_lock(2).unwrap().start_ts == 5);
    assert!(cm.read_max_ts() == 10, "discard must not undo shared CM effects");
    let applied = prepare(&mut store,&cm,props(10,1,0),mutations);
    assert!(!applied.publish && store.get_lock(1).is_none() && store.get_value(1,10).is_none());
    let shared = cm.clone_handle();
    let thread = std::thread::spawn(move || assert!(shared.update_max_ts(12).is_ok()));
    assert!(cm.update_max_ts(11).is_ok());
    thread.join().unwrap();
    assert!(cm.read_max_ts() == 12);
    println!("ok prewrite-discard preserves foreign lock and shared CM updates");
}

fn error_precedence_and_old_values() {
    let mut store = Store::new();
    let cm = ConcurrencyManager::new(0);
    assert!(prepare(&mut store,&cm,props(1,4,0),vec![put(4,40,true)]).publish);
    assert!(commit(&mut store,&cm,1,vec![4],2).publish);
    let assertion = Mutation { assertion: Assertion::Exist, ..put(5,50,true) };
    let insert = Mutation { kind: MutationKind::Insert, ..put(4,41,true) };
    let failed = prepare(&mut store,&cm,props(3,5,0),vec![assertion,insert]);
    assert!(!failed.publish && matches!(failed.result,Err(Error::AlreadyExist { key: 4, .. })));
    assert!(store.get_lock(5).is_none() && value(&store,4,3) == Some(40));
    let p = TransactionProperties { need_old_value: true, ..props(3,4,0) };
    let overwritten = prepare(&mut store,&cm,p,vec![put(4,41,true)]);
    assert!(overwritten.publish);
    assert!(matches!(overwritten.old_values.get((4,3)),
        Some((OldValue::Value { value: 40 },MutationKind::Put))));
    assert!(commit(&mut store,&cm,3,vec![4],4).publish);
    let retry = prepare(&mut store,&cm,p,vec![put(4,41,true)]);
    assert!(retry.publish && retry.actual_commit_ts == Some(4) && retry.min_commit_ts == 0);
    assert!(store.get_lock(4).is_none() && value(&store,4,4) == Some(41));
    println!("ok deferred-assertion precedence, old values, committed prewrite retry");
}

fn primary_last_and_echo() {
    let mut store = Store::new();
    let cm = ConcurrencyManager::new(0);
    assert!(prepare(&mut store,&cm,props(20,10,0),vec![put(10,100,true),put(11,110,false)]).publish);
    let committed = commit(&mut store,&cm,20,vec![11,10],30);
    assert!(committed.publish && committed.released.len() == 2);
    assert!(store.get_lock(10).is_none() && store.get_lock(11).is_none());
    assert!(store.get_write(10,30).unwrap().start_ts == 20);
    assert!(store.get_write(11,30).unwrap().start_ts == 20);
    let duplicate = commit(&mut store,&cm,20,vec![10],31);
    assert!(duplicate.publish && duplicate.known_status == Some((20,31)));
    assert!(matches!(duplicate.wire_status,Some(TxnStatus::Committed { commit_ts: 31 })));
    assert!(store.get_write(10,31).is_none() && store.get_write(10,30).is_some());
    let actual = status(&mut store,&cm,20,10,0,0,false);
    assert!(matches!(actual.result,Ok((TxnStatus::Committed { commit_ts: 30 },None))));
    let invalid = commit(&mut store,&cm,20,vec![10],20);
    assert!(!invalid.publish && matches!(invalid.result,Err(Error::InvalidTxnTso { .. })));
    assert!(value(&store,11,30) == Some(110));
    println!("ok primary-last atomic batch; retry echo differs from authentic status");
}

fn fenced_partial_commit_is_discarded() {
    let mut store = Store::new();
    let cm = ConcurrencyManager::new(0);
    assert!(prepare(&mut store,&cm,props(40,20,41),vec![put(20,200,true)]).publish);
    assert!(prepare(&mut store,&cm,props(40,20,0),vec![put(21,210,true)]).publish);
    let pushed = status(&mut store,&cm,40,20,0,59,false);
    assert!(matches!(pushed.result,Ok((TxnStatus::Uncommitted { lock, min_commit_ts_pushed: true },None))
        if lock.min_commit_ts == 60));
    let failed = commit(&mut store,&cm,40,vec![21,20],50);
    assert!(!failed.publish && matches!(failed.result,Err(Error::CommitTsExpired { key: 20, .. })));
    assert!(failed.released.len() == 1, "the earlier secondary was processed but not applied");
    assert!(store.get_lock(20).is_some() && store.get_lock(21).is_some());
    assert!(store.get_write(20,50).is_none() && store.get_write(21,50).is_none());
    assert!(commit(&mut store,&cm,40,vec![21,20],61).publish);
    assert!(value(&store,20,61) == Some(200) && value(&store,21,61) == Some(210));
    println!("ok primary min push rejects and discards an earlier staged secondary commit");
}

fn cancellation_and_rollback_cleanup() {
    let mut store = Store::new();
    let cm = ConcurrencyManager::new(0);
    assert!(prepare(&mut store,&cm,props(70,30,0),vec![put(30,300,false),put(31,310,false)]).publish);
    let out = certified::run_batch_rollback(&mut store,cm.clone_handle(),70,&vec![31,30],g(),g(),g()).0;
    assert!(out.publish && out.released.len() == 2);
    assert!(store.get_value(30,70).is_none() && store.get_value(31,70).is_none());
    assert!(store.get_lock(30).is_none() && store.get_lock(31).is_none());
    assert!(store.get_write(30,70).unwrap().protected);
    assert!(!store.get_write(31,70).unwrap().protected);
    let delayed = prepare(&mut store,&cm,props(70,30,0),vec![put(30,300,false)]);
    assert!(!delayed.publish && matches!(delayed.result,Err(Error::WriteConflict { reason: ConflictReason::SelfRolledBack, .. })));
    println!("ok secondary-first cancellation cleanup removes long data and fences primary");
}

fn heterogeneous_resolve_and_status_edges() {
    let mut store = Store::new();
    let cm = ConcurrencyManager::new(0);
    assert!(prepare(&mut store,&cm,props(100,40,0),vec![put(40,400,true),put(41,410,true)]).publish);
    assert!(prepare(&mut store,&cm,props(110,50,0),vec![put(50,500,true),put(51,510,false)]).publish);
    assert!(commit(&mut store,&cm,100,vec![40],120).publish);
    assert!(certified::run_cleanup(&mut store,cm.clone_handle(),110,50,0,g(),g(),g()).0.publish);
    let a = status(&mut store,&cm,100,40,0,0,false);
    let b = status(&mut store,&cm,110,50,0,0,false);
    assert!(matches!(a.result,Ok((TxnStatus::Committed { commit_ts: 120 },None))));
    assert!(matches!(b.result,Ok((TxnStatus::RolledBack,None))));
    let items = vec![commands::ResolveItem { key: 41, lock: store.get_lock(41).unwrap(), status_index: 0 },
        commands::ResolveItem { key: 51, lock: store.get_lock(51).unwrap(), status_index: 1 }];
    let out = certified::run_resolve(&mut store,cm.clone_handle(),&items,&vec![(100,120),(110,0)],
        None,2,false,g(),g(),g(),g(),g()).0;
    assert!(out.publish && out.processed == 2 && out.continuation.is_none());
    assert!(store.get_lock(41).is_none() && store.get_lock(51).is_none());
    assert!(value(&store,41,120) == Some(410));
    assert!(store.get_write(51,110).unwrap().kind == Kind::Rollback && store.get_value(51,110).is_none());
    assert!(prepare(&mut store,&cm,props(130,60,0),vec![put(60,600,true)]).publish);
    let zero = status(&mut store,&cm,130,60,0,140,false);
    assert!(matches!(zero.result,Ok((TxnStatus::Uncommitted { lock, min_commit_ts_pushed: false },None))
        if lock.min_commit_ts == 0));
    let sentinel = status(&mut store,&cm,130,60,0,u64::MAX,false);
    assert!(matches!(sentinel.result,Ok((TxnStatus::Uncommitted { lock, min_commit_ts_pushed: true },None))
        if lock.min_commit_ts == 0));
    let expired = status(&mut store,&cm,130,60,1 << 18,0,false);
    assert!(matches!(expired.result,Ok((TxnStatus::TtlExpire,Some(_)))));
    assert!(store.get_lock(60).is_none() && store.get_write(60,130).unwrap().protected);
    println!("ok heterogeneous resolve, zero-min compatibility, MAX sentinel, physical-time TTL");
}

fn lost_reply_and_delete_read_through() {
    let mut store = Store::new();
    let cm = ConcurrencyManager::new(0);
    assert!(prepare(&mut store,&cm,props(140,70,0),vec![put(70,700,true),put(71,710,true)]).publish);
    assert!(commit(&mut store,&cm,140,vec![70,71],145).publish);
    let deletion = |key| Mutation { key, kind: MutationKind::Delete,
        value: 0, short: true, assertion: Assertion::None };
    assert!(prepare(&mut store,&cm,props(150,70,0),vec![deletion(70),deletion(71)]).publish);
    assert!(value(&store,71,146) == Some(710));
    // Deliberately discard the response, not the accepted storage application.
    drop(commit(&mut store,&cm,150,vec![70],160));
    assert!(store.get_lock(70).is_none() && store.get_lock(71).is_some());
    assert!(matches!(status(&mut store,&cm,150,70,0,0,false).result,
        Ok((TxnStatus::Committed { commit_ts: 160 },None))));
    let accessed = certified::run_get(&store,71,160,&vec![],&vec![150],
        false,false,g(),g(),g()).0;
    assert!(matches!(accessed,Ok(None)));
    assert!(store.get_lock(71).is_some() && store.get_write(71,160).is_none());
    let resolved = certified::run_resolve_lite(&mut store,cm.clone_handle(),150,
        &vec![71],160,g(),g(),g()).0;
    assert!(resolved.publish && store.get_lock(71).is_none());
    assert!(value(&store,71,159) == Some(710) && value(&store,71,160).is_none());
    assert!(store.get_write(71,160).unwrap().kind == Kind::Delete);
    println!("ok lost primary reply, authentic status, Delete read-through and lazy installation");
}

fn collected_epoch_point_reads() {
    let mut store = Store::new();
    let cm = ConcurrencyManager::new(0);
    assert!(prepare(&mut store,&cm,props(5,1,0),vec![put(1,100,false),put(2,101,false)]).publish);
    assert!(commit(&mut store,&cm,5,vec![1,2],10).publish);
    let deletion = Mutation { key: 1, kind: MutationKind::Delete,
        value: 0, short: true, assertion: Assertion::None };
    assert!(prepare(&mut store,&cm,props(15,1,0),vec![deletion,put(2,200,false)]).publish);
    assert!(commit(&mut store,&cm,15,vec![1,2],20).publish);
    let removed = certified::run_gc(&mut store,cm.clone_handle(),1,20,9,
        g(),g(),g(),g(),g()).0;
    assert!(removed.is_completed && removed.found_versions == 2 && removed.deleted_versions == 2);
    assert!(store.get_write(1,10).is_none() && store.get_write(1,20).is_none());
    assert!(store.get_value(1,5).is_none());
    let kept = certified::run_gc(&mut store,cm.clone_handle(),2,20,9,
        g(),g(),g(),g(),g()).0;
    assert!(kept.is_completed && kept.found_versions == 2 && kept.deleted_versions == 1);
    assert!(store.get_value(2,5).is_none() && store.get_value(2,15) == Some(200));
    let absent = certified::run_get_after_gc(&store,1,20,&vec![],&vec![],false,false,
        g(),g(),g(),g(),g()).0;
    assert!(matches!(absent,Ok(None)));
    let present = certified::run_get_after_gc(&store,2,20,&vec![],&vec![],true,false,
        g(),g(),g(),g(),g()).0;
    assert!(matches!(present,Ok(Some(entry)) if entry.value == 200 && entry.commit_ts == Some(20)));
    println!("ok certified GC publication, collected Delete, long-value ownership and post-GC reads");
}

fn main() {
    discarded_prewrite_and_shared_cm();
    error_precedence_and_old_values();
    primary_last_and_echo();
    fenced_partial_commit_is_discarded();
    cancellation_and_rollback_cleanup();
    heterogeneous_resolve_and_status_edges();
    lost_reply_and_delete_read_through();
    collected_epoch_point_reads();
    println!("PASS 8 adversarial command histories through actual decoded handlers/application");
}

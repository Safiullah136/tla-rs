//! Executable decoded conformance driver, not a proof root or a raw-byte codec.
#![allow(non_snake_case, dead_code, unused_imports)]
#[path = "../../../src/protocol/TiKV/mod.rs"]
pub mod tikv_protocol;
#[path = "../../../src/ports/tikv/mod.rs"]
pub mod tikv_port;
pub mod protocol { pub use crate::tikv_protocol as TiKV; }
pub mod ports { pub use crate::tikv_port as tikv; }

use ports::tikv::{commands, decision, gc, prewrite, reader};
use ports::tikv::storage::{ConcurrencyManager, Kind, LastChange, Lock, Modify, MvccTxn, Store, Write};
use ports::tikv::types::{Assertion, AssertionLevel, Error, Mutation, MutationKind, TransactionProperties, TxnStatus};

// Exact injective fixture table: these are decoded identities, not encodings.
// 0 is empty, 1 is the protected-rollback marker b"p".
fn payload(id: u64) -> Vec<u8> {
    match id {
        0 => vec![], 1 => b"p".to_vec(), 2 => b"v".to_vec(),
        3 => vec![b'x'; 256], 4 => b"r".to_vec(), 5 => b"m".to_vec(),
        6 => vec![b'y'; 255],
        _ => panic!("unknown fixture payload identity {id}"),
    }
}
fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes { write!(&mut out, "{byte:02x}").unwrap(); }
    out
}
fn key_hex(key: u64) -> String {
    assert!(KEYS.contains(&key), "key outside fixture observation domain");
    format!("{key:02x}")
}
fn value_hex(id: u64) -> String { hex(&payload(id)) }
fn opt_hex(value: Option<u64>) -> String {
    value.map(value_hex).unwrap_or_else(|| "none".into())
}
fn kind(k: Kind) -> &'static str {
    match k { Kind::Put => "Put", Kind::Delete => "Delete", Kind::Lock => "Lock", Kind::Rollback => "Rollback" }
}
fn change(lc: LastChange) -> String {
    match lc {
        LastChange::Unknown => "0:0".into(), LastChange::NotExist => "0:1".into(),
        LastChange::Exist { ts, estimated } => format!("{ts}:{estimated}"),
    }
}
fn lock_record(key: u64, l: Lock) {
    println!("decoded-lock raw-key={} kind={} primary={} start={} ttl={} min={} size={} short={} last-change={} txn-source={}",
        key_hex(key), kind(l.kind), key_hex(l.primary), l.start_ts, l.ttl,
        l.min_commit_ts, l.txn_size, opt_hex(l.short_value), change(l.last_change), l.txn_source);
}
fn write_record(key: u64, ts: u64, w: Write) {
    println!("decoded-write raw-key={} commit={} kind={} start={} protected={} short={} overlapped={} last-change={} gc-fence={} txn-source={}",
        key_hex(key), ts, kind(w.kind), w.start_ts, w.protected, opt_hex(w.short_value),
        w.overlapped, change(w.last_change),
        w.gc_fence.map(|t| t.to_string()).unwrap_or_else(|| "none".into()), w.txn_source);
}
fn value_record(key: u64, ts: u64, value: u64) {
    println!("decoded-default raw-key={} start={} value={}", key_hex(key), ts, value_hex(value));
}
fn category(e: Error) -> &'static str {
    match e {
        Error::KeyIsLocked { .. } => "locked",
        Error::TxnLockNotFound { .. } => "txn-lock-not-found",
        Error::WriteConflict { .. } => "write-conflict",
        Error::CommitTsExpired { .. } => "commit-ts-expired",
        Error::Committed { .. } => "already-committed",
        _ => panic!("unexpected port error outside reference categories"),
    }
}
// Every stage is checked against this finite observation domain. Keys ascend;
// timestamps descend, matching TiKV's memcomparable key + descending timestamp.
const KEYS: &[u64] = &[b'd' as u64, b'e' as u64, b'g' as u64, b'h' as u64, b'm' as u64, b'p' as u64, b'r' as u64, b's' as u64];
const MAX_FIXTURE_TS: u64 = 4000;
fn state(store: &Store, phase: &str) {
    println!("state {phase}");
    let mut values = Vec::new();
    let mut locks = Vec::new();
    let mut writes = Vec::new();
    for &key in KEYS {
        if let Some(lock) = store.get_lock(key) { locks.push((key, lock)); }
        for ts in (1..=MAX_FIXTURE_TS).rev() {
            if let Some(value) = store.get_value(key, ts) { values.push((key, ts, value)); }
            if let Some(write) = store.get_write(key, ts) { writes.push((key, ts, write)); }
        }
    }
    println!("cf default count={}", values.len());
    for (key, ts, value) in values { value_record(key, ts, value); }
    println!("cf lock count={}", locks.len());
    for (key, lock) in locks { lock_record(key, lock); }
    println!("cf write count={}", writes.len());
    for (key, ts, write) in writes { write_record(key, ts, write); }
}
fn stage(index: usize, m: Modify) {
    let (key, ts) = match m {
        Modify::PutLock { key, .. } | Modify::DeleteLock { key } => (key, None),
        Modify::PutWrite { key, ts, .. } | Modify::DeleteWrite { key, ts }
        | Modify::PutValue { key, ts, .. } | Modify::DeleteValue { key, ts } => (key, Some(ts)),
    };
    assert!(KEYS.contains(&key));
    if let Some(ts) = ts { assert!((1..=MAX_FIXTURE_TS).contains(&ts), "timestamp outside fixture observation domain"); }
    match m {
        Modify::PutLock { key, lock } => {
            println!("decoded-modify index={index} op=put cf=lock"); lock_record(key, lock);
        }
        Modify::PutWrite { key, ts, write } => {
            println!("decoded-modify index={index} op=put cf=write"); write_record(key, ts, write);
        }
        Modify::PutValue { key, ts, value } => {
            println!("decoded-modify index={index} op=put cf=default"); value_record(key, ts, value);
        }
        Modify::DeleteLock { key } => println!("decoded-modify index={index} op=delete cf=lock raw-key={}", key_hex(key)),
        Modify::DeleteWrite { key, ts } => println!("decoded-modify index={index} op=delete cf=write raw-key={} ts={ts}", key_hex(key)),
        Modify::DeleteValue { key, ts } => println!("decoded-modify index={index} op=delete cf=default raw-key={} ts={ts}", key_hex(key)),
    }
}
fn apply(store: &mut Store, txn: MvccTxn, ok: bool) {
    println!("staged count={}", txn.modifies.len());
    for (index, m) in txn.modifies.iter().enumerate() { stage(index, *m); }
    state(store, "before-apply");
    if ok && !txn.modifies.is_empty() {
        store.apply_atomically(&txn.modifies);
        println!("apply written");
    } else {
        println!("apply {}", if ok { "empty" } else { "discarded-error" });
    }
    state(store, "after-apply");
}
fn prepare(store: &mut Store, label: &str, key: u64, primary: u64, start: u64, min: u64, value: Option<u64>) {
    prepare_kind(store,label,key,primary,start,min,value,false);
}
fn prepare_kind(store: &mut Store, label: &str, key: u64, primary: u64,
                start: u64, min: u64, value: Option<u64>, delete: bool) {
    println!("action {label} prewrite key={} primary={} start={start} min={min} value={}", key_hex(key), key_hex(primary), opt_hex(value));
    let mut txn = MvccTxn::new(start, ConcurrencyManager::new(start));
    let props = TransactionProperties {
        start_ts: start, primary, txn_size: 2, lock_ttl: 0, min_commit_ts: min,
        need_old_value: false, is_retry_request: false, assertion_level: AssertionLevel::Off,
        txn_source: 0, skip_constraint_check: false, last_change_enabled: true,
    };
    let mutation = Mutation {
        key, kind: if delete { MutationKind::Delete } else if value.is_some() { MutationKind::Put } else { MutationKind::Lock },
        value: value.unwrap_or(0), short: value.map(|v| payload(v).len() <= 255).unwrap_or(false),
        assertion: Assertion::None,
    };
    let res = prewrite::prewrite(&mut txn, store, props, mutation);
    match res { Ok((min, _)) => println!("result ok min={min}"), Err(e) => println!("result {}", category(e)) }
    apply(store, txn, res.is_ok());
}
fn decide(store: &mut Store, label: &str, key: u64, start: u64, end: Option<u64>) {
    println!("action {label} {} key={} start={start} commit={}", if end.is_some() { "commit" } else { "cleanup" }, key_hex(key), end.unwrap_or(0));
    let mut txn = MvccTxn::new(start, ConcurrencyManager::new(start));
    let res = match end {
        Some(c) => decision::commit(&mut txn, store, key, c),
        None => decision::cleanup(&mut txn, store, key, 0, true),
    };
    match res {
        Ok(Some(l)) => println!("result ok released={} start={} commit={} pessimistic=false", key_hex(l.key), l.start_ts, l.commit_ts),
        Ok(None) => println!("result ok released=none"),
        Err(e) => println!("result {}", category(e)),
    }
    apply(store, txn, res.is_ok());
}
fn read_si(store: &Store, label: &str, key: u64, ts: u64, access: Vec<u64>) {
    read_bypass(store,label,key,ts,vec![],access);
}
fn read_bypass(store: &Store, label: &str, key: u64, ts: u64,
               bypass: Vec<u64>, access: Vec<u64>) {
    if bypass.is_empty() {
        println!("action {label} si-read key={} ts={ts} access={access:?}", key_hex(key));
    } else {
        println!("action {label} si-read key={} ts={ts} access={access:?} bypass={bypass:?}", key_hex(key));
    }
    match reader::get(store, key, ts, &bypass, &access, false, false) {
        Ok(Some(v)) => println!("result value={}", value_hex(v.value)),
        Ok(None) => println!("result absent"),
        Err(e) => println!("result {}", category(e)),
    }
}
fn main() {
    println!("port pin=a1fdd6a59bb9c8a282c15677e1894501a52425cf engine=decoded-store durability=applied-memory bytes=not-implemented decoded=fixture-identities");
    if std::env::args().any(|arg| arg == "--adversarial") { return adversarial(); }
    let mut e = Store::new();
    prepare(&mut e, "primary", 112, 112, 10, 0, Some(2));
    prepare(&mut e, "secondary-long", 115, 112, 10, 0, Some(3));
    read_si(&e, "before-start", 115, 9, vec![]);
    read_si(&e, "unresolved", 115, 12, vec![]);
    decide(&mut e, "commit-primary", 112, 10, Some(20));
    read_si(&e, "secondary-still-locked", 115, 20, vec![]);
    let w = e.get_write(112, 20).expect("primary commit applied");
    assert!(w.start_ts == 10 && w.kind == Kind::Put);
    println!("authority primary=70 start=10 commit=20 source=applied-write-cf");
    read_si(&e, "known-commit-read-through", 115, 20, vec![10]);
    state(&e, "after-read-through-no-apply");
    decide(&mut e, "commit-secondary", 115, 10, Some(20));
    decide(&mut e, "duplicate-same", 112, 10, Some(20));
    decide(&mut e, "duplicate-different", 112, 10, Some(21));
    read_si(&e, "before-commit", 115, 19, vec![]);
    read_si(&e, "at-commit", 115, 20, vec![]);
    decide(&mut e, "rollback-before-prewrite", 114, 30, None);
    prepare(&mut e, "prewrite-after-rollback", 114, 114, 30, 0, Some(4));
    decide(&mut e, "commit-after-rollback", 114, 30, Some(40));
    prepare(&mut e, "min-commit", 109, 109, 40, 50, Some(5));
    read_si(&e, "min-future-read", 109, 45, vec![]);
    decide(&mut e, "min-expired", 109, 40, Some(45));
    decide(&mut e, "min-valid", 109, 40, Some(50));
    prepare(&mut e, "neutral-lock", 112, 112, 60, 0, None);
    read_si(&e, "neutral-pending", 112, 65, vec![]);
    decide(&mut e, "neutral-commit", 112, 60, Some(70));
    read_si(&e, "neutral-committed", 112, 70, vec![]);
    prepare(&mut e, "empty-value", 101, 101, 80, 0, Some(0));
    decide(&mut e, "empty-commit", 101, 80, Some(90));
    read_si(&e, "empty-read", 101, 90, vec![]);
    prepare(&mut e, "max-short", 104, 104, 100, 0, Some(6));
    decide(&mut e, "max-short-commit", 104, 100, Some(110));
    read_si(&e, "max-short-read", 104, 110, vec![]);
}

fn collect(store: &mut Store, label: &str, key: u64, safe: u64) -> gc::GcInfo {
    println!("action {label} gc key={} safe={safe}", key_hex(key));
    let mut txn = MvccTxn::new(0,ConcurrencyManager::new(safe));
    // Every fixture key is one byte: native memcomparable encoding is nine bytes.
    let info = gc::collect(&mut txn,store,key,safe,9,0);
    println!("result gc found={} deleted={} completed={} bytes={}",
        info.found_versions,info.deleted_versions,info.is_completed,info.write_size);
    apply(store,txn,true);
    info
}

fn push_status(store: &mut Store, label: &str, key: u64, start: u64, caller: u64) -> u64 {
    println!("action {label} status key={} start={start} caller={caller}", key_hex(key));
    let mut txn = MvccTxn::new(start,ConcurrencyManager::new(caller));
    let out = commands::command_check_txn_status(&mut txn,store,key,caller,caller,true,false);
    let floor = match out.result {
        Ok((TxnStatus::Uncommitted { lock, min_commit_ts_pushed },_)) => {
            assert!(min_commit_ts_pushed);
            assert_eq!(lock.start_ts,start);
            println!("result uncommitted start={} minimum={} pushed={min_commit_ts_pushed}",
                lock.start_ts,lock.min_commit_ts);
            lock.min_commit_ts
        },
        _ => panic!("expected pushed primary reply"),
    };
    apply(store,txn,out.publish);
    floor
}

fn seed_put(store: &mut Store, key: u64, start: u64, end: u64) {
    let props = TransactionProperties {
        start_ts: start, primary: key, txn_size: 2, lock_ttl: 0, min_commit_ts: 0,
        need_old_value: false, is_retry_request: false, assertion_level: AssertionLevel::Off,
        txn_source: 0, skip_constraint_check: false, last_change_enabled: true,
    };
    let mutation = Mutation { key, kind: MutationKind::Put, value: 2, short: true, assertion: Assertion::None };
    let mut txn = MvccTxn::new(start,ConcurrencyManager::new(start));
    prewrite::prewrite(&mut txn,store,props,mutation)
        .unwrap_or_else(|error| panic!("seed prewrite: {}", category(error)));
    store.apply_atomically(&txn.modifies);
    let mut txn = MvccTxn::new(start,ConcurrencyManager::new(start));
    decision::commit(&mut txn,store,key,end)
        .unwrap_or_else(|error| panic!("seed commit: {}", category(error)));
    store.apply_atomically(&txn.modifies);
}

fn adversarial() {
    let mut e = Store::new();
    prepare(&mut e,"receipt-old",115,115,10,0,Some(2));
    decide(&mut e,"receipt-old-commit",115,10,Some(20));
    prepare(&mut e,"receipt-primary",112,112,120,130,Some(5));
    prepare(&mut e,"receipt-secondary",115,112,120,130,Some(3));
    assert_eq!(push_status(&mut e,"receipt-push",112,120,140),141);
    decide(&mut e,"receipt-primary-decided",112,120,Some(200));
    read_bypass(&e,"delayed-reply-after-commit",115,140,vec![120],vec![]);
    read_si(&e,"wrong-snapshot-still-locked",115,210,vec![]);
    read_si(&e,"wrong-snapshot-authentic-access",115,210,vec![120]);
    decide(&mut e,"receipt-secondary-decided",115,120,Some(200));
    prepare(&mut e,"abort-receipt-primary",112,112,220,230,Some(5));
    prepare(&mut e,"abort-receipt-secondary",115,112,220,230,Some(5));
    assert_eq!(push_status(&mut e,"abort-receipt-push",112,220,240),241);
    decide(&mut e,"abort-receipt-decided",112,220,None);
    read_bypass(&e,"delayed-reply-after-abort",115,240,vec![220],vec![]);
    decide(&mut e,"abort-receipt-secondary-clean",115,220,None);

    let mut e = Store::new();
    prepare(&mut e,"gc-old-long",100,100,5,0,Some(3));
    decide(&mut e,"gc-old-commit",100,5,Some(10));
    prepare_kind(&mut e,"gc-delete",100,100,15,0,None,true);
    decide(&mut e,"gc-delete-commit",100,15,Some(20));
    prepare(&mut e,"gc-live-neutral",100,100,25,0,None);
    let info = collect(&mut e,"gc-target-collected",100,20);
    assert!(info.is_completed && info.deleted_versions == 2);
    decide(&mut e,"gc-neutral-after-target-removal",100,25,Some(30));
    read_si(&e,"gc-missing-target-read",100,35,vec![]);

    prepare(&mut e,"gc-active-old-long",103,103,5,0,Some(3));
    decide(&mut e,"gc-active-old-commit",103,5,Some(10));
    prepare_kind(&mut e,"gc-active-delete",103,103,15,0,None,true);
    decide(&mut e,"gc-active-delete-commit",103,15,Some(20));
    prepare(&mut e,"gc-active-long",103,103,25,0,Some(3));
    collect(&mut e,"gc-active-payload-preserved",103,20);
    decide(&mut e,"gc-active-commit",103,25,Some(40));
    read_si(&e,"gc-active-value-read",103,45,vec![]);

    let mut e = Store::new();
    for i in 0..1600 { seed_put(&mut e,103,2*i+1,2*i+2); }
    prepare_kind(&mut e,"gc-cutoff-delete",103,103,3201,0,None,true);
    decide(&mut e,"gc-cutoff-delete-commit",103,3201,Some(3202));
    let first = collect(&mut e,"gc-cutoff-first",103,3202);
    assert!(!first.is_completed && first.found_versions == 1492 && first.deleted_versions == 1490);
    read_si(&e,"gc-cutoff-tombstone-read",103,3500,vec![]);
    let second = collect(&mut e,"gc-cutoff-second",103,3202);
    assert!(second.is_completed && second.found_versions == 111 && second.deleted_versions == 111);
    read_si(&e,"gc-cutoff-completed-read",103,3500,vec![]);

    let mut e = Store::new();
    for i in 0..1490 { seed_put(&mut e,103,2*i+1,2*i+2); }
    prepare_kind(&mut e,"gc-eof-limit-delete",103,103,2981,0,None,true);
    decide(&mut e,"gc-eof-limit-delete-commit",103,2981,Some(2982));
    let info = collect(&mut e,"gc-eof-limit-complete",103,2982);
    assert!(info.is_completed && info.found_versions == 1491 && info.deleted_versions == 1491);
    assert_eq!(info.write_size,32802);
    read_si(&e,"gc-eof-limit-read",103,3500,vec![]);

    // Local retirement counterexample; this intentionally bypasses client expiry.
    let mut e = Store::new();
    decide(&mut e,"retired-primary-rollback",114,30,None);
    collect(&mut e,"retired-primary-gc",114,40);
    prepare(&mut e,"retired-primary-late-prewrite",114,114,30,0,Some(4));
    decide(&mut e,"retired-primary-late-commit",114,30,Some(50));
    read_si(&e,"retired-primary-visible",114,60,vec![]);
}

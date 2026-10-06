//! Executable decoded conformance driver, not a proof root or a raw-byte codec.
#![allow(non_snake_case, dead_code, unused_imports)]
#[path = "../../../src/protocol/TiKV/mod.rs"]
pub mod tikv_protocol;
#[path = "../../../src/ports/tikv/mod.rs"]
pub mod tikv_port;
pub mod protocol { pub use crate::tikv_protocol as TiKV; }
pub mod ports { pub use crate::tikv_port as tikv; }

use ports::tikv::{decision, prewrite, reader};
use ports::tikv::storage::{ConcurrencyManager, Kind, LastChange, Lock, Modify, MvccTxn, Store, Write};
use ports::tikv::types::{Assertion, AssertionLevel, Error, Mutation, MutationKind, TransactionProperties};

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
const KEYS: &[u64] = &[b'e' as u64, b'h' as u64, b'm' as u64, b'p' as u64, b'r' as u64, b's' as u64];
const TIMES: &[u64] = &[110, 100, 90, 80, 70, 60, 50, 45, 40, 30, 21, 20, 10];
fn state(store: &Store, phase: &str) {
    println!("state {phase}");
    let mut values = Vec::new();
    let mut locks = Vec::new();
    let mut writes = Vec::new();
    for &key in KEYS {
        if let Some(lock) = store.get_lock(key) { locks.push((key, lock)); }
        for &ts in TIMES {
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
    if let Some(ts) = ts { assert!(TIMES.contains(&ts), "timestamp outside fixture observation domain"); }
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
    println!("action {label} prewrite key={} primary={} start={start} min={min} value={}", key_hex(key), key_hex(primary), opt_hex(value));
    let mut txn = MvccTxn::new(start, ConcurrencyManager::new(start));
    let props = TransactionProperties {
        start_ts: start, primary, txn_size: 2, lock_ttl: 0, min_commit_ts: min,
        need_old_value: false, is_retry_request: false, assertion_level: AssertionLevel::Off,
        txn_source: 0, skip_constraint_check: false, last_change_enabled: true,
    };
    let mutation = Mutation {
        key, kind: if value.is_some() { MutationKind::Put } else { MutationKind::Lock },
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
    println!("action {label} si-read key={} ts={ts} access={access:?}", key_hex(key));
    match reader::get(store, key, ts, &vec![], &access, false, false) {
        Ok(Some(v)) => println!("result value={}", value_hex(v.value)),
        Ok(None) => println!("result absent"),
        Err(e) => println!("result {}", category(e)),
    }
}
fn main() {
    println!("port pin=a1fdd6a59bb9c8a282c15677e1894501a52425cf engine=decoded-store durability=applied-memory bytes=not-implemented decoded=fixture-identities");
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

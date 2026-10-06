// Native TiKV reference: TestEngineBuilder's RocksEngine with stable snapshots.
// raw-* records are exact upstream codec bytes. decoded-* are projections only.
use concurrency_manager::ConcurrencyManager;
use engine_traits::{IterOptions, CF_DEFAULT, CF_LOCK, CF_WRITE};
use kvproto::kvrpcpb::{Assertion, AssertionLevel, Context, IsolationLevel,
    PrewriteRequestPessimisticAction::SkipPessimisticCheck};
use tikv::storage::kv::TestEngineBuilder;
use tikv::storage::mvcc::{self, MvccTxn, SnapshotReader};
use tikv::storage::txn::{self, cleanup, commit, prewrite, CommitKind,
    SnapshotStore, Store, TransactionKind, TransactionProperties};
use tikv_kv::{Engine, Iterator, Modify, RocksEngine, Snapshot, Statistics, WriteData};
use txn_types::{Key, Lock, Mutation, TimeStamp, TsSet, WriteRef, WriteType};

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes { write!(&mut s, "{b:02x}").unwrap(); }
    s
}
fn opt_hex(bytes: Option<&[u8]>) -> String {
    bytes.map(hex).unwrap_or_else(|| "none".into())
}
fn category(e: &mvcc::Error) -> &'static str {
    use mvcc::ErrorInner::*;
    match e.0.as_ref() {
        KeyIsLocked(_) => "locked",
        TxnLockNotFound { .. } => "txn-lock-not-found",
        WriteConflict { .. } => "write-conflict",
        CommitTsExpired { .. } => "commit-ts-expired",
        Committed { .. } => "already-committed",
        _ => panic!("unexpected native error: {e:?}"),
    }
}
fn record(cf: &str, key: &Key, value: &[u8]) {
    println!("raw-record cf={cf} key={} value={}", hex(key.as_encoded()), hex(value));
    if cf == CF_LOCK {
        let l = Lock::parse(value).unwrap();
        let (change_ts, versions) = l.last_change.to_parts();
        println!("decoded-lock raw-key={} kind={:?} primary={} start={} ttl={} min={} size={} short={} last-change={}:{} txn-source={}",
            hex(&key.to_raw().unwrap()), l.lock_type, hex(&l.primary), l.ts.into_inner(),
            l.ttl, l.min_commit_ts.into_inner(), l.txn_size, opt_hex(l.short_value.as_deref()),
            change_ts.into_inner(), versions, l.txn_source);
    } else if cf == CF_WRITE {
        let w = WriteRef::parse(value).unwrap();
        let (change_ts, versions) = w.last_change.to_parts();
        println!("decoded-write raw-key={} commit={} kind={:?} start={} protected={} short={} overlapped={} last-change={}:{} gc-fence={} txn-source={}",
            hex(&key.clone().truncate_ts().unwrap().to_raw().unwrap()),
            key.decode_ts().unwrap().into_inner(), w.write_type, w.start_ts.into_inner(),
            w.is_protected(), opt_hex(w.short_value), w.has_overlapped_rollback,
            change_ts.into_inner(), versions,
            w.gc_fence.map(|ts| ts.into_inner().to_string()).unwrap_or_else(|| "none".into()),
            w.txn_source);
    } else {
        println!("decoded-default raw-key={} start={} value={}",
            hex(&key.clone().truncate_ts().unwrap().to_raw().unwrap()),
            key.decode_ts().unwrap().into_inner(), hex(value));
    }
}
fn state(engine: &mut RocksEngine, phase: &str) {
    println!("state {phase}");
    let snapshot = engine.snapshot(Default::default()).unwrap();
    for cf in [CF_DEFAULT, CF_LOCK, CF_WRITE] {
        // Total-order iteration exposes the exact native CF records. Count and
        // emit from the same stable snapshot without buffering copied records.
        let mut iter = snapshot.iter(cf, IterOptions::new(None, None, false)).unwrap();
        let mut count = 0;
        let mut valid = iter.seek_to_first().unwrap();
        while valid {
            count += 1;
            valid = iter.next().unwrap();
        }
        println!("cf {cf} count={count}");
        valid = iter.seek_to_first().unwrap();
        while valid {
            record(cf, &Key::from_encoded_slice(iter.key()), iter.value());
            valid = iter.next().unwrap();
        }
    }
}
fn apply(engine: &mut RocksEngine, txn: MvccTxn, ok: bool) {
    let modifies = txn.into_modifies();
    println!("staged count={}", modifies.len());
    for (i, m) in modifies.iter().enumerate() {
        match m {
            Modify::Put(cf, k, v) => {
                println!("raw-modify index={i} op=put cf={cf} key={} value={}", hex(k.as_encoded()), hex(v));
                println!("decoded-modify index={i} op=put cf={cf}");
                record(cf, k, v);
            }
            Modify::Delete(cf, k) => {
                println!("raw-modify index={i} op=delete cf={cf} key={}", hex(k.as_encoded()));
                if *cf == CF_LOCK {
                    println!("decoded-modify index={i} op=delete cf={cf} raw-key={}",
                        hex(&k.to_raw().unwrap()));
                } else {
                    println!("decoded-modify index={i} op=delete cf={cf} raw-key={} ts={}",
                        hex(&k.clone().truncate_ts().unwrap().to_raw().unwrap()),
                        k.decode_ts().unwrap().into_inner());
                }
            }
            _ => panic!("nonclassic modification"),
        }
    }
    state(engine, "before-apply");
    if ok && !modifies.is_empty() {
        engine.write(&Context::default(), WriteData::from_modifies(modifies)).unwrap();
        println!("apply written");
    } else {
        println!("apply {}", if ok { "empty" } else { "discarded-error" });
    }
    // Applied engine state only: no flush/reopen or crash-durability claim.
    state(engine, "after-apply");
}
fn prepare(engine: &mut RocksEngine, label: &str, raw: &[u8], primary: &[u8],
           start: u64, min: u64, value: Option<&[u8]>) {
    println!("action {label} prewrite key={} primary={} start={start} min={min} value={}",
        hex(raw), hex(primary), opt_hex(value));
    let ts = TimeStamp::new(start);
    let snapshot = engine.snapshot(Default::default()).unwrap();
    let mut reader = SnapshotReader::new(ts, snapshot, true);
    let mut txn = MvccTxn::new(ts, ConcurrencyManager::new(ts));
    let mutation = match value {
        Some(v) => Mutation::Put((Key::from_raw(raw), v.to_vec()), Assertion::None),
        None => Mutation::Lock(Key::from_raw(raw), Assertion::None),
    };
    let res = prewrite(&mut txn, &mut reader, &TransactionProperties {
        start_ts: ts, kind: TransactionKind::Optimistic(false), commit_kind: CommitKind::TwoPc,
        primary, txn_size: 2, lock_ttl: 0, min_commit_ts: min.into(), need_old_value: false,
        is_retry_request: false, assertion_level: AssertionLevel::Off, txn_source: 0,
    }, mutation, &None, SkipPessimisticCheck, None);
    match &res {
        Ok((min, _)) => println!("result ok min={}", min.into_inner()),
        Err(e) => println!("result {}", category(e)),
    }
    drop(reader);
    apply(engine, txn, res.is_ok());
}
fn decide(engine: &mut RocksEngine, label: &str, raw: &[u8], start: u64, end: Option<u64>) {
    println!("action {label} {} key={} start={start} commit={}",
        if end.is_some() { "commit" } else { "cleanup" }, hex(raw), end.unwrap_or(0));
    let ts = TimeStamp::new(start);
    let snapshot = engine.snapshot(Default::default()).unwrap();
    let mut reader = SnapshotReader::new(ts, snapshot, true);
    let mut txn = MvccTxn::new(ts, ConcurrencyManager::new(ts));
    let res = match end {
        Some(c) => commit(&mut txn, &mut reader, Key::from_raw(raw), c.into()),
        None => cleanup(&mut txn, &mut reader, Key::from_raw(raw), TimeStamp::zero(), true),
    };
    match &res {
        Ok(Some(l)) => println!("result ok released={} start={} commit={} pessimistic={}",
            hex(&l.key.to_raw().unwrap()), l.start_ts.into_inner(), l.commit_ts.into_inner(), l.pessimistic),
        Ok(None) => println!("result ok released=none"),
        Err(e) => println!("result {}", category(e)),
    }
    drop(reader);
    apply(engine, txn, res.is_ok());
}
fn read_si(engine: &mut RocksEngine, label: &str, raw: &[u8], ts: u64, access: Vec<u64>) {
    println!("action {label} si-read key={} ts={ts} access={access:?}", hex(raw));
    let snapshot = engine.snapshot(Default::default()).unwrap();
    let store = SnapshotStore::new(snapshot, ts.into(), IsolationLevel::Si, true,
        TsSet::default(), TsSet::from_u64s(access), false);
    match store.get(&Key::from_raw(raw), &mut Statistics::default()) {
        Ok(Some(v)) => println!("result value={}", hex(&v)),
        Ok(None) => println!("result absent"),
        Err(e) => match e.0.as_ref() {
            txn::ErrorInner::Mvcc(e) => println!("result {}", category(e)),
            _ => panic!("unexpected SI error: {e:?}"),
        },
    }
}
fn main() {
    println!("reference pin=a1fdd6a59bb9c8a282c15677e1894501a52425cf engine=upstream-rocksdb durability=applied-engine bytes=upstream-exact decoded=projection");
    // Uses pinned DbConfig CF options, including the write-CF timestamp-suffix
    // prefix extractor required by PointGetter's prefix seeks.
    let mut e = TestEngineBuilder::new().build().unwrap();
    prepare(&mut e, "primary", b"p", b"p", 10, 0, Some(b"v"));
    prepare(&mut e, "secondary-long", b"s", b"p", 10, 0, Some(&[b'x'; 256]));
    read_si(&mut e, "before-start", b"s", 9, vec![]);
    read_si(&mut e, "unresolved", b"s", 12, vec![]);
    decide(&mut e, "commit-primary", b"p", 10, Some(20));
    read_si(&mut e, "secondary-still-locked", b"s", 20, vec![]);
    // Authoritative primary outcome is read from actual applied write-CF bytes.
    // access_locks is an external resolver decision, not discovery by PointGetter.
    {
        let snapshot = e.snapshot(Default::default()).unwrap();
        let key = Key::from_raw(b"p").append_ts(20.into());
        let value = snapshot.get_cf(CF_WRITE, &key).unwrap().expect("primary commit applied");
        let w = WriteRef::parse(&value).unwrap();
        assert_eq!(w.start_ts, 10.into());
        assert_eq!(w.write_type, WriteType::Put);
        println!("authority primary=70 start=10 commit=20 source=applied-write-cf");
    }
    read_si(&mut e, "known-commit-read-through", b"s", 20, vec![10]);
    state(&mut e, "after-read-through-no-apply");
    decide(&mut e, "commit-secondary", b"s", 10, Some(20));
    decide(&mut e, "duplicate-same", b"p", 10, Some(20));
    decide(&mut e, "duplicate-different", b"p", 10, Some(21));
    read_si(&mut e, "before-commit", b"s", 19, vec![]);
    read_si(&mut e, "at-commit", b"s", 20, vec![]);
    decide(&mut e, "rollback-before-prewrite", b"r", 30, None);
    prepare(&mut e, "prewrite-after-rollback", b"r", b"r", 30, 0, Some(b"r"));
    decide(&mut e, "commit-after-rollback", b"r", 30, Some(40));
    prepare(&mut e, "min-commit", b"m", b"m", 40, 50, Some(b"m"));
    read_si(&mut e, "min-future-read", b"m", 45, vec![]);
    decide(&mut e, "min-expired", b"m", 40, Some(45));
    decide(&mut e, "min-valid", b"m", 40, Some(50));
    prepare(&mut e, "neutral-lock", b"p", b"p", 60, 0, None);
    read_si(&mut e, "neutral-pending", b"p", 65, vec![]);
    decide(&mut e, "neutral-commit", b"p", 60, Some(70));
    read_si(&mut e, "neutral-committed", b"p", 70, vec![]);
    prepare(&mut e, "empty-value", b"e", b"e", 80, 0, Some(b""));
    decide(&mut e, "empty-commit", b"e", 80, Some(90));
    read_si(&mut e, "empty-read", b"e", 90, vec![]);
    prepare(&mut e, "max-short", b"h", b"h", 100, 0, Some(&[b'y'; 255]));
    decide(&mut e, "max-short-commit", b"h", 100, Some(110));
    read_si(&mut e, "max-short-read", b"h", 110, vec![]);
}

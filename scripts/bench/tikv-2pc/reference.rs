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
use tikv::storage::txn::commands::{CheckTxnStatus, WriteCommand, WriteContext};
use tikv::storage::txn::txn_status_cache::TxnStatusCache;
use tikv::storage::lock_manager::MockLockManager;
use tikv::storage::{ProcessResult, TxnStatus};
// Test-only utility from server/gc_worker/compaction_filter.rs; runs the real
// WriteCompactionFilter over a manual write-CF compaction.
#[cfg(feature = "failpoints")]
use tikv::server::gc_worker::compaction_filter::test_utils::{TestGcRunner, gc_by_compact};
use engine_traits::{MiscExt, SyncMutable};
use tikv_util::deadline::Deadline;
use std::sync::Arc;
use std::time::Duration;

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
// Labeled counters from `server/gc_worker/compaction_filter.rs`; these are
// process-cumulative so deltas between two compactions identify which pass ran.
fn report_gc_metrics() {
    use tikv::server::gc_worker::compaction_filter::{
        GC_COMPACTION_FILTERED, GC_COMPACTION_FILTER_MVCC_DELETION_MET,
        GC_COMPACTION_FILTER_MVCC_DELETION_WASTED, GC_COMPACTION_FILTER_PERFORM,
        GC_COMPACTION_FILTER_SKIP, GC_COMPACTION_MVCC_ROLLBACK,
    };
    println!("compaction-metric performed={} skipped={} filtered={} rollback={} deletion-met={} deletion-wasted={}",
        GC_COMPACTION_FILTER_PERFORM.with_label_values(&["txn"]).get(),
        GC_COMPACTION_FILTER_SKIP.with_label_values(&["txn"]).get(),
        GC_COMPACTION_FILTERED.with_label_values(&["txn"]).get(),
        GC_COMPACTION_MVCC_ROLLBACK.with_label_values(&["txn"]).get(),
        GC_COMPACTION_FILTER_MVCC_DELETION_MET.with_label_values(&["txn"]).get(),
        GC_COMPACTION_FILTER_MVCC_DELETION_WASTED.with_label_values(&["txn"]).get());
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
    apply_modifies(engine, txn.into_modifies(), ok);
}
fn apply_modifies(engine: &mut RocksEngine, modifies: Vec<Modify>, ok: bool) {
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
    prepare_kind(engine,label,raw,primary,start,min,value,false);
}
fn prepare_kind(engine: &mut RocksEngine, label: &str, raw: &[u8], primary: &[u8],
                start: u64, min: u64, value: Option<&[u8]>, delete: bool) {
    println!("action {label} prewrite key={} primary={} start={start} min={min} value={}",
        hex(raw), hex(primary), opt_hex(value));
    let ts = TimeStamp::new(start);
    let snapshot = engine.snapshot(Default::default()).unwrap();
    let mut reader = SnapshotReader::new(ts, snapshot, true);
    let mut txn = MvccTxn::new(ts, ConcurrencyManager::new(ts));
    let mutation = if delete { Mutation::Delete(Key::from_raw(raw), Assertion::None) } else {
        match value {
            Some(v) => Mutation::Put((Key::from_raw(raw), v.to_vec()), Assertion::None),
            None => Mutation::Lock(Key::from_raw(raw), Assertion::None),
        }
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
    read_bypass(engine,label,raw,ts,vec![],access);
}
fn read_bypass(engine: &mut RocksEngine, label: &str, raw: &[u8], ts: u64,
               bypass: Vec<u64>, access: Vec<u64>) {
    if bypass.is_empty() {
        println!("action {label} si-read key={} ts={ts} access={access:?}", hex(raw));
    } else {
        println!("action {label} si-read key={} ts={ts} access={access:?} bypass={bypass:?}", hex(raw));
    }
    let snapshot = engine.snapshot(Default::default()).unwrap();
    let store = SnapshotStore::new(snapshot, ts.into(), IsolationLevel::Si, true,
        TsSet::from_u64s(bypass), TsSet::from_u64s(access), false);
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
    tikv_util::logger::init_log(
        tikv_util::logger::text_format(std::io::stderr(), true),
        slog::Level::Debug, true, true, vec![], 0).unwrap();
    println!("reference pin=a1fdd6a59bb9c8a282c15677e1894501a52425cf engine=upstream-rocksdb durability=applied-engine bytes=upstream-exact decoded=projection");
    if std::env::args().any(|arg| arg == "--adversarial") { return adversarial(); }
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

fn collect(engine: &mut RocksEngine, label: &str, raw: &[u8], safe: u64) -> mvcc::GcInfo {
    println!("action {label} gc key={} safe={safe}", hex(raw));
    let snapshot = engine.snapshot(Default::default()).unwrap();
    let mut reader = mvcc::MvccReader::new(snapshot, None, true);
    let mut txn = MvccTxn::new(TimeStamp::zero(), ConcurrencyManager::new(safe.into()));
    let info = txn::gc(&mut txn, &mut reader, Key::from_raw(raw), safe.into()).unwrap();
    println!("result gc found={} deleted={} completed={} bytes={}",
        info.found_versions, info.deleted_versions, info.is_completed, txn.write_size());
    drop(reader);
    apply(engine, txn, true);
    info
}

fn push_status(engine: &mut RocksEngine, label: &str, raw: &[u8],
               start: u64, caller: u64) -> u64 {
    println!("action {label} status key={} start={start} caller={caller}", hex(raw));
    let snapshot = engine.snapshot(Default::default()).unwrap();
    let command = CheckTxnStatus {
        ctx: Context::default(), primary_key: Key::from_raw(raw), lock_ts: start.into(),
        caller_start_ts: caller.into(), current_ts: caller.into(),
        rollback_if_not_exist: false, force_sync_commit: false,
        resolving_pessimistic_lock: false, verify_is_primary: true,
        deadline: Deadline::from_now(Duration::from_secs(60)),
    };
    let result = command.process_write(snapshot, WriteContext {
        lock_mgr: &MockLockManager::new(), concurrency_manager: ConcurrencyManager::new(caller.into()),
        extra_op: Default::default(), statistics: &mut Statistics::default(),
        async_apply_prewrite: false, raw_ext: None,
        txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
    }).unwrap();
    let floor = match result.pr {
        ProcessResult::TxnStatus { txn_status: TxnStatus::Uncommitted { lock, min_commit_ts_pushed } } => {
            assert!(min_commit_ts_pushed);
            assert_eq!(lock.ts.into_inner(), start);
            println!("result uncommitted start={} minimum={} pushed={min_commit_ts_pushed}",
                lock.ts.into_inner(), lock.min_commit_ts.into_inner());
            lock.min_commit_ts.into_inner()
        },
        other => panic!("expected pushed primary reply: {other:?}"),
    };
    apply_modifies(engine, result.to_be_write.modifies, true);
    floor
}

// Build the cutoff history through the original actions, not injected CF bytes.
fn seed_put(engine: &mut RocksEngine, raw: &[u8], start: u64, end: u64) {
    let ts = TimeStamp::new(start);
    let snapshot = engine.snapshot(Default::default()).unwrap();
    let mut reader = SnapshotReader::new(ts, snapshot, true);
    let mut txn = MvccTxn::new(ts, ConcurrencyManager::new(ts));
    prewrite(&mut txn, &mut reader, &TransactionProperties {
        start_ts: ts, kind: TransactionKind::Optimistic(false), commit_kind: CommitKind::TwoPc,
        primary: raw, txn_size: 2, lock_ttl: 0, min_commit_ts: TimeStamp::zero(),
        need_old_value: false, is_retry_request: false, assertion_level: AssertionLevel::Off,
        txn_source: 0,
    }, Mutation::Put((Key::from_raw(raw), b"v".to_vec()), Assertion::None),
       &None, SkipPessimisticCheck, None).unwrap();
    drop(reader);
    engine.write(&Context::default(), WriteData::from_modifies(txn.into_modifies())).unwrap();
    let snapshot = engine.snapshot(Default::default()).unwrap();
    let mut reader = SnapshotReader::new(ts, snapshot, true);
    let mut txn = MvccTxn::new(ts, ConcurrencyManager::new(ts));
    commit(&mut txn, &mut reader, Key::from_raw(raw), end.into()).unwrap();
    drop(reader);
    engine.write(&Context::default(), WriteData::from_modifies(txn.into_modifies())).unwrap();
}

fn compact_gc(engine: &mut RocksEngine, label: &str, raw: &[u8], safe: u64) -> Option<()> {
    #[cfg(feature = "failpoints")]
    {
        println!("action {label} compaction-gc key={} safe={safe}", hex(raw));
        // The upstream fixtures flush first so the filter sees real SST input;
        // a memtable-only compact range can skip the compaction entirely.
        engine
            .get_rocksdb()
            .flush_cf(CF_WRITE, true)
            .expect("flush write cf");
        // The filter mutates write/default CF directly; no staged MvccTxn batch.
        println!("staged count=0");
        // Deterministic filter creation: a sub-1.0 ratio satisfies the
        // `check_need_gc` entry branch unconditionally, so a sparse fixture
        // still gets a WriteCompactionFilter instead of being skipped.
        let mut runner = TestGcRunner::new(safe);
        runner.ratio_threshold = Some(0.9);
        let db = engine.get_rocksdb();
        // NB: no `delete_cf("write", ..)` insert here, unlike the upstream
        // `gc_by_compact` helper: that synthetic tombstone lacks a MVCC
        // suffix, poisons `MvccPropertiesCollector` (min_ts stays MAX), and
        // `check_need_gc` then wrongly skips the whole compaction.
        runner.gc(&db);
        report_gc_metrics();
        println!("apply written");
        state(engine, "after-apply");
        Some(())
    }
    #[cfg(not(feature = "failpoints"))]
    {
        let _ = (engine, label, raw, safe);
        None
    }
}

fn adversarial() {
    let mut e = TestEngineBuilder::new().build().unwrap();
    prepare(&mut e,"receipt-old",b"s",b"s",10,0,Some(b"v"));
    decide(&mut e,"receipt-old-commit",b"s",10,Some(20));
    prepare(&mut e,"receipt-primary",b"p",b"p",120,130,Some(b"m"));
    prepare(&mut e,"receipt-secondary",b"s",b"p",120,130,Some(&[b'x';256]));
    let floor = push_status(&mut e,"receipt-push",b"p",120,140);
    assert_eq!(floor,141);
    decide(&mut e,"receipt-primary-decided",b"p",120,Some(200));
    read_bypass(&mut e,"delayed-reply-after-commit",b"s",140,vec![120],vec![]);
    read_si(&mut e,"wrong-snapshot-still-locked",b"s",210,vec![]);
    read_si(&mut e,"wrong-snapshot-authentic-access",b"s",210,vec![120]);
    decide(&mut e,"receipt-secondary-decided",b"s",120,Some(200));
    prepare(&mut e,"abort-receipt-primary",b"p",b"p",220,230,Some(b"m"));
    prepare(&mut e,"abort-receipt-secondary",b"s",b"p",220,230,Some(b"m"));
    assert_eq!(push_status(&mut e,"abort-receipt-push",b"p",220,240),241);
    decide(&mut e,"abort-receipt-decided",b"p",220,None);
    read_bypass(&mut e,"delayed-reply-after-abort",b"s",240,vec![220],vec![]);
    decide(&mut e,"abort-receipt-secondary-clean",b"s",220,None);

    let mut e = TestEngineBuilder::new().build().unwrap();
    prepare(&mut e,"gc-old-long",b"d",b"d",5,0,Some(&[b'x';256]));
    decide(&mut e,"gc-old-commit",b"d",5,Some(10));
    prepare_kind(&mut e,"gc-delete",b"d",b"d",15,0,None,true);
    decide(&mut e,"gc-delete-commit",b"d",15,Some(20));
    prepare(&mut e,"gc-live-neutral",b"d",b"d",25,0,None);
    let info = collect(&mut e,"gc-target-collected",b"d",20);
    assert!(info.is_completed && info.deleted_versions == 2);
    decide(&mut e,"gc-neutral-after-target-removal",b"d",25,Some(30));
    read_si(&mut e,"gc-missing-target-read",b"d",35,vec![]);

    prepare(&mut e,"gc-active-old-long",b"g",b"g",5,0,Some(&[b'x';256]));
    decide(&mut e,"gc-active-old-commit",b"g",5,Some(10));
    prepare_kind(&mut e,"gc-active-delete",b"g",b"g",15,0,None,true);
    decide(&mut e,"gc-active-delete-commit",b"g",15,Some(20));
    prepare(&mut e,"gc-active-long",b"g",b"g",25,0,Some(&[b'x';256]));
    collect(&mut e,"gc-active-payload-preserved",b"g",20);
    decide(&mut e,"gc-active-commit",b"g",25,Some(40));
    read_si(&mut e,"gc-active-value-read",b"g",45,vec![]);

    let mut e = TestEngineBuilder::new().build().unwrap();
    for i in 0..1600 { seed_put(&mut e,b"g",2*i+1,2*i+2); }
    prepare_kind(&mut e,"gc-cutoff-delete",b"g",b"g",3201,0,None,true);
    decide(&mut e,"gc-cutoff-delete-commit",b"g",3201,Some(3202));
    let first = collect(&mut e,"gc-cutoff-first",b"g",3202);
    assert!(!first.is_completed && first.found_versions == 1492 && first.deleted_versions == 1490);
    read_si(&mut e,"gc-cutoff-tombstone-read",b"g",3500,vec![]);
    let second = collect(&mut e,"gc-cutoff-second",b"g",3202);
    assert!(second.is_completed && second.found_versions == 111 && second.deleted_versions == 111);
    read_si(&mut e,"gc-cutoff-completed-read",b"g",3500,vec![]);

    let mut e = TestEngineBuilder::new().build().unwrap();
    for i in 0..1490 { seed_put(&mut e,b"g",2*i+1,2*i+2); }
    prepare_kind(&mut e,"gc-eof-limit-delete",b"g",b"g",2981,0,None,true);
    decide(&mut e,"gc-eof-limit-delete-commit",b"g",2981,Some(2982));
    let info = collect(&mut e,"gc-eof-limit-complete",b"g",2982);
    assert!(info.is_completed && info.found_versions == 1491 && info.deleted_versions == 1491);
    read_si(&mut e,"gc-eof-limit-read",b"g",3500,vec![]);

    // Local retirement counterexample; not claimed admissible in deployed TiDB.
    let mut e = TestEngineBuilder::new().build().unwrap();
    decide(&mut e, "retired-primary-rollback", b"r", 30, None);
    collect(&mut e, "retired-primary-gc", b"r", 40);
    prepare(&mut e, "retired-primary-late-prewrite", b"r", b"r", 30, 0, Some(b"r"));
    decide(&mut e, "retired-primary-late-commit", b"r", 30, Some(50));
    read_si(&mut e, "retired-primary-visible", b"r", 60, vec![]);

    // Same boundary through the production-compaction-filter GC path. Requires
    // `--features failpoints`; compaction fixtures live behind that gate.
    // Keys must start with the MVCC data prefix byte `z` (upstream test
    // convention `keys::validate_data_key`); otherwise the table-properties
    // collector counts errors and `check_need_gc` never sees a real minimum.
    let mut e2 = TestEngineBuilder::new().build().unwrap();
    decide(&mut e2, "compact-only-primary-rollback", b"zr", 30, None);
    if compact_gc(&mut e2, "compact-only-primary-removal", b"zr", 40).is_none() {
        eprintln!("--adversarial compaction stage requires the failpoints feature");
        return;
    }
    prepare(&mut e2, "compact-only-late-prewrite", b"zr", b"zr", 30, 0, Some(b"r"));
    decide(&mut e2, "compact-only-late-commit", b"zr", 30, Some(50));
    read_si(&mut e2, "compact-only-visible", b"zr", 60, vec![]);

    // A committed long value has no short payload; the filter must deliver the
    // default-CF delete itself, before any deferred ReadKeys path can react.
    let mut e3 = TestEngineBuilder::new().build().unwrap();
    prepare(&mut e3, "compact-old-long", b"zl", b"zl", 5, 0, Some(&[b'x'; 256]));
    decide(&mut e3, "compact-old-commit", b"zl", 5, Some(10));
    if compact_gc(&mut e3, "compact-old-removal", b"zl", 20).is_none() {
        eprintln!("--adversarial compaction stage requires the failpoints feature");
        return;
    }
    read_si(&mut e3, "compact-old-absence", b"zl", 25, vec![]);
}

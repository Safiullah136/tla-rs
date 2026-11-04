//! [DL5] Commit-path benchmark (docs/ghost-log/delta-rs/perf.md). The same file runs, as the integration test
//! `commit_bench`, on the original delta-rs, the original with the three fixes, and the fork whose commit path is the
//! verified port (scripts/bench/delta-rs/fork/make_fork.py).
//!
//! W writers append to one table concurrently, C commits each, F new files per commit, after a preload of P files.
//! Each writer commits from the snapshot its previous commit returned, so a writer that falls behind retries: its
//! commit loop reads every version it missed and runs the conflict checker against each. An append has no read
//! predicate, so its read set is every live file of its snapshot: P scales the checker's work per winning commit.
//!
//! Environment: BENCH_STORE (`memory`, `local:<dir>`, or `s3://<bucket>/<prefix>` in the S3 build), BENCH_WRITERS, BENCH_COMMITS, BENCH_FILES, BENCH_PRELOAD,
//! BENCH_REPS. Output: one `BENCH` line per repetition (wall time, commits, retries, latency percentiles).
//!
//! With BENCH_LAG=K the run is deterministic instead: C times, other writers commit K versions (untimed), then one
//! writer commits from the snapshot taken before them. That commit reads the K versions and runs the conflict checker
//! against each, with a read set of every live file. One `LAG` line per repetition (the timed commits' latency).

use std::sync::Arc;
use std::time::{Duration, Instant};

use object_store::memory::InMemory;
use url::Url;

use deltalake_core::kernel::transaction::{CommitBuilder, TableReference};
use deltalake_core::kernel::{Action, Add, DataType, PrimitiveType, StructField};
use deltalake_core::logstore::LogStoreRef;
use deltalake_core::operations::create::CreateBuilder;
use deltalake_core::protocol::{DeltaOperation, SaveMode};
use deltalake_core::{DeltaTable, DeltaTableBuilder};

fn env(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn add(path: String) -> Action {
    Action::Add(Add {
        path,
        size: 100,
        modification_time: 1,
        data_change: true,
        ..Default::default()
    })
}

fn append() -> DeltaOperation {
    DeltaOperation::Write {
        mode: SaveMode::Append,
        partition_by: None,
        predicate: None,
    }
}

fn storage(rep: usize) -> LogStoreRef {
    let spec = std::env::var("BENCH_STORE").unwrap_or_else(|_| "memory".into());
    if let Some(dir) = spec.strip_prefix("local:") {
        let dir = std::path::Path::new(dir).join(format!("t{}-{}", std::process::id(), rep));
        std::fs::create_dir_all(&dir).unwrap();
        let url = Url::from_directory_path(&dir).unwrap();
        DeltaTableBuilder::from_url(url).unwrap().build_storage().unwrap()
    } else if let Some(root) = spec.strip_prefix("s3://") {
        // A fresh table under `s3://<bucket>/<prefix>`, through delta-rs's S3 store (deltalake-aws: the default log
        // store, create-only puts as S3 conditional writes). Only the S3 build (build_bench_s3.sh, a test of
        // crates/aws) registers the handlers, on the next line; the core build has none.
        // BENCH_S3_REGISTER
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let url = Url::parse(&format!("s3://{}/t{}-{}-{}/", root.trim_end_matches('/'), std::process::id(), rep, stamp)).unwrap();
        DeltaTableBuilder::from_url(url).unwrap().build_storage().unwrap()
    } else {
        let url = Url::parse("memory:///").unwrap();
        DeltaTableBuilder::from_url(url.clone())
            .unwrap()
            .with_storage_backend(Arc::new(InMemory::new()), url)
            .build_storage()
            .unwrap()
    }
}

async fn run_once(rep: usize, writers: usize, commits: usize, files: usize, preload: usize) {
    let log_store = storage(rep);
    CreateBuilder::new()
        .with_log_store(log_store.clone())
        .with_columns([StructField::new("id", DataType::Primitive(PrimitiveType::Long), true)])
        .await
        .unwrap();
    let mut table = DeltaTable::new(log_store.clone());
    table.load().await.unwrap();
    if preload > 0 {
        let actions = (0..preload).map(|i| add(format!("p-{i}.parquet"))).collect();
        CommitBuilder::default()
            .with_actions(actions)
            .build(table.snapshot().ok().map(|s| s as &dyn TableReference), log_store.clone(), append())
            .await
            .unwrap();
        table.load().await.unwrap();
    }
    let start_version = table.version().unwrap();
    let state = table.snapshot().unwrap().clone();

    let t0 = Instant::now();
    let mut tasks = Vec::new();
    for w in 0..writers {
        let log_store = log_store.clone();
        let mut state = state.clone();
        tasks.push(tokio::spawn(async move {
            let mut lat = Vec::with_capacity(commits);
            let mut retries = 0u64;
            for c in 0..commits {
                let actions = (0..files).map(|f| add(format!("w{w}-c{c}-f{f}.parquet"))).collect();
                let t = Instant::now();
                let done = CommitBuilder::default()
                    .with_actions(actions)
                    .with_max_retries(1_000_000)
                    .build(Some(&state as &dyn TableReference), log_store.clone(), append())
                    .await
                    .unwrap();
                lat.push(t.elapsed());
                retries += done.metrics.num_retries;
                state = done.snapshot;
            }
            (lat, retries)
        }));
    }
    let mut lat: Vec<Duration> = Vec::new();
    let mut retries = 0u64;
    for t in tasks {
        let (l, r) = t.await.unwrap();
        lat.extend(l);
        retries += r;
    }
    let wall = t0.elapsed();
    table.load().await.unwrap();
    let total = writers * commits;
    assert_eq!(table.version().unwrap() - start_version, total as u64, "every commit landed once");
    lat.sort();
    let pct = |p: f64| lat[((lat.len() as f64 - 1.0) * p) as usize].as_micros();
    println!(
        "BENCH rep={rep} writers={writers} commits={commits} files={files} preload={preload} wall_ms={:.1} \
         commits_per_s={:.1} retries={retries} p50_us={} p90_us={} p99_us={}",
        wall.as_secs_f64() * 1e3,
        total as f64 / wall.as_secs_f64(),
        pct(0.5),
        pct(0.9),
        pct(0.99)
    );
}

async fn run_lag(rep: usize, lag: usize, commits: usize, files: usize, preload: usize) {
    let log_store = storage(rep);
    CreateBuilder::new()
        .with_log_store(log_store.clone())
        .with_columns([StructField::new("id", DataType::Primitive(PrimitiveType::Long), true)])
        .await
        .unwrap();
    let mut table = DeltaTable::new(log_store.clone());
    table.load().await.unwrap();
    if preload > 0 {
        let actions = (0..preload).map(|i| add(format!("p-{i}.parquet"))).collect();
        CommitBuilder::default()
            .with_actions(actions)
            .build(table.snapshot().ok().map(|s| s as &dyn TableReference), log_store.clone(), append())
            .await
            .unwrap();
        table.load().await.unwrap();
    }
    let mut stale = table.snapshot().unwrap().clone();
    let mut fresh = stale.clone();
    let mut lat = Vec::with_capacity(commits);
    for c in 0..commits {
        for k in 0..lag {
            let done = CommitBuilder::default()
                .with_actions(vec![add(format!("o-{c}-{k}.parquet"))])
                .build(Some(&fresh as &dyn TableReference), log_store.clone(), append())
                .await
                .unwrap();
            fresh = done.snapshot;
        }
        let actions = (0..files).map(|f| add(format!("w-{c}-f{f}.parquet"))).collect();
        let t = Instant::now();
        let done = CommitBuilder::default()
            .with_actions(actions)
            .build(Some(&stale as &dyn TableReference), log_store.clone(), append())
            .await
            .unwrap();
        lat.push(t.elapsed());
        assert_eq!(done.metrics.num_retries, 0, "one attempt after checking the lagged versions");
        stale = done.snapshot;
        fresh = stale.clone();
    }
    lat.sort();
    let pct = |p: f64| lat[((lat.len() as f64 - 1.0) * p) as usize].as_micros();
    let mean = lat.iter().map(|d| d.as_micros()).sum::<u128>() / lat.len() as u128;
    println!(
        "LAG rep={rep} lag={lag} commits={commits} files={files} preload={preload} mean_us={mean} p50_us={} p90_us={}",
        pct(0.5),
        pct(0.9)
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 8)]
async fn commit_bench() {
    if let Some(lag) = std::env::var("BENCH_LAG").ok().and_then(|v| v.parse().ok()) {
        for rep in 0..env("BENCH_REPS", 3) {
            run_lag(rep, lag, env("BENCH_COMMITS", 50), env("BENCH_FILES", 1), env("BENCH_PRELOAD", 0)).await;
        }
        return;
    }
    let writers = env("BENCH_WRITERS", 8);
    let commits = env("BENCH_COMMITS", 50);
    let files = env("BENCH_FILES", 1);
    let preload = env("BENCH_PRELOAD", 0);
    for rep in 0..env("BENCH_REPS", 3) {
        run_once(rep, writers, commits, files, preload).await;
    }
}

    // [DL5] Conflict-checker micro-benchmark (docs/ghost-log/delta-rs/perf.md §3), inserted into the checker's unit
    // test module of each build by add_checker_bench.py. It times `ConflictChecker::new(..).check_conflicts()` alone:
    // the read set's snapshot, the transaction and the winning commit are built outside the timed region.
    // BENCH_CHK_SECS: seconds per scenario (default 2). One `CHK` line per scenario.
    #[tokio::test]
    #[ignore]
    #[cfg(feature = "datafusion")]
    async fn dl5_checker_bench() {
        use crate::protocol::SaveMode;
        use crate::table::state::DeltaTableState;
        use std::time::{Duration, Instant};

        let secs: f64 = std::env::var("BENCH_CHK_SECS").ok().and_then(|v| v.parse().ok()).unwrap_or(2.0);
        let append = DeltaOperation::Write { mode: SaveMode::Append, partition_by: None, predicate: None };
        let delete = DeltaOperation::Delete { predicate: None };
        for p in [1_000usize, 10_000] {
            let files: Vec<Add> = (0..p).map(|_| simple_add(true, "1", "10")).collect();
            let mut setup = init_table_actions();
            setup.extend(files.iter().cloned().map(Action::Add));
            let state = DeltaTableState::from_actions(setup).await.unwrap();
            let k = p / 10;
            // K1, the benchmark's commit: an append (no read predicate: every live file is read) against a winning
            // append of one file.
            // K2, read vs remove: a transaction that read the first half and deletes one file of it, against a
            // winning DELETE of k files of the second half (`dataChange`).
            // K3, remove vs remove: a DELETE of k files, against a winning OPTIMIZE that removes k other files and adds
            // one (no `dataChange`).
            let read_half: Vec<Add> = files[..p / 2].to_vec();
            let scenarios: Vec<(&str, Vec<Action>, Vec<Action>, Option<&[Add]>, &DeltaOperation)> = vec![
                ("K1", vec![simple_add(true, "1", "10").into()], vec![simple_add(true, "1", "10").into()], None, &append),
                (
                    "K2",
                    vec![ActionFactory::remove(&files[0], true).into()],
                    files[p / 2..p / 2 + k].iter().map(|f| ActionFactory::remove(f, true).into()).collect(),
                    Some(&read_half[..]),
                    &delete,
                ),
                (
                    "K3",
                    files[..k].iter().map(|f| ActionFactory::remove(f, true).into()).collect(),
                    files[p - k..]
                        .iter()
                        .map(|f| ActionFactory::remove(f, false).into())
                        .chain(std::iter::once(simple_add(false, "1", "10").into()))
                        .collect(),
                    None,
                    &delete,
                ),
            ];
            for (name, actions, winning, read_files, op) in scenarios.iter() {
                let mut times: Vec<Duration> = Vec::new();
                let mut verdict = String::new();
                let until = Instant::now() + Duration::from_secs_f64(secs);
                while Instant::now() < until || times.len() < 5 {
                    let read_set = ConflictReadSet::from_log_data_for_test(state.snapshot().log_data());
                    let info = TransactionInfo::new(read_set, None, actions, false).with_read_files(*read_files);
                    let summary = WinningCommitSummary { actions: winning.clone(), commit_info: None };
                    let t = Instant::now();
                    let checker = ConflictChecker::new(info, summary, Some(*op));
                    let r = checker.check_conflicts();
                    times.push(t.elapsed());
                    verdict = format!("{:?}", r.is_ok());
                }
                times.sort();
                let med = times[times.len() / 2].as_nanos();
                let mean = times.iter().map(|d| d.as_nanos()).sum::<u128>() / times.len() as u128;
                println!("CHK scenario={name} p={p} k={k} ok={verdict} n={} median_ns={med} mean_ns={mean}", times.len());
            }
        }
    }

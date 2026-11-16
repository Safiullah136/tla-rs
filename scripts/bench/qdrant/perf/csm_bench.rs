
// [QD7-3] CSM micro-benchmark (docs/ghost-log/qdrant/perf.md): the time of `plan` plus `apply_actions` per consensus
// operation, in process, on one state: 18 peers, collection `alpha` with 64 shards of three Active replicas, and
// eight more collections like it. Each sample plans and applies on a fresh clone of the machine; the clone is not
// timed. Appended to tests/ops/transfer.rs of both trees (the pin and the fork) by perf/run.sh.
fn csm_bench_state() -> ClusterState {
    const SHARDS: u32 = 64;
    const PEERS: u64 = 16;
    let mut state = auto_resharding_state(SHARDS);
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    add_peer(&mut state, OTHER_PEER_ID, Some("1.18.0"));
    for p in 0..PEERS {
        add_peer(&mut state, 100 + p, Some("1.18.0"));
    }
    let collection = state.collections.get_mut(COLLECTION).expect("collection");
    for s in 0..SHARDS {
        let replicas = &mut collection.shards.get_mut(&s).expect("shard").replicas;
        replicas.insert(100 + (s as u64 % PEERS), ReplicaState::Active);
        replicas.insert(100 + ((s as u64 + 1) % PEERS), ReplicaState::Active);
    }
    let alpha = state.collections[COLLECTION].clone();
    for i in 0..8 {
        state.collections.insert(format!("other-{i}"), alpha.clone());
    }
    state
}

fn csm_bench_run(name: &str, state: &ClusterState, operation: &ConsensusOperations, n: usize) {
    let mut times = Vec::with_capacity(n);
    for _ in 0..n {
        let mut machine = state_machine(state.clone());
        let t0 = std::time::Instant::now();
        let plan = machine.plan(operation).expect("accepted");
        machine.apply_actions(&plan.actions);
        times.push(t0.elapsed().as_nanos() as u64);
        std::hint::black_box(&machine);
    }
    times.sort_unstable();
    println!("BENCH op={name} median_ns={} p90_ns={} n={n}", times[n / 2], times[n * 9 / 10]);
}

#[test]
fn csm_bench() {
    let n: usize = std::env::var("CSM_BENCH_N").ok().and_then(|v| v.parse().ok()).unwrap_or(20000);
    let state = csm_bench_state();
    let transfer = ShardTransfer {
        shard_id: 7,
        to_shard_id: None,
        from: PEER_ID,
        to: OTHER_PEER_ID,
        sync: true,
        method: Some(ShardTransferMethod::StreamRecords),
        filter: None,
    };
    let transfer_op = |op: ShardTransferOperations| {
        collection_meta_op(CollectionMetaOperations::TransferShard(COLLECTION.into(), op))
    };
    let start = transfer_op(ShardTransferOperations::Start(transfer.clone()));
    let mut started = state_machine(state.clone());
    started.apply(&start).expect("start");
    let running = started.state().clone();

    let mut create = CreateCollectionOperation::new("bench-new".into(), super::super::create_collection_request())
        .expect("valid operation");
    create.set_distribution(crate::content_manager::shard_distribution::ShardDistributionProposal {
        distribution: (0..16).map(|s| (s as ShardId, vec![PEER_ID, OTHER_PEER_ID, 100 + s as u64])).collect(),
    });
    let mut remove = UpdateCollectionOperation::new_empty(COLLECTION.into());
    remove.set_shard_replica_changes(vec![collection::shards::replica_set::Change::Remove(9, 100 + 9)]);

    csm_bench_run("create_collection_16x3", &state,
        &collection_meta_op(CollectionMetaOperations::CreateCollection(create)), n);
    csm_bench_run("delete_collection", &state,
        &collection_meta_op(CollectionMetaOperations::DeleteCollection(DeleteCollectionOperation("other-0".into()))), n);
    csm_bench_run("set_state_partial", &state,
        &set_replica_state_op(5, 100 + 5, ReplicaState::Partial, Some(ReplicaState::Active)), n);
    csm_bench_run("remove_replica", &state,
        &collection_meta_op(CollectionMetaOperations::UpdateCollection(remove)), n);
    csm_bench_run("transfer_start", &state, &start, n);
    csm_bench_run("transfer_finish", &running, &transfer_op(ShardTransferOperations::Finish(transfer.clone())), n);
    csm_bench_run("transfer_abort", &running,
        &transfer_op(ShardTransferOperations::Abort { transfer: transfer.key(), reason: "bench".into() }), n);
    csm_bench_run("set_state_dead_aborts", &running,
        &set_replica_state_op(7, OTHER_PEER_ID, ReplicaState::Dead, Some(ReplicaState::Partial)), n);
}

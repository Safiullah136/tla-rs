// [QD1-6, witness W2; K1's variants] The same start as W1 (a sync transfer of shard 0 from 42 to 43, then 43 set
// Active), followed by a different operation that takes the source away:
//   (b) SetShardReplicaState(42, Dead, from Active): 42 is not the last active replica (43 is active), so the guard
//       passes; deactivating 42 aborts the transfers it takes part in, which marks 43 Dead; then 42 is set Dead.
//   (c) SetShardReplicaState(42, Partial, from Active), then AbortTransfer (what a failed transfer driver proposes,
//       `on_error`): the abort marks 43 Dead and has no guard; 42 is Partial.
// Expected on the pin: every operation accepted, and shard 0 is left with no Active (and no Initializing/Listener)
// replica.
fn w2_shard_sources(machine: &ConsensusStateMachine) -> (HashMap<PeerId, ReplicaState>, bool) {
    let replicas = machine.state().collection(COLLECTION).expect("collection").shards[&0].replicas.clone();
    let source = replicas.values().any(|r| r.is_active())
        || replicas.values().any(|r| matches!(r, ReplicaState::Initializing | ReplicaState::Listener));
    (replicas, source)
}

fn w2_start(sync: bool) -> (ConsensusStateMachine, ShardTransfer) {
    let mut machine = state_machine(transfer_state());
    let transfer = shard_transfer(PEER_ID, OTHER_PEER_ID, sync, ShardTransferMethod::StreamRecords);
    machine
        .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(transfer.clone()),
        )))
        .expect("start");
    machine
        .apply(&w2_set_state(OTHER_PEER_ID, ReplicaState::Active, ReplicaState::Partial))
        .expect("activate the destination");
    (machine, transfer)
}

fn w2_set_state(peer_id: PeerId, state: ReplicaState, from: ReplicaState) -> ConsensusOperations {
    collection_meta_op(CollectionMetaOperations::SetShardReplicaState(SetShardReplicaState {
        collection_name: COLLECTION.into(),
        shard_id: 0,
        peer_id,
        state,
        from_state: Some(from),
    }))
}

#[test]
fn w2_k1_variants() {
    let mut violations = 0;
    // (b)
    let (mut machine, _) = w2_start(true);
    let r = machine.apply(&w2_set_state(PEER_ID, ReplicaState::Dead, ReplicaState::Active));
    let (replicas, source) = w2_shard_sources(&machine);
    println!("W2 (b) deactivate the source: ok={} -> replicas={replicas:?}, source of truth={source}", r.is_ok());
    if r.is_ok() && !source {
        violations += 1;
    }
    // (c)
    let (mut machine, transfer) = w2_start(true);
    let r1 = machine.apply(&w2_set_state(PEER_ID, ReplicaState::Partial, ReplicaState::Active));
    let r2 = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Abort { transfer: transfer.key(), reason: "driver failed".into() },
    )));
    let (replicas, source) = w2_shard_sources(&machine);
    println!(
        "W2 (c) source to Partial ok={}, then abort ok={} -> replicas={replicas:?}, source of truth={source}",
        r1.is_ok(),
        r2.is_ok()
    );
    if r1.is_ok() && r2.is_ok() && !source {
        violations += 1;
    }
    assert_eq!(violations, 0, "P2: a committed operation left shard 0 without a source of truth");
}

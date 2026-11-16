
// [QD4, witness W5; E1' (E1 through SetShardReplicaState)] P1 for deactivating a transfer's source. Shard 0 holds
// 42 Active, 43 the destination of a sync transfer from 42, set Active (K1's step 2), and 44 Initializing (a founding
// replica, so the shard keeps a source of truth after the operation). `SetShardReplicaState(42, Dead, from Active)`
// is accepted: 43 is active too. Its plan aborts the transfer (43 marked Dead), then marks 42 Dead. After a crash past
// the abort's `SetReplicaState(43, Dead)`, the replay finds 42 the last active replica and rejects the operation.
// Expected on the pin: a rejected replay with reached_goal=false.
fn w5_set_state(peer_id: PeerId, state: ReplicaState, from: Option<ReplicaState>) -> ConsensusOperations {
    collection_meta_op(CollectionMetaOperations::SetShardReplicaState(SetShardReplicaState {
        collection_name: COLLECTION.into(),
        shard_id: 0,
        peer_id,
        state,
        from_state: from,
    }))
}

#[test]
fn w5_deactivate_replay_rejected() {
    const THIRD_PEER_ID: PeerId = 44;
    let mut state = transfer_state();
    add_peer(&mut state, THIRD_PEER_ID, Some("1.18.0"));
    let mut setup = state_machine(state);
    setup.apply(&w5_set_state(THIRD_PEER_ID, ReplicaState::Initializing, None)).expect("44 initializing");
    setup
        .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords)),
        )))
        .expect("start");
    setup
        .apply(&w5_set_state(OTHER_PEER_ID, ReplicaState::Active, Some(ReplicaState::Partial)))
        .expect("activate the destination");
    let state = setup.state().clone();
    let operation = w5_set_state(PEER_ID, ReplicaState::Dead, Some(ReplicaState::Active));
    let mut uncrashed = state_machine(state.clone());
    let Plan { actions, .. } = uncrashed.apply(&operation).expect("deactivation accepted");
    let goal = uncrashed.state().clone();
    println!("W5 goal: replicas={:?}", goal.collection(COLLECTION).expect("collection").shards[&0].replicas);
    let mut violations = 0;
    for crash_after in 0..=actions.len() {
        let mut crashed = state.clone();
        for action in &actions[..crash_after] {
            crashed.apply_action(action);
        }
        let reached_goal = crashed == goal;
        let replay = state_machine(crashed).apply(&operation);
        println!(
            "W5 replay after {crash_after} of {} actions: ok={}, reached_goal={reached_goal}{}",
            actions.len(),
            replay.is_ok(),
            replay.as_ref().err().map(|e| format!(", error: {e}")).unwrap_or_default(),
        );
        if replay.is_err() && !reached_goal {
            violations += 1;
        }
    }
    assert_eq!(violations, 0, "P1: a partially applied deactivation was rejected on replay");
}


// A transfer's destination set Active while the transfer is registered (`activate_shard` proposes this after a shard
// snapshot recovery, with `from_state: None`). Shard 0 is Active on 42; a transfer from 42 to 43 starts (43 Partial);
// then 43 is set Active. Each test then takes a step that dev accepts, and checks the outcome.
fn destination_active_state(sync: bool) -> ClusterState {
    let mut machine = state_machine(transfer_state());
    machine
        .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, sync, ShardTransferMethod::StreamRecords)),
        )))
        .expect("start");
    machine.apply(&set_replica_state_op(0, OTHER_PEER_ID, ReplicaState::Active, None)).expect("activate the destination");
    machine.state().clone()
}

fn shard_has_active_replica(machine: &ConsensusStateMachine) -> bool {
    machine.state().collection(COLLECTION).expect("collection").shards[&0].replicas.values().any(|r| r.is_active())
}

// Removing the source replica (`UpdateCollection`): 43 counts as Active, so the removal is accepted; its plan aborts
// the transfer, which discards 43, then removes 42. Fails on dev: the shard is left with no Active replica.
#[test]
fn removing_transfer_source_keeps_an_active_replica() {
    for sync in [true, false] {
        let mut machine = state_machine(destination_active_state(sync));
        let mut remove = UpdateCollectionOperation::new_empty(COLLECTION.into());
        remove.set_shard_replica_changes(vec![collection::shards::replica_set::Change::Remove(0, PEER_ID)]);
        let accepted = machine.apply(&collection_meta_op(CollectionMetaOperations::UpdateCollection(remove))).is_ok();
        let replicas = machine.state().collection(COLLECTION).expect("collection").shards[&0].replicas.clone();
        println!("sync={sync}: removal accepted={accepted}, replicas={replicas:?}");
        assert!(!accepted || shard_has_active_replica(&machine), "no Active replica left");
    }
}

// Deactivating the source (`SetShardReplicaState(42, Dead)`): accepted, aborts the transfer (43 discarded), then marks
// 42 Dead. Fails on dev: no Active replica left.
#[test]
fn deactivating_transfer_source_keeps_an_active_replica() {
    let mut machine = state_machine(destination_active_state(true));
    let accepted = machine.apply(&set_replica_state_op(0, PEER_ID, ReplicaState::Dead, Some(ReplicaState::Active))).is_ok();
    println!("deactivation accepted={accepted}");
    assert!(!accepted || shard_has_active_replica(&machine), "no Active replica left");
}

// The source set Partial (accepted: 43 is Active), then the transfer aborted, as a failed driver proposes. Fails on
// dev: the abort discards 43 and leaves no Active replica.
#[test]
fn aborting_transfer_keeps_an_active_replica() {
    let transfer = shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    let mut machine = state_machine(destination_active_state(true));
    machine.apply(&set_replica_state_op(0, PEER_ID, ReplicaState::Partial, Some(ReplicaState::Active))).expect("source Partial");
    let accepted = machine
        .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Abort { transfer: transfer.key(), reason: "driver failed".into() },
        )))
        .is_ok();
    println!("abort accepted={accepted}");
    assert!(!accepted || shard_has_active_replica(&machine), "no Active replica left");
}

// A second start under the registered transfer's name, as a move with another method: accepted, because the
// destination is not in a transfer state, and registered as a second record. Peers that load the collection build
// their transfer set with their own hasher, so an abort by name can read either record. Fails on dev: two records,
// and copies of the state with rebuilt sets disagree on the destination after the abort.
#[test]
fn second_start_under_registered_name_is_one_record() {
    let first = shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    let mut machine = state_machine(destination_active_state(true));
    let _ = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, false, ShardTransferMethod::Snapshot)),
    )));
    let records = machine.state().collection(COLLECTION).expect("collection").transfers.iter()
        .filter(|t| t.key() == first.key())
        .count();
    let mut outcomes = std::collections::BTreeSet::new();
    for _ in 0..64 {
        let mut state = machine.state().clone();
        let collection = state.collections.get_mut(COLLECTION).expect("collection");
        collection.transfers = collection.transfers.iter().cloned().collect();
        let mut peer = state_machine(state);
        let _ = peer.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Abort { transfer: first.key(), reason: "abort".into() },
        )));
        outcomes.insert(format!("{:?}", peer.state().collection(COLLECTION).expect("collection").shards[&0].replicas.get(&OTHER_PEER_ID)));
    }
    println!("records under the name: {records}; destination after the abort on 64 rebuilt copies: {outcomes:?}");
    assert!(records <= 1 && outcomes.len() == 1, "two records under one name, and the copies disagree");
}

// Replay safety of deactivating the source when a third replica (Initializing) keeps the shard a source of truth:
// after a crash past the abort's discard of 43, the replay finds 42 the last active replica and rejects. Fails on
// dev: 42 stays Active although it was being deactivated.
#[test]
fn deactivating_transfer_source_is_replay_safe() {
    const THIRD_PEER_ID: PeerId = 44;
    let mut state = transfer_state();
    add_peer(&mut state, THIRD_PEER_ID, Some("1.18.0"));
    let mut setup = state_machine(state);
    setup.apply(&set_replica_state_op(0, THIRD_PEER_ID, ReplicaState::Initializing, None)).expect("44 initializing");
    setup
        .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords)),
        )))
        .expect("start");
    setup.apply(&set_replica_state_op(0, OTHER_PEER_ID, ReplicaState::Active, None)).expect("activate the destination");
    let state = setup.state().clone();
    let operation = set_replica_state_op(0, PEER_ID, ReplicaState::Dead, Some(ReplicaState::Active));
    let mut uncrashed = state_machine(state.clone());
    let Plan { actions, .. } = uncrashed.apply(&operation).expect("deactivation accepted");
    let goal = uncrashed.state().clone();
    for crash_after in 0..=actions.len() {
        let mut crashed = state.clone();
        for action in &actions[..crash_after] {
            crashed.apply_action(action);
        }
        let reached_goal = crashed == goal;
        let replay = state_machine(crashed).apply(&operation);
        println!("replay after {crash_after} of {} actions: ok={}, reached_goal={reached_goal}", actions.len(), replay.is_ok());
        assert!(replay.is_ok() || reached_goal, "replay rejected before the goal: {:?}", replay.err());
    }
}

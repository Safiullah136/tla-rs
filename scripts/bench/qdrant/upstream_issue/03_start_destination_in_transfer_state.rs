
// Replay safety of a transfer start whose destination already is in a transfer state: 43 set ManualRecovery (as a
// collection snapshot recovery does on its peer), then a stream-records start from 42 to 43; and 43 set Partial,
// then a snapshot start. After a crash past `RegisterTransfer`, the replay finds the name registered and the
// destination in a transfer state. Fails on dev: the replay is rejected as "already involved" before the
// destination reaches the transfer's state, and the transfer stays registered with no driver.
#[test]
fn start_to_destination_in_transfer_state_is_replay_safe() {
    for (before, method) in [
        (ReplicaState::ManualRecovery, ShardTransferMethod::StreamRecords),
        (ReplicaState::Partial, ShardTransferMethod::Snapshot),
    ] {
        let mut setup = state_machine(transfer_state());
        setup.apply(&set_replica_state_op(0, OTHER_PEER_ID, before, None)).expect("destination state");
        let state = setup.state().clone();
        let operation = collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, true, method)),
        ));
        let mut uncrashed = state_machine(state.clone());
        let Ok(Plan { actions, .. }) = uncrashed.apply(&operation) else {
            continue;
        };
        let goal = uncrashed.state().clone();
        for crash_after in 0..=actions.len() {
            let mut crashed = state.clone();
            for action in &actions[..crash_after] {
                crashed.apply_action(action);
            }
            let reached_goal = crashed == goal;
            let replay = state_machine(crashed).apply(&operation);
            println!("{before:?}/{method:?}: replay after {crash_after} of {}: ok={}, reached_goal={reached_goal}", actions.len(), replay.is_ok());
            assert!(replay.is_ok() || reached_goal, "replay rejected before the goal: {:?}", replay.err());
        }
    }
}

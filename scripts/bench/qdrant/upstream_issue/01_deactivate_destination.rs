
// Replay safety of `SetShardReplicaState(Dead)` for a transfer's destination: shard 0 is Active on 42 and is being
// transferred to 43 (Partial). Deactivating 43 (from Partial), as its peer does when it fails to apply updates,
// aborts the transfer first. After a crash at any point of the plan, replaying the operation must either be accepted
// (and reach the uncrashed result) or find that result already reached. Fails on dev: after the abort has discarded
// 43, the replay is rejected on `from_state`, and the transfer stays registered.
#[test]
fn deactivating_transfer_destination_is_replay_safe() {
    for sync in [true, false] {
        let mut setup = state_machine(transfer_state());
        setup
            .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
                COLLECTION.into(),
                ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, sync, ShardTransferMethod::StreamRecords)),
            )))
            .expect("start");
        let state = setup.state().clone();
        let operation = set_replica_state_op(0, OTHER_PEER_ID, ReplicaState::Dead, Some(ReplicaState::Partial));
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
            println!(
                "sync={sync}: replay after {crash_after} of {} actions: ok={}, reached_goal={reached_goal}",
                actions.len(),
                replay.is_ok(),
            );
            assert!(replay.is_ok() || reached_goal, "replay rejected before the goal: {:?}", replay.err());
        }
    }
}

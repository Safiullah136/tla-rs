
// [QD4, witness W4; lead L9] P1 (replay safety) for `Start`: a destination that already is in a transfer-like state
// before the start. The start is accepted. After a crash past `RegisterTransfer`, the replay finds the name
// registered and the destination in a transfer-like state, and `validate_transfer` rejects it as "already involved",
// although the state has not reached the goal (the destination is not in the transfer's running state, and the
// driver was not spawned).
//   (a) 43 set ManualRecovery (from None), then a stream-records start from 42 to 43 (running state Partial);
//   (b) 43 set Partial (from None), then a snapshot start (running state Recovery).
// Expected on the pin: a rejected replay with reached_goal=false.
#[test]
fn w4_start_replay_rejected() {
    let mut violations = 0;
    for (before, method) in [
        (ReplicaState::ManualRecovery, ShardTransferMethod::StreamRecords),
        (ReplicaState::Partial, ShardTransferMethod::Snapshot),
    ] {
        let mut setup = state_machine(transfer_state());
        let pre = setup.apply(&collection_meta_op(CollectionMetaOperations::SetShardReplicaState(SetShardReplicaState {
            collection_name: COLLECTION.into(),
            shard_id: 0,
            peer_id: OTHER_PEER_ID,
            state: before,
            from_state: None,
        })));
        let state = setup.state().clone();
        let operation = collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, true, method)),
        ));
        let mut uncrashed = state_machine(state.clone());
        let Ok(Plan { actions, .. }) = uncrashed.apply(&operation) else {
            println!("W4 {before:?}/{method:?}: setup ok={}, start rejected", pre.is_ok());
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
            println!(
                "W4 {before:?}/{method:?}: replay after {crash_after} of {} actions: ok={}, reached_goal={reached_goal}{}",
                actions.len(),
                replay.is_ok(),
                replay.as_ref().err().map(|e| format!(", error: {e}")).unwrap_or_default(),
            );
            if replay.is_err() && !reached_goal {
                violations += 1;
            }
        }
    }
    assert_eq!(violations, 0, "P1: a partially applied start was rejected on replay");
}


// [QD4, witness W6; E1c] P1 for deactivating a transfer's destination, the operation a failing destination's peer
// proposes. Shard 0 holds 42 Active; a transfer from 42 to 43 runs (43 Partial). `SetShardReplicaState(43, Dead,
// from Partial)` is accepted. Its plan aborts the transfer, whose first state change discards 43 (Dead for a sync
// transfer, removed for a move), then marks 43 Dead. After a crash past that first change, the replay finds 43 no
// longer Partial and rejects the operation on its `from_state`, before the transfer is unregistered.
// Expected on the pin: a rejected replay with reached_goal=false, for both kinds of transfer.
#[test]
fn w6_deactivate_destination_replay() {
    let mut violations = 0;
    for sync in [true, false] {
        let mut setup = state_machine(transfer_state());
        setup
            .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
                COLLECTION.into(),
                ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, sync, ShardTransferMethod::StreamRecords)),
            )))
            .expect("start");
        let state = setup.state().clone();
        let operation = collection_meta_op(CollectionMetaOperations::SetShardReplicaState(SetShardReplicaState {
            collection_name: COLLECTION.into(),
            shard_id: 0,
            peer_id: OTHER_PEER_ID,
            state: ReplicaState::Dead,
            from_state: Some(ReplicaState::Partial),
        }));
        let mut uncrashed = state_machine(state.clone());
        let Plan { actions, .. } = uncrashed.apply(&operation).expect("deactivation accepted");
        let goal = uncrashed.state().clone();
        for crash_after in 0..=actions.len() {
            let mut crashed = state.clone();
            for action in &actions[..crash_after] {
                crashed.apply_action(action);
            }
            let reached_goal = crashed == goal;
            let transfers = crashed.collection(COLLECTION).expect("collection").transfers.len();
            let replay = state_machine(crashed).apply(&operation);
            println!(
                "W6 sync={sync}: replay after {crash_after} of {} actions: ok={}, reached_goal={reached_goal}, transfers before replay={transfers}{}",
                actions.len(),
                replay.is_ok(),
                replay.as_ref().err().map(|e| format!(", error: {e}")).unwrap_or_default(),
            );
            if replay.is_err() && !reached_goal {
                violations += 1;
            }
        }
    }
    assert_eq!(violations, 0, "P1: a partially applied deactivation was rejected on replay");
}

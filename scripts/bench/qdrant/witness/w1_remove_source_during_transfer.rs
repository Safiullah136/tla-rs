// [QD1-6, witness W1; lead K1] P2 (every shard keeps an Active replica) through committed operations only, from the
// suite's own two-peer state (`transfer_state`: shard 0 Active on PEER_ID, both peers at 1.18.0).
//   1. Start a transfer of shard 0 from PEER_ID to OTHER_PEER_ID (sync, and a move): the destination becomes
//      Partial.
//   2. SetShardReplicaState(OTHER_PEER_ID, Active, from Partial): accepted; the planner does not look at the
//      registered transfer.
//   3. UpdateCollection removing PEER_ID's replica: the guard sees two Active replicas and accepts. The plan then
//      aborts the transfer, which marks the destination Dead (sync) or removes it (move), and removes PEER_ID.
// Expected on the pin: step 3 accepted, and shard 0 is left with no Active replica.
#[test]
fn w1_remove_source_during_transfer() {
    let mut violations = 0;
    for sync in [true, false] {
        let mut machine = state_machine(transfer_state());
        let transfer = shard_transfer(PEER_ID, OTHER_PEER_ID, sync, ShardTransferMethod::StreamRecords);
        let start = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(transfer.clone()),
        )));
        let activate = machine.apply(&collection_meta_op(CollectionMetaOperations::SetShardReplicaState(
            SetShardReplicaState {
                collection_name: COLLECTION.into(),
                shard_id: 0,
                peer_id: OTHER_PEER_ID,
                state: ReplicaState::Active,
                from_state: Some(ReplicaState::Partial),
            },
        )));
        let before = machine.state().collection(COLLECTION).expect("collection").clone();
        let mut operation = UpdateCollectionOperation::new_empty(COLLECTION.into());
        operation.set_shard_replica_changes(vec![replica_set::Change::Remove(0, PEER_ID)]);
        let remove = machine.apply(&collection_meta_op(CollectionMetaOperations::UpdateCollection(operation)));
        let after = machine.state().collection(COLLECTION).expect("collection");
        let active = after.shards.get(&0).map_or(0, |s| s.replicas.values().filter(|r| r.is_active()).count());
        println!(
            "W1 sync={sync}: start ok={} activate ok={} | before remove: replicas={:?}, transfers={} | remove ok={} | after: replicas={:?}, transfers={}, active replicas={active}",
            start.is_ok(), activate.is_ok(), before.shards[&0].replicas, before.transfers.len(),
            remove.is_ok(), after.shards.get(&0).map(|s| s.replicas.clone()), after.transfers.len(),
        );
        if remove.is_ok() && active == 0 {
            violations += 1;
        }
    }
    assert_eq!(violations, 0, "P2: a committed operation left shard 0 with no Active replica");
}

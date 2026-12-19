
// [QD12-5, witness W11; lead K5] P2 (every shard has a source of truth) through committed operations only, from the
// suite's own auto-sharded state with two shards on one peer.
//   1. Start a scale-down of shard 1.
//   2. Start a resharding transfer from shard 1 to shard 0: shard 0's replica becomes `ReshardingScaleDown`.
//   3. Commit the read hash ring, commit the write hash ring, finish the scale-down: shard 1 is dropped; the transfer
//      stays registered (K3).
//   4. Finish the transfer: no resharding is in progress any more.
// Expected on the pin: every step accepted; step 4 marks shard 0's only replica `Dead`.
#[test]
fn w11_move_finished_after_resharding() {
    let mut state = auto_resharding_state(2);
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    let mut machine = state_machine(state);
    let key = resharding_key(ReshardingDirection::Down, 1);
    let start = machine.apply(&resharding_op(ReshardingOperation::Start(key.clone())));
    let transfer = ShardTransfer {
        shard_id: 1,
        to_shard_id: Some(0),
        from: PEER_ID,
        to: PEER_ID,
        sync: true,
        method: Some(ShardTransferMethod::ReshardingStreamRecords),
        filter: None,
    };
    let mv_start = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Start(transfer.clone()),
    )));
    let read = machine.apply(&resharding_op(ReshardingOperation::CommitRead(key.clone())));
    let write = machine.apply(&resharding_op(ReshardingOperation::CommitWrite(key.clone())));
    let finish = machine.apply(&resharding_op(ReshardingOperation::Finish(key)));
    let registered = machine.state().collection(COLLECTION).expect("collection").transfers.len();
    let mv_finish = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Finish(transfer),
    )));
    let after = machine.state().collection(COLLECTION).expect("collection");
    let replicas = after.shards.get(&0).map(|s| s.replicas.clone());
    let sources = after.shards.get(&0).map_or(0, |s| {
        s.replicas
            .values()
            .filter(|r| r.is_active() || matches!(r, ReplicaState::Initializing | ReplicaState::Listener))
            .count()
    });
    println!(
        "W11: scale-down start ok={} move start ok={} read ok={} write ok={} finish ok={} (transfers still registered: {registered}) | move finish ok={} | after: shard 0 replicas={:?}, sources of truth={sources}",
        start.is_ok(), mv_start.is_ok(), read.is_ok(), write.is_ok(), finish.is_ok(), mv_finish.is_ok(), replicas,
    );
    assert!(
        !(mv_finish.is_ok() && sources == 0),
        "P2: a resharding transfer finished after its resharding ended left its destination shard with no source of truth",
    );
}

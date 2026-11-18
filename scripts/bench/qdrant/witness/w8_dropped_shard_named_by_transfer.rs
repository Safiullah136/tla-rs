
// [QD12, witness W8; lead K3] P2 (a registered transfer names an existing shard) through committed operations only,
// from the suite's own auto-sharded state with two shards and two peers.
//   1. Start an ordinary transfer (a replication) of shard 1 from PEER_ID to OTHER_PEER_ID.
//   2. Start a scale-down of shard 1, commit the read hash ring, commit the write hash ring.
//   3. Finish the scale-down: it drops shard 1.
// Expected on the pin: step 3 accepted; shard 1 is gone and the transfer of shard 1 is still registered.
#[test]
fn w8_dropped_shard_named_by_transfer() {
    let mut state = auto_resharding_state(2);
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    add_peer(&mut state, OTHER_PEER_ID, Some("1.18.0"));
    let mut machine = state_machine(state);
    let transfer = ShardTransfer {
        shard_id: 1,
        to_shard_id: None,
        from: PEER_ID,
        to: OTHER_PEER_ID,
        sync: true,
        method: Some(ShardTransferMethod::StreamRecords),
        filter: None,
    };
    let start_transfer = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Start(transfer),
    )));
    let key = resharding_key(ReshardingDirection::Down, 1);
    let start = machine.apply(&resharding_op(ReshardingOperation::Start(key.clone())));
    let read = machine.apply(&resharding_op(ReshardingOperation::CommitRead(key.clone())));
    let write = machine.apply(&resharding_op(ReshardingOperation::CommitWrite(key.clone())));
    let finish = machine.apply(&resharding_op(ReshardingOperation::Finish(key)));
    let after = machine.state().collection(COLLECTION).expect("collection");
    let dangling: Vec<_> = after
        .transfers
        .iter()
        .filter(|t| !after.shards.contains_key(&t.shard_id))
        .map(|t| t.key())
        .collect();
    println!(
        "W8: transfer start ok={} | resharding start ok={} read ok={} write ok={} finish ok={} | after: shards={:?}, transfers naming a missing shard={:?}",
        start_transfer.is_ok(), start.is_ok(), read.is_ok(), write.is_ok(), finish.is_ok(),
        { let mut ids: Vec<_> = after.shards.keys().copied().collect(); ids.sort_unstable(); ids },
        dangling,
    );
    assert!(
        !(finish.is_ok() && !dangling.is_empty()),
        "P2: a finished scale-down dropped a shard that a registered transfer still names",
    );
}

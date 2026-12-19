
// [QD12-5, witness W10; lead K4] P2 (every shard has a source of truth) through committed operations only, from the
// suite's own auto-sharded state with two shards on one peer.
//   1. Start a scale-up to shard 2: the new shard gets one replica, `Resharding`.
//   2. Start a resharding transfer from shard 0 to shard 1, which is not the shard the scale-up is filling.
// Expected on the pin: step 2 accepted; shard 1's only replica, `Active` before, is now `Resharding`.
#[test]
fn w10_move_onto_other_shard() {
    let mut state = auto_resharding_state(2);
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    let mut machine = state_machine(state);
    let key = resharding_key(ReshardingDirection::Up, 2);
    let start = machine.apply(&resharding_op(ReshardingOperation::Start(key)));
    let transfer = ShardTransfer {
        shard_id: 0,
        to_shard_id: Some(1),
        from: PEER_ID,
        to: PEER_ID,
        sync: true,
        method: Some(ShardTransferMethod::ReshardingStreamRecords),
        filter: None,
    };
    let before = machine.state().collection(COLLECTION).expect("collection").shards[&1].replicas.clone();
    let mv = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Start(transfer),
    )));
    let after = machine.state().collection(COLLECTION).expect("collection");
    let replicas = after.shards[&1].replicas.clone();
    let sources = replicas
        .values()
        .filter(|r| r.is_active() || matches!(r, ReplicaState::Initializing | ReplicaState::Listener))
        .count();
    println!(
        "W10: scale-up to shard 2 start ok={} | move 0 -> 1 start ok={} | shard 1 replicas before={:?} after={:?}, sources of truth={sources}",
        start.is_ok(), mv.is_ok(), before, replicas,
    );
    assert!(
        !(mv.is_ok() && sources == 0),
        "P2: a resharding transfer into a shard the scale-up is not filling left that shard with no source of truth",
    );
}

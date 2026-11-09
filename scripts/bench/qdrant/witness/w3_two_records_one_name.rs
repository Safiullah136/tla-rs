
// [QD4, witness W3; lead L8] A second `Start` under a registered transfer's name adds a second record, and peers
// that rebuilt their transfer set (another peer, or this one after a restart) can find different records.
//   1. Start a sync transfer of shard 0 from 42 to 43 (stream records); 43 becomes Partial.
//   2. SetShardReplicaState(43, Active, from Partial): K1's step 2 (e.g. `activate_shard`).
//   3. Start a move of shard 0 from 42 to 43 (snapshot): the same name. `validate_transfer` accepts it, because the
//      destination is not in a transfer state, and `RegisterTransfer` inserts a second record.
//   4. On 64 copies of the state whose transfer set is rebuilt with a fresh `RandomState` (as a peer that loads the
//      collection from disk has), abort the transfer by name. The abort reads the record `transfer_by_key` finds:
//      a sync record marks 43 Dead, a move record removes it.
// Expected on the pin: step 3 accepted, two records under the name, and the copies disagree on 43.
fn w3_start(transfer: ShardTransfer) -> ConsensusOperations {
    collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Start(transfer),
    ))
}

#[test]
fn w3_two_records_one_name() {
    let mut machine = state_machine(transfer_state());
    let first = shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    machine.apply(&w3_start(first.clone())).expect("first start");
    machine
        .apply(&collection_meta_op(CollectionMetaOperations::SetShardReplicaState(SetShardReplicaState {
            collection_name: COLLECTION.into(),
            shard_id: 0,
            peer_id: OTHER_PEER_ID,
            state: ReplicaState::Active,
            from_state: Some(ReplicaState::Partial),
        })))
        .expect("activate the destination");
    let second = shard_transfer(PEER_ID, OTHER_PEER_ID, false, ShardTransferMethod::Snapshot);
    let r = machine.apply(&w3_start(second));
    let records = machine.state().collection(COLLECTION).expect("collection").transfers.iter()
        .filter(|t| t.key() == first.key())
        .count();
    println!("W3 second start under the same name: ok={}, records under the name={records}", r.is_ok());

    let mut outcomes: std::collections::BTreeMap<String, usize> = Default::default();
    for _ in 0..64 {
        let mut state = machine.state().clone();
        let collection = state.collections.get_mut(COLLECTION).expect("collection");
        collection.transfers = collection.transfers.iter().cloned().collect();
        let mut peer = state_machine(state);
        peer.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Abort { transfer: first.key(), reason: "W3".into() },
        )))
        .expect("abort");
        let destination = peer.state().collection(COLLECTION).expect("collection").shards[&0]
            .replicas
            .get(&OTHER_PEER_ID)
            .copied();
        *outcomes.entry(format!("{destination:?}")).or_default() += 1;
    }
    println!("W3 abort on 64 peers with rebuilt transfer sets: replica 43 afterwards -> {outcomes:?}");
    assert!(records <= 1 && outcomes.len() <= 1, "two records under one name; peers disagree");
}

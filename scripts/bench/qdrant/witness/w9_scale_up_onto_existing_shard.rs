
// [QD12, witness W9; lead L10] A scale-up started onto a shard that exists, and what its abort then does; committed
// operations only, from the suite's own custom-sharded state with one peer.
//   1. CreateShardKey "north" on PEER_ID: it takes shard 1.
//      The API would now propose a scale-up of "north" with shard id 2 (the largest id plus one, at proposal time).
//   2. CreateShardKey "south" on PEER_ID, committed before that proposal is applied: it takes shard 2.
//   3. Start the scale-up {shard 2, key "north"}: the plan does not check that shard 2 is new.
//   4. Abort the scale-up.
// Expected on the pin: steps 3 and 4 accepted; the abort drops shard 2, which is "south"'s shard, and leaves it
// listed under "south".
#[test]
fn w9_scale_up_onto_existing_shard() {
    let mut state = custom_sharding_state();
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    let mut machine = state_machine(state);
    let create = |key: &str| {
        collection_meta_op(CollectionMetaOperations::CreateShardKey(CreateShardKey {
            collection_name: COLLECTION.into(),
            shard_key: ShardKey::from(key),
            placement: vec![vec![PEER_ID]],
            initial_state: Some(ReplicaState::Active),
        }))
    };
    let north = machine.apply(&create("north"));
    let south = machine.apply(&create("south"));
    let listed = |machine: &ConsensusStateMachine, key: &str| {
        let collection = machine.state().collection(COLLECTION).expect("collection");
        let mut ids: Vec<_> = collection
            .shards_key_mapping
            .get(&ShardKey::from(key))
            .map(|ids| ids.iter().copied().collect())
            .unwrap_or_default();
        ids.sort_unstable();
        ids
    };
    let (north_ids, south_ids) = (listed(&machine, "north"), listed(&machine, "south"));
    let target = *south_ids.first().expect("south has a shard");
    let mut key = resharding_key(ReshardingDirection::Up, target);
    key.shard_key = Some(ShardKey::from("north"));
    let start = machine.apply(&resharding_op(ReshardingOperation::Start(key.clone())));
    let abort = machine.apply(&resharding_op(ReshardingOperation::Abort(key)));
    let after = machine.state().collection(COLLECTION).expect("collection");
    let exists = after.shards.contains_key(&target);
    println!(
        "W9: create north ok={} (shards {north_ids:?}) create south ok={} (shards {south_ids:?}) | scale-up of north onto shard {target}: start ok={} abort ok={} | after: shard {target} exists={exists}, south lists {:?}, resharding in progress={}",
        north.is_ok(), south.is_ok(), start.is_ok(), abort.is_ok(), listed(&machine, "south"), after.resharding.is_some(),
    );
    assert!(
        !(start.is_ok() && abort.is_ok() && !exists && listed(&machine, "south").contains(&target)),
        "a scale-up started onto another key's shard, and its abort dropped that shard and left it listed",
    );
}

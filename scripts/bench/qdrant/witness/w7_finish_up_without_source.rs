
// [QD12, witness W7; lead K2] P2 (every shard has a source of truth) through committed operations only, from the
// suite's own one-shard, auto-sharded state.
//   1. Start a scale-up to shard 1: the new shard gets one replica, `Resharding`.
//   2. Commit the read hash ring, commit the write hash ring.
//   3. Finish. No operation activated the new shard's replica (the API proposes that separately, on request).
// Expected on the pin: step 3 accepted; the resharding record is cleared and shard 1 is left with one replica,
// still `Resharding`, which is neither active nor a founding state.
#[test]
fn w7_finish_up_without_source() {
    let key = resharding_key(ReshardingDirection::Up, 1);
    let mut machine = state_machine(auto_resharding_state(1));
    let start = machine.apply(&resharding_op(ReshardingOperation::Start(key.clone())));
    let read = machine.apply(&resharding_op(ReshardingOperation::CommitRead(key.clone())));
    let write = machine.apply(&resharding_op(ReshardingOperation::CommitWrite(key.clone())));
    let finish = machine.apply(&resharding_op(ReshardingOperation::Finish(key)));
    let after = machine.state().collection(COLLECTION).expect("collection");
    let replicas = after.shards.get(&1).map(|s| s.replicas.clone());
    let sources = after.shards.get(&1).map_or(0, |s| {
        s.replicas
            .values()
            .filter(|r| r.is_active() || matches!(r, ReplicaState::Initializing | ReplicaState::Listener))
            .count()
    });
    println!(
        "W7: start ok={} read ok={} write ok={} finish ok={} | after: resharding in progress={}, shard 1 replicas={:?}, sources of truth={sources}",
        start.is_ok(), read.is_ok(), write.is_ok(), finish.is_ok(), after.resharding.is_some(), replicas,
    );
    assert!(
        !(finish.is_ok() && after.resharding.is_none() && after.shards.contains_key(&1) && sources == 0),
        "P2: a finished scale-up left its new shard with no source of truth",
    );
}

// [QD17, witness W15] L14: during a scale-up, deactivating a replica of the shard being filled, where the replica is
// in a move and is NOT in a resharding state, is rejected on replay after a crash past the action that drops the
// shard. The replica gets out of its resharding state by one accepted state change (tried: every replica state).
// Prints, for each intermediate state, whether the change is accepted and what it leaves, then the deactivation's
// plan and its bad crash points (W14's printer). Appended after w12, w13 and w14 (it uses their helpers).
#[test]
fn w15_deactivate_filled_replica() {
    let mut base = auto_resharding_state(2);
    add_peer(&mut base, PEER_ID, Some("1.18.0"));
    add_peer(&mut base, OTHER_PEER_ID, Some("1.18.0"));
    let up = resharding_key(ReshardingDirection::Up, 2);
    let started = w12_after(base.clone(), &[resharding_op(ReshardingOperation::Start(up.clone()))]);
    let mv = w13_transfer(0, Some(2), PEER_ID, OTHER_PEER_ID);
    let a = w12_after(started.clone(), &[w12_transfer_op(ShardTransferOperations::Start(mv))]);

    // (0) the control: the replica still in its resharding state (the path that aborts the resharding first)
    w14_case("W15 (0) 2@43 still Resharding; deactivate 2@43", &a, &w12_set(2, OTHER_PEER_ID, ReplicaState::Dead));

    let states = [
        ReplicaState::Active,
        ReplicaState::Partial,
        ReplicaState::Initializing,
        ReplicaState::Listener,
        ReplicaState::PartialSnapshot,
        ReplicaState::Recovery,
        ReplicaState::ReshardingScaleDown,
        ReplicaState::ActiveRead,
        ReplicaState::ManualRecovery,
    ];
    for st in states {
        let mut machine = state_machine(a.clone());
        match machine.apply(&w12_set(2, OTHER_PEER_ID, st)) {
            Err(e) => println!("W15 [{st:?}] setting 2@43 to {st:?} is not accepted: {e}"),
            Ok(Plan { actions, .. }) => {
                println!("W15 [{st:?}] setting 2@43 to {st:?} is accepted, {} action(s)", actions.len());
                let b = machine.state().clone();
                w14_case(&format!("W15 [{st:?}] then deactivate 2@43"), &b, &w12_set(2, OTHER_PEER_ID, ReplicaState::Dead));
            }
        }
    }
}

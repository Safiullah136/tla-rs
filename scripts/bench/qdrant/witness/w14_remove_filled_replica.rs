
// [QD16, witness W14] L13: during a scale-up, removing a replica of the shard being filled (when it has a second
// replica) is rejected on replay after a crash past the action that drops the shard. Prints the plan, and for each
// bad crash point what the peer's state holds after the rejected replay against the goal. Appended after
// w12_p1_probe.rs and w13_p1_wide.rs (it uses their helpers).
fn w14_show(tag: &str, state: &ClusterState) {
    let c = state.collections.get(COLLECTION).expect("collection");
    let mut shards: Vec<String> = c
        .shards
        .iter()
        .map(|(id, s)| {
            let mut r: Vec<String> = s.replicas.iter().map(|(p, st)| format!("{p}:{st:?}")).collect();
            r.sort();
            format!("{id}[{}]", r.join(","))
        })
        .collect();
    shards.sort();
    let mut transfers: Vec<String> = c
        .transfers
        .iter()
        .map(|t| format!("{}@{}->{}@{}", t.shard_id, t.from, t.to_shard_id.map(|x| x.to_string()).unwrap_or("-".into()), t.to))
        .collect();
    transfers.sort();
    println!(
        "W14   {tag}: shards {} | transfers [{}] | resharding {} | shard_number {}",
        shards.join(" "),
        transfers.join(", "),
        c.resharding.as_ref().map(|r| format!("{:?}/{:?}", r.direction, r.stage)).unwrap_or("none".into()),
        c.config.params.shard_number,
    );
}

fn w14_case(name: &str, state: &ClusterState, operation: &ConsensusOperations) {
    println!("W14 {name}");
    w14_show("before", state);
    let mut uncrashed = state_machine(state.clone());
    let actions = match uncrashed.apply(operation) {
        Ok(Plan { actions, .. }) => actions,
        Err(e) => {
            println!("W14   not accepted: {e}");
            return;
        }
    };
    let goal = uncrashed.state().clone();
    for (i, action) in actions.iter().enumerate() {
        println!("W14   action {}: {}", i + 1, format!("{action:?}").chars().take(150).collect::<String>());
    }
    w14_show("goal", &goal);
    for crash_after in 0..=actions.len() {
        let mut crashed = state.clone();
        for action in &actions[..crash_after] {
            crashed.apply_action(action);
        }
        let reached_goal = crashed == goal;
        let mut machine = state_machine(crashed);
        let replay = machine.apply(operation);
        if let Err(e) = &replay {
            if !reached_goal {
                println!("W14   crash after {crash_after} of {}: replay REJECTED ({e}); the peer is left with:", actions.len());
                w14_show("left", machine.state());
            }
        }
    }
}

#[test]
fn w14_remove_filled_replica() {
    let mut base = auto_resharding_state(2);
    add_peer(&mut base, PEER_ID, Some("1.18.0"));
    add_peer(&mut base, OTHER_PEER_ID, Some("1.18.0"));
    let up = resharding_key(ReshardingDirection::Up, 2);
    let started = w12_after(base.clone(), &[resharding_op(ReshardingOperation::Start(up.clone()))]);

    // (a) the second replica comes from a move into the new shard on another peer
    let mv = w13_transfer(0, Some(2), PEER_ID, OTHER_PEER_ID);
    let a = w12_after(started.clone(), &[w12_transfer_op(ShardTransferOperations::Start(mv))]);
    w14_case("(a) second replica by a move 0@42->2@43; remove 2@43", &a, &w12_remove(2, OTHER_PEER_ID));
    w14_case("(a') the same state; remove 2@42 (the resharding's own replica)", &a, &w12_remove(2, PEER_ID));

    // (b) the second replica comes from an ordinary transfer of the new shard (replication of the new shard)
    let tr = w13_transfer(2, None, PEER_ID, OTHER_PEER_ID);
    let mut machine = state_machine(started.clone());
    match machine.apply(&w12_transfer_op(ShardTransferOperations::Start(tr))) {
        Ok(_) => {
            let b = machine.state().clone();
            w14_case("(b) second replica by a transfer 2@42->43; remove 2@43", &b, &w12_remove(2, OTHER_PEER_ID));
            w14_case("(b') the same state; remove 2@42", &b, &w12_remove(2, PEER_ID));
        }
        Err(e) => println!("W14 (b) a transfer of the new shard is not accepted during the scale-up: {e}"),
    }

    // (d) the order a scale-up is documented to take: the moves into the resharding's own replica run and finish; the
    // new shard is replicated to the other peer by an ordinary transfer, tried at each stage of the resharding; the
    // new replica is removed while the resharding is still open
    let moves: Vec<ConsensusOperations> = vec![
        w12_transfer_op(ShardTransferOperations::Start(w13_transfer(0, Some(2), PEER_ID, PEER_ID))),
        w12_transfer_op(ShardTransferOperations::Finish(w13_transfer(0, Some(2), PEER_ID, PEER_ID))),
        w12_transfer_op(ShardTransferOperations::Start(w13_transfer(1, Some(2), PEER_ID, PEER_ID))),
        w12_transfer_op(ShardTransferOperations::Finish(w13_transfer(1, Some(2), PEER_ID, PEER_ID))),
    ];
    let migrated = w12_after(started.clone(), &moves);
    let stages: Vec<(&str, Vec<ConsensusOperations>)> = vec![
        ("migrating points", vec![]),
        ("read committed", vec![resharding_op(ReshardingOperation::CommitRead(up.clone()))]),
        (
            "write committed",
            vec![
                resharding_op(ReshardingOperation::CommitRead(up.clone())),
                resharding_op(ReshardingOperation::CommitWrite(up.clone())),
            ],
        ),
    ];
    for (stage, commits) in &stages {
        let at = w12_after(migrated.clone(), commits);
        let replicate = w13_transfer(2, None, PEER_ID, OTHER_PEER_ID);
        let mut machine = state_machine(at.clone());
        match machine.apply(&w12_transfer_op(ShardTransferOperations::Start(replicate.clone()))) {
            Err(e) => {
                println!("W14 (d, {stage}) replicating the new shard 2@42->43 is not accepted: {e}");
                w14_show("at", &at);
            }
            Ok(_) => {
                let d = machine.state().clone();
                w14_case(&format!("(d, {stage}) the new shard being replicated 2@42->43; remove 2@43"), &d, &w12_remove(2, OTHER_PEER_ID));
                if machine.apply(&w12_transfer_op(ShardTransferOperations::Finish(replicate))).is_ok() {
                    let e = machine.state().clone();
                    w14_case(&format!("(e, {stage}) the replication finished; remove 2@43"), &e, &w12_remove(2, OTHER_PEER_ID));
                    w14_case(&format!("(e', {stage}) the same state; remove 2@42"), &e, &w12_remove(2, PEER_ID));
                }
            }
        }
    }

    // (c) the natural move: into the resharding's own replica, from the other peer's replica of a source shard
    let mut two = base.clone();
    for shard in two.collections.get_mut(COLLECTION).expect("collection").shards.values_mut() {
        shard.replicas.insert(OTHER_PEER_ID, ReplicaState::Active);
    }
    let started2 = w12_after(two, &[resharding_op(ReshardingOperation::Start(up.clone()))]);
    let natural = w13_transfer(0, Some(2), OTHER_PEER_ID, PEER_ID);
    let c = w12_after(started2, &[w12_transfer_op(ShardTransferOperations::Start(natural))]);
    w14_case("(c) the natural move 0@43->2@42 only; remove 2@42", &c, &w12_remove(2, PEER_ID));
}

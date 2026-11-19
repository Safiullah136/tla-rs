
// [QD13-2, probe W12] P1 (a replay after a crash converges) for resharding and resharding transfers, on Qdrant at the
// pin. For each scenario: the operation is planned and applied from a state reached by committed operations (the
// goal); then, for every prefix of its actions, the prefix is applied (the crash), the operation is applied again
// (the replay), and the result is compared with the goal. A line is REJECTED when the replay fails before the goal
// was reached, DIVERGES when the state after the replay is not the goal.
fn w12_probe(name: &str, state: &ClusterState, operation: &ConsensusOperations) -> usize {
    let mut uncrashed = state_machine(state.clone());
    let actions = match uncrashed.apply(operation) {
        Ok(Plan { actions, .. }) => actions,
        Err(e) => {
            println!("W12 {name}: not accepted from the start state ({e}); skipped");
            return 0;
        }
    };
    let goal = uncrashed.state().clone();
    let mut bad = 0;
    for crash_after in 0..=actions.len() {
        let mut crashed = state.clone();
        for action in &actions[..crash_after] {
            crashed.apply_action(action);
        }
        let reached_goal = crashed == goal;
        let mut machine = state_machine(crashed);
        let replay = machine.apply(operation);
        let same = machine.state() == &goal;
        let verdict = if replay.is_err() && !reached_goal {
            "REJECTED"
        } else if !same {
            "DIVERGES"
        } else {
            "ok"
        };
        if verdict != "ok" {
            bad += 1;
            println!(
                "W12 {name}: crash after {crash_after} of {} actions ({:?}): {verdict}{}",
                actions.len(),
                actions[..crash_after].last().map(|a| format!("{a:?}").chars().take(60).collect::<String>()),
                replay.as_ref().err().map(|e| format!(", error: {e}")).unwrap_or_default(),
            );
        }
    }
    println!("W12 {name}: {} actions, {} crash points, {bad} bad", actions.len(), actions.len() + 1);
    bad
}

fn w12_move(shard_id: ShardId, to_shard_id: ShardId) -> ShardTransfer {
    ShardTransfer {
        shard_id,
        to_shard_id: Some(to_shard_id),
        from: PEER_ID,
        to: PEER_ID,
        sync: true,
        method: Some(ShardTransferMethod::ReshardingStreamRecords),
        filter: None,
    }
}

fn w12_transfer_op(operation: ShardTransferOperations) -> ConsensusOperations {
    collection_meta_op(CollectionMetaOperations::TransferShard(COLLECTION.into(), operation))
}

fn w12_set(shard_id: ShardId, peer_id: PeerId, state: ReplicaState) -> ConsensusOperations {
    collection_meta_op(CollectionMetaOperations::SetShardReplicaState(SetShardReplicaState {
        collection_name: COLLECTION.into(),
        shard_id,
        peer_id,
        state,
        from_state: None,
    }))
}

fn w12_remove(shard_id: ShardId, peer_id: PeerId) -> ConsensusOperations {
    let mut operation = UpdateCollectionOperation::new_empty(COLLECTION.into());
    operation.set_shard_replica_changes(vec![collection::shards::replica_set::Change::Remove(shard_id, peer_id)]);
    collection_meta_op(CollectionMetaOperations::UpdateCollection(operation))
}

// Two shards; with `two_replicas`, each also has an Active replica on OTHER_PEER_ID.
fn w12_base(two_replicas: bool) -> ClusterState {
    let mut state = auto_resharding_state(2);
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    add_peer(&mut state, OTHER_PEER_ID, Some("1.18.0"));
    if two_replicas {
        let collection = state.collections.get_mut(COLLECTION).expect("collection");
        for shard in collection.shards.values_mut() {
            shard.replicas.insert(OTHER_PEER_ID, ReplicaState::Active);
        }
    }
    state
}

fn w12_after(state: ClusterState, operations: &[ConsensusOperations]) -> ClusterState {
    let mut machine = state_machine(state);
    for (i, operation) in operations.iter().enumerate() {
        if let Err(e) = machine.apply(operation) {
            panic!("W12 setup step {i} rejected: {e}");
        }
    }
    machine.state().clone()
}

#[test]
fn w12_p1_probe() {
    let mut bad = 0;
    for two in [false, true] {
        let t = if two { "two replicas" } else { "one replica" };
        let base = w12_base(two);
        let up = resharding_key(ReshardingDirection::Up, 2);
        let down = resharding_key(ReshardingDirection::Down, 1);
        let start = |k: &ReshardKey| resharding_op(ReshardingOperation::Start(k.clone()));
        let abort = |k: &ReshardKey| resharding_op(ReshardingOperation::Abort(k.clone()));
        let read = |k: &ReshardKey| resharding_op(ReshardingOperation::CommitRead(k.clone()));
        let write = |k: &ReshardKey| resharding_op(ReshardingOperation::CommitWrite(k.clone()));
        let finish = |k: &ReshardKey| resharding_op(ReshardingOperation::Finish(k.clone()));
        let mv_up = w12_move(0, 2);
        let mv_down = w12_move(1, 0);
        let mstart = |m: &ShardTransfer| w12_transfer_op(ShardTransferOperations::Start(m.clone()));
        let mfinish = |m: &ShardTransfer| w12_transfer_op(ShardTransferOperations::Finish(m.clone()));
        let mabort = |m: &ShardTransfer| {
            w12_transfer_op(ShardTransferOperations::Abort { transfer: m.key(), reason: "probe".into() })
        };

        // the five resharding operations
        bad += w12_probe(&format!("[{t}] start up"), &base, &start(&up));
        bad += w12_probe(&format!("[{t}] start down"), &base, &start(&down));
        let s_up = w12_after(base.clone(), &[start(&up)]);
        let s_down = w12_after(base.clone(), &[start(&down)]);
        bad += w12_probe(&format!("[{t}] abort up, no move"), &s_up, &abort(&up));
        bad += w12_probe(&format!("[{t}] abort down, no move"), &s_down, &abort(&down));
        bad += w12_probe(&format!("[{t}] commit read up"), &s_up, &read(&up));
        let s_up_r = w12_after(s_up.clone(), &[read(&up)]);
        bad += w12_probe(&format!("[{t}] commit write up"), &s_up_r, &write(&up));
        let s_up_w = w12_after(s_up_r.clone(), &[write(&up)]);
        bad += w12_probe(&format!("[{t}] finish up"), &s_up_w, &finish(&up));
        let s_down_w = w12_after(s_down.clone(), &[read(&down), write(&down)]);
        bad += w12_probe(&format!("[{t}] finish down"), &s_down_w, &finish(&down));

        // the moves, and the resharding operations with a move registered
        bad += w12_probe(&format!("[{t}] move start (up)"), &s_up, &mstart(&mv_up));
        bad += w12_probe(&format!("[{t}] move start (down)"), &s_down, &mstart(&mv_down));
        let m_up = w12_after(s_up.clone(), &[mstart(&mv_up)]);
        let m_down = w12_after(s_down.clone(), &[mstart(&mv_down)]);
        bad += w12_probe(&format!("[{t}] move finish (up)"), &m_up, &mfinish(&mv_up));
        bad += w12_probe(&format!("[{t}] move finish (down)"), &m_down, &mfinish(&mv_down));
        bad += w12_probe(&format!("[{t}] move abort (up)"), &m_up, &mabort(&mv_up));
        bad += w12_probe(&format!("[{t}] move abort (down)"), &m_down, &mabort(&mv_down));
        bad += w12_probe(&format!("[{t}] abort up, move registered"), &m_up, &abort(&up));
        bad += w12_probe(&format!("[{t}] abort down, move registered"), &m_down, &abort(&down));
        let m_down_w = w12_after(m_down.clone(), &[mfinish(&mv_down), read(&down), write(&down)]);
        bad += w12_probe(&format!("[{t}] finish down, after its move"), &m_down_w, &finish(&down));

        // a deactivation or a removal of a replica that takes part in a move
        bad += w12_probe(&format!("[{t}] deactivate the filled replica (up)"), &m_up, &w12_set(2, PEER_ID, ReplicaState::Dead));
        bad += w12_probe(&format!("[{t}] deactivate the move's source (up)"), &m_up, &w12_set(0, PEER_ID, ReplicaState::Dead));
        bad += w12_probe(&format!("[{t}] deactivate the move's destination (down)"), &m_down, &w12_set(0, PEER_ID, ReplicaState::Dead));
        bad += w12_probe(&format!("[{t}] deactivate the move's source (down)"), &m_down, &w12_set(1, PEER_ID, ReplicaState::Dead));
        bad += w12_probe(&format!("[{t}] remove the move's source (up)"), &m_up, &w12_remove(0, PEER_ID));
        bad += w12_probe(&format!("[{t}] remove the move's destination (down)"), &m_down, &w12_remove(0, PEER_ID));
        bad += w12_probe(&format!("[{t}] remove the move's source (down)"), &m_down, &w12_remove(1, PEER_ID));
    }
    println!("W12 total bad crash points: {bad}");

    // positive control: W5's known case (a deactivation that aborts an ordinary transfer; findings E1') must show
    let mut state = transfer_state();
    add_peer(&mut state, 44, Some("1.18.0"));
    let known = w12_after(state, &[
        w12_set(0, 44, ReplicaState::Initializing),
        w12_transfer_op(ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords))),
        w12_set(0, OTHER_PEER_ID, ReplicaState::Active),
    ]);
    let control = w12_probe("positive control (W5)", &known, &w12_set(0, PEER_ID, ReplicaState::Dead));
    println!("W12 positive control bad crash points: {control}");
    assert!(control > 0, "the probe does not see the known case");
}

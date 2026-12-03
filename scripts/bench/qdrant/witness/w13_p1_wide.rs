
// [QD16, probe W13] P1 (a replay after a crash converges) for resharding and moves, widened past W12's hand-picked
// scenarios: a bounded exploration. From each base (one or two replicas per shard; automatic sharding or a shard key;
// a scale-up or a scale-down started), every state reachable by up to `W13_DEPTH` accepted operations out of a fixed
// menu (starts and finishes of moves and of ordinary transfers between any two of three peers, the commits) is a
// context; in every context every operation of the menu (plus aborts, deactivations, activations, removals, the
// resharding's own finish and abort) is probed as W12 probes one: every prefix of its plan applied, the operation
// replayed, the state compared with the goal. Appended after w12_p1_probe.rs (it uses its helpers).
const W13_DEPTH: usize = 2;
const W13_THIRD: PeerId = 44;

fn w13_transfer(shard_id: ShardId, to_shard_id: Option<ShardId>, from: PeerId, to: PeerId) -> ShardTransfer {
    ShardTransfer {
        shard_id,
        to_shard_id,
        from,
        to,
        sync: true,
        method: Some(if to_shard_id.is_some() {
            ShardTransferMethod::ReshardingStreamRecords
        } else {
            ShardTransferMethod::StreamRecords
        }),
        filter: None,
    }
}

// The menu: (label, operation, may it be a setup step).
fn w13_menu(key: &ReshardKey) -> Vec<(String, ConsensusOperations, bool)> {
    let peers = [PEER_ID, OTHER_PEER_ID, W13_THIRD];
    let mut menu = Vec::new();
    menu.push(("reshard commit-read".to_string(), resharding_op(ReshardingOperation::CommitRead(key.clone())), true));
    menu.push(("reshard commit-write".to_string(), resharding_op(ReshardingOperation::CommitWrite(key.clone())), true));
    menu.push(("reshard finish".to_string(), resharding_op(ReshardingOperation::Finish(key.clone())), false));
    menu.push(("reshard abort".to_string(), resharding_op(ReshardingOperation::Abort(key.clone())), false));
    for shard_id in 0..3u32 {
        for from in peers {
            for to in peers {
                // moves (a resharding transfer names the shard it fills)
                for to_shard_id in 0..3u32 {
                    if to_shard_id == shard_id {
                        continue;
                    }
                    let t = w13_transfer(shard_id, Some(to_shard_id), from, to);
                    let l = format!("{shard_id}@{from}->{to_shard_id}@{to}");
                    menu.push((format!("move start {l}"), w12_transfer_op(ShardTransferOperations::Start(t.clone())), true));
                    menu.push((format!("move finish {l}"), w12_transfer_op(ShardTransferOperations::Finish(t.clone())), true));
                    menu.push((
                        format!("move abort {l}"),
                        w12_transfer_op(ShardTransferOperations::Abort { transfer: t.key(), reason: "probe".into() }),
                        false,
                    ));
                }
                // ordinary transfers
                if from != to {
                    let t = w13_transfer(shard_id, None, from, to);
                    let l = format!("{shard_id}@{from}->{to}");
                    menu.push((format!("transfer start {l}"), w12_transfer_op(ShardTransferOperations::Start(t.clone())), true));
                    menu.push((format!("transfer finish {l}"), w12_transfer_op(ShardTransferOperations::Finish(t.clone())), true));
                    menu.push((
                        format!("transfer abort {l}"),
                        w12_transfer_op(ShardTransferOperations::Abort { transfer: t.key(), reason: "probe".into() }),
                        false,
                    ));
                }
            }
        }
        for peer in peers {
            menu.push((format!("deactivate {shard_id}@{peer}"), w12_set(shard_id, peer, ReplicaState::Dead), false));
            menu.push((format!("activate {shard_id}@{peer}"), w12_set(shard_id, peer, ReplicaState::Active), false));
            menu.push((format!("remove {shard_id}@{peer}"), w12_remove(shard_id, peer), false));
        }
    }
    menu
}

// One probe, quiet: (accepted, crash points, the bad ones as text).
fn w13_probe(state: &ClusterState, operation: &ConsensusOperations) -> (bool, usize, Vec<String>) {
    let mut uncrashed = state_machine(state.clone());
    let actions = match uncrashed.apply(operation) {
        Ok(Plan { actions, .. }) => actions,
        Err(_) => return (false, 0, Vec::new()),
    };
    let goal = uncrashed.state().clone();
    let mut bad = Vec::new();
    for crash_after in 0..=actions.len() {
        let mut crashed = state.clone();
        for action in &actions[..crash_after] {
            crashed.apply_action(action);
        }
        let reached_goal = crashed == goal;
        let mut machine = state_machine(crashed);
        let replay = machine.apply(operation);
        let same = machine.state() == &goal;
        if replay.is_err() && !reached_goal {
            bad.push(format!(
                "crash after {crash_after} of {}: REJECTED ({})",
                actions.len(),
                replay.as_ref().err().map(|e| e.to_string()).unwrap_or_default()
            ));
        } else if !same {
            bad.push(format!("crash after {crash_after} of {}: DIVERGES", actions.len()));
        }
    }
    (true, actions.len() + 1, bad)
}

fn w13_explore(name: &str, base: ClusterState, key: &ReshardKey) -> usize {
    let menu = w13_menu(key);
    // the contexts: breadth first over the setup steps, one representative per state (compared as states: a
    // `Debug` text of a hash map is not canonical)
    let mut contexts: Vec<(ClusterState, String)> = Vec::new();
    contexts.push((base, "start".to_string()));
    let mut frontier = 0;
    for _depth in 0..W13_DEPTH {
        let end = contexts.len();
        for i in frontier..end {
            for (label, operation, setup) in &menu {
                if !*setup {
                    continue;
                }
                let mut machine = state_machine(contexts[i].0.clone());
                if machine.apply(operation).is_ok() {
                    let next = machine.state().clone();
                    if !contexts.iter().any(|(state, _)| state == &next) {
                        let path = format!("{}; {label}", contexts[i].1);
                        contexts.push((next, path));
                    }
                }
            }
        }
        frontier = end;
    }
    let (mut accepted, mut points, mut bad) = (0usize, 0usize, 0usize);
    // the bad points by class: the operation's kind and the replay's verdict, with the ids left out
    let mut classes: std::collections::BTreeMap<String, (usize, Vec<(usize, String)>)> = std::collections::BTreeMap::new();
    let strip = |t: &str| t.chars().filter(|c| !c.is_ascii_digit()).collect::<String>();
    for (state, path) in &contexts {
        for (label, operation, _) in &menu {
            let (ok, n, b) = w13_probe(state, operation);
            if !ok {
                continue;
            }
            accepted += 1;
            points += n;
            if !b.is_empty() {
                bad += b.len();
                let kind = label.split(' ').take(2).collect::<Vec<_>>().join(" ");
                let verdict = b[0].splitn(2, ": ").nth(1).unwrap_or("");
                let class = format!("{} / {}", strip(&kind), strip(verdict));
                if std::env::var("W13_ALL").is_ok() {
                    println!("W13BAD\t{name}\t{path}\t{label}\t{}\t{}", b.len(), b[0]);
                }
                let entry = classes.entry(class).or_default();
                entry.0 += b.len();
                entry.1.push((path.len(), format!("in [{path}] op [{label}]: {}", b.join(" | "))));
            }
        }
    }
    println!("W13 {name}: {} contexts, {accepted} accepted probes, {points} crash points, {bad} bad", contexts.len());
    for (class, (n, examples)) in classes.iter_mut() {
        println!("W13 {name}:   {n:5} bad: {class}");
        examples.sort();
        for (_, example) in examples.iter().take(2) {
            println!("W13 {name}:         e.g. {example}");
        }
    }
    bad
}

#[test]
fn w13_p1_wide() {
    let mut bad = 0;
    for two in [false, true] {
        for custom in [false, true] {
            let t = format!("{}, {}", if two { "two replicas" } else { "one replica" }, if custom { "shard key" } else { "auto" });
            let shard_key = ShardKey::from("north");
            let mut base = if custom {
                let mut state = custom_sharding_state();
                let collection = state.collections.get_mut(COLLECTION).expect("collection");
                for shard_id in 0..2u32 {
                    collection
                        .shards
                        .insert(shard_id, ShardInfo { replicas: HashMap::from([(PEER_ID, ReplicaState::Active)]) });
                }
                add_shard_key(&mut state, shard_key.clone(), &[0, 1]);
                state
            } else {
                auto_resharding_state(2)
            };
            add_peer(&mut base, PEER_ID, Some("1.18.0"));
            add_peer(&mut base, OTHER_PEER_ID, Some("1.18.0"));
            add_peer(&mut base, W13_THIRD, Some("1.18.0"));
            if two {
                let collection = base.collections.get_mut(COLLECTION).expect("collection");
                for shard in collection.shards.values_mut() {
                    shard.replicas.insert(OTHER_PEER_ID, ReplicaState::Active);
                }
            }
            for (dir, shard_id, d) in [(ReshardingDirection::Up, 2, "up"), (ReshardingDirection::Down, 1, "down")] {
                let mut key = resharding_key(dir, shard_id);
                if custom {
                    key.shard_key = Some(shard_key.clone());
                }
                // the start itself, from the base
                let (ok, n, b) = w13_probe(&base, &resharding_op(ReshardingOperation::Start(key.clone())));
                println!("W13 [{t}, {d}] start: accepted {ok}, {n} crash points, {} bad {b:?}", b.len());
                bad += b.len();
                let mut machine = state_machine(base.clone());
                if machine.apply(&resharding_op(ReshardingOperation::Start(key.clone()))).is_err() {
                    println!("W13 [{t}, {d}]: the start is rejected; skipped");
                    continue;
                }
                bad += w13_explore(&format!("[{t}, {d}]"), machine.state().clone(), &key);
            }
        }
    }
    println!("W13 total bad crash points: {bad}");
}

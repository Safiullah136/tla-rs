use std::sync::Arc;
use std::time::Duration;

use maplit::btreeset;
use openraft::Config;
use openraft::async_runtime::WatchReceiver;
use openraft::ServerState;
use openraft::Vote;
use openraft::storage::RaftLogReader;
use openraft_memstore::ClientRequest;
use openraft_memstore::IntoMemClientRequest;
use openraft_memstore::TypeConfig;
use openraft::type_config::TypeConfigExt;

use crate::fixtures::RaftRouter;
use crate::fixtures::ut_harness;

/// [F-O2 witness] A leader sends an entry before its own flush; the followers persist it; the leader crashes
/// before the flush and loses it; it restores itself as leader of the same vote (`enable_leader_restore`, the
/// default) and writes a new entry, which takes the lost entry's log id. A follower keeps the lost entry under that
/// log id. The only scaffolding is the log store's lossy mode (a delayed flush and a crash that drops unflushed
/// entries).
#[tracing::instrument]
#[test_harness::test(harness = ut_harness)]
async fn f_o2_leader_restore_reuses_log_id() -> anyhow::Result<()> {
    let config = Arc::new(
        Config {
            enable_heartbeat: false,
            enable_tick: false,
            ..Default::default()
        }
        .validate()?,
    );

    let mut router = RaftRouter::new(config.clone());

    tracing::info!("--- bring up a cluster of 3 voters, node-0 the leader");
    let mut log_index = router.new_cluster(btreeset! {0,1,2}, btreeset! {}).await?;
    log_index += router.client_request_many(0, "foo", 1).await?;
    let x_index = log_index + 1;

    tracing::info!(x_index, "--- the leader writes X without flushing it; only follower 1 receives it (X is not committed)");
    router.set_unreachable(2, true);
    let (ls0, _sm0) = router.get_storage_handle(&0)?;
    ls0.set_lossy(true);
    let r0 = router.get_raft_handle(&0)?;
    let _x = TypeConfig::spawn(async move { r0.client_write(ClientRequest::make_request("x", 1)).await });
    router.wait(&1, timeout()).log_index(Some(x_index), "follower 1 holds X").await?;

    let (mut ls1, _sm1) = router.get_storage_handle(&1)?;
    let x_on_f1 = ls1.try_get_log_entries(x_index..=x_index).await?;
    tracing::info!("X on follower 1: {:?}", x_on_f1);

    tracing::info!("--- the leader crashes before its flush and restarts with the persisted log");
    let (node0, ls0, sm0) = router.remove_node(0).unwrap();
    node0.shutdown().await?;
    let dropped = ls0.crash_drop_unflushed().await;
    ls0.set_lossy(false);
    tracing::info!("dropped unflushed indexes: {:?}", dropped);
    assert!(dropped.contains(&x_index), "X was not flushed on the leader");
    router.new_raft_node_with_sto(0, ls0.clone(), sm0).await;

    router.wait(&0, timeout()).state(ServerState::Leader, "restored as leader").await?;
    router.wait(&0, timeout()).vote(Vote::new_committed(1, 0), "the same vote").await?;
    router.set_unreachable(2, false);
    router.get_raft_handle(&0)?.trigger().heartbeat().await?;
    router.wait(&0, timeout()).leader_with_quorum_acked(None, "the restored leader's lease").await?;

    tracing::info!("--- the restored leader writes Y; it commits with follower 2");
    router.client_request(0, "y", 1).await?;
    router.wait(&0, timeout()).applied_index_at_least(Some(x_index), "the leader applies Y").await?;
    router.wait(&2, timeout()).applied_index_at_least(Some(x_index), "follower 2 applies Y").await?;
    router.wait(&1, timeout()).applied_index_at_least(Some(x_index), "follower 1 applies the entry at X's index").await?;
    let (mut ls2, _sm2) = router.get_storage_handle(&2)?;
    let y_on_f2 = ls2.try_get_log_entries(x_index..=x_index).await?;
    println!("F-O2 follower 2 @{}: {:?}", x_index, y_on_f2);

    let mut ls0r = ls0.clone();
    let y_on_leader = ls0r.try_get_log_entries(x_index..=x_index).await?;
    let x_on_f1_now = ls1.try_get_log_entries(x_index..=x_index).await?;
    tracing::info!("leader's entry at {}: {:?}", x_index, y_on_leader);
    tracing::info!("follower 1's entry at {}: {:?}", x_index, x_on_f1_now);
    println!("F-O2 leader   @{}: {:?}", x_index, y_on_leader);
    println!("F-O2 follower @{}: {:?}", x_index, x_on_f1_now);

    // the state machines after applying index x_index
    let (_l0, sm0r) = router.get_storage_handle(&0)?;
    let (_l1, sm1r) = router.get_storage_handle(&1)?;
    let (_l2, sm2r) = router.get_storage_handle(&2)?;
    let st0 = sm0r.get_state_machine().await;
    let st1 = sm1r.get_state_machine().await;
    let st2 = sm2r.get_state_machine().await;
    println!("F-O2 sm node 0: applied {:?}, clients {:?}", st0.last_applied_log, st0.client_status.keys().collect::<std::collections::BTreeSet<_>>());
    println!("F-O2 sm node 1: applied {:?}, clients {:?}", st1.last_applied_log, st1.client_status.keys().collect::<std::collections::BTreeSet<_>>());
    println!("F-O2 sm node 2: applied {:?}, clients {:?}", st2.last_applied_log, st2.client_status.keys().collect::<std::collections::BTreeSet<_>>());
    assert!(st1.client_status.contains_key("x") && !st1.client_status.contains_key("y"), "follower 1 applied X");
    assert!(st0.client_status.contains_key("y") && !st0.client_status.contains_key("x"), "the leader applied Y");

    assert_eq!(y_on_leader[0].log_id, x_on_f1_now[0].log_id, "one log id");
    assert_ne!(
        format!("{:?}", y_on_leader[0].payload),
        format!("{:?}", x_on_f1_now[0].payload),
        "two entries under one log id, both applied"
    );

    Ok(())
}

/// [F-O2 control] The same run with `enable_leader_restore` off: the node comes back as a follower, wins a normal
/// election at term 2, and its entry at X's index has a new log id, so follower 1 truncates X. No divergence.
#[tracing::instrument]
#[test_harness::test(harness = ut_harness)]
async fn f_o2_control_restore_disabled() -> anyhow::Result<()> {
    let config = Arc::new(
        Config {
            enable_heartbeat: false,
            enable_tick: false,
            enable_leader_restore: Some(false),
            ..Default::default()
        }
        .validate()?,
    );

    let mut router = RaftRouter::new(config.clone());
    let mut log_index = router.new_cluster(btreeset! {0,1,2}, btreeset! {}).await?;
    log_index += router.client_request_many(0, "foo", 1).await?;
    let x_index = log_index + 1;

    router.set_unreachable(2, true);
    let (ls0, _sm0) = router.get_storage_handle(&0)?;
    ls0.set_lossy(true);
    let r0 = router.get_raft_handle(&0)?;
    let _x = TypeConfig::spawn(async move { r0.client_write(ClientRequest::make_request("x", 1)).await });
    router.wait(&1, timeout()).log_index(Some(x_index), "follower 1 holds X").await?;

    let (node0, ls0, sm0) = router.remove_node(0).unwrap();
    node0.shutdown().await?;
    let dropped = ls0.crash_drop_unflushed().await;
    ls0.set_lossy(false);
    assert!(dropped.contains(&x_index));
    router.new_raft_node_with_sto(0, ls0.clone(), sm0).await;
    router.set_unreachable(2, false);

    // no ticks: once the old leader's lease is over, elect the most up-to-date node (follower 1) by hand
    TypeConfig::sleep(Duration::from_millis(1_500)).await;
    router.get_raft_handle(&1)?.trigger().elect(false).await?;
    router.wait(&1, timeout()).state(ServerState::Leader, "node 1 elected").await?;
    router.get_raft_handle(&1)?.trigger().heartbeat().await?;
    router.wait(&1, timeout()).leader_with_quorum_acked(None, "lease").await?;

    router.client_request(1, "y", 1).await?;
    let last = router.get_raft_handle(&1)?.metrics().borrow_watched().last_log_index;
    for id in [0, 1, 2] {
        router.wait(&id, timeout()).applied_index_at_least(last, "all apply").await?;
    }
    let (_l0, sm0r) = router.get_storage_handle(&0)?;
    let (_l1, sm1r) = router.get_storage_handle(&1)?;
    let st0 = sm0r.get_state_machine().await;
    let st1 = sm1r.get_state_machine().await;
    println!("F-O2 control sm node 0: clients {:?}", st0.client_status.keys().collect::<std::collections::BTreeSet<_>>());
    println!("F-O2 control sm node 1: clients {:?}", st1.client_status.keys().collect::<std::collections::BTreeSet<_>>());
    let (_l2, sm2r) = router.get_storage_handle(&2)?;
    let st2 = sm2r.get_state_machine().await;
    println!("F-O2 control sm node 2: clients {:?}", st2.client_status.keys().collect::<std::collections::BTreeSet<_>>());
    assert_eq!(st0.client_status, st1.client_status, "the state machines agree");
    assert_eq!(st0.client_status, st2.client_status, "the state machines agree");
    Ok(())
}

fn timeout() -> Option<Duration> {
    Some(Duration::from_millis(2_000))
}

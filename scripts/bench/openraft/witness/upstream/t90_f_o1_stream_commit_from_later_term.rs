use std::collections::BTreeSet;
use std::time::Duration;

use maplit::btreeset;
use openraft::Config;
use openraft::ServerState;
use openraft::Vote;
use openraft::async_runtime::WatchReceiver;
use openraft::errors::Infallible;
use openraft::errors::RPCError;
use openraft::errors::Unreachable;
use openraft::f_o1_hook;
use openraft::storage::RaftLogReader;
use openraft::type_config::TypeConfigExt;
use openraft_memstore::ClientRequest;
use openraft_memstore::IntoMemClientRequest;
use openraft_memstore::TypeConfig;

use crate::fixtures::RaftRouter;
use crate::fixtures::rpc_kind::RpcKind;
use crate::fixtures::rpc_request::RpcRequest;
use crate::fixtures::ut_harness;

const A: u64 = 0;
const B: u64 = 1;
const F: u64 = 4;

/// [F-O1 witness] A's stream to F passes its leader check at term 1 with entry X and pauses before reading the
/// commit (the only scaffolding: a pause in that window, standing for the thread being descheduled). Without F,
/// B leads at term 2 and overwrites X's index; A leads again at term 3 and commits. The stream resumes and sends F
/// vote 1, entry X and A's term-3 commit. F, which has seen neither term 2 nor term 3, commits and applies X.
#[tracing::instrument]
#[test_harness::test(harness = ut_harness)]
async fn f_o1_stream_commit_from_later_term() -> anyhow::Result<()> {
    // F_O1_FIXED: the run on the fixed stream (commit read before the leader check); F must not apply X
    let fixed = std::env::var("F_O1_FIXED").is_ok();
    let (router, x_index) = run(true).await?;

    let applied = router.wait_with_timeout(&F, timeout()).applied_index_at_least(Some(x_index), "F applies the entry at X's index").await;
    let (x_on_f, f_clients, f_applied) = entry_and_sm(&router, F, x_index).await?;
    let (x_on_a, a_clients, a_applied) = entry_and_sm(&router, A, x_index).await?;
    let tag = if fixed { "F-O1 fixed" } else { "F-O1" };
    println!("{} node A @{}: {}; applied {}; clients {:?}", tag, x_index, x_on_a, a_applied, a_clients);
    println!("{} node F @{}: {}; applied {}; clients {:?}", tag, x_index, x_on_f, f_applied, f_clients);

    if fixed {
        assert!(applied.is_err() && !f_clients.contains("x"), "with the fix F does not apply X");
        return Ok(());
    }
    applied?;
    assert!(f_clients.contains("x"), "F applied X");
    assert!(!a_clients.contains("x"), "the cluster overwrote X");
    assert_ne!(x_on_a, x_on_f, "two entries applied at one index");
    Ok(())
}

/// [F-O1 control] The same run without the pause: the stream sends X at term 1 with the term-1 commit. F holds X
/// but never commits it.
#[tracing::instrument]
#[test_harness::test(harness = ut_harness)]
async fn f_o1_control_no_pause() -> anyhow::Result<()> {
    let (router, x_index) = run(false).await?;

    TypeConfig::sleep(Duration::from_millis(1_000)).await;
    let (x_on_f, f_clients, f_applied) = entry_and_sm(&router, F, x_index).await?;
    let (x_on_a, a_clients, a_applied) = entry_and_sm(&router, A, x_index).await?;
    println!("F-O1 control node A @{}: {}; applied {}; clients {:?}", x_index, x_on_a, a_applied, a_clients);
    println!("F-O1 control node F @{}: {}; applied {}; clients {:?}", x_index, x_on_f, f_applied, f_clients);

    assert!(!f_clients.contains("x"), "F did not apply X");
    Ok(())
}

/// Drives the run up to the release of the paused request; returns X's index.
async fn run(pause: bool) -> anyhow::Result<(RaftRouter, u64)> {
    let config = Config {
        enable_heartbeat: false,
        enable_tick: false,
        ..Default::default()
    };

    let mut router = RaftRouter::new(config)?;

    tracing::info!("--- a cluster of 5 voters, A = node 0 the leader at term 1, F = node 4");
    let mut log_index = router.new_cluster(btreeset! {0,1,2,3,4}, btreeset! {}).await?;
    log_index += router.client_request_many(A, "foo", 1).await?.count;
    for id in 0..5 {
        router.wait_with_timeout(&id, timeout()).applied_index(Some(log_index), "foo applied").await?;
    }
    let x_index = log_index + 1;

    tracing::info!("--- from here F receives only vote-1 AppendEntries (A's term-1 stream)");
    let old_vote = Vote::new_committed(1, A);
    router
        .set_rpc_pre_hook(RpcKind::AppendEntries, move |call| {
            let pass = call.to != F || matches!(&call.request, RpcRequest::AppendEntries(ae) if ae.vote == old_vote);
            async move { if pass { Ok(()) } else { Err(cut_off()) } }
        })
        .await;
    for t in [RpcKind::Vote, RpcKind::PreVote, RpcKind::InstallSnapshot, RpcKind::InstallFullSnapshot, RpcKind::TransferLeader] {
        router
            .set_rpc_pre_hook(t, move |call| async move { if call.to != F { Ok(()) } else { Err(cut_off()) } })
            .await;
    }

    tracing::info!(x_index, "--- term 1: A writes X; B, C, D unreachable; A's stream to F holds X");
    for id in [1, 2, 3] {
        router.set_unreachable(id, true);
    }
    if pause {
        f_o1_hook::arm(F);
    }
    let r0 = router.get_raft_handle(&A)?;
    let _x = TypeConfig::spawn(async move { r0.client_write(ClientRequest::make_request("x", 1)).await });
    if pause {
        wait_until(|| f_o1_hook::is_paused(), "the stream to F paused after its leader check").await?;
    } else {
        router.wait_with_timeout(&F, timeout()).log_index(Some(x_index), "F holds X").await?;
    }

    tracing::info!("--- term 2: B leads with C, D (A unreachable, F cut off) and overwrites X's index");
    router.set_unreachable(A, true);
    for id in [1, 2, 3] {
        router.set_unreachable(id, false);
    }
    TypeConfig::sleep(Duration::from_millis(1_500)).await;
    router.get_raft_handle(&B)?.trigger().elect(false).await?;
    router.wait_with_timeout(&B, timeout()).state(ServerState::Leader, "B elected").await?;
    router.wait_with_timeout(&B, timeout()).vote(Vote::new_committed(2, B), "B leads at term 2").await?;
    router.get_raft_handle(&B)?.trigger().heartbeat().await?;
    router.wait_with_timeout(&B, timeout()).leader_with_quorum_acked(None, "B's lease").await?;
    router.client_request(B, "y", 1).await?;

    tracing::info!("--- A rejoins, steps down and takes B's log");
    router.set_unreachable(A, false);
    router.get_raft_handle(&B)?.trigger().heartbeat().await?;
    router.client_request(B, "y", 2).await?;
    let b_last = router.get_raft_handle(&B)?.metrics().borrow_watched().last_log_index;
    router.wait_with_timeout(&A, timeout()).log_index(b_last, "A holds B's log").await?;

    tracing::info!("--- term 3: A leads with B, C, D and commits");
    TypeConfig::sleep(Duration::from_millis(1_500)).await;
    router.get_raft_handle(&A)?.trigger().elect(false).await?;
    router.wait_with_timeout(&A, timeout()).state(ServerState::Leader, "A elected again").await?;
    router.wait_with_timeout(&A, timeout()).vote(Vote::new_committed(3, A), "A leads at term 3").await?;
    router.get_raft_handle(&A)?.trigger().heartbeat().await?;
    router.wait_with_timeout(&A, timeout()).leader_with_quorum_acked(None, "A's lease").await?;
    router.client_request(A, "z", 1).await?;
    let a_last = router.get_raft_handle(&A)?.metrics().borrow_watched().last_log_index;
    router.wait_with_timeout(&A, timeout()).applied_index(a_last, "A commits at term 3").await?;
    let f_metrics = router.get_raft_handle(&F)?.metrics().borrow_watched().clone();
    println!(
        "F-O1 before release: F vote {:?}, last log {:?}, applied {:?}",
        f_metrics.vote, f_metrics.last_log_index, f_metrics.last_applied
    );

    if pause {
        assert!(f_o1_hook::is_paused(), "still paused");
        tracing::info!("--- the stream resumes");
        f_o1_hook::release();
    }
    Ok((router, x_index))
}

fn cut_off() -> RPCError<TypeConfig, Infallible> {
    RPCError::Unreachable(Unreachable::<TypeConfig>::from_string("F-O1: F cut off"))
}

async fn entry_and_sm(router: &RaftRouter, id: u64, index: u64) -> anyhow::Result<(String, BTreeSet<String>, String)> {
    let (mut ls, sm) = router.get_storage_handle(&id)?;
    let ents = ls.try_get_log_entries(index..=index).await?;
    let st = sm.get_state_machine().await;
    let ent = ents.first().map(|e| format!("{}", e.log_id)).unwrap_or_default();
    let clients = st.client_status.keys().cloned().collect();
    Ok((ent, clients, format!("{:?}", st.last_applied_log)))
}

async fn wait_until(f: impl Fn() -> bool, msg: &str) -> anyhow::Result<()> {
    for _ in 0..500 {
        if f() {
            return Ok(());
        }
        TypeConfig::sleep(Duration::from_millis(10)).await;
    }
    anyhow::bail!("timeout: {}", msg)
}

fn timeout() -> Duration {
    Duration::from_millis(5_000)
}

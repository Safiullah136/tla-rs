use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::Duration;

use maplit::btreeset;
use openraft::Config;
use openraft::EntryPayload;
use openraft::Membership;
use openraft::RPCTypes;
use openraft::ServerState;
use openraft::Vote;
use openraft::async_runtime::WatchReceiver;
use openraft::errors::RPCError;
use openraft::errors::Unreachable;
use openraft::storage::RaftLogReader;
use openraft::type_config::TypeConfigExt;
use openraft_memstore::TypeConfig;

use crate::fixtures::RaftRouter;
use crate::fixtures::rpc_request::RpcRequest;
use crate::fixtures::ut_harness;

const A: u64 = 0;
const B: u64 = 1;
const C: u64 = 2;
const D: u64 = 3;
const E: u64 = 4;
const F: u64 = 5;

/// [F-O4 witness] From one committed joint parent P = [C1, C2] (C1 = {A, B, C}, C2 = {D, E, F}), two leaders of
/// different terms each propose a uniform child through the library's own transition rule: A at term 1 proposes
/// Y = [C2] (the second step of its change, held by F only), D at term 2 proposes X = [C1] with
/// `change_membership`, which takes no own-term barrier, while D's blank entry at Y's index is not yet committed.
/// B and C commit D's blank and X under [C1]; F then leads at term 3 under its effective Y and commits Y with E
/// under [C2]. The same index is committed with two different entries, and the two halves hold two memberships.
///
/// Scaffolding: none in the library. The test drives the steps with the router's RPC hooks (which requests reach
/// which node) and the two membership appends of A through `append_membership`, standing for the two steps of
/// one `change_membership` call, so that P's commit reaches D before Y is proposed.
#[tracing::instrument]
#[test_harness::test(harness = ut_harness)]
async fn f_o4_two_children_of_a_joint_parent() -> anyhow::Result<()> {
    // F_O4_FIXED: the run on the fixed `change_membership` (the own-term barrier taken); D's change must be refused
    let fixed = std::env::var("F_O4_FIXED").is_ok();
    let config = Arc::new(
        Config {
            enable_heartbeat: false,
            enable_tick: false,
            ..Default::default()
        }
        .validate()?,
    );
    let mut router = RaftRouter::new(config.clone());

    tracing::info!("--- a cluster of voters C1 = {{A, B, C}} and learners {{D, E, F}}; A leads at term 1");
    let mut log_index = router.new_cluster(btreeset! {A, B, C}, btreeset! {D, E, F}).await?;
    log_index += router.client_request_many(A, "foo", 1).await?;
    for id in 0..6 {
        router.wait(&id, timeout()).applied_index(Some(log_index), "foo applied").await?;
    }
    let nodes = (0..6u64).map(|i| (i, ())).collect::<BTreeMap<_, _>>();

    tracing::info!("--- step 1 of A's change: the joint parent P = [C1, C2], committed and applied everywhere");
    let p_index = log_index + 1;
    let p = Membership::new(vec![btreeset! {A, B, C}, btreeset! {D, E, F}], nodes.clone())?;
    router.get_raft_handle(&A)?.append_membership(p, EntryPayload::Blank, []).await?;
    for id in 0..6 {
        router.wait(&id, timeout()).applied_index(Some(p_index), "P applied").await?;
    }
    let y_index = p_index + 1;
    let x_index = y_index + 1;

    tracing::info!(y_index, "--- from here, A's entries at Y's index and above reach only F");
    router
        .set_rpc_pre_hook(RPCTypes::AppendEntries, move |_router, req, from, to| {
            let carries_y = matches!(&req, RpcRequest::AppendEntries(ae) if ae.entries.iter().any(|e| e.log_id.index >= y_index));
            let pass = !(from == A && to != F && carries_y);
            Box::pin(async move { if pass { Ok(()) } else { Err(cut_off("A's Y reaches only F")) } })
        })
        .await;

    tracing::info!("--- step 2 of A's change: Y = [C2] at Y's index; only A and F hold it");
    let y = Membership::new(vec![btreeset! {D, E, F}], nodes.clone())?;
    let a = router.get_raft_handle(&A)?;
    let _y = TypeConfig::spawn(async move { a.append_membership(y, EntryPayload::Blank, []).await });
    router.wait(&F, timeout()).log_index(Some(y_index), "F holds Y").await?;
    router.wait(&A, timeout()).log_index(Some(y_index), "A holds Y").await?;

    tracing::info!("--- A is cut off; D's entries never reach E or F (its heartbeats do: D keeps its lease)");
    router.set_unreachable(A, true);
    router
        .set_rpc_pre_hook(RPCTypes::AppendEntries, move |_router, req, from, to| {
            let carries_y = matches!(&req, RpcRequest::AppendEntries(ae) if ae.entries.iter().any(|e| e.log_id.index >= y_index));
            let carries_entries = matches!(&req, RpcRequest::AppendEntries(ae) if !ae.entries.is_empty());
            let pass = !(from == A && to != F && carries_y)
                && !(from == D && (to == E || to == F) && carries_entries)
                && !(from == F && to == D);
            Box::pin(async move { if pass { Ok(()) } else { Err(cut_off("partition")) } })
        })
        .await;
    router
        .set_rpc_pre_hook(RPCTypes::Vote, move |_router, _req, from, to| {
            let pass = !(from == F && to == D);
            Box::pin(async move { if pass { Ok(()) } else { Err(cut_off("partition")) } })
        })
        .await;

    tracing::info!("--- term 2: D is elected under P by B, C, E; its blank entry at Y's index reaches B and C only");
    TypeConfig::sleep(Duration::from_millis(1_500)).await;
    router.get_raft_handle(&D)?.trigger().elect(false).await?;
    router.wait(&D, timeout()).state(ServerState::Leader, "D elected").await?;
    router.wait(&D, timeout()).vote(Vote::new_committed(2, D), "D leads at term 2").await?;
    router.get_raft_handle(&D)?.trigger().heartbeat().await?;
    router.wait(&D, timeout()).leader_with_quorum_acked(None, "D's lease").await?;
    for id in [B, C] {
        router.wait(&id, timeout()).log_index(Some(y_index), "D's blank entry stored").await?;
    }
    let d_before = router.get_raft_handle(&D)?.metrics().borrow_watched().clone();
    println!(
        "F-O4 D before the change: last log {:?}, applied {:?}, membership {}",
        d_before.last_log_index,
        d_before.last_applied,
        d_before.membership_config.membership()
    );
    assert!(d_before.last_applied.map(|l| l.index) < Some(y_index), "D's blank entry is not committed");

    tracing::info!("--- the operator rolls back on D: change_membership(ReplaceAllVoters(C1)) -> X = [C1]");
    let res = router.get_raft_handle(&D)?.change_membership(btreeset! {A, B, C}, true).await;
    if fixed {
        println!("F-O4 fixed: D's change_membership -> {:?}", res.as_ref().map(|_| ()).map_err(|e| e.to_string()));
        assert!(res.is_err(), "with the barrier D's change is refused");
        return Ok(());
    }
    println!("F-O4 D's change_membership -> {:?}", res.as_ref().map(|_| ()).map_err(|e| e.to_string()));
    res?;
    router.wait(&D, timeout()).applied_index(Some(x_index), "D commits its blank entry and X under [C1]").await?;

    tracing::info!("--- term 3: F is elected under its effective Y = [C2] by E, and commits Y with E");
    TypeConfig::sleep(Duration::from_millis(1_500)).await;
    router.get_raft_handle(&F)?.trigger().elect(false).await?;
    router.wait(&F, timeout()).state(ServerState::Leader, "F elected").await?;
    router.wait(&F, timeout()).vote(Vote::new_committed(3, F), "F leads at term 3").await?;
    router.wait(&F, timeout()).applied_index(Some(x_index), "F commits Y and its blank entry under [C2]").await?;
    router.wait(&E, timeout()).applied_index(Some(x_index), "E applies them").await?;

    let (on_d, d_mem, d_applied) = entry_and_membership(&router, D, y_index).await?;
    let (on_f, f_mem, f_applied) = entry_and_membership(&router, F, y_index).await?;
    println!("F-O4 node D @{}: {}; applied {}; membership {}", y_index, on_d, d_applied, d_mem);
    println!("F-O4 node F @{}: {}; applied {}; membership {}", y_index, on_f, f_applied, f_mem);
    assert_ne!(on_d, on_f, "two entries committed at one index");
    assert_ne!(d_mem, f_mem, "two memberships in force");
    Ok(())
}

fn cut_off(why: &str) -> RPCError<TypeConfig, openraft::errors::Infallible> {
    RPCError::Unreachable(Unreachable::<TypeConfig>::from_string(format!("F-O4: {}", why)))
}

async fn entry_and_membership(router: &RaftRouter, id: u64, index: u64) -> anyhow::Result<(String, String, String)> {
    let (mut ls, _sm) = router.get_storage_handle(&id)?;
    let ents = ls.try_get_log_entries(index..=index).await?;
    let ent = ents.first().map(|e| format!("{}", e.log_id)).unwrap_or_default();
    let m = router.get_raft_handle(&id)?.metrics().borrow_watched().clone();
    Ok((ent, format!("{}", m.membership_config.membership()), format!("{:?}", m.last_applied)))
}

fn timeout() -> Option<Duration> {
    Some(Duration::from_millis(5_000))
}

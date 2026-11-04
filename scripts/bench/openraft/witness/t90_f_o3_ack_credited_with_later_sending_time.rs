use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::time::Duration;
use std::time::Instant;

use maplit::btreeset;
use openraft::Config;
use openraft::LinearizerOption;
use openraft::RPCTypes;
use openraft::type_config::TypeConfigExt;
use openraft_memstore::ClientRequest;
use openraft_memstore::IntoMemClientRequest;
use openraft_memstore::TypeConfig;

use crate::fixtures::RaftRouter;
use crate::fixtures::rpc_request::RpcRequest;
use crate::fixtures::ut_harness;

const L: u64 = 0;
const F1: u64 = 1;
const F2: u64 = 2;

/// [F-O3 witness] Over a pipelined replication stream (the router's `stream_append` of
/// `f_o3_pipelined_router.patch`, as the gRPC example's), the leader L sends R1 (entry x) to F1 and F2 at t1. F1
/// answers after 300 ms, and the commit of x makes L send the entry-less R2 (prev = last = x) to F2 at t2. A
/// linearizable read in ReadIndex mode, issued at tr with t1 < tr < t2, needs a quorum acknowledgement of an RPC
/// sent after tr. F2's answer to R1 arrives at t1 + 1.2 s: `drain_acked` pops R1 and R2 together and credits F2
/// with t2, so the read is answered, although the only RPC sent to F2 after tr (R2) is still unanswered (the hook
/// holds every entry-less answer).
///
/// Scaffolding: the pipelined router (the default test network is the sequential adapter, which never has two
/// requests in flight) and the response delays through the router's post-hooks. Nothing in the library.
#[tracing::instrument]
#[test_harness::test(harness = ut_harness)]
async fn f_o3_ack_credited_with_later_sending_time() -> anyhow::Result<()> {
    // F_O3_FIXED: the run on the fixed `drain_acked` (one response acknowledges one request); the read must wait
    let fixed = std::env::var("F_O3_FIXED").is_ok();
    let config = Arc::new(
        Config {
            enable_heartbeat: false,
            enable_tick: false,
            ..Default::default()
        }
        .validate()?,
    );
    let mut router = RaftRouter::new(config.clone());

    tracing::info!("--- a cluster of 3 voters, L = node 0 the leader");
    let mut log_index = router.new_cluster(btreeset! {L, F1, F2}, btreeset! {}).await?;
    log_index += router.client_request_many(L, "foo", 1).await?;
    for id in [L, F1, F2] {
        router.wait(&id, timeout()).applied_index(Some(log_index), "foo applied").await?;
    }
    let x_index = log_index + 1;

    tracing::info!("--- from here: F1 answers a request with entries after 300 ms, F2 after 1200 ms; an entry-less request is never answered");
    let late = Arc::new(AtomicBool::new(false));
    let late_h = late.clone();
    router
        .set_rpc_post_hook(RPCTypes::AppendEntries, move |_router, req, _resp, from, to| {
            let with_entries = matches!(&req, RpcRequest::AppendEntries(ae) if !ae.entries.is_empty());
            let late = late_h.clone();
            let delay = match (from == L, with_entries, to) {
                (true, true, F1) => Some(Duration::from_millis(300)),
                (true, true, F2) => Some(Duration::from_millis(1_200)),
                (true, false, _) => None,
                _ => Some(Duration::ZERO),
            };
            Box::pin(async move {
                match delay {
                    Some(d) => TypeConfig::sleep(d).await,
                    None => {
                        TypeConfig::sleep(Duration::from_secs(30)).await;
                        late.store(true, Ordering::SeqCst);
                    }
                }
                Ok(())
            })
        })
        .await;

    tracing::info!(x_index, "--- t1: L writes x; R1 goes to F1 and F2");
    let t1 = Instant::now();
    let l = router.get_raft_handle(&L)?;
    let _x = TypeConfig::spawn(async move { l.client_write(ClientRequest::make_request("x", 1)).await });
    router.wait(&L, timeout()).log_index(Some(x_index), "L holds x").await?;
    TypeConfig::sleep(Duration::from_millis(100)).await;

    tracing::info!("--- tr: a ReadIndex read at L: it needs a quorum acknowledgement of an RPC sent after now");
    let tr = Instant::now();
    let option = LinearizerOption::new(Some(Duration::ZERO), false).with_wait_timeout(Duration::from_secs(5));
    let read = router.get_raft_handle(&L)?.ensure_linearizable(option).await;
    let answered_at = tr.elapsed();
    let late_answered = late.load(Ordering::SeqCst);
    let tag = if fixed { "F-O3 fixed" } else { "F-O3" };
    println!(
        "{} read issued {} ms after R1; answered after {} ms: {:?}; an RPC sent after the read was answered: {}",
        tag,
        (tr - t1).as_millis(),
        answered_at.as_millis(),
        read.as_ref().map(|r| format!("{:?}", r)).map_err(|e| e.to_string()),
        late_answered
    );
    if fixed {
        assert!(read.is_err(), "with the fix the read waits for an acknowledgement of an RPC sent after it, and times out");
        return Ok(());
    }
    assert!(read.is_ok(), "the read is answered");
    assert!(!late_answered, "no RPC sent after the read was answered");
    assert!(answered_at < Duration::from_secs(4), "answered before the wait ran out");
    Ok(())
}

fn timeout() -> Option<Duration> {
    Some(Duration::from_millis(5_000))
}

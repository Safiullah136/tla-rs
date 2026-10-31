# replication: over a pipelined stream, `drain_acked` credits an acknowledgement with a later request's sending time; a ReadIndex read is answered without any acknowledgement of an RPC sent after it

With a pipelined `stream_append`, `drain_acked(matching)` pops every queued request whose `last_log_id <=
matching`, and returns the sending time of the *last* one it popped. One case is an entry-less request queued
behind the answered one, with a range that ends at the same log id. The stream sends such a request when the
commit advances without new entries. That request is popped by the earlier request's response, and its later
sending time is credited to the follower, although the follower has not answered it. A ReadIndex read then
counts as confirmed by a quorum after it was issued, when no RPC sent after the read has been answered.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying openraft's
`Engine` with [Verus](https://github.com/verus-lang/verus). The verified core records, per follower, the sending
time of the acknowledged request as the leader's quorum clock. Its proof needs a contract from the replication
task that reports that time: each response must be credited with the sending time of a request the follower has
answered. `drain_acked` does not meet this contract. The test below reproduces the behaviour on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding comes
from the verification.

**Where.** `openraft/src/replication/inflight_append_queue.rs`, `drain_acked`. The code is from `main` 1aa68b0
and is the same in v0.10.0-alpha.37.

```rust
let mut last = None;
while let Some(first) = q.front() {
    if matching >= &first.last_log_id {
        last = Some(first.sending_time)
    } else {
        if matching > &first.prev_log_id {
            last = Some(first.sending_time);
        }
        break;
    }

    q.pop_front();
}

last
```

The caller (`replication/mod.rs`, `handle_response_stream`) passes `last` to `notify_heartbeat_progress`.
`Leader::update_clock` records it as the follower's acknowledged sending time. A linearizable read with
`max_quorum_ack_age = 0` checks `last_quorum_acked_time` against the time the read was issued.

Only pipelined streams are affected, such as the gRPC example's. The default `stream_append_sequential` never has
two requests in flight.

**Reproduction.** The test reproduced the failure in 20 of 20 runs on main 1aa68b0, and in 20 of 20 on 49488dd5.
The scenario:
- There are three voters, and L (node 0) leads.
- At t1, L writes `x`, and R1 (entry `x`) goes to F1 and F2 over pipelined streams.
- F1's answer is delayed 300 ms and F2's 1.2 s. Every entry-less answer is held.
- F1's answer commits `x`. The commit makes L send F2 the entry-less R2 (prev = last = `x`) at t2 ≈ t1 + 300 ms,
  pipelined behind R1.
- A ReadIndex read (`LinearizerOption::new(Some(Duration::ZERO), false)`) is issued at tr ≈ t1 + 100 ms.
- F2's answer to R1 arrives at t1 + 1.2 s. `drain_acked` pops R1 and R2 and returns t2. With the leader's own
  entry, the quorum clock reads t2 > tr, and the read is answered:

```
F-O3 read issued 105 ms after R1; answered after 1112 ms: Ok(ReadLogId { ... }); an RPC sent after the read was answered: false
```

The test router's default is the sequential adapter. The patch below adds a pipelined `stream_append` with the
gRPC example's shape, and it touches only the tests, not the library.

To run it:
1. Apply the patch.
2. Add the module to `tests/tests/replication/` and register it in `main.rs`.
3. Run the test.

```
cargo test -p tests --test replication t90_f_o3_ack_credited_with_later_sending_time -- --nocapture --test-threads=1
```

The test asserts the faulty behaviour: the read is answered while no entry-less answer has been returned.

<details><summary>Pipelined test router (patch against main 1aa68b0, tests only)</summary>

```diff
--- a/tests/tests/fixtures/network.rs
+++ b/tests/tests/fixtures/network.rs
@@ -55,6 +55,48 @@
 impl RaftNetworkV2<MemConfig> for RaftRouterNetwork {
     type SnapshotData = MemSnapshotData;
 
+    /// [F-O3 witness] A pipelined stream, as the gRPC example's `NetworkConnection::stream_append`: every request
+    /// is sent as soon as the stream yields it, and the responses come back in request order. The default is the
+    /// sequential adapter, which never has two requests in flight.
+    fn stream_append<'s, S>(
+        &'s mut self,
+        input: S,
+        option: RPCOption,
+    ) -> openraft::base::BoxFuture<
+        's,
+        Result<
+            openraft::base::BoxStream<'s, Result<openraft::raft::StreamAppendResult<MemConfig>, RPCError<MemConfig>>>,
+            RPCError<MemConfig>,
+        >,
+    >
+    where
+        S: futures::Stream<Item = AppendEntriesRequest<MemConfig>> + OptionalSend + Unpin + 'static,
+    {
+        use futures::StreamExt;
+        let target = self.target;
+        let owner = self.owner.clone();
+        let fu = async move {
+            let strm = input
+                .map(move |req| {
+                    let mut net = RaftRouterNetwork {
+                        target,
+                        owner: owner.clone(),
+                    };
+                    let option = option.clone();
+                    let prev = req.prev_log_id.clone();
+                    let last = req.entries.last().map(|e| e.log_id()).or_else(|| prev.clone());
+                    async move {
+                        let resp = net.append_entries(req, option).await?;
+                        Ok(resp.into_stream_result(prev, last))
+                    }
+                })
+                .buffered(64);
+            let strm: openraft::base::BoxStream<'s, _> = Box::pin(strm);
+            Ok(strm)
+        };
+        Box::pin(fu)
+    }
+
     /// Send an AppendEntries RPC to the target Raft node (§5).
     async fn append_entries(
         &mut self,
```

</details>

<details><summary>Test module</summary>

```rust
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::time::Duration;
use std::time::Instant;

use maplit::btreeset;
use openraft::Config;
use openraft::LinearizerOption;
use openraft::type_config::TypeConfigExt;
use openraft_memstore::ClientRequest;
use openraft_memstore::IntoMemClientRequest;
use openraft_memstore::TypeConfig;

use crate::fixtures::RaftRouter;
use crate::fixtures::rpc_kind::RpcKind;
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
    let config = Config {
        enable_heartbeat: false,
        enable_tick: false,
        ..Default::default()
    };
    let mut router = RaftRouter::new(config)?;

    tracing::info!("--- a cluster of 3 voters, L = node 0 the leader");
    let mut log_index = router.new_cluster(btreeset! {L, F1, F2}, btreeset! {}).await?;
    log_index += router.client_request_many(L, "foo", 1).await?.count;
    for id in [L, F1, F2] {
        router.wait_with_timeout(&id, timeout()).applied_index(Some(log_index), "foo applied").await?;
    }
    let x_index = log_index + 1;

    tracing::info!("--- from here: F1 answers a request with entries after 300 ms, F2 after 1200 ms; an entry-less request is never answered");
    let late = Arc::new(AtomicBool::new(false));
    let late_h = late.clone();
    router
        .set_rpc_post_hook(RpcKind::AppendEntries, move |call| {
            let with_entries = matches!(&call.request, RpcRequest::AppendEntries(ae) if !ae.entries.is_empty());
            let late = late_h.clone();
            let delay = match (call.from == L, with_entries, call.to) {
                (true, true, F1) => Some(Duration::from_millis(300)),
                (true, true, F2) => Some(Duration::from_millis(1_200)),
                (true, false, _) => None,
                _ => Some(Duration::ZERO),
            };
            async move {
                match delay {
                    Some(d) => TypeConfig::sleep(d).await,
                    None => {
                        TypeConfig::sleep(Duration::from_secs(30)).await;
                        late.store(true, Ordering::SeqCst);
                    }
                }
                Ok(())
            }
        })
        .await;

    tracing::info!(x_index, "--- t1: L writes x; R1 goes to F1 and F2");
    let t1 = Instant::now();
    let l = router.get_raft_handle(&L)?;
    let _x = TypeConfig::spawn(async move { l.client_write(ClientRequest::make_request("x", 1)).await });
    router.wait_with_timeout(&L, timeout()).log_index(Some(x_index), "L holds x").await?;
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

fn timeout() -> Duration {
    Duration::from_millis(5_000)
}
```

</details>

**Impact.** A ReadIndex read is guaranteed that a quorum confirmed this leader after the read was issued. Here the
leader concludes it from an answer to an RPC sent before the read. In between, another leader may have been
elected and may have committed, so the read can return a stale value. The test shows the contract broken at the
leader. It does not stage the leader change that would make a stale value visible.

**Fix (verified).** A covered request that ends at the same log id as the previous covered request must not
replace the credited sending time. The patch adds two lines and one variable to `drain_acked`, and every covered
request is still removed. The answer to R1 then credits R1's time, not the time of the entry-less R2 queued behind
it. The cumulative cases in the existing unit tests keep their results. An answer that covers requests ending at
different log ids still credits the latest of them, and a partial answer still credits the request it reaches
into. One test changes, `test_drain_acked_same_last_log_id`. It is this issue's situation: two requests end at 10,
the answer is at 10, and the test expected the later request's time.

We made the same change in our Verus port, where the body of `drain_acked` is now verified against a functional
specification. Take a stream's queue, with requests in sending order and each range starting where the previous
one ended, and an answer to the front request. The verifier proves that the credited time is then the front
request's sending time. Under the `NetStreamAppend` contract of one answer per request, in order, that is the
answered request. Against the same specification, the verifier rejects the current body. On main 1aa68b0 with the
patch, `make verify` passes, with openraft's 672 library tests, and so do the `replication`, `client_api` and `append_entries` suites. With
the patch, the read above waits out its 5 s and fails with `QuorumNotEnough`. This is the right answer while no
RPC sent after the read has been acknowledged.

<details><summary>Patch against main 1aa68b0</summary>

```diff
diff --git a/openraft/src/replication/inflight_append_queue.rs b/openraft/src/replication/inflight_append_queue.rs
index 33c90a6..83ee3cc 100644
--- a/openraft/src/replication/inflight_append_queue.rs
+++ b/openraft/src/replication/inflight_append_queue.rs
@@ -13,8 +13,8 @@ use crate::type_config::alias::LogIdOf;
 ///
 /// When an AppendEntries request is sent, its metadata is pushed to this queue.
 /// When a response arrives with a matching log id, all requests up to and including
-/// that log id are drained. The sending time of the last fully or partially acknowledged
-/// request is returned for RTT calculation.
+/// that log id are drained. The sending time of the request the response answers is
+/// returned for RTT calculation and the leader's quorum-acknowledgement clock.
 #[derive(Clone)]
 pub(crate) struct InflightAppendQueue<C>
 where C: RaftTypeConfig
@@ -88,9 +88,17 @@ where C: RaftTypeConfig
         );
 
         let mut last = None;
+        let mut last_end = None;
         while let Some(first) = q.front() {
             if matching >= &first.last_log_id {
-                last = Some(first.sending_time)
+                // A later request ending at the same log id, such as the entry-less request sent
+                // when the commit advances, is covered by this response but was not answered by
+                // it. Crediting its later sending time would let a ReadIndex read issued between
+                // the two sends be answered without an acknowledgement of any RPC sent after it.
+                if last.is_none() || first.last_log_id > last_end {
+                    last = Some(first.sending_time);
+                    last_end = first.last_log_id.clone();
+                }
             } else {
                 if matching > &first.prev_log_id {
                     last = Some(first.sending_time);
@@ -216,15 +224,16 @@ mod tests {
         q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 10)));
         q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 20)));
 
-        let expected_time = {
+        let first_time = {
             let mut queue = q.queue.lock().unwrap();
-            let expected_time = queue[0].sending_time + std::time::Duration::from_secs(1);
-            queue[1].sending_time = expected_time;
-            expected_time
+            let later_time = queue[0].sending_time + std::time::Duration::from_secs(1);
+            queue[1].sending_time = later_time;
+            queue[0].sending_time
         };
 
-        // Both requests ending at 10 are removed; the request ending at 20 remains.
-        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(expected_time));
+        // Both requests ending at 10 are removed; the request ending at 20 remains. The response
+        // answers the first of them: the later one, ending at the same log id, is not credited.
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(first_time));
         assert_eq!(q.queue.lock().unwrap().len(), 1);
         assert_eq!(q.queue.lock().unwrap()[0].last_log_id, Some(log_id(1, 1, 20)));
     }
```

</details>

# replication: over a pipelined stream, `drain_acked` credits an acknowledgement with a later request's sending time; a ReadIndex read is answered without any acknowledgement of an RPC sent after it

**How this was found.** This was found while writing the contract of the replication task's acknowledgement for a
formal verification of openraft's `Engine` with [Verus](https://github.com/verus-lang/verus), a deductive verifier
for Rust. The verified core records, per follower, the sending time of the acknowledged request as the leader's
quorum clock; the task that supplies that time (`ReplicationCore`) is outside the verified region, and stating what
it guarantees meant reading `InflightAppendQueue::drain_acked`, which does not guarantee it. We then wrote the test
below, which shows the property failing on unmodified `main`.

**LLM disclosure.** LLM tools helped us write the proof annotations, the reproduction test and the text of this
report. The finding comes from reading the code against the contract the proof needed, and the test was run on
`main` 1aa68b0.

**Summary.** With a pipelined `stream_append` (the gRPC example's; the default `stream_append_sequential` never has
two requests in flight), a stream pushes every request it sends onto `InflightAppendQueue` and, on each response,
calls `drain_acked(matching)`. `drain_acked` pops every queued request whose `last_log_id <= matching` and returns
the sending time of the *last* request it popped. An entry-less request queued behind the answered one, whose
range ends at the same log id (the request the stream sends when the commit advances with no new entries), is
popped by the earlier request's response, and its later sending time is credited to the follower
(`notify_heartbeat_progress` → `update_clock`). The follower has not answered that request. A ReadIndex read
(`LinearizerOption` with `max_quorum_ack_age = 0`) requires a quorum acknowledgement of an RPC sent after the read
was issued; the credited time satisfies it although no RPC sent after the read has been answered.

Reproduced on `main` at 1aa68b0 (2026-10-31), 20 of 20 runs, and on 49488dd5 (2026-10-04), 20 of 20 runs; the
code involved is the same in v0.10.0-alpha.37.

**Where.** `openraft/src/replication/inflight_append_queue.rs`, `drain_acked` (on `main`):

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

The caller (`replication/mod.rs`, `handle_response_stream`) passes `last` to `notify_heartbeat_progress`, and
`Leader::update_clock` records it as the follower's acknowledged sending time; `last_quorum_acked_time` is what a
linearizable read checks.

**Reproduction.** Three voters, L (node 0) the leader. L writes `x` at t1: R1 (entry `x`) goes to F1 and F2 over
pipelined streams. F1's answer is delayed 300 ms, F2's 1.2 s, and every entry-less answer is held (post-hooks on
the test router). F1's answer commits `x`, and the commit makes L send F2 the entry-less R2 (prev = last = `x`) at
t2 ≈ t1 + 300 ms, pipelined behind R1. A ReadIndex read (`LinearizerOption::new(Some(Duration::ZERO), false)`, no
heartbeat, 5 s wait) is issued at tr ≈ t1 + 100 ms. When F2's answer to R1 arrives at t1 + 1.2 s, `drain_acked`
pops R1 and R2 and returns t2; with the leader's own entry the quorum clock reads t2 > tr, and the read is answered:

```
F-O3 read issued 105 ms after R1; answered after 1112 ms: Ok(ReadLogId { ... }); an RPC sent after the read was answered: false
```

The test router needs a pipelined `stream_append` for this (its default is the sequential adapter); the patch
below adds one with the gRPC example's shape (every request sent as the stream yields it, answers in request
order). It is test-side only; nothing in the library changes. Apply it, add the module to
`tests/tests/replication/`, register it in `main.rs`, and run:

```
cargo test -p tests --test replication t90_f_o3_ack_credited_with_later_sending_time -- --nocapture --test-threads=1
```

The test asserts the faulty behaviour: the read is answered within the wait while no entry-less answer has been
returned.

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

**Impact.** A ReadIndex read's guarantee is that a quorum confirmed this leader after the read was issued; here the
leader concludes it from an answer to an RPC sent before the read. Between the earlier RPC and the read another
leader may have been elected and committed, so the read can return a stale value. Making the stale value visible
needs, in addition to the above, a leader change inside the delayed answer; the test shows the contract broken at
the leader and does not stage that. Only networks that implement a pipelined `stream_append` are affected.

**Fix.** The response answers the front request, and only that request's sending time is a time at which the
follower is known to have heard from this leader. The patch keeps popping every request that `matching` covers (the
follower holds their entries) but credits only the front request's time, when `matching` reaches into its range.
One unit test, `test_drain_acked_cumulative_partial`, encoded the old crediting and is adjusted. With the patch, the
read above waits out its 5 s and fails with `QuorumNotEnough` (got: the leader alone), which is the right answer
while no RPC sent after it has been acknowledged (`F_O3_FIXED=1` in the test).

<details><summary>Patch against main 1aa68b0</summary>

```diff
--- a/openraft/src/replication/inflight_append_queue.rs
+++ b/openraft/src/replication/inflight_append_queue.rs
@@ -87,18 +87,24 @@
             q.as_slices()
         );
 
+        // [F-O3 fix] The response answers the front request, and only that request's sending time is a
+        // time at which the follower is known to have heard from this leader. A later request whose range
+        // `matching` also covers is done (the follower holds its entries) and is popped, but it has not
+        // been answered: crediting its sending time would move the quorum clock to a time the follower
+        // has not confirmed, and a ReadIndex read issued in between would be answered without a
+        // quorum acknowledgement of any RPC sent after it.
         let mut last = None;
+        if let Some(first) = q.front() {
+            if matching > &first.prev_log_id {
+                last = Some(first.sending_time);
+            }
+        }
         while let Some(first) = q.front() {
             if matching >= &first.last_log_id {
-                last = Some(first.sending_time)
+                q.pop_front();
             } else {
-                if matching > &first.prev_log_id {
-                    last = Some(first.sending_time);
-                }
                 break;
             }
-
-            q.pop_front();
         }
 
         last
@@ -197,7 +203,10 @@
             expected_time
         };
 
-        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 15))), Some(expected_time));
+        // [F-O3 fix] the answered request is the first one; the second is partially covered but not answered
+        let _ = expected_time;
+        let first_time = q.queue.lock().unwrap()[0].sending_time;
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 15))), Some(first_time));
         let deque = q.queue.lock().unwrap();
         assert_eq!(deque.len(), 1);
         assert_eq!(deque[0].last_log_id, Some(log_id(1, 1, 20)));
```

</details>

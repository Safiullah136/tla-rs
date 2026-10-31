# replication: on a pipelined stream, `drain_acked` credits a request the follower did not answer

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

**Fix.** A stream returns one response per request, in request order: `NetStreamAppend` requires it, and
`Raft::stream_append` answers each request in turn. A response therefore answers the oldest request whose response
has not arrived, and only that request's sending time shows that the follower has heard from this leader since. The
patch records in each `InflightAppend` whether its response has arrived. `drain_acked` marks the oldest unanswered
request answered and returns its sending time if the response acknowledges any of it (covers it, or reaches into
its range, as today). It then removes the answered requests at the front that `matching` covers. A covered request
whose response has not arrived stays queued, so its own response is credited to it and not to a request sent
later. `is_empty`, which the no-progress backoff in `run_stream_session` reads, now also counts such requests.

Five unit tests modelled cumulative acknowledgements: one response covering several requests, or two responses to
one request. The contract excludes both. The patch replaces them with one-response-per-request scenarios and adds
`test_drain_acked_same_last_log_id_across_responses`:
1. R1 and R2 both end at 10, and R1's response arrives.
2. R3, also ending at 10, is sent.
3. R2's response must then credit R2's time, not R3's.

A fix that changes only which covered request is credited, and still removes them all, fails this test.

**Formally verified fix.** We implemented the repair in our Verus port and verified `push` and `drain_acked`
against a specification over the whole stream. The specification relates the queue to the requests the stream has
sent, in order, and to the number of responses received so far. Verus proves that both calls preserve this
relation. It also proves that the k-th call to `drain_acked` returns the k-th request's sending time if the
response acknowledges that request, and nothing otherwise. With one response per request, in request order, the
k-th response answers the k-th request, so a response is never credited with the time of a later request.

Against the same specification, the verifier rejects the current body. The proof assumes the response order and
the replication task's calls: one `push` per request sent, one `drain_acked` per successful response, and a new
queue per stream session. These come from `NetStreamAppend`'s documentation and `replication/mod.rs`.

The corresponding upstream patch passes `make verify`, which runs openraft's 671 library tests (the patch replaces
five tests with four), and the `replication`, `client_api` and `append_entries` suites. It also eliminates the
reproduced failure: the read above waits out its 5 s and fails with `QuorumNotEnough`, the right answer while no
RPC sent after it has been acknowledged.

<details><summary>Patch against main 1aa68b0</summary>

```diff
diff --git a/openraft/src/replication/inflight_append.rs b/openraft/src/replication/inflight_append.rs
index 34183700..2609a1f7 100644
--- a/openraft/src/replication/inflight_append.rs
+++ b/openraft/src/replication/inflight_append.rs
@@ -24,6 +24,10 @@ where C: RaftTypeConfig
 
     /// The last log id included in this request.
     pub(crate) last_log_id: Option<LogIdOf<C>>,
+
+    /// Whether the response to this request has arrived. A stream returns one response per
+    /// request, in request order, so a response answers the oldest unanswered request.
+    pub(crate) answered: bool,
 }
 
 impl<C> fmt::Display for InflightAppend<C>
@@ -48,6 +52,7 @@ where C: RaftTypeConfig
             sending_time: C::now(),
             prev_log_id,
             last_log_id,
+            answered: false,
         }
     }
 }
diff --git a/openraft/src/replication/inflight_append_queue.rs b/openraft/src/replication/inflight_append_queue.rs
index 33c90a61..7d87d4af 100644
--- a/openraft/src/replication/inflight_append_queue.rs
+++ b/openraft/src/replication/inflight_append_queue.rs
@@ -12,9 +12,10 @@ use crate::type_config::alias::LogIdOf;
 /// A queue tracking in-flight AppendEntries requests for measuring replication latency.
 ///
 /// When an AppendEntries request is sent, its metadata is pushed to this queue.
-/// When a response arrives with a matching log id, all requests up to and including
-/// that log id are drained. The sending time of the last fully or partially acknowledged
-/// request is returned for RTT calculation.
+/// A stream returns one response per request, in request order: a response answers the
+/// oldest unanswered request, whose sending time is returned for RTT calculation and the
+/// leader's quorum-acknowledgement clock. Answered requests are drained once the matching
+/// log id covers them.
 #[derive(Clone)]
 pub(crate) struct InflightAppendQueue<C>
 where C: RaftTypeConfig
@@ -71,13 +72,13 @@ where C: RaftTypeConfig
         None
     }
 
-    /// Removes all requests with `last_log_id <= matching` and returns
-    /// the sending time of the last fully or partially acknowledged request.
+    /// Handles a successful response: it answers the oldest unanswered request, whose sending
+    /// time is returned if the response acknowledges any of it. Then removes the answered
+    /// requests with `last_log_id <= matching`.
     ///
-    /// A request with `prev_log_id < matching < last_log_id` contributes its sending time
-    /// but remains queued until its last log id is acknowledged.
-    ///
-    /// Returns `None` if no request is fully or partially acknowledged.
+    /// A request that `matching` covers but whose own response has not arrived stays queued,
+    /// so that its response is attributed to it. An answered request with
+    /// `prev_log_id < matching < last_log_id` stays queued until its last log id is acknowledged.
     pub(crate) fn drain_acked(&self, matching: &Option<LogIdOf<C>>) -> Option<InstantOf<C>> {
         let mut q = self.queue.lock().unwrap();
 
@@ -87,24 +88,24 @@ where C: RaftTypeConfig
             q.as_slices()
         );
 
-        let mut last = None;
+        let answered = q.iter_mut().find(|req| !req.answered).and_then(|req| {
+            req.answered = true;
+            let acknowledged = matching >= &req.last_log_id || matching > &req.prev_log_id;
+            acknowledged.then_some(req.sending_time)
+        });
+
         while let Some(first) = q.front() {
-            if matching >= &first.last_log_id {
-                last = Some(first.sending_time)
+            if first.answered && matching >= &first.last_log_id {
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
 
-        last
+        answered
     }
 
-    /// Returns `true` if every recorded request is fully acknowledged.
+    /// Returns `true` if every recorded request is answered and fully acknowledged.
     pub(crate) fn is_empty(&self) -> bool {
         let q = self.queue.lock().unwrap();
         q.is_empty()
@@ -173,40 +174,48 @@ mod tests {
         assert_eq!(q.queue.lock().unwrap().len(), 2);
     }
 
+    /// Gives the queued requests distinct sending times, one second apart, and returns them.
+    fn spread_sending_times(q: &InflightAppendQueue<UTConfig>) -> Vec<InstantOf<UTConfig>> {
+        let mut queue = q.queue.lock().unwrap();
+        let base = queue[0].sending_time;
+        let mut times = Vec::new();
+        for (i, req) in queue.iter_mut().enumerate() {
+            req.sending_time = base + std::time::Duration::from_secs(i as u64);
+            times.push(req.sending_time);
+        }
+        times
+    }
+
     #[test]
-    fn test_drain_acked_inside_request() {
+    fn test_drain_acked_partial_success() {
         let q = InflightAppendQueue::<UTConfig>::new();
         q.push(Some(log_id(1, 1, 0)), Some(log_id(1, 1, 10)));
         q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 20)));
+        let t = spread_sending_times(&q);
 
-        let expected_time = q.queue.lock().unwrap()[0].sending_time;
-
-        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 5))), Some(expected_time));
+        // The first response answers the first request inside its range: it stays queued.
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 5))), Some(t[0]));
         assert_eq!(q.queue.lock().unwrap().len(), 2);
 
-        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(expected_time));
-        assert_eq!(q.queue.lock().unwrap().len(), 1);
-        assert_eq!(q.queue.lock().unwrap()[0].last_log_id, Some(log_id(1, 1, 20)));
-        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), None);
+        // The second response answers the second request and covers both.
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 20))), Some(t[1]));
+        assert_eq!(q.queue.lock().unwrap().len(), 0);
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 20))), None);
     }
 
     #[test]
-    fn test_drain_acked_cumulative_partial() {
+    fn test_drain_acked_one_response_per_request() {
         let q = InflightAppendQueue::<UTConfig>::new();
-        q.push(Some(log_id(1, 1, 0)), Some(log_id(1, 1, 10)));
-        q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 20)));
-
-        let expected_time = {
-            let mut queue = q.queue.lock().unwrap();
-            let expected_time = queue[0].sending_time + std::time::Duration::from_secs(1);
-            queue[1].sending_time = expected_time;
-            expected_time
-        };
+        q.push(None, Some(log_id(1, 1, 5)));
+        q.push(Some(log_id(1, 1, 5)), Some(log_id(1, 1, 10)));
+        q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 15)));
+        let t = spread_sending_times(&q);
 
-        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 15))), Some(expected_time));
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 5))), Some(t[0]));
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(t[1]));
         let deque = q.queue.lock().unwrap();
         assert_eq!(deque.len(), 1);
-        assert_eq!(deque[0].last_log_id, Some(log_id(1, 1, 20)));
+        assert_eq!(deque[0].last_log_id, Some(log_id(1, 1, 15)));
     }
 
     #[test]
@@ -215,58 +224,40 @@ mod tests {
         q.push(None, Some(log_id(1, 1, 10)));
         q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 10)));
         q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 20)));
+        let t = spread_sending_times(&q);
 
-        let expected_time = {
-            let mut queue = q.queue.lock().unwrap();
-            let expected_time = queue[0].sending_time + std::time::Duration::from_secs(1);
-            queue[1].sending_time = expected_time;
-            expected_time
-        };
+        // The response to the first request also covers the entry-less second one, which has
+        // not been answered: the first request's time is credited, and the second stays queued.
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(t[0]));
+        assert_eq!(q.queue.lock().unwrap().len(), 2);
 
-        // Both requests ending at 10 are removed; the request ending at 20 remains.
-        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(expected_time));
+        // Its own response credits its own time.
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(t[1]));
         assert_eq!(q.queue.lock().unwrap().len(), 1);
         assert_eq!(q.queue.lock().unwrap()[0].last_log_id, Some(log_id(1, 1, 20)));
     }
 
     #[test]
-    fn test_drain_acked_partial() {
+    fn test_drain_acked_same_last_log_id_across_responses() {
+        // Two entry-less requests ending at 10 are answered in turn while a third, also ending at
+        // 10, is sent between the two responses: each response credits the request it answers.
         let q = InflightAppendQueue::<UTConfig>::new();
-        q.push(None, Some(log_id(1, 1, 5)));
-        q.push(Some(log_id(1, 1, 5)), Some(log_id(1, 1, 10)));
-        q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 15)));
-
-        // Read the expected sending_time before calling drain_acked
-        let expected_time = q.queue.lock().unwrap()[1].sending_time;
-
-        // matching=10 should ack entries with last_log_id <= 10
-        let result = q.drain_acked(&Some(log_id(1, 1, 10)));
-
-        // Should return the sending_time of entry with log_id=10
-        assert_eq!(result, Some(expected_time));
-
-        // Two entries removed (5 and 10), one remains (15)
-        let deque = q.queue.lock().unwrap();
-        assert_eq!(deque.len(), 1);
-        assert_eq!(deque[0].last_log_id, Some(log_id(1, 1, 15)));
-    }
-
-    #[test]
-    fn test_drain_acked_all() {
-        let q = InflightAppendQueue::<UTConfig>::new();
-        q.push(None, Some(log_id(1, 1, 5)));
-        q.push(Some(log_id(1, 1, 5)), Some(log_id(1, 1, 10)));
-
-        // Read the expected sending_time before calling drain_acked
-        let expected_time = q.queue.lock().unwrap()[1].sending_time;
+        q.push(None, Some(log_id(1, 1, 10)));
+        q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 10)));
+        let t = spread_sending_times(&q);
 
-        // matching=20 is greater than all entries
-        let result = q.drain_acked(&Some(log_id(1, 1, 20)));
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(t[0]));
 
-        // Should return the sending_time of the last entry (log_id=10)
-        assert_eq!(result, Some(expected_time));
+        q.push(Some(log_id(1, 1, 10)), Some(log_id(1, 1, 10)));
+        let t2 = {
+            let mut queue = q.queue.lock().unwrap();
+            let last = queue.len() - 1;
+            queue[last].sending_time = t[1] + std::time::Duration::from_secs(1);
+            queue[last].sending_time
+        };
 
-        // All entries should be removed
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(t[1]));
+        assert_eq!(q.drain_acked(&Some(log_id(1, 1, 10))), Some(t2));
         assert_eq!(q.queue.lock().unwrap().len(), 0);
     }
 
```

</details>

# replication: a stream can pair an old term's entries with a later term's commit; the follower applies an overwritten entry

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying openraft's
`Engine` and the replication request builder with [Verus](https://github.com/verus-lang/verus), a deductive
verifier for Rust, against an abstract Raft specification. For `StreamState::next_request` the verifier could not
prove that the commit a request carries was published by the leader of the request's vote: the commit is read
from a channel that holds the node's commits from every term it led, after the check that the stream's leader is
still current. We then wrote the test below, which shows the property failing on unmodified `main`.

**LLM disclosure.** LLM tools helped us write the proof annotations, the reproduction test and the text of this
report. The finding itself comes from the verifier, and the test was run on `main` 1aa68b0.

**Summary.** `next_request` (`openraft/src/replication/stream_state.rs`) checks that the stream's leader is still
the accepted one (`leader_changed`) and then, in a separate read, takes `leader_commit` from `committed_rx`. The
two reads are not synchronized with the core. `committed_rx` is the node's `io_broadcast.committed` for its whole
lifetime, set with `send_if_greater`, so it holds the latest cluster commit of *any* term this node led. If the
stream's worker is descheduled between the two reads for as long as two elections take, the request it sends
carries the old vote and the old term's entries together with a commit the node published as the leader of a later
term. A follower that has not seen the intermediate terms accepts the request (the votes match), computes its local
commit as `min(accepted, leader_commit)` in log-id order, where the old term's log id is the smaller one, and
commits and applies the old term's entry: an entry the cluster has overwritten in between. Two different entries
are applied at one index.

Reproduced on `main` at 1aa68b0 (2026-10-31), 20 of 20 runs, and on 49488dd5 (2026-10-04), 20 of 20 runs; the
code involved is the same in v0.10.0-alpha.37.

**Where.** `openraft/src/replication/stream_state.rs`, `next_request` (on `main`):

```rust
let accepted_io: IOId<C> = self.event_watcher.io_accepted_rx.borrow_watched().clone();
if self.replication_context.leader_changed(&accepted_io) {
    return Ok(None);
}

self.update_sent(&sending_range);

let payload: AppendEntriesRequest<C> = AppendEntriesRequest {
    vote: self.replication_context.leader_vote.clone().into_vote(),
    prev_log_id: sending_range.prev.clone(),
    // ...
    leader_commit: self.event_watcher.committed_rx.borrow_and_update().clone(),
    entries,
};
```

`close_replication` (`core/raft_core.rs`) drops the senders and joins the old stream's task in a detached task, so
nothing bounds how long a stream of a stepped-down leader keeps running.

**Reproduction.** Five voters, A (node 0) the leader at term 1, entries up to 8 applied everywhere. From then on F
(node 4) receives only AppendEntries carrying vote `(1, 0)`. B, C, D are cut off; A writes X, which takes
`T1-N0.9`; A's stream to F reads X, passes the leader check and pauses there. A is cut off; B wins term 2 with C, D
and writes, so index 9 becomes `T2-N1.9` on a quorum; A rejoins, steps down, takes B's log, wins term 3 with B, C, D
and commits through `T3-N0.13`. F has seen neither term. The stream resumes and sends F:

```
AppendEntries: vote=<T1-N0:Q>, prev_log_id=T1-N0.8, leader_commit=T3-N0.13, entries=[T1-N0.9:normal:ClientRequest{client:x, ...}]
update_committed: leader_committed: by:<T1-N0:Q>, T3-N0.13, my_accepted: (by:<T1-N0:Q>, T1-N0.9), my_committed: T1-N0.8
calculate_local_committed, cluster_committed: by:<T1-N0:Q>, T3-N0.13, accepted: (by:<T1-N0:Q>, T1-N0.9), local_committed: T1-N0.9
```

F applies `T1-N0.9` (client `x`); A, the term-3 leader, holds `T2-N1.9` at index 9 and has applied through 13 without
`x`.

The pause is the only change to the library: `f_o1_hook::window`, called in `next_request` right after the leader
check, blocks the worker thread while a test has it armed (patch below). It blocks rather than awaits on purpose: a
descheduled thread is in the middle of one poll, so no cancellation can drop the future there, and an `.await`
would add a cancellation point the real code does not have. The test drives everything else through the test
router's RPC hooks. Apply the patch, add the module to `tests/tests/replication/`, register it in `main.rs`, and
run (the pause is process-global, so one test at a time):

```
cargo test -p tests --test replication t90_f_o1_stream_commit_from_later_term -- --nocapture --test-threads=1
```

`f_o1_stream_commit_from_later_term` asserts the faulty behaviour (F applies X, A does not, the two entries at
index 9 differ). `f_o1_control_no_pause` runs the same scenario without the pause: the request leaves at term 1
with the term-1 commit, and F applies only up to 8.

<details><summary>Pause hook (patch against main 1aa68b0)</summary>

```diff
diff --git a/openraft/src/f_o1_hook.rs b/openraft/src/f_o1_hook.rs
new file mode 100644
index 00000000..242fdf14
--- /dev/null
+++ b/openraft/src/f_o1_hook.rs
@@ -0,0 +1,52 @@
+//! [F-O1 witness] A test-controlled pause in `StreamState::next_request`, between the leader check and the
+//! commit read. The pause blocks the worker thread inside one poll, as the OS descheduling the thread would;
+//! nothing else changes.
+
+use std::sync::Condvar;
+use std::sync::Mutex;
+use std::time::Duration;
+
+struct State {
+    armed: Option<String>,
+    paused: bool,
+    released: bool,
+}
+
+static STATE: Mutex<State> = Mutex::new(State {
+    armed: None,
+    paused: false,
+    released: false,
+});
+static CV: Condvar = Condvar::new();
+
+/// The next request to `target` that carries entries pauses in the window until [`release`].
+pub fn arm(target: impl ToString) {
+    let mut s = STATE.lock().unwrap();
+    *s = State {
+        armed: Some(target.to_string()),
+        paused: false,
+        released: false,
+    };
+}
+
+pub fn is_paused() -> bool {
+    STATE.lock().unwrap().paused
+}
+
+pub fn release() {
+    let mut s = STATE.lock().unwrap();
+    s.released = true;
+    CV.notify_all();
+}
+
+pub(crate) fn window(target: &impl ToString, n_entries: usize) {
+    let mut s = STATE.lock().unwrap();
+    if n_entries == 0 || s.armed.is_none() || s.armed.as_deref() != Some(target.to_string().as_str()) {
+        return;
+    }
+    s.armed = None;
+    s.paused = true;
+    // bounded, so a failed run does not hang the test binary
+    let (mut s, _) = CV.wait_timeout_while(s, Duration::from_secs(60), |s| !s.released).unwrap();
+    s.paused = false;
+}
diff --git a/openraft/src/lib.rs b/openraft/src/lib.rs
index aa81387e..fbec2c6c 100644
--- a/openraft/src/lib.rs
+++ b/openraft/src/lib.rs
@@ -60,6 +60,7 @@ pub mod compat;
 pub mod docs;
 pub mod entry;
 pub mod errors;
+pub mod f_o1_hook;
 pub mod impls;
 pub mod log_id;
 pub mod membership;
diff --git a/openraft/src/replication/stream_state.rs b/openraft/src/replication/stream_state.rs
index 07e4b02f..c24326dc 100644
--- a/openraft/src/replication/stream_state.rs
+++ b/openraft/src/replication/stream_state.rs
@@ -87,6 +87,8 @@ where
             return Ok(None);
         }
 
+        crate::f_o1_hook::window(&self.replication_context.target, entries.len());
+
         self.update_sent(&sending_range);
 
         let payload: AppendEntriesRequest<C> = AppendEntriesRequest {
```

</details>

<details><summary>Test module</summary>

```rust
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
```

</details>

**Impact.** A follower commits and applies an entry that the cluster overwrote: State Machine Safety. The window
is two adjacent reads with no `.await` between them, so it opens only when the worker thread is descheduled there
for the duration of two elections (a multi-threaded runtime under load); the test forces it and says nothing about
how often it happens in production. The same request reaching a node that leads at a term between the two (and
has not heard of the later one) is worse: its vote check refuses the request, but `update_committed` still raises
its cluster commit to the carried value, and `min(last, c)` in log-id order is its own last log id, so it commits
its whole log, entries no quorum holds included (from reading the code; not reproduced).

**Fix.** Read the commit before the leader check. The core publishes a new leader's accepted io
(`io_broadcast.accepted`, on the vote and append commands) before any commit of that leader (`ReplicateCommitted`),
so a commit read before the check that a later leader published makes the check fail, and the request is dropped.
With the patch below on top of the pause, the paused request carries the commit read before the check, `T1-N0.8`,
and F applies only up to 8 (`F_O1_FIXED=1` in the test). The other direction, dropping a commit whose leader is
newer than the stream's vote, also works but needs a comparison the stream does not make today.

<details><summary>Patch against main 1aa68b0</summary>

```diff
--- a/openraft/src/replication/stream_state.rs
+++ b/openraft/src/replication/stream_state.rs
@@ -82,6 +82,9 @@
             }
         };
 
+        // [F-O1 fix] Read the commit before the leader check: the core publishes a new leader's accepted io
+        // before that leader's commit, so a commit read here that a later leader published fails the check.
+        let leader_commit = self.event_watcher.committed_rx.borrow_and_update().clone();
         let accepted_io: IOId<C> = self.event_watcher.io_accepted_rx.borrow_watched().clone();
         if self.replication_context.leader_changed(&accepted_io) {
             return Ok(None);
@@ -97,7 +100,7 @@
             // Marking the commit as seen keeps the pending `committed_rx.changed()` from forcing a
             // second, entry-less request that carries this same commit. A commit that advances
             // after this read stays unseen and gets a request of its own.
-            leader_commit: self.event_watcher.committed_rx.borrow_and_update().clone(),
+            leader_commit,
             entries,
         };
```

</details>

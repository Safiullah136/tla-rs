# raftstore: a follower's read-index retry reuses its context, so a late heartbeat echo can confirm a stale read at a deposed leader

`Peer::retry_pending_reads` re-sends a follower's pending read index with the same `read.id`. raft-rs matches
heartbeat echoes to reads by this context alone (tikv/raft-rs#NNN). Suppose an echo from the first round is
delayed until after the retry has reached a leader that has since been deposed. The echo is then credited to
the retry, and raft-rs confirms the retry together with every read queued before it. One of those reads is
answered from the deposed leader's state and returns a value older than a write the new leader had already
acknowledged. In the controlled run below, `apply_reads` then renewed the deposed leader's lease from that
read, and a lease read at that leader also returned the old value. A fresh `Uuid` for each retry avoids this on
TiKV's side.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying raft-rs
against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). The proof that reads
are linearizable needs each read context to be used at most once per leader term. raft-rs's `ReadState`
documentation asks callers for the same thing ("given a unique id as request_ctx"). We checked TiKV's code
against that requirement and found the retry below. The test below reproduces the stale read inside TiKV's
integration test framework.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verification.

**Where.** `components/raftstore/src/store/peer.rs`, `retry_pending_reads`, line 4292 on master 2ee9caf3
(unchanged since c61d92c2, where the test below was run):

```rust
let read = self.pending_reads.back_mut().unwrap();
debug_assert!(read.read_index.is_none());
self.raft_group
    .read_index(ReadIndexContext::fields_to_bytes(
        read.id,
        read.addition_request.as_deref(),
        None,
        None,
    ));
```

raftstore v2 does the same (`components/raftstore-v2/src/operation/query/replica.rs`, `retry_pending_reads`). On
the leader, `ReplicaReadLockChecker::on_step` (`src/server/raftkv/mod.rs`) re-encodes the forwarded context as
the `Uuid` plus the lock check's result. Two rounds of one read therefore carry identical bytes whenever the
lock check gives the same answer both times.

Three more pieces of TiKV make the sequence possible:
- An active leader renews its lease ahead of expiry (`try_renew_leader_lease`). While the lease is valid,
  `Peer::step` answers a forwarded `MsgReadIndex` directly, without a heartbeat round, so no echo carries the
  follower's context. A hibernated region stops renewing, and the first follower read after it went idle goes
  through raft-rs's queue.
- The lease (9 s by default) is shorter than the election timeout (10 s), so a deposed leader's reads always
  go through raft-rs's queue.
- After a ready read, `apply_reads` renews the leader lease from the read's `propose_time`. A read wrongly
  confirmed at a deposed leader thus gives that leader a fresh lease, and lease reads are served from its
  stale state.

**Reproduction.** The test is a module of TiKV's integration tests (`tests/integrations/raftstore/`, raftstore
v1). It uses three stores, 50 ms ticks, a 2 s election timeout and a 1.95 s lease, with hibernation and
`check_quorum` on. The steps:
1. Write `k1 = v1` with store 1 leading. Wait 12 s, so that the region hibernates and store 1's lease lapses.
2. A follower read at store 2 is forwarded to store 1 with context U. Filters drop the `MsgReadIndexResp` to
   store 2, hold store 2's retries of U, and hold store 3's heartbeat echoes that carry a context. Store 1
   answers U after store 2's echo. Store 2 never sees the answer and retries U with the same context.
3. Store 1 is cut off without being told. The test then injects a `MsgTimeoutNow` at store 3 in store 1's
   name, which forces an election at once, well inside store 1's check-quorum window. It stands in for the
   election a partition would cause. Store 1 never sends it, so store 1's lease is not marked suspect, as in a
   partition; a real leader transfer would mark it. Store 3 wins the next term, and the test writes
   `k1 = v2` there, which is acknowledged.
4. A read-index `Get(k1)` Y is sent to store 1, which still reports itself leader. Y stays pending.
5. The held retry of U is released and is queued after Y. Then store 3's held first-round echo for U is
   released.

In 12 of 12 runs on c61d92c2, Y returned `v1` from store 1 at the old term, about 150 ms after store 3 had
acknowledged `v2`. A lease read at store 1 right after also returned `v1`. The control
`test_without_stale_echo_deposed_leader_answers_no_read` runs the same steps but does not release the echo, and
there Y stayed unanswered (6 of 6 runs). The stale echo is what confirms Y.

This is a controlled scenario. It shows the mechanism: a stale echo, a wrong confirmation, a stale read and the
lease renewal. It does not show that a natural partition produces this timeline, because the election is
forced rather than timed out. In a partition, store 3 would be elected only after one to two election timeouts
of silence. Store 1 would step down at the first check-quorum that finds no quorum active, and the stale echo
itself marks store 3 active. Whether the retry, Y and the echo can all reach store 1 inside that window is a
timing question we analysed but did not reproduce. A first attempt with a 1 s election timeout saw store 1
step down before the release. Once the wrong confirmation happens, the lease renewal follows from the code:
store 1 is still leader, and its lease is not suspect.

To run it:
1. Add the module as `tests/integrations/raftstore/test_read_index_ctx_reuse.rs`.
2. Register it in `tests/integrations/raftstore/mod.rs` (`mod test_read_index_ctx_reuse;`).
3. Run:

```
cargo test -p tests --test integrations raftstore::test_read_index_ctx_reuse -- --nocapture --test-threads=1
```

<details><summary>Test module</summary>

```rust
// A follower's read-index retry reuses its context (`Peer::retry_pending_reads`);
// a late echo from the first round then confirms, at a deposed leader, a read
// queued before the retry, and that read returns a value older than a write the
// new leader acknowledged before the read was sent.
//
// Message faults used:
//   (a) the leader's MsgReadIndexResp to the follower is dropped;
//   (b) the follower's retry MsgReadIndex is held, then released;
//   (c) a first-round MsgHeartbeatResponse carrying the context is held, then
//       released;
//   (d) the old leader is cut off; a MsgTimeoutNow delivered to store 3 stands
//       in for the election a partition would cause, so that the new leader is
//       elected well inside the old leader's check-quorum window.

use std::{
    collections::HashSet,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

use kvproto::raft_serverpb::RaftMessage;
use raft::eraftpb::MessageType;
use raftstore::Result;
use test_raftstore::*;
use tikv_util::future::block_on_timeout;

const PHASE_HOLD: usize = 0;
const PHASE_ISOLATE: usize = 1;

/// The receive filter on the old leader's store (store 1).
///
/// In `PHASE_HOLD`, the first MsgReadIndex from store 2 with a given context
/// passes and every later one with the same context (a retry) is held in
/// `held_retry`; every MsgHeartbeatResponse from store 3 that carries a read
/// context is held in `held_echo`; everything else passes.
/// In `PHASE_ISOLATE`, every message is dropped except those the test puts in
/// `pass` (MsgReadIndex from store 2 is still recorded in `held_retry`).
struct OldLeaderRecvFilter {
    phase: Arc<AtomicUsize>,
    passed_ctx: Mutex<HashSet<Vec<u8>>>,
    held_retry: Arc<Mutex<Vec<RaftMessage>>>,
    held_echo: Arc<Mutex<Vec<RaftMessage>>>,
    pass: Arc<Mutex<Vec<RaftMessage>>>,
}

impl Filter for OldLeaderRecvFilter {
    fn before(&self, msgs: &mut Vec<RaftMessage>) -> Result<()> {
        let phase = self.phase.load(Ordering::SeqCst);
        let mut held_retry = self.held_retry.lock().unwrap();
        let mut held_echo = self.held_echo.lock().unwrap();
        let mut pass = self.pass.lock().unwrap();
        msgs.retain(|m| {
            if let Some(pos) = pass.iter().position(|p| p == m) {
                pass.remove(pos);
                return true;
            }
            let from_store = m.get_from_peer().get_store_id();
            let msg = m.get_message();
            let is_retry = from_store == 2 && msg.get_msg_type() == MessageType::MsgReadIndex;
            if is_retry {
                let ctx = read_index_ctx(m);
                if phase == PHASE_HOLD && self.passed_ctx.lock().unwrap().insert(ctx) {
                    return true;
                }
                held_retry.push(m.clone());
                return false;
            }
            if phase == PHASE_ISOLATE {
                return false;
            }
            let is_echo_with_ctx = from_store == 3
                && msg.get_msg_type() == MessageType::MsgHeartbeatResponse
                && !msg.get_context().is_empty();
            if is_echo_with_ctx {
                held_echo.push(m.clone());
                return false;
            }
            true
        });
        check_messages(msgs)
    }
}

fn read_index_ctx(m: &RaftMessage) -> Vec<u8> {
    m.get_message().get_entries()[0].get_data().to_vec()
}

/// A held retry and a held first-round echo with the same context.
fn matching_pair(
    held_retry: &Mutex<Vec<RaftMessage>>,
    held_echo: &Mutex<Vec<RaftMessage>>,
) -> Option<(RaftMessage, RaftMessage)> {
    let retries = held_retry.lock().unwrap();
    let echoes = held_echo.lock().unwrap();
    for r in retries.iter() {
        let ctx = read_index_ctx(r);
        if let Some(e) = echoes.iter().find(|e| e.get_message().get_context() == &ctx[..]) {
            return Some((r.clone(), e.clone()));
        }
    }
    None
}

fn wait_until(mut cond: impl FnMut() -> bool, timeout: Duration, what: &str) {
    let start = Instant::now();
    while !cond() {
        assert!(start.elapsed() < timeout, "timed out waiting for {}", what);
        thread::sleep(Duration::from_millis(10));
    }
}

/// Runs the scenario; with `release_echo == false` it is the control, in which
/// the first-round echo stays held.
fn run_scenario(release_echo: bool) {
    let mut cluster = new_node_cluster(0, 3);
    // 50 ms ticks, 40-tick election timeout (2 s), lease 1.95 s; the read-index
    // retry interval stays at its default of 4 ticks (200 ms).
    configure_for_lease_read(&mut cluster.cfg, Some(50), Some(40));
    // Hibernation stays on (the default). An active leader renews its lease by
    // a read index every lease / 4 (`try_renew_leader_lease`), so a forwarded
    // read would be answered by the lease shortcut; an idle, hibernated leader
    // stops renewing, and its lease lapses.
    assert!(cluster.cfg.raft_store.hibernate_regions);
    let pd_client = Arc::clone(&cluster.pd_client);
    pd_client.disable_default_operator();
    cluster.run();

    cluster.must_transfer_leader(1, new_peer(1, 1));
    cluster.must_put(b"k1", b"v1");
    for id in 1..=3 {
        must_get_equal(&cluster.get_engine(id), b"k1", b"v1");
    }
    let region = cluster.get_region(b"k1");

    // Let the region go idle and the old leader's lease lapse, so that reads go
    // through raft-rs's ReadOnly queue instead of the lease shortcut in
    // `Peer::step`.
    thread::sleep(Duration::from_secs(12));

    // (a) The answer to the follower is lost.
    cluster.add_recv_filter_on_node(
        2,
        Box::new(
            RegionPacketFilter::new(1, 2)
                .direction(Direction::Recv)
                .msg_type(MessageType::MsgReadIndexResp),
        ),
    );
    // (b), (c) on the old leader's side.
    let phase = Arc::new(AtomicUsize::new(PHASE_HOLD));
    let held_retry = Arc::new(Mutex::new(vec![]));
    let held_echo = Arc::new(Mutex::new(vec![]));
    let pass = Arc::new(Mutex::new(vec![]));
    cluster.add_recv_filter_on_node(
        1,
        Box::new(OldLeaderRecvFilter {
            phase: phase.clone(),
            passed_ctx: Mutex::new(HashSet::default()),
            held_retry: held_retry.clone(),
            held_echo: held_echo.clone(),
            pass: pass.clone(),
        }),
    );

    // Read U: a follower read at store 2, forwarded to the leader. The leader
    // answers it after store 2's echo; store 3's echo and the answer to store 2
    // are held or dropped, so store 2 retries U with the same context.
    let mut resp_u = async_read_on_peer(
        &mut cluster,
        new_peer(2, 2),
        region.clone(),
        b"k1",
        true,
        true,
    );
    wait_until(
        || matching_pair(&held_retry, &held_echo).is_some(),
        Duration::from_secs(5),
        "a held retry of U and a held first-round echo with U's context",
    );
    block_on_timeout(resp_u.as_mut(), Duration::from_millis(1)).unwrap_err();
    let (retry, echo) = matching_pair(&held_retry, &held_echo).unwrap();
    println!(
        "WITNESS: U = {:?}; held retries {}, held echoes {}",
        read_index_ctx(&retry),
        held_retry.lock().unwrap().len(),
        held_echo.lock().unwrap().len()
    );

    // (d) Depose the old leader without telling it.
    phase.store(PHASE_ISOLATE, Ordering::SeqCst);
    let t0 = Instant::now();
    cluster.add_send_filter_on_node(
        1,
        Box::new(RegionPacketFilter::new(1, 1).direction(Direction::Send)),
    );
    let old_term = cluster.raft_local_state(1, 1).get_hard_state().get_term();
    println!("TIMING old term {}", old_term);
    let mut timeout_now = RaftMessage::default();
    timeout_now.set_region_id(1);
    timeout_now.set_from_peer(new_peer(1, 1));
    timeout_now.set_to_peer(new_peer(3, 3));
    timeout_now.set_region_epoch(region.get_region_epoch().clone());
    timeout_now
        .mut_message()
        .set_msg_type(MessageType::MsgTimeoutNow);
    timeout_now.mut_message().set_from(1);
    timeout_now.mut_message().set_to(3);
    timeout_now.mut_message().set_term(old_term);
    cluster.send_raft_msg(timeout_now).unwrap();
    wait_until(
        || {
            cluster
                .query_leader(3, 1, Duration::from_millis(100))
                .is_some_and(|p| p.get_store_id() == 3)
        },
        Duration::from_secs(3),
        "store 3 to lead",
    );
    println!("TIMING {:?} store 3 leads, term {}", t0.elapsed(), cluster.raft_local_state(1, 3).get_hard_state().get_term());

    // W: the new leader commits k1 = v2 and acknowledges it.
    let mut put = new_request(
        1,
        region.get_region_epoch().clone(),
        vec![new_put_cmd(b"k1", b"v2")],
        false,
    );
    put.mut_header().set_peer(new_peer(3, 3));
    let resp_w = cluster
        .call_command_on_node(3, put, Duration::from_secs(3))
        .unwrap();
    assert!(!resp_w.get_header().has_error(), "{:?}", resp_w);
    println!("TIMING {:?} W acknowledged", t0.elapsed());

    // Y: after W was acknowledged, a read-index read at the old leader, which
    // still believes it leads; it is queued with the old commit index.
    assert_eq!(
        cluster
            .query_leader(1, 1, Duration::from_millis(100))
            .map(|p| p.get_store_id()),
        Some(1),
        "the old leader stepped down too early"
    );
    let mut resp_y = async_read_on_peer(
        &mut cluster,
        new_peer(1, 1),
        region.clone(),
        b"k1",
        true,
        false,
    );
    thread::sleep(Duration::from_millis(100));
    block_on_timeout(resp_y.as_mut(), Duration::from_millis(1)).unwrap_err();

    // Release the held retry of U (queued after Y), then the first-round echo.
    pass.lock().unwrap().push(retry.clone());
    cluster.send_raft_msg(retry).unwrap();
    thread::sleep(Duration::from_millis(50));
    if !release_echo {
        // Control: without the stale echo the deposed leader cannot confirm Y.
        block_on_timeout(resp_y.as_mut(), Duration::from_millis(500)).unwrap_err();
        println!("CONTROL: Y unanswered 500 ms after the retry, without the stale echo");
        return;
    }
    pass.lock().unwrap().push(echo.clone());
    cluster.send_raft_msg(echo).unwrap();

    // Y is answered, with the value from before W.
    println!("TIMING {:?} retry and echo released", t0.elapsed());
    let resp_y = block_on_timeout(resp_y, Duration::from_secs(2)).unwrap();
    println!("TIMING {:?} Y answered: {:?}", t0.elapsed(), resp_y.get_header());
    assert!(!resp_y.get_header().has_error(), "{:?}", resp_y);
    let y_value = resp_y.get_responses()[0].get_get().get_value().to_vec();

    // The renewed lease: a lease read at the old leader also answers.
    let resp_lease = block_on_timeout(
        async_read_on_peer(&mut cluster, new_peer(1, 1), region, b"k1", false, false),
        Duration::from_millis(200),
    );

    println!(
        "WITNESS: Y = {:?}; lease read = {:?}",
        String::from_utf8_lossy(&y_value),
        resp_lease.as_ref().map(|r| (
            r.get_header().clone(),
            r.get_responses()
                .first()
                .map(|x| String::from_utf8_lossy(x.get_get().get_value()).to_string())
        ))
    );
    assert_eq!(
        y_value, b"v1",
        "Y saw W: the stale-read scenario did not occur"
    );
}

#[test]
fn test_reused_read_index_context_answers_stale_read_at_deposed_leader() {
    run_scenario(true);
}

#[test]
fn test_without_stale_echo_deposed_leader_answers_no_read() {
    run_scenario(false);
}
```

</details>

**Impact.** A follower read or a read-index read returns state older than an acknowledged write. In the
controlled run, lease reads at the deposed leader did the same, from the renewed lease. The trigger needs
several faults at once:
- the read-index response to the follower is lost;
- the follower's retry is delayed by several seconds;
- a first-round echo is delayed even longer;
- a client still routes to the old leader before `check_quorum` or a message from the new term removes it.

TiKV's own timing works against the second fault: the follower retries after 4 ticks, while a new leader needs
at least an election timeout. The faults are the kind fault injection produces (partial partitions, a stalled
connection that later delivers its backlog, a paused process). They are also the pattern of the Antithesis
stale-read report against etcd (etcd-io/etcd#20418), which etcd traced to the same raft mechanism
(etcd-io/raft#392). We have not checked whether gRPC keepalive would drop a stalled connection's backlog
instead of delivering it late.

**Fix.** Give each retry a fresh `Uuid`, and register it in `ReadIndexQueue::contexts` for the same pending
read. Keep the earlier ids as well: an answer to an earlier round is still a valid read index for the read,
because the read was invoked before that round. `ReadIndexQueue` assumes one id per read, so the response
matching and the cleanup of all of a read's retry ids need to change with it. With unique contexts, a late echo
can only confirm the round it belongs to. The library-side fix in raft-rs (tikv/raft-rs#NNN, porting etcd-io/raft#397) would make reused
contexts harmless for every caller.

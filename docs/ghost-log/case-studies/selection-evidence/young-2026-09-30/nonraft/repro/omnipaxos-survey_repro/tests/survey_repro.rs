//! Survey reproduction tests (manual message routing, no kompact, no ticks).
//!
//! All leader changes are driven with `try_become_leader()`, all messages are routed by hand,
//! and BLE messages are dropped, so every run is deterministic.

use omnipaxos::{
    messages::{
        sequence_paxos::{PaxosMessage, PaxosMsg},
        Message,
    },
    storage::{Entry, NoSnapshot},
    util::{LogEntry, NodeId},
    ClusterConfig, OmniPaxos, ServerConfig,
};
use omnipaxos::storage::Snapshot;
use omnipaxos_storage::memory_storage::MemoryStorage;
use std::collections::{BTreeMap, VecDeque};

#[derive(Clone, Debug, PartialEq)]
pub struct V(u64);

impl Entry for V {
    type Snapshot = NoSnapshot;
}

type Node<E> = OmniPaxos<E, MemoryStorage<E>>;

struct Net<E: Entry> {
    nodes: BTreeMap<NodeId, Node<E>>,
    queue: VecDeque<PaxosMessage<E>>,
    log: Vec<String>,
}

impl<E: Entry> Net<E> {
    fn new(pids: &[NodeId], batch_size: usize) -> Self {
        let cluster = ClusterConfig {
            configuration_id: 1,
            nodes: pids.to_vec(),
            flexible_quorum: None,
        };
        let mut nodes = BTreeMap::new();
        for &pid in pids {
            let server = ServerConfig {
                pid,
                batch_size,
                ..Default::default()
            };
            let op: Node<E> = cluster
                .clone()
                .build_for_server(server, MemoryStorage::default())
                .unwrap();
            nodes.insert(pid, op);
        }
        let mut net = Net {
            nodes,
            queue: VecDeque::new(),
            log: vec![],
        };
        net.collect();
        net.queue.clear(); // drop start-up chatter
        net
    }

    fn node(&mut self, pid: NodeId) -> &mut Node<E> {
        self.nodes.get_mut(&pid).unwrap()
    }

    fn collect(&mut self) {
        for node in self.nodes.values_mut() {
            let mut buf = vec![];
            node.take_outgoing_messages(&mut buf);
            for m in buf {
                if let Message::SequencePaxos(p) = m {
                    self.queue.push_back(p);
                }
            }
        }
    }

    /// Deliver messages until quiescence; `drop` decides which messages are lost.
    fn run(&mut self, drop: impl Fn(&PaxosMessage<E>) -> bool) {
        loop {
            self.collect();
            let Some(m) = self.queue.pop_front() else { break };
            let name = msg_name(&m.msg);
            if drop(&m) {
                self.log.push(format!("DROP {} {}->{}", name, m.from, m.to));
                continue;
            }
            self.log.push(format!("     {} {}->{}", name, m.from, m.to));
            let to = m.to;
            self.node(to).handle_incoming(Message::SequencePaxos(m));
        }
    }
}

fn msg_name<T: Entry>(m: &PaxosMsg<T>) -> String {
    match m {
        PaxosMsg::PrepareReq(_) => "PrepareReq".into(),
        PaxosMsg::Prepare(p) => format!("Prepare(n={})", p.n.n),
        PaxosMsg::Promise(p) => format!(
            "Promise(n={},na={},acc={},dec={},sync={})",
            p.n.n,
            p.n_accepted.n,
            p.accepted_idx,
            p.decided_idx,
            p.log_sync.is_some()
        ),
        PaxosMsg::AcceptSync(a) => format!(
            "AcceptSync(n={},dec={},sync_idx={},suffix_len={})",
            a.n.n,
            a.decided_idx,
            a.log_sync.sync_idx,
            a.log_sync.suffix.len()
        ),
        PaxosMsg::AcceptDecide(a) => format!(
            "AcceptDecide(n={},dec={},entries={})",
            a.n.n,
            a.decided_idx,
            a.entries.len()
        ),
        PaxosMsg::Accepted(a) => format!("Accepted(n={},idx={})", a.n.n, a.accepted_idx),
        PaxosMsg::Decide(d) => format!("Decide(n={},dec={})", d.n.n, d.decided_idx),
        PaxosMsg::NotAccepted(_) => "NotAccepted".into(),
        PaxosMsg::Compaction(c) => format!("Compaction({:?})", c),
        PaxosMsg::AcceptStopSign(_) => "AcceptStopSign".into(),
        PaxosMsg::ForwardStopSign(_) => "ForwardStopSign".into(),
        PaxosMsg::ProposalForward(_) => "ProposalForward".into(),
    }
}

fn state<E: Entry>(net: &Net<E>, pid: NodeId) -> String {
    let n = &net.nodes[&pid];
    format!(
        "node {}: promise.n={} decided_idx={} accepted_idx={} compacted_idx={}",
        pid,
        n.get_promise().n,
        n.get_decided_idx(),
        n.get_accepted_idx(),
        n.get_compacted_idx()
    )
}

/// Steps 1-4: node 1 leads round 1, decides 10 entries (Decide to node 3 lost), trims to 10
/// (default `trim(None)` = min accepted index of ALL servers); node 2 then runs round 2 with
/// node 1 only, which bumps node 1/2's accepted_round past node 3's.
fn trimmed_then_stale_round() -> Net<V> {
    let mut net: Net<V> = Net::new(&[1, 2, 3], 1);

    // 1. node 1 leads round n=1
    net.node(1).try_become_leader();
    net.run(|_| false);
    // 2. 10 entries; every node accepts all 10, the Decide to node 3 is lost
    for i in 0..10 {
        net.node(1).append(V(i)).unwrap();
    }
    net.run(|m| m.to == 3 && matches!(m.msg, PaxosMsg::Decide(_)));
    assert_eq!(net.nodes[&1].get_decided_idx(), 10);
    assert_eq!(net.nodes[&3].get_accepted_idx(), 10);
    assert_eq!(net.nodes[&3].get_decided_idx(), 0);
    assert_eq!(net.nodes[&1].read(0), Some(LogEntry::Decided(V(0))));
    // 3. leader trims with the documented default (min accepted index of all servers)
    net.node(1).trim(None).expect("trim");
    net.run(|_| false);
    assert_eq!(net.nodes[&1].get_compacted_idx(), 10);
    // 4. node 2 runs round n=2 with node 1 only (node 3 partitioned)
    net.node(2).try_become_leader();
    net.run(|m| m.to == 3 || m.from == 3);
    net
}

/// Lead: follower-side `followers_decided_idx` branch of `send_accsync` (leader.rs:163-175)
/// reads `get_suffix(followers_decided_idx)` below the leader's compacted index when snapshots
/// are disabled (mod.rs:425-429). Debug build: panic inside MemoryStorage::get_suffix
/// (`from - trimmed_idx` underflow). Release build: empty suffix with `sync_idx = 0` and
/// `decided_idx = 10`, so node 3 ends with decided_idx > accepted_idx and later reports a
/// different decided entry at index 0 than the one the cluster decided.
#[test]
fn trim_then_resync_stale_follower() {
    let mut net = trimmed_then_stale_round();
    for pid in 1..=3 {
        println!("{}", state(&net, pid));
    }
    // 5. node 1 leads round n=3; node 3 rejoins with accepted_round from round 1
    net.node(1).try_become_leader();
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        net.run(|_| false);
    }));
    for l in &net.log {
        println!("{}", l);
    }
    if cfg!(debug_assertions) {
        let err = res.expect_err("expected a panic in debug build");
        let msg = err
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| err.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_default();
        println!("PANIC (debug build): {}", msg);
        return;
    }
    res.expect("release build: no panic expected");
    for pid in 1..=3 {
        println!("after round 3 sync: {}", state(&net, pid));
    }
    let n3 = &net.nodes[&3];
    println!(
        "node 3: decided_idx={} accepted_idx={} (invariant decided <= accepted {})",
        n3.get_decided_idx(),
        n3.get_accepted_idx(),
        if n3.get_decided_idx() <= n3.get_accepted_idx() { "holds" } else { "VIOLATED" }
    );
    // 6. one more proposal
    net.node(1).append(V(100)).unwrap();
    net.run(|_| false);
    for pid in 1..=3 {
        println!("after append V(100): {}", state(&net, pid));
    }
    let r1 = net.nodes[&1].read(10);
    let r3_0 = net.nodes[&3].read(0);
    let r3_10 = net.nodes[&3].read(10);
    println!("node1.read(10) = {:?}", r1);
    println!("node3.read(0)  = {:?}   (index 0 was decided as V(0) in round 1)", r3_0);
    println!("node3.read(10) = {:?}", r3_10);
    assert_eq!(
        r3_0,
        Some(LogEntry::Decided(V(0))),
        "UniformAgreement: node 3 reports a different decided entry at index 0"
    );
}

/// Control: the same schedule without trimming has no problem.
#[test]
fn control_no_trim() {
    let mut net: Net<V> = Net::new(&[1, 2, 3], 1);
    net.node(1).try_become_leader();
    net.run(|_| false);
    for i in 0..10 {
        net.node(1).append(V(i)).unwrap();
    }
    net.run(|m| m.to == 3 && matches!(m.msg, PaxosMsg::Decide(_)));
    net.node(2).try_become_leader();
    net.run(|m| m.to == 3 || m.from == 3);
    net.node(1).try_become_leader();
    net.run(|_| false);
    net.node(1).append(V(100)).unwrap();
    net.run(|_| false);
    for pid in 1..=3 {
        println!("{}", state(&net, pid));
        assert_eq!(net.nodes[&pid].read(0), Some(LogEntry::Decided(V(0))));
        assert_eq!(net.nodes[&pid].read(10), Some(LogEntry::Decided(V(100))));
    }
}

// ---------------------------------------------------------------------------------------------
// Lead: sync_log (internal_storage.rs:319-340) writes the NEW decided_idx into the state cache
// before the Delta arm calls create_decided_snapshot(), which snapshots the local log up to that
// new decided_idx instead of the old one the delta was computed against.

#[derive(Clone, Debug, PartialEq)]
pub struct W(u64);

/// A snapshot that records exactly which entries it covers, in order.
#[derive(Clone, Debug, PartialEq, Default, serde::Serialize, serde::Deserialize)]
pub struct WS(Vec<u64>);

impl Snapshot<W> for WS {
    fn create(entries: &[W]) -> Self {
        WS(entries.iter().map(|w| w.0).collect())
    }
    fn merge(&mut self, delta: Self) {
        self.0.extend(delta.0);
    }
    fn use_snapshots() -> bool {
        true
    }
}

impl Entry for W {
    type Snapshot = WS;
}

#[test]
fn delta_sync_snapshots_with_new_decided_idx() {
    let mut net: Net<W> = Net::new(&[1, 2, 3], 1);
    // 1. node 1 leads round 1; 1,2,3 decided everywhere
    net.node(1).try_become_leader();
    net.run(|_| false);
    for i in 1..=3 {
        net.node(1).append(W(i)).unwrap();
    }
    net.run(|_| false);
    for pid in 1..=3 {
        assert_eq!(net.nodes[&pid].get_decided_idx(), 3);
    }
    // 2. node 1 (still leader) appends 6,7 but is partitioned: they are accepted only by node 1
    net.node(1).append(W(6)).unwrap();
    net.node(1).append(W(7)).unwrap();
    net.run(|m| m.from == 1 || m.to == 1);
    // 3. node 2 leads round 2 with node 3; 4,5 decided at indices 3,4
    net.node(2).try_become_leader();
    net.run(|m| m.from == 1 || m.to == 1);
    net.node(2).append(W(4)).unwrap();
    net.node(2).append(W(5)).unwrap();
    net.run(|m| m.from == 1 || m.to == 1);
    assert_eq!(net.nodes[&2].get_decided_idx(), 5);
    for pid in 1..=3 {
        println!("before rejoin: {}", state(&net, pid));
    }
    // 4. node 2 starts round 3 and node 1 rejoins
    net.node(2).try_become_leader();
    net.run(|_| false);
    for l in net.log.iter().skip_while(|l| !l.contains("Prepare(n=3)")) {
        println!("{}", l);
    }
    for pid in 1..=3 {
        println!("after rejoin: {}", state(&net, pid));
        println!("  read(0) = {:?}", net.nodes[&pid].read(0));
    }
    let n1 = net.nodes[&1].read(0);
    println!("node 1 decided entries 0..5 should be [1,2,3,4,5]; node 1 has {:?}", n1);
    match n1 {
        Some(LogEntry::Snapshotted(s)) => assert_eq!(
            s.snapshot,
            WS(vec![1, 2, 3, 4, 5]),
            "node 1 snapshot at trimmed_idx {} contains non-chosen entries",
            s.trimmed_idx
        ),
        other => panic!("unexpected {:?}", other),
    }
}

/// Same root cause, follower side (follower.rs:26-28): the stale node 3 becomes the leader and a
/// trimmed follower answers its Prepare with create_log_sync(prep.decided_idx = 0, ..).
#[test]
fn trim_then_stale_node_becomes_leader() {
    let mut net = trimmed_then_stale_round();
    net.node(3).try_become_leader();
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        net.run(|_| false);
    }));
    for l in net.log.iter().skip_while(|l| !l.contains("Prepare(n=3)")) {
        println!("{}", l);
    }
    if cfg!(debug_assertions) {
        assert!(res.is_err(), "expected a panic in debug build");
        println!("PANIC (debug build), see message above");
        return;
    }
    res.expect("release build: no panic expected");
    for pid in 1..=3 {
        println!("{}", state(&net, pid));
    }
    let n3 = &net.nodes[&3];
    assert!(
        n3.get_decided_idx() <= n3.get_accepted_idx(),
        "new leader 3 has decided_idx {} > accepted_idx {}",
        n3.get_decided_idx(),
        n3.get_accepted_idx()
    );
}

/// Panic surface: a PrepareReq from a pid outside 1..=max_pid reaches pid_to_idx (util.rs:110)
/// through handle_preparereq (leader.rs:69-71); only a ballot comparison guards it.
#[test]
fn preparereq_from_unknown_pid_panics_leader() {
    let mut net: Net<V> = Net::new(&[1, 2, 3], 1);
    net.node(1).try_become_leader();
    net.run(|_| false);
    let n = net.nodes[&1].get_promise();
    let m = PaxosMessage {
        from: 4,
        to: 1,
        msg: PaxosMsg::PrepareReq(omnipaxos::messages::sequence_paxos::PrepareReq { n }),
    };
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        net.node(1).handle_incoming(Message::SequencePaxos(m));
    }));
    assert!(res.is_err(), "expected index-out-of-bounds panic");
}

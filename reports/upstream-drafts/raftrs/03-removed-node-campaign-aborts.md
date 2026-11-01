# raft: a removed node asked to campaign wins the election and panics in `become_leader`

`Raft::hup` does not check `promotable`. A node that has applied its own removal can therefore still start an
election through `RawNode::campaign()` (a local `MsgHup`). The remaining voters grant the vote whenever the
node's log is up to date, because voting does not check membership. The candidate's tally counts only their
votes, so it wins. `become_leader` then unwraps the node's own progress, which the removal deleted, and the
process panics.

etcd/raft refuses this case in `hup` ("%x is unpromotable and can not campaign"). raft-rs checks `promotable`
only in `tick_election` and for `MsgTimeoutNow`.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying raft-rs
against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). The specification
lets only a voter of its own configuration start an election. For `hup`, the verifier could not prove that the
node starting the election is one. The test below reproduces the panic on master.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verifier.

**Where.** `src/raft.rs` on master ad13f3d. `hup` (line 1539) checks only for the leader role and for
unapplied configuration changes before it campaigns:

```rust
fn hup(&mut self, transfer_leader: bool) {
    if self.state == StateRole::Leader {
        // ...
        return;
    }
    // ... unapplied configuration changes ...
    if transfer_leader {
        self.campaign(CAMPAIGN_TRANSFER);
    } else if self.pre_vote {
        self.campaign(CAMPAIGN_PRE_ELECTION);
    } else {
        self.campaign(CAMPAIGN_ELECTION);
    }
}
```

`become_leader`, line 1256:

```rust
let id = self.id;
self.mut_prs().get_mut(id).unwrap().become_replicate();
```

**Reproduction.** There are three voters, and every message is delivered:
- Node 2 is elected and removes node 1. All three nodes apply the removal, and node 1's `promotable()` is
  false.
- The application calls `campaign()` on node 1. It becomes a candidate at the next term and asks nodes 2
  and 3.
- Both grant the vote: their logs are no longer than node 1's, and `check_quorum` is off. The second grant
  elects node 1, which panics:

```
thread 'removed_node_asked_to_campaign_aborts_on_winning' (2840675) panicked at src/raft.rs:1256:36:
called `Option::unwrap()` on a `None` value
```

To run it, save the module as `tests/removed_node_campaign.rs` and run
`cargo test --test removed_node_campaign -- --nocapture`.

<details><summary>Test module</summary>

```rust
//! A node that applied its own removal can still be asked to campaign: `hup` does not check
//! `promotable`. The remaining voters grant the vote and `become_leader` unwraps the winner's
//! own progress, which the removal deleted.
use raft::eraftpb::{ConfChangeSingle, ConfChangeType, ConfChangeV2, ConfState, EntryType, Message};
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};
use std::collections::HashMap;
use std::panic::{catch_unwind, AssertUnwindSafe};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<String>() { return s.clone(); }
    if let Some(s) = e.downcast_ref::<&str>() { return s.to_string(); }
    "<non-string panic payload>".to_string()
}

fn remove_node(id: u64) -> ConfChangeV2 {
    let mut cs = ConfChangeSingle::default();
    cs.set_change_type(ConfChangeType::RemoveNode);
    cs.node_id = id;
    let mut cc = ConfChangeV2::default();
    cc.changes = vec![cs].into();
    cc
}

/// Persist what the ready carries, apply the committed configuration change (the only one this
/// test proposes is the removal of node 1), advance; return the messages to send.
fn drain(node: &mut RawNode<MemStorage>) -> Vec<Message> {
    let mut msgs = Vec::new();
    while node.has_ready() {
        let mut rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        msgs.extend(rd.take_messages());
        msgs.extend(rd.take_persisted_messages());
        let mut committed = rd.take_committed_entries();
        let mut light = node.advance(rd);
        msgs.extend(light.take_messages());
        committed.extend(light.take_committed_entries());
        for e in &committed {
            if e.get_entry_type() == EntryType::EntryConfChangeV2 {
                node.apply_conf_change(&remove_node(1)).unwrap();
            }
        }
        node.advance_apply();
    }
    msgs
}

/// Deliver messages among the three nodes until none is left. A response from a peer the
/// receiver no longer tracks is refused by `RawNode::step`; that is expected and ignored.
fn settle(nodes: &mut HashMap<u64, RawNode<MemStorage>>) {
    loop {
        let mut pending = Vec::new();
        for id in 1..=3u64 {
            pending.extend(drain(nodes.get_mut(&id).unwrap()));
        }
        if pending.is_empty() {
            return;
        }
        for m in pending {
            let _ = nodes.get_mut(&m.to).unwrap().step(m);
        }
    }
}

#[test]
fn removed_node_asked_to_campaign_aborts_on_winning() {
    let mut nodes: HashMap<u64, RawNode<MemStorage>> = (1..=3u64)
        .map(|id| {
            let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
            (id, RawNode::new(&Config::new(id), storage, &logger()).unwrap())
        })
        .collect();

    // node 2 is elected and removes node 1; every node applies the removal
    nodes.get_mut(&2).unwrap().campaign().unwrap();
    settle(&mut nodes);
    assert_eq!(nodes[&2].raft.state, StateRole::Leader);
    nodes.get_mut(&2).unwrap().propose_conf_change(vec![], remove_node(1)).unwrap();
    settle(&mut nodes);
    assert!(nodes[&2].raft.prs().get(1).is_none(), "the leader applied the removal");
    assert!(!nodes[&1].raft.promotable(), "node 1 applied its own removal");
    assert_eq!(nodes[&1].raft.state, StateRole::Follower);

    // node 1 is asked to campaign; `hup` does not refuse it
    nodes.get_mut(&1).unwrap().campaign().unwrap();
    assert_eq!(nodes[&1].raft.state, StateRole::Candidate, "a removed node became a candidate");

    // nodes 2 and 3 grant the vote; the second grant elects node 1
    let r = catch_unwind(AssertUnwindSafe(|| settle(&mut nodes)));
    let msg = panic_text(r.expect_err("the removed node did not abort on winning"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("unwrap()"), "unexpected panic text: {msg}");
}
```

</details>

**Impact.** The process aborts. The election timer does not reach this path, because `tick_election` checks
`promotable`, and neither does a leader transfer. An explicit `campaign()` does, for example from a host that
campaigns on its own trigger, or on a removed node that has not been shut down yet. With `check_quorum` on,
voters that heard from a leader within the election timeout ignore the request. The removed node then wins
only after the leader has been gone that long, but it still wins.

**Fix.** Check `promotable` in `hup`, as etcd does:

```rust
if !self.promotable {
    warn!(self.logger, "is unpromotable and can not campaign");
    return;
}
```

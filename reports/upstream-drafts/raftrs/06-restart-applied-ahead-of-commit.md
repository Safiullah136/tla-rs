# raw_node: after a restart with `Config::applied` above the stored commit index, the first `advance()` panics

`Raft::new` deliberately accepts `Config::applied` above the stored commit index:

```rust
if c.applied > 0 {
    // at initialize, it is possible that applied_index > committed_index,
    // so we should skip the check at `commit_apply`.
    r.commit_apply_internal(c.applied, true);
}
```

`RawNode::new` sets `commit_since_index = config.applied`, and the first `advance()` passes it to the checked
`RaftLog::applied_to`, which panics (`applied(..) is out of range [prev_applied(..), committed(..)]`). A node
restarted in this state panics on the first Ready it handles, unless a leader's message raises `committed`
first. If its own election timer fires first, it panics on every restart.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying raft-rs
against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). `applied_to`'s check became
the obligation `commit_since_index <= committed` in `RawNode`'s invariant, and the verifier could not prove that
`RawNode::new` establishes it. The tests below reproduce the panic on master.
**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding itself
comes from the verifier.

**Where.** On master ad13f3d: `src/raft.rs` lines 384–388 (above); `src/raw_node.rs` line 317
(`commit_since_index: config.applied`); `RawNode::advance` (line 663) calls `advance_apply_to(commit_since_index)`;
`src/raft_log.rs` lines 322–336, `applied_to`:

```rust
if idx > self.committed || idx < self.applied {
    fatal!(
        self.unstable.logger,
        "applied({}) is out of range [prev_applied({}), committed({})]",
        // ...
    )
}
```

**Reproduction.** Both tests restart node 1 of voters {1, 2, 3}, which then hears from no one. `has_ready()` is
false right after the restart; the tests tick until the election timer makes it true, persist that Ready and
call `advance()`, as in the documented loop.
1. `first_advance_aborts_when_config_applied_exceeds_stored_commit`: a store with three entries and
   `HardState { term: 1, commit: 2 }`, restarted with `Config { applied: 3 }`. This needs no API misuse:
   `LightReady::commit_index` is documented as "not required to save it to stable storage", while the same
   `LightReady`'s committed entries are handed out to apply. An application that applies them, records its
   apply index and crashes before the commit is written restarts like this, passing that index as
   `Config::applied` says.
2. `restart_after_applying_unpersisted_entries_aborts_first_advance`: the same through
   `max_apply_unpersisted_log_limit`, which lets a leader apply entries it has not persisted. Node 1 wins an
   election (term and vote reported persisted), sets the limit, proposes an entry and reports nothing more. The
   followers persist and acknowledge it; the leader applies the two committed entries and crashes. It restarts
   with what was reported (term and vote, no entries) and `Config::applied = 2`. `RaftLog`'s comment says
   `applied <= committed` "can be break after restart if max_apply_unpersisted_log_limit > 0"; the `advance`
   loop does not tolerate it.

```
thread 'first_advance_aborts_when_config_applied_exceeds_stored_commit' (2853135) panicked at src/raft_log.rs:329:13:
applied(3) is out of range [prev_applied(3), committed(2)], raft_id: 1
thread 'restart_after_applying_unpersisted_entries_aborts_first_advance' (2853136) panicked at src/raft_log.rs:329:13:
applied(2) is out of range [prev_applied(2), committed(0)], raft_id: 1
```

To run: save the module as `tests/restart_applied_ahead.rs` and run
`cargo test --test restart_applied_ahead -- --nocapture`.

<details><summary>Test module</summary>

```rust
//! `Raft::new` accepts `Config::applied` above the stored commit index ("at initialize, it is
//! possible that applied_index > committed_index"), but the first `advance()` passes that index to
//! the checked `applied_to`, which panics. Both tests restart a voter of three with such an index,
//! let its election timer produce the first Ready, and handle it in the documented loop. The second
//! test reaches the state with `max_apply_unpersisted_log_limit`: a leader that applied entries it
//! had not persisted crashes and restarts with its applied index, as `Config::applied` documents.
use raft::eraftpb::{ConfState, Entry, HardState, Message};
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<String>() { return s.clone(); }
    if let Some(s) = e.downcast_ref::<&str>() { return s.to_string(); }
    "<non-string panic payload>".to_string()
}

/// The documented loop on a restarted node that hears from no one: wait for `has_ready()` (the
/// election timer fires and the node campaigns), persist the Ready, `advance()`. Returns the panic.
fn first_ready_after_restart(node: &mut RawNode<MemStorage>) -> String {
    assert!(!node.has_ready(), "nothing to handle right after the restart");
    let mut ticks = 0;
    while !node.has_ready() {
        node.tick();
        ticks += 1;
        assert!(ticks < 100, "the election timer did not fire");
    }
    let rd = node.ready();
    assert!(rd.hs().is_some(), "the campaign changed the hard state");
    if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.advance(rd); }));
    panic_text(r.expect_err("the first advance() after the restart did not panic"))
}

#[test]
fn first_advance_aborts_when_config_applied_exceeds_stored_commit() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    // three entries at term 1 in the store, hard state commits 2 of them; the application reports
    // having applied 3 (its apply state outran raft's persisted commit index).
    let ents: Vec<Entry> = (1..=3).map(|i| { let mut e = Entry::default(); e.index = i; e.term = 1; e }).collect();
    storage.wl().append(&ents).unwrap();
    let hs = HardState { term: 1, vote: 0, commit: 2, ..Default::default() };
    storage.wl().set_hardstate(hs);
    let mut cfg = Config::new(1);
    cfg.applied = 3;
    cfg.validate().unwrap();
    let mut node = RawNode::new(&cfg, storage, &logger()).expect("RawNode::new accepts applied > commit");
    let msg = first_ready_after_restart(&mut node);
    eprintln!("panic: {msg}");
    assert!(msg.contains("out of range"), "unexpected panic text: {msg}");
}

fn node(id: u64, voters: Vec<u64>) -> RawNode<MemStorage> {
    let storage = MemStorage::new_with_conf_state(ConfState { voters, ..Default::default() });
    RawNode::new(&Config::new(id), storage, &logger()).unwrap()
}

/// The ordinary loop: persist the Ready, advance, collect the messages.
fn drive(n: &mut RawNode<MemStorage>) -> Vec<Message> {
    let mut out = Vec::new();
    while n.has_ready() {
        let mut rd = n.ready();
        if let Some(hs) = rd.hs() { n.mut_store().wl().set_hardstate(hs.clone()); }
        if !rd.snapshot().is_empty() { n.mut_store().wl().apply_snapshot(rd.snapshot().clone()).unwrap(); }
        if !rd.entries().is_empty() { n.mut_store().wl().append(rd.entries()).unwrap(); }
        out.extend(rd.take_messages());
        out.extend(rd.take_persisted_messages());
        let _ = rd.take_committed_entries();
        let mut light = n.advance(rd);
        out.extend(light.take_messages());
        let _ = light.take_committed_entries();
        n.advance_apply();
    }
    out
}

/// The split loop at a leader whose host never reports persistence: the Ready is written to
/// the store (raft-rs reads the log back from it) but not reported, a leader's messages go out
/// at once, and the committed entries handed out are applied.
fn drive_unreported(n: &mut RawNode<MemStorage>) -> Vec<Message> {
    let mut out = Vec::new();
    while n.has_ready() {
        let mut rd = n.ready();
        if let Some(hs) = rd.hs() { n.mut_store().wl().set_hardstate(hs.clone()); }
        if !rd.entries().is_empty() { n.mut_store().wl().append(rd.entries()).unwrap(); }
        out.extend(rd.take_messages());
        assert!(rd.persisted_messages().is_empty(), "a leader's messages do not wait for persistence");
        let _ = rd.take_committed_entries();
        n.advance_append_async(rd);
        n.advance_apply();
    }
    out
}

#[test]
fn restart_after_applying_unpersisted_entries_aborts_first_advance() {
    let mut n1 = node(1, vec![1, 2, 3]);
    let mut n2 = node(2, vec![1, 2, 3]);
    let mut n3 = node(3, vec![1, 2, 3]);

    // node 1 campaigns and wins (its vote requests go out once its Ready is persisted)
    n1.campaign().unwrap();
    let votes = drive(&mut n1);
    assert_eq!(votes.len(), 2);
    // the last hard state reported persisted (term and vote); nothing later is reported
    let reported_hs = n1.raft.hard_state();
    assert_eq!((reported_hs.term, reported_hs.vote, reported_hs.commit), (1, 1, 0));
    let mut replies = Vec::new();
    for m in votes {
        let to = m.to;
        if to == 2 { n2.step(m).unwrap(); replies.extend(drive(&mut n2)); } else { n3.step(m).unwrap(); replies.extend(drive(&mut n3)); }
    }
    for m in replies { n1.step(m).unwrap(); }
    assert_eq!(n1.raft.state, StateRole::Leader);

    // the host lets the leader apply entries up to 8 past what it persisted, proposes one
    // entry, and runs the leader without ever reporting its Readies persisted
    n1.raft.set_max_apply_unpersisted_log_limit(8);
    n1.propose(vec![], b"x".to_vec()).unwrap();
    let mut appends = drive_unreported(&mut n1);
    while !appends.is_empty() {
        let mut replies = Vec::new();
        for m in appends.drain(..) {
            let to = m.to;
            if to == 2 { n2.step(m).unwrap(); replies.extend(drive(&mut n2)); } else { n3.step(m).unwrap(); replies.extend(drive(&mut n3)); }
        }
        for m in replies { n1.step(m).unwrap(); }
        appends = drive_unreported(&mut n1);
    }
    let applied = n1.raft.raft_log.applied;
    assert!(applied >= 2, "the leader's empty entry and the proposal were committed by the two followers and applied at the leader");
    assert_eq!(n1.raft.raft_log.persisted, 0, "the leader itself persisted nothing");

    // the leader crashes: its store keeps what was reported persisted, the hard state of its
    // campaign (term and vote) and no entries; the host restarts it with the applied index its
    // state machine reached, as `Config::applied` says
    let store = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    store.wl().set_hardstate(reported_hs);
    let mut cfg = Config::new(1);
    cfg.applied = applied;
    let mut restarted = RawNode::new(&cfg, store, &logger()).unwrap();
    assert_eq!(restarted.raft.raft_log.applied, applied);
    assert_eq!(restarted.raft.raft_log.committed, 0);
    let msg = first_ready_after_restart(&mut restarted);
    eprintln!("panic: {msg}");
    assert!(msg.contains("is out of range"), "unexpected panic text: {msg}");
}
```

</details>

**Impact.** The restarted node panics deterministically. The only ways out are to understate `applied`, which
re-applies entries (its documentation warns against that), or to edit the stored hard state. No state is
corrupted. TiKV computes its own `advance_apply_to` index, so we know of no TiKV exposure; applications using the
documented `ready` / `advance` loop are exposed.

**Fix.** Make applying to the current applied index a no-op: `applied_to` could return early when
`idx == self.applied`, or `advance` could skip `advance_apply_to` when nothing new was handed out. Until
`committed` catches up, `next_entries_since` hands out nothing and `commit_since_index` stays at `applied`, so
the node just waits, as the comments in `Raft::new` and `RaftLog` describe. This is untested. Clamping
`commit_since_index` to `committed` would not work (`applied_to` would reject it as below `prev_applied`), and
rejecting `applied > commit` at construction would contradict both comments and the apply-unpersisted feature.

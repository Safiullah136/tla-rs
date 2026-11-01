# raft: an election timeout between `advance_append` and `advance_apply` of a snapshot panics ("error scanning unapplied entries")

Before campaigning, `hup` scans the committed, unapplied entries for a configuration change, starting at
`applied + 1`. A follower that has persisted a snapshot through the split-apply API (`advance_append`, or
`advance_append_async` followed by `on_persist_ready`) but has not applied it yet has `applied` below the
snapshot's index. Its store, however, starts right after that index. The scan therefore asks the store for
entries it has compacted, `Storage::entries` returns `Compacted`, and `has_unapplied_conf_changes` treats the
error as fatal. If the election timer fires in that window, the node panics.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying raft-rs
against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). For `hup`, the
verifier could not prove that the scan for unapplied configuration changes starts inside the range of entries
the store holds. The test below reproduces the panic on master.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verifier.

**Where.** `src/raft.rs` on master ad13f3d, in `hup` (line 1539) and `has_unapplied_conf_changes` (line 1583):

```rust
// If there is a pending snapshot, its index will be returned by
// `maybe_first_index`. Note that snapshot updates configuration
// already, so as long as pending entries don't contain conf change
// it's safe to start campaign.
let low = match self.raft_log.unstable.maybe_first_index() {
    Some(idx) => idx,
    None => self.raft_log.applied + 1,
};
let high = self.raft_log.committed + 1;
let ctx = GetEntriesContext(GetEntriesFor::TransferLeader);
if self.has_unapplied_conf_changes(low, high, ctx) {
```

```rust
if let Err(err) = self.raft_log.scan(lo, hi, page_size, context, |ents| { /* ... */ }) {
    fatal!(
        self.logger,
        "error scanning unapplied entries [{}, {}): {:?}",
        lo,
        hi,
        err
    );
}
```

The comment covers a snapshot that is still pending. Once the snapshot is persisted, `stable_snap` clears it
from `unstable`, `maybe_first_index` returns `None`, and the scan starts at `applied + 1`. That index is below
the store's first index until `advance_apply` moves `applied` past the snapshot.

**Reproduction.** Node 1 of the voters {1, 2} receives a snapshot at index 5 from the leader 2. The host
persists the Ready (snapshot and hard state) and calls `advance_append`, intending to apply the snapshot later.
`applied` is 0 and `committed` is 5. The leader then goes quiet, and the election timer fires before
`advance_apply`:

```
thread 'election_timeout_after_persisted_unapplied_snapshot_aborts' (2841066) panicked at src/raft.rs:1606:13:
error scanning unapplied entries [1, 6): Store(Compacted), raft_id: 1
```

The second test calls `campaign()` at the same point and panics with the same message.

To run it, save the module as `tests/unapplied_snapshot_campaign.rs` and run
`cargo test --test unapplied_snapshot_campaign -- --nocapture`.

<details><summary>Test module</summary>

```rust
//! A follower that persisted a snapshot through `advance_append` (the split-apply API) but has
//! not applied it yet aborts when its election timer fires or when it is asked to campaign.
//! `hup` scans the log for unapplied configuration entries from `applied + 1`, which the
//! persisted snapshot has compacted away, and the scan treats the store's `Compacted` answer
//! as fatal.
use raft::eraftpb::{ConfState, Message, MessageType, Snapshot};
use raft::storage::MemStorage;
use raft::{Config, RawNode};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<String>() { return s.clone(); }
    if let Some(s) = e.downcast_ref::<&str>() { return s.to_string(); }
    "<non-string panic payload>".to_string()
}

/// Node 1 of {1, 2} receives a snapshot at index 5 from the leader 2; the host persists the
/// Ready (snapshot, hard state) and reports it with `advance_append`, but applies later.
fn follower_with_persisted_unapplied_snapshot() -> RawNode<MemStorage> {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();

    let mut snap = Snapshot::default();
    snap.mut_metadata().index = 5;
    snap.mut_metadata().term = 1;
    snap.mut_metadata().mut_conf_state().voters = vec![1, 2];
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgSnapshot);
    m.from = 2;
    m.to = 1;
    m.term = 1;
    m.set_snapshot(snap);
    node.step(m).unwrap();

    let rd = node.ready();
    assert!(!rd.snapshot().is_empty(), "the Ready carries the snapshot");
    node.mut_store().wl().apply_snapshot(rd.snapshot().clone()).unwrap();
    if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let _light = node.advance_append(rd);
    assert_eq!(node.raft.raft_log.applied, 0, "not applied yet");
    assert_eq!(node.raft.raft_log.committed, 5);
    node
}

#[test]
fn election_timeout_after_persisted_unapplied_snapshot_aborts() {
    let mut node = follower_with_persisted_unapplied_snapshot();
    // the leader goes quiet and the election timer fires before `advance_apply`
    let r = catch_unwind(AssertUnwindSafe(|| {
        for _ in 0..100 {
            node.tick();
        }
    }));
    let msg = panic_text(r.expect_err("the election timeout after a persisted, unapplied snapshot did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("error scanning unapplied entries"), "unexpected panic text: {msg}");
}

#[test]
fn campaign_after_persisted_unapplied_snapshot_aborts() {
    let mut node = follower_with_persisted_unapplied_snapshot();
    // the scan starts at applied + 1 = 1, below the store's first index 6
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.campaign(); }));
    let msg = panic_text(r.expect_err("campaign() after a persisted, unapplied snapshot did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("error scanning unapplied entries"), "unexpected panic text: {msg}");
}
```

</details>

**Impact.** The process panics. The combined `advance` has no such window. The split API exists so that a
host can apply entries and snapshots off the raft thread, and applying a snapshot takes time. A host that does
so, and keeps ticking meanwhile, can reach this path through an ordinary election timeout. TiKV avoids it by
not ticking the election timer while a snapshot is pending or being applied
(`components/raftstore/src/store/fsm/peer.rs`, `on_raft_base_tick`: "When having pending snapshot, if
election timeout is met, it can't pass the pending conf change check because first index has been updated to
a value that is larger than last index."). Other hosts would have to know to do the same.

**Fix.** Start the scan at `max(applied + 1, first_index)`. A snapshot's configuration is already in effect
when the snapshot is restored, which is what the existing comment relies on for a pending snapshot. The
alternative is to decline the campaign in `hup` while `applied + 1` is below the first index, as for a pending
configuration change.

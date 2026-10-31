# engine: `LogIdList::purge` panics in debug builds when a snapshot replaces a newer term's uncommitted entries

When a follower installs a snapshot that reaches past its last log index, `LogIdList::purge` clears the log. Before
it does, it asserts that the snapshot's log id is greater than the last log id. Log ids compare by leader first. A
snapshot from an older term can reach past an uncommitted entry of a newer term, and then the snapshot's log id is
the smaller of the two. Debug builds panic on this assertion. Release builds clear the log, which is the correct
outcome.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying openraft's
`Engine` against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). The verifier
could not prove this assertion. We had recorded the fact it needs as a property of the protocol. When we checked
that property against Raft, it did not hold. The test below reproduces the failure on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verification.

**Where.** `openraft/src/engine/log_id_list.rs`, `LogIdList::purge`, reached from
`FollowingHandler::install_full_snapshot`. The code is from `main` b49795b7 and is the same in v0.10.0-alpha.37.

```rust
// When installing snapshot it may need to purge across the `last_log_id`.
if upto_index >= self.last().next_index() {
    debug_assert!(Some(upto) > self.last());
    self.purged = Some(upto.clone());
    self.key_log_ids.clear();
    return;
}
```

`install_full_snapshot` checks only that the snapshot is above the local committed log id, at a greater index. When
the local log has no entry at the snapshot's index, nothing is truncated, and the purge takes this branch.

**Reproduction.** The follower state below is an ordinary one in Raft, the situation of Figure 8 in the Raft paper:
- The follower has committed through `(4,1,9)`. It also holds `(5,1,10)` from a leader at term 5 that was deposed
  before the entry reached a quorum.
- A leader at term 6 holds term 4's entries through index 100 and commits them with an entry of its own.
- A later leader has purged its log through `(4,1,100)`. Its probe finds no match on the follower, so it sends that
  snapshot.

The unit test below builds this follower state and installs the snapshot. In a debug build it panics:

```text
panicked at openraft/src/engine/log_id_list.rs:283:13:
assertion failed: Some(upto) > self.last()
```

In a release build the test passes: the snapshot replaces the whole log, `(5,1,10)` included. The test builds the
follower state directly; we have not run the whole scenario in a cluster.

To run it:
1. Add the test to `openraft/src/engine/handler/following_handler/install_snapshot_test.rs`. It uses that file's
   imports.
2. Run `cargo test -p openraft --lib test_install_snapshot_beyond_higher_term_uncommitted_tail`.

<details><summary>Unit test</summary>

```rust
#[test]
fn test_install_snapshot_beyond_higher_term_uncommitted_tail() -> anyhow::Result<()> {
    // The follower committed through (4,1,9), then appended (5,1,10) from a leader at term 5 that was
    // deposed before the entry reached a quorum. The cluster went on to commit term 4's entries
    // through index 100 (a leader at term 6 that held them committed its own entry after them). A
    // leader at term 7 that has purged its log sends a snapshot at (4,1,100): above the follower's
    // commit, beyond its last index, below its last log id in log-id order.
    let mut eng = {
        let mut eng = Engine::<UTConfig>::testing_default(0);
        eng.state.enable_validation(false); // Disable validation for incomplete state

        eng.state.vote.update(
            UTConfig::<()>::now(),
            Duration::from_millis(500),
            Vote::new_committed(7, 1),
        );
        eng.state.apply_progress_mut().accept(log_id(4, 1, 9));
        eng.state.log_ids = LogIdList::new(None, vec![
            //
            log_id(2, 1, 4),
            log_id(4, 1, 9),
            log_id(5, 1, 10),
        ]);

        eng.state.snapshot_meta = SnapshotMetaOf::<UTConfig> {
            last_log_id: Some(log_id(2, 1, 2)),
            last_membership: StoredMembershipOf::<UTConfig>::new(Some(log_id(1, 1, 1)), m12()),
        };

        eng.state.server_state = eng.calc_server_state();

        eng
    };

    let cond = eng.following_handler().install_full_snapshot(SnapshotOf::<UTConfig, ()> {
        meta: SnapshotMetaOf::<UTConfig> {
            last_log_id: Some(log_id(4, 1, 100)),
            last_membership: StoredMembershipOf::<UTConfig>::new(Some(log_id(1, 1, 1)), m12()),
        },
        snapshot: (),
    });

    // The snapshot replaces the whole log, the uncommitted (5,1,10) included: the snapshot's log
    // id is smaller than the last log id, but it lies past the last index.
    assert_eq!(
        Some(Condition::Snapshot::<UTConfig> {
            log_id: log_id(4, 1, 100)
        }),
        cond
    );
    assert!(eng.state.log_ids.key_log_ids().is_empty());
    assert_eq!(Some(&log_id(4, 1, 100)), eng.state.log_ids.purged());
    assert_eq!(Some(&log_id(4, 1, 100)), eng.state.local_committed());

    Ok(())
}
```

</details>

**Impact.** In a debug build the follower's `RaftCore` panics when it installs such a snapshot, and the node stops.
Release builds are not affected. To get there:
- A follower holds an uncommitted entry of a term that lost.
- Later, a leader sends it a snapshot rather than entries. With the default `max_in_snapshot_log_to_keep` of 1000,
  that takes more than 1000 committed entries after the stale one.

**Fix.** Remove the assertion. The branch runs only when the snapshot's index is past the last index, which is the
order the purge needs. The log-id order does not hold in general, because a snapshot from an older leader can
replace a newer leader's uncommitted entries. The patch removes the assertion, says why in a comment, and adds the
test above as a regression test.

**Formally verified fix.** We made the same change in our Verus port. Verus now proves the purge on this path
without the assumption that the assertion needed: the purge no longer carries a precondition, and the trusted fact
we had recorded for it is gone. The rest of the snapshot-install proof is unchanged. With the assertion restored,
the verifier rejects `LogIdList::purge`. The corresponding upstream patch passes `make verify`, which runs
openraft's 677 library tests, the new one among them, and the new test also passes in a release build.

<details><summary>Patch against main b49795b7</summary>

```diff
--- a/openraft/src/engine/log_id_list.rs
+++ b/openraft/src/engine/log_id_list.rs
@@ -279,8 +279,10 @@
         let upto_index = upto.index();
 
         // When installing snapshot it may need to purge across the `last_log_id`.
+        //
+        // `upto` may be smaller than the last log id: a snapshot from an older leader can reach past
+        // the uncommitted entries of a newer leader, which it replaces.
         if upto_index >= self.last().next_index() {
-            debug_assert!(Some(upto) > self.last());
             self.purged = Some(upto.clone());
             self.key_log_ids.clear();
             return;
--- a/openraft/src/engine/handler/following_handler/install_snapshot_test.rs
+++ b/openraft/src/engine/handler/following_handler/install_snapshot_test.rs
@@ -526,3 +526,60 @@
         snapshot: (),
     });
 }
+
+#[test]
+fn test_install_snapshot_beyond_higher_term_uncommitted_tail() -> anyhow::Result<()> {
+    // The follower committed through (4,1,9), then appended (5,1,10) from a leader at term 5 that was
+    // deposed before the entry reached a quorum. The cluster went on to commit term 4's entries
+    // through index 100 (a leader at term 6 that held them committed its own entry after them). A
+    // leader at term 7 that has purged its log sends a snapshot at (4,1,100): above the follower's
+    // commit, beyond its last index, below its last log id in log-id order.
+    let mut eng = {
+        let mut eng = Engine::<UTConfig>::testing_default(0);
+        eng.state.enable_validation(false); // Disable validation for incomplete state
+
+        eng.state.vote.update(
+            UTConfig::<()>::now(),
+            Duration::from_millis(500),
+            Vote::new_committed(7, 1),
+        );
+        eng.state.apply_progress_mut().accept(log_id(4, 1, 9));
+        eng.state.log_ids = LogIdList::new(None, vec![
+            //
+            log_id(2, 1, 4),
+            log_id(4, 1, 9),
+            log_id(5, 1, 10),
+        ]);
+
+        eng.state.snapshot_meta = SnapshotMetaOf::<UTConfig> {
+            last_log_id: Some(log_id(2, 1, 2)),
+            last_membership: StoredMembershipOf::<UTConfig>::new(Some(log_id(1, 1, 1)), m12()),
+        };
+
+        eng.state.server_state = eng.calc_server_state();
+
+        eng
+    };
+
+    let cond = eng.following_handler().install_full_snapshot(SnapshotOf::<UTConfig, ()> {
+        meta: SnapshotMetaOf::<UTConfig> {
+            last_log_id: Some(log_id(4, 1, 100)),
+            last_membership: StoredMembershipOf::<UTConfig>::new(Some(log_id(1, 1, 1)), m12()),
+        },
+        snapshot: (),
+    });
+
+    // The snapshot replaces the whole log, the uncommitted (5,1,10) included: the snapshot's log
+    // id is smaller than the last log id, but it lies past the last index.
+    assert_eq!(
+        Some(Condition::Snapshot::<UTConfig> {
+            log_id: log_id(4, 1, 100)
+        }),
+        cond
+    );
+    assert!(eng.state.log_ids.key_log_ids().is_empty());
+    assert_eq!(Some(&log_id(4, 1, 100)), eng.state.log_ids.purged());
+    assert_eq!(Some(&log_id(4, 1, 100)), eng.state.local_committed());
+
+    Ok(())
+}
```

</details>

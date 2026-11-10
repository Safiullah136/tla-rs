# Interleaved action effects across the case studies (survey, 2026-11-08)

The paper's running example and central challenge is interleaved action effects (`Reflex/Section/introduction-new.tex`,
§1; `verification-framework-grouping.tex`). In the spec each action is atomic: its guard holds and all its effects
happen in one step. An implementation interleaves action effects when it spreads one action A's effects over several
steps (calls, callbacks, I/O completions, tasks, threads) and, between A's first and last effect, performs or observes
effects of another action B. The example is a Raft follower: it updates its in-memory log, defers persistence to a
batched flush, and acknowledges the leader after the flush, while other code reads the updated log.

The paper names one case with this pattern, OpenRaft (`case-studies.tex`, the consensus paragraph). This survey asks
which of the cases, the ten of the OSDI set and Mako, have it in their code, and how each proof handles it. It is
read-only work on `origin/main` `044f7734`, `origin/quinn` `d94c201e`, kube `d956e12a` and qdrant `0dc965af`. Line
numbers refer to those trees. Rows marked *(inferred)* come from reading code, not from a proof or a run.

**Update 2026-11-10 (Qdrant, after its QD5d, branch `qdrant` `580bdaec`).** The Qdrant row was inferred before the
port. The suspected F1 turned out to be a commuting interleaving. The partial snapshot recovery writes only state the
model does not keep, so the retry's re-plan does not depend on it at the spec level. Reading the code also found the
same interleaving on the steady path. It is now proved with grouping (§3).

## 1. Forms

| Form | What happens | Library support |
|---|---|---|
| **F1** split, and the later effects depend on the interleaved actions | A's remaining effects depend on state that B changed in between, so A cannot be certified at its first step | `ghost_log_tickets.rs` (re-validating insertion `close_ok`, `lemma_path_ok_insert`) |
| **F1′** split, and the interleaved actions read A's pending effects | B reads A's not-yet-final writes, or B would break A's guard if A were certified at its close. A's own effects are fixed at its first step | tickets (certify at the opening position), or early certification (F3) |
| **F2** deferred effect, logged later | an effect happens before other segments and is logged after them; the reordering is justified by commutation | `ghost_log_defer.rs` |
| **F3** early certification with owed effects | the state change is atomic in one call; outputs or durability come later; the action is logged at the first step | `ghost_log_outputs.rs`, `ghost_log_bind.rs`, `ghost_log_wire.rs`, certificates (`ghost_log_certs.rs`) |
| **F4** cross-thread interleaving under locks | different workers' effects interleave in time; ownership keeps each action's keys stable | latch or lock tokens in the coupling, `ghost_log_compose.rs` |
| **F5** batching | one call performs several actions, with nothing in between | consecutive closed segments |
| **S** absorbed by the spec | the spec models the separate effects as separate actions, so nothing interleaves at the spec level | none |

## 2. Summary

| Case | Code has the running example's shape | How the proof handles it | Forms present | Uses grouping |
|---|---|---|---|---|
| openraft | yes: the follower append, accepted in memory and replied to after the flush | tickets (O10-13); early certification (O10-9/10) also verified, on the removed branch `openraft-reflex` | F1′, F3, F5, S | **yes** |
| raft-rs | yes: unstable append, persistence through `Ready`, the ack after the flush | early certification: the ack is built and recorded in the call that closes the action; durability by certificates | F3, F5, S | no |
| TiKV txn | across threads: snapshot under latches, then an atomic write | F4, certified at the write; histories always fully closed | F4, F5, S | no |
| libp2p-kad | lazy routing-table maintenance, logged by the next table-touching entry point | F2: the defer theorem is proved but not wired into `inv` | F2, F3, F5, S | no (the defer rule is proved, unused) |
| Timely | receive and tracker update split, other receives in between | absorbed by the view (additive updates) | F5, S, F3 | no |
| smoltcp | delayed ACK, Nagle, retransmission | spec-permissive: every emission is its own `Emit` | F5, S | no |
| quinn-proto | buffered writes, deferred credit, retransmission | spec-permissive: one action per frame | F5, S | no |
| delta-rs | none: a writer's one effect is a put | spec has separate Prepare, Commit, Respond | S | no |
| Mako (not in the paper's set) | persistence removed from the core | batching only | F5 | no |
| Qdrant CSM (ported) | yes: one committed operation is several storage writes, each its own critical section, and a partial snapshot recovery (an API thread, outside consensus) can land between two of them, on the steady path and while consensus is stopped after a failed write | grouping (QD5d): the recovery is an environment segment moved ahead of the open segment; the swap is trivial, since it writes only what the model does not keep; the reply before the applied index is persisted stays F3 (restart not composed) | F4-like (an environment writer), F3, F5 | **yes** |
| kube-runtime (not ported) | relist: pages buffered, then swapped into the store | *(inferred)* F2 | F2, F3, F5 | possibly |

**Findings.**
1. **No proof in the gate has an F1 site.** No case has an action whose remaining effects depend on what an
   interleaved action changed. Qdrant's failure path was the one suspected F1. Once ported (QD5d), it is a commuting
   interleaving: the interleaved writer writes nothing the model keeps.
2. **The running example's shape appears in the code of three cases**: openraft, raft-rs and Qdrant. The first two
   handle it differently. openraft fixes the reply at the accept but other actions read the pending writes (F1′).
   It uses tickets, though early certification also verified. raft-rs builds the ack before the flush, so
   early certification suffices.
3. **Two proofs use grouping**: openraft (tickets, interleaved actions read the pending writes) and Qdrant (QD5d,
   an environment segment moved out of an open segment, a trivial swap). Every other proof has fully closed histories
   at every call boundary.
4. **Two more mechanisms exist but carry little weight**: kad's defer theorem (proved, not wired into `inv`) and
   TiKV's latch-based cross-thread composition (F4, which the paper already describes).
5. **Several cases avoid the challenge by an abstract spec** (smoltcp, quinn, Timely, delta-rs). This fits the
   paper's stance (keep the spec abstract) but is not an instance of the challenge.

## 3. Per case

### openraft
- **Follower AppendEntries** (F1′ + F5). `follow.rs:1405` (`ghost_accept_comps`) opens one ticket per entry at the
  accept. Openers and writes are recorded then, and the reply Sends are owed. Before the flush:
  - the carrier's `update_committed` reads `accepted` (LLearnCommit);
  - a pipelined second AppendEntries checks `prev` against the unflushed log;
  - a higher-term RequestVote steps down and holds its reject on the vote io.

  At `LocalIO`, `ghost_settle` (`core/protocol.rs:925`) releases the Sends. It then closes, in opening order, every
  ticket the io covers (`gstate.rs:472`, `tickets.rs:1003`; the swap at `:1079`; `lemma_settle_all` `gstate.rs:553`;
  `theorem_respond_release` `view.rs:1358`).
- **Why the closing order fails** (`docs/ghost-log/openraft/roadmap.md:130-136`). Certifying the step-down first
  would put `current_term` past the append's term, so the append's guard fails at its close. The later actions
  read the append's writes, so they cannot precede it.
- **Early certification works for safety** (O10-9/10, `roadmap.md:161-162`). Its cost: the reply is recorded before
  it is sent, and a crash before the flush needs per-step certificates. Tickets record the Send where the host sends
  it and make the certified log the durable prefix (`coupling.md:780-819`).
- **The re-validating insertion is not used.** Tickets close only in opening order, as an append
  (`ghost_log_tickets_bridge.rs:1837`, `swap_ok` at `:1409`).
- **Other sites:**
  - F3: votes, campaigns, replication streams and heartbeats, snapshot install;
  - S: step-down, progress updates, reads;
  - F5: leader client batches.
- **Left out:**
  - crash windows behind the restart row "every message sent is certified" (`restart.rs:209`);
  - K13c, applying unflushed entries;
  - the snapshot reply binding;
  - `send_satisfied_responds` (not ported).

### raft-rs
- **Follower AppendEntries** (F3). The unstable append is at `raft.rs:6134`, the ack is built and queued at `:6247`,
  and the segment closes at `:6297`, all in one call. The ack leaves as a persisted message after the host persists
  (`raw_node.rs:306,1557`). The Send is recorded at the enqueue and checked by `wire_ok` (`coupling.rs:706`).
  `ready()` puts the Sends in the Ready's certificate (`raw_node.rs:1449-1456`). Restart splices the durable
  certificate (`docs/ghost-log/raftrs/composition.md` §6-7).
- **Vote, snapshot and LightReady** (F3). These follow the same scheme: votes `raft.rs:3721-3772`, snapshot `:6364`,
  LightReady `raw_node.rs:1811`.
- **Async persistence** (`advance_append_async` `raw_node.rs:1885`, `on_persist_ready` `:1709`). Durability only: the
  term-change race touches `persisted`, which is not spec state, and raft-rs guards it itself
  (`raft_log.rs:1414-1436`).
- **Absorbed by the spec** (S): leader self-ack, commit and apply, ReadIndex phases.
- **Batching** (F5): multi-entry append (`lemma_append_decomposition`).
- **Outside the gate:**
  - **leader early send** (B45, 3a): entries go out before they are durable. This would need an F2-style
    commutation of a pending durable append (`docs/ghost-log/theory/log-abstraction.md:598-601`);
  - async entry fetch (`on_entries_fetched`, `requires outside_gate()`);
  - `try_batching` (B30).

### TiKV transactions
- **A command** (F4). Its snapshot is read under latches, its write batch goes through Raft, then the reply. Nothing
  is logged at the snapshot: the action is certified at the write, with the certificate computed at the snapshot and
  carried by latch tokens (`surface/store.rs:228,235`, `lemma_slice_frame` `views.rs:50`). Segments are appended in
  `CHost::effect_c` (`scheduler.rs:5160-5201`). "TiKV's histories are always fully closed"
  (`docs/ghost-log/tikv/coupling.md:1429`).
- **Async-commit prewrite** (F4 with a fence): `min_commit_ts` against unlatched reads, through the trusted `fenced`
  contract.
- **Batching** (F5): 1PC.
- **Lock waiting** (F1-shaped, degenerate): the first run writes nothing, and the resumed command is certified at its
  own write (`surface/resumed.rs`). Finding T-3 shows the dependence on the intervening commit is real; the proof
  catches it as a guard failure at the effect.
- **Absorbed by the spec** (S): pipelined pessimistic locks (the port replies after the write), in-memory locks.

### libp2p-kad
- **Routing-table maintenance** (F2). It runs inside the application's iterator (`kbucket.rs` `iter`/`bucket`) after
  the call returned. Table-free segments are logged meanwhile. The next table-touching entry point logs it through
  `catch_up` (`behaviour.rs:3200`).
- **The certificate is the logged order**, proved directly. `theorem_deferred_maintenance` (`Kademlia/defer.rs:166`;
  `lemma_maint_commutes` `:119`) shows the real order is certified too, but it is not wired into `inv`
  (`docs/ghost-log/libp2p/coupling.md:673-676`).
- **The side condition is a port discipline**, not a theorem: only table-free segments come in between.
- **Other sites:**
  - S: queries across polls, the jobs (the guards found KAD-02 and KAD-04);
  - F3: queued events and requests (`ghost_log_bind`);
  - F5: Expire + ServeGet.

### Timely
- **Receives** (F5, absorbed by the view). Received batches reach the tracker later, in `propagate_all`
  (`subgraph.rs:1121`). All k receive segments are logged at the receive, and `lview` counts the pending buffers as
  applied (`:511-519`): the updates are additive.
- **Absorbed by the spec** (S): PerformOp, `temp`, SendUpd.
- **Told marks** (F3): logged after the Close.
- **A cross-worker capability race** (F2-like) stays a premise (`run.rs:11-15`).

### smoltcp
Every segment closes in the call that opens it (`docs/ghost-log/smoltcp/coupling.md:34`). `Emit` is "any segment the
state allows"; one action absorbs Nagle, delayed ACK, congestion control, retransmission, probing and keep-alive
(`roadmap.md:190`).
- **Batching** (F5): `process` takes a segment with SYN, ACK, window, text and FIN.

### quinn-proto
- **Every segment is consecutive and the log is fully closed** at call boundaries (`src/protocol/Quic/ghost_log.rs:133,
  154-156`). The spec has one action per received frame, emitted frame and application call (`endpoint.rs:467-492`).
  ACKs, packets, loss and 0-RTT stay in the host `Connection`.
- **The nearest F1 was D8 case 2** (`docs/ghost-log/quinn/coupling.md` §8.7). Credit computed under the old window,
  the window shrunk, MAX_DATA announced. It was made S by widening the MAX_DATA guard to `window_hi`.
- **0-RTT rejection is a rollback**, not an interleaving. It is outside the scope.

### delta-rs
A writer's only effect is one conditional put; its reads have no effects (`docs/ghost-log/delta-rs/coupling.md` §4).
- **Absorbed by the spec** (S). The spec has separate Prepare, Commit and Respond actions, so other writers' commits
  between a writer's read and its put are spec-level interleavings.
- **No site needs grouping.** The optimizations change only how the guard is computed (optimistic put, the snapshot
  advanced on retry, statistics pruning). Their coupling shows the code's check implies the spec's guard.

### Mako (not in the paper's set)
- **Batching** (F5): multi-entry appends, heartbeat rounds. Persistence was removed from the core (B6).
- **B17 is an F4-like bug**: a leadership check before taking the lock. It is excluded by a premise.

### Qdrant CSM with its raft-rs host (ported; proved on branch `qdrant`, `docs/ghost-log/qdrant/host.md` §4)
- **Steady path** (F3). A committed entry is planned into storage actions
  (`lib/storage/src/content_manager/consensus_manager/state_machine.rs:14-29`). Then come the cached state, the reply
  (`consensus_manager.rs:616`), and the persisted applied index (`:480`). The reply before the persisted index is
  not composed (restart is out of QD5c's scope).
- **The interleaving** (grouped, QD5d). Each storage action is its own `apply_action`, a short critical section; no
  lock spans the plan. A partial snapshot recovery runs on an API thread outside consensus and can land between two
  actions: on the steady path (`finish_state_machine`'s comment: "Partial snapshot recovery may have changed
  collection state during execution"), and while consensus is stopped after a failed write.
  - What it writes: the shard's data, the payload index schema, the partial-snapshot metadata and, on a failed
    restore, the local disabled mark. Its follow-up `activate_shard` is a consensus proposal, a separate operation.
  - None of these writes is in the model. So the retry's re-plan does not depend on the recovery at the spec level,
    and the suspected F1 is a commuting interleaving.
  - The proof records the recovery as an environment segment (`Env`, contract C4). `group` moves it ahead of the open
    segment, and the paper's three obligations are proved: grouping only reorders (multiset), GroupValid, and
    LogLegal at each close.
- **A failed save** leaves the change in memory while the proposer is told `ServiceError`. This is by design: Qdrant's
  own test `state_machine_service_error_notifies_and_reloads_for_replay` expects the error reply and the replay
  (Qdrant `findings.md` L6). P4 states it: a service error claims nothing.
- The raft host loop (step up to 128 messages, persist, send, apply) is raft-rs's pattern, not new.

### kube-runtime (not ported; *inferred*)
- **Relist after 410** (F2). The `Init` pages are buffered and swapped into the store at `InitDone`
  (`reflector/store.rs:118-130`). It is atomic in a spec, with the buffer as private ghost state.
- **A lead, not checked.** Relist's triggers reach the runner before the swap (`utils/event_decode.rs:32`,
  `controller/mod.rs:580-582`), and the reconcile reads the old store (`mod.rs:281`). An object created during the
  410 gap is then dropped with `ObjectNotFound` (`mod.rs:309-311`) and never triggered again. This needs more than
  500 objects or a streaming list.
- **Separate actions in a level-triggered spec**: per-object holds, deduplication, requeue.

## 4. What this means for the paper

Today the challenge is real in the code of several cases, but only one proof needs the grouping machinery, and even
that one has a verified alternative. Ways to strengthen the claim, from cheapest:
1. **Present the challenge with its resolutions.** The same split shows up in the code of openraft and raft-rs:
   - raft-rs certifies early, because its reply is fixed before the flush and nothing leaves before durability;
   - openraft groups, because interleaved actions read the pending writes and the reply is released at the flush.

   Add TiKV for threads (F4) and kad for deferral (F2). The text must not say the other proofs use grouping.
2. **Wire kad's defer theorem into `inv`**, so the certificate is the real order. This would make kad a second proof
   that uses a reordering rule (F2).
3. **Bring raft-rs's leader early send into the gate** (B45, today 3a). This would be a second Raft proof with a
   deferred durable append, and it would remove a 3a row.
4. **Qdrant** is a second proof that uses grouping (QD5d). Its interleaving comes from threads (an environment
   writer between a plan's critical sections), not from deferral, and the swap is trivial. It shows the machinery
   applied to a concurrent writer outside the protocol.

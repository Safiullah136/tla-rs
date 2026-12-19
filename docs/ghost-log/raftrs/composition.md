# The composition theorem for the raft-rs port (A4)

> Since 2026-10-15 (A14 T6) the construction of §2 is the library's, `src/protocol/ghost_log_compose.rs`,
> stated for any protocol; `src/protocol/Raft/ghost_log_compose.rs` is its Raft instance and keeps every
> name below as a wrapper. The record of the move is in [roadmap.md](roadmap.md) §3 A14.

Date: 2026-09-08. Sites: `src/protocol/Raft/ghost_log_compose.rs` (method layer, independent of the
implementation), `src/ports/raftrs/compose_bridge.rs` (the bridge from the port to the certificates),
`src/protocol/Raft/ghost_log.rs` (routing fields on Entry + the `routed` predicate),
`src/ports/raftrs/coupling.rs` (the `rank` index space).

## 0. Conclusion

After A3, we had proved only that each node's **own** ghost log satisfies `log_inv ∧ fully_closed ∧ wf`,
i.e. the single-node behavior given by `theorem_log_refines`. A4 adds the theorem that takes N
single-node certificates to a **behavior of the distributed model** (`IsValidRaftBehavior` in
`refinement_proof/state_machine.rs`). As a result, the distributed safety proof
(`lemma_invariant_holds_throughout_behavior` ⇒ `RaftSafetyInvariant`: election safety, log matching,
state machine safety) holds for every causal schedule of the raft-rs port. The three theorems:

```
theorem_compose(logs, n, sched):
    certs_ok(logs, n) ∧ sched_ok(logs, n, sched) ∧ causal(logs, n, sched)
    ⟹ IsValidRaftBehavior(behavior_of(logs, n, sched))

theorem_compose_safety(logs, n, sched, k):  same premises ⟹ RaftSafetyInvariant(ds_at(logs, n, sched, k))

Raft::lemma_node_cert(&self):  self.inv() ⟹ node_cert(self.log@, |voters|, rank(voters, id))
```

Full-crate re-verification (at A4): pinned 0.2026.08.02 and rolling 0.2026.09.08 both report 1832
verified / 0 errors, with 0 auto-trigger notes; the differential tests and the transpiler regression
tests are unaffected.

## 1. Three prerequisite changes

### 1.1 Index space: `rank`

The distributed model requires `server_constants[i].my_id == i` and `servers == range(0, N)`, whereas
raft-rs ids are arbitrary nonzero u64 values. The port therefore works with the **rank** at the ghost
level: `rank(voters, id) = |{x ∈ voters : x < id}|`, with `unrank` as its inverse. Every view converts
ids to ranks: `state_view.voted_for`, `votes_view` (V1), `match_view` (V2, keyed by `rank as u64`, with
values read from progress via `unrank`), the from field of `msg_view`, `rv_view.candidate`, and
`candidate_id` / `voter` / `follower` in the action labels. `c_bound` becomes
`my_id == rank(voters, id) ∧ servers == range(0, |voters|)`, and `gate` gains `voters ∋ id`
(`new_gated` checks this in exec code and otherwise returns `ConfigOutsideGate`). New on the proof side:
`lemma_rank_bounds` / `lemma_rank_injective` / `lemma_unrank_rank` / `lemma_rank_le_id`
(rank ≤ id, so the cast to u64 is safe), and `lemma_idx_view_len` / `lemma_idx_view_range` (the ranks
of the voters are exactly `range(0, N)`, used for quorum counting). `match_view` uses
`Set::map_by(rank_key, unrank_key)` (vstd's `map` is a closed, exists-based interface, while `map_by`
gives a membership test without exists).

Under the same configuration every node computes the same ranks; this is part of the "static
configuration" assumption (membership changes are A9).

### 1.2 Routed entries: `Recv(src, m)` / `Send(dst, m)`

The distributed model's network is a `Set<LRaftPacket{src, dst, msg}>`, and the dst of a new packet is
constrained by routing (responses go back to `received_from`, leader pushes go to `target`, broadcasts
may go anywhere). Ghost-log entries therefore carry endpoints (spec messages themselves have no
to/from): `Recv(src, m)` records the sender's rank, and `Send(dst, m)` the destination's rank.
`label_compatible` / `sends_between` ignore the endpoints (pattern `Recv(_, ..)`). New routing
predicates:

- `dst_ok(label, trigger, dst)`: `SendAppendEntries{follower}` ⟹ `dst == follower`;
  Timeout / ClientRequest / AdvanceCommitIndex / BecomeLeader / LoseElection ⟹ any dst;
  message-triggered actions ⟹ `dst == trigger's src`;
- `segment_routed(log, i, j)` / `routed(log)` (every Send in every closed segment satisfies `dst_ok`),
  and `seg_dsts_ok(log, label)` (close's third precondition: the destinations of the open segment's
  Sends agree with the label);
- `lemma_routed_empty` / `lemma_routed_push_non_close` / `lemma_routed_push_close`.

`routed` joins the port's `inv_core`, and `close_seg(_if)` gains the precondition `seg_dsts_ok`. The
ghost operations maintain `seg_sends_to(log, d)` (every Send in the open segment goes to d):
`ghost_send(dst)` establishes it from an empty segment and `ghost_set` preserves it. At close,
`lemma_seg_dsts_ok_no_sends` (a segment with no Sends) or `lemma_seg_dsts_ok_to` (a response segment:
`dst == rank(m.from)`) is used. A RequestVote broadcast is a single `Send(0, rv)` in the log; `dst_ok`
is true for Timeout, and composition expands it into N packets.

Accordingly, `wire_ok` (E1) becomes `wire_recorded(m)`: `∃ k, d: log[k] == Send(d, msg_view(voters, m))
∧ (m is RequestVote ∨ d == rank(voters, m.to))`, i.e. the `to` of a wire message agrees with the dst
recorded in the log.

### 1.3 B20: modeled messages come from configured voters

`step_pre` gains `modeled_msg_type(m) ⟹ progress ∋ m.from` (previously required only for the three
response types), and `valid_incoming` checks the same condition. Rank is meaningless for a non-voter,
and the composition theorem indexes packets by the sender's rank.

## 2. Construction of the composition theorem

| Concept | Definition |
|---|---|
| `cluster_c(n, i)` | `LConstants{servers: range(0,n), quorum: n/2+1, my_id: i}` |
| `node_cert(log, n, i)` | `log_inv(log, cluster_c(n,i)) ∧ fully_closed ∧ wf ∧ routed` |
| Segment k | `boundaries(log)[k] .. boundaries(log)[k+1]`; `seg_label/pre/post/sent/trig` are read off from it; `lemma_boundaries_adjacent` proves that consecutive boundaries satisfy `adjacent_boundaries` |
| `seg_recv` / `seg_target` | Message-triggered label ⟹ `Some(trigger.src)`; `SendAppendEntries{follower}` ⟹ `target = Some(follower)` |
| `seg_pkts(i, n, log, k)` | Timeout segment: every sent message × every dst (`bcast_pkts`); all others: delivered directly as given by `Send(d, m)` (`dir_pkts`) |
| Schedule `sched: Seq<int>` | At step k, node `sched[k]` executes segment `count(sched, sched[k], k)` of its own log; `sched_ok`: at every step the node still has a segment left to execute |
| `ds_at(logs, n, sched, k)` | A fold: `ds_init` (all `init_state`, empty network, empty history) → `ds_step` (update that node's state, merge `seg_pkts` into the network, advance the history variables by the `ghost_step` equations) |
| `causal(logs, n, sched)` | Environment assumption: when a message-triggered segment executes, its `seg_pkt = {src, dst: i, msg}` is already in `ds_at(k).network` |

Proof skeleton: `lemma_seg_facts` (certificate ⇒ the segment's `action_holds` / `label_compatible` /
`dst_ok`) → `lemma_seg_action` (maps each of the 17 labels to a branch of `RaftActionProducesT`; for
message-triggered labels, `label_compatible` pins the parameters to the Recv payload, giving
`RaftMessageAction`) → `lemma_ds_step_next` (one step = `RaftDistributedNext`: the frame, network
monotonicity, new packets satisfying `src == i ∧ dst ∈ range ∧ msg ∈ sent ∧
routed`, and `ghost_step` all hold by construction; the step also preserves the fold invariant `ds_props`: each node's state is
the replay of its own log up to `count`, and all packet endpoints are in range) → induction in
`lemma_ds_at_props` → `theorem_compose`.

## 3. Assumptions (the trust boundary)

1. **The transport delivers only genuine packets** (`causal`): every wire message the host hands to
   `step_checked` is one that appeared earlier in some verified node's `msgs` (E1 guarantees that it is
   a copy of some `Send` in that node's log, with its `to` agreeing with the dst), and it is delivered
   to its `to`. Duplication, reordering and loss are all allowed (the network set is monotone, and
   `causal` only requires "was sent at some point"). This is an environment assumption that cannot be
   proved inside a node: a node cannot see the other nodes.
2. **A shared universe and initial configuration**: every node is built with the same initial voter set
   (`cfg0`, the universe the ranks are taken in, so the ranks agree). Since A9, configuration changes among
   the universe's nodes are inside the theorem (the spec's `LProposeConfChange` / `LApplyConfChange`, joint
   configurations since A9-2). A node outside the initial set is not (`coupling.md` §5.3, B34).
3. **The schedule is a global order of segments**: `sched` is some linearization of all nodes' closes.
   Within a node, segments follow log order; across nodes the order is arbitrary. The causality
   assumption is the only constraint on this order. *Since A18-3 (2026-10-30, §7) assumptions 1 and 3
   are derived from per-packet contracts by the library's run theorem.*
4. The existing trusted base inside each node is unchanged (`coupling.md` §7: storage trait, FFI;
   `Raft::new` until A11-2 verified its body).

## 4. Not done / follow-up

- ~~Host instantiation~~: done in A6 (2026-09-23, `port-audit.md` §11): one process per node, TCP
  transport; `sched` is the actual order of the processes' event loops, and `causal` is guaranteed by
  "deliver only frames emitted by a peer's `Ready`".
- For a Timeout segment, the network in `ds_at` gains N packets, one more than the N−1 that raft-rs
  actually sends (the extra one is a packet to self); the model allows extra packets (the network is a superset), so
  safety is unaffected.

## 5. Snapshots: a ghost argument of the receive, not a prophecy variable (A10, 2026-09-28)

A snapshot on the wire carries a state-machine image, while the spec's `Snapshot` message carries the log
prefix it stands for (`spec/raft-spec.md` §9). The receiver cannot compute that prefix. The roadmap first
planned a prophecy variable: a ghost parameter `cp` of every node proof, the run's final committed log,
instantiated at composition. The design settled on 2026-09-28 needs no such parameter and no change to the
theorem: the receiving `step` takes the prefix as a ghost argument, constrained by the wire message (its
length is the snapshot index, its last term the snapshot term, its configuration fold the `ConfState`),
and records `Recv(src, Snapshot { .., prefix })` with that value. The certificate holds for every such
argument; at composition the argument is the sender's `Send` payload, and assumption 1 of §3 (`causal`:
a received packet, with its full view, was sent) is exactly the consistency needed. The executable
behavior does not depend on the choice: raft-rs never reads entries below a snapshot. So the trust
boundary is unchanged; what is new is only that a ghost argument of a step may be fixed by the
composition rather than by the host, like the ghost preconditions the host already promises.

## 6. Crash and restart: incarnations spliced through certificates (A11, 2026-09-28)

A crash loses the in-memory node, its ghost log included. What survives is the storage, and the port keeps,
inside `Raft::inv`, the certificates that describe it: `durable`, the ghost log as of the last Ready the host
reported persisted, and `pending`, the ghost logs as of the Readies handed out since, each a prefix of the
next and of the live log (`certs.rs`). Every message a Ready hands out has its `Send`s recorded in that
Ready's certificate (`ready()` ensures it), and the host sends a Ready's messages only after persisting it
(B45). So at any crash, every message this node ever emitted has its `Send` in a certificate the host had
persisted, and that certificate is a prefix of the certificate of the last persisted Ready, call it `prev`.

The next incarnation is built by `new_from_store` from the store and `prev` (a ghost argument, as the
snapshot prefix is: fixed by the composition, not by the host), and its ghost log is `prev` followed by one
step-aside segment (raft-rs's restart keeps the term, the vote, the log, the commit index and the applied
configuration, and forgets the role, the votes, the progress and the reads: `LStepAside`). From then on the
node extends that log as before.

The theorem does not change. A node's certificate for a run with crashes is the spliced log: the last
incarnation's ghost log, which contains `prev`, which contains the previous incarnation's last persisted
certificate, and so on down to the first incarnation. It is a closed, refining, well-formed, routed log
because every piece was, and every `Send` of an emitted message lies in it (the truncated tails held no
emitted `Send`), so assumption 1 of §3 (`causal`) holds for the spliced logs exactly as it did without
crashes. What the composition adds to the trust boundary is the two host contracts a restart needs: the
store holds what the certificate's replayed state says (B46, the hard state and the entries checked in
exec against each other), and the stored configuration and applied index agree with it (B47).

## 7. The run theorem (A18-3, 2026-10-30)

Assumptions 1 and 3 of §3 were stated over a whole schedule. `theorem_run_safety`
(`src/protocol/Raft/ghost_log_compose.rs`) replaces them by the library's run theorem
(`src/protocol/ghost_log_run.rs`): certified logs of a run in which every server runs one segment at a
time (C1) and every packet a segment consumed was emitted to its server by a segment that began earlier
(C2) have a schedule that runs every closed segment once, with `sched_ok` and `causal`, and
`RaftSafetyInvariant` holds after every step of it. A segment's stamp is the real time at which the call
that opened it began. `theorem_run_read_output` (`src/ports/raftrs/compose_bridge.rs`) is the read-output
theorem for every run.

raft-rs meets C2 at every point of a run, crashes included: a message leaves only after `ready()` has
handed it out with its `Send` in a closed certificate, and the host persists the Ready before it sends
(B23, B45; §6). A crash truncates the log to the persisted certificate, which still holds every `Send`
whose message left. The incarnations of §6 are one node's spliced log, so C1 holds across a restart.

## 8. Crashes and leader early sends (B45, 2026-11-10)

Section 6 splices incarnations through certificates: with every message sent after its Ready was persisted
(B45), nothing a crash loses ever left the node, so a restarted node's log simply continues its persisted
certificate. raft-rs's leader sends its `Ready.messages` before persisting them; then entries the crash loses may
already be in other nodes' hands, and the run must contain the lost steps and a real restart that cuts the log back.
`b45.md` has the design; the theorem:

- **The model.** Raft⁺ (`subsumption/plus.rs`): raft-rs's distributed model with a durable length per server, a
  flush step, and a restart step `LRestartRS` (the log cut to the durable length, the saved commit and applied
  configuration). Its guards: a campaign needs a durable log, and a leader counts itself in a commit quorum only up to
  its durable length. Every clean Raft⁺ run lifts to RaftOR (`theorem_subsumption_plus_safety`).
- **A node's history** (`ports/raftrs/crash_fold.rs`): its incarnations' certified logs and, per crash, a cut: the
  persisted certificate `P`, or the last Ready whose early messages left (the port's `ready()` guarantees that every
  Ready from the durable one on carries that Ready's term and vote, fix F10, and that the node is a leader there).
  Its events: each incarnation's segments before the cut, then the restart.
- **The fold** (`ports/raftrs/crash_induct.rs`): a segment is a clean Raft⁺ `Act` step (`lemma_act`: the durable
  rule flushes the whole log at a campaign and a commit's witnessed count past the commit index, the count the port
  records in the log, `certs::commits_ok`); a crash is a `Restart` step (`lemma_restart`). Three of the restart's
  conditions are facts of an earlier state of the same run (K13 and the restored configuration at `P`, the term bound
  at a covered mark's state), so the induction carries RaftOR's invariant at every state a node has passed.
- **The theorem** (`theorem_crash_run`): crashing nodes with valid histories, in a run that meets C1 and C2 on their
  events (A18's stamps), have a schedule that runs every event once in stamp order; the run is a clean Raft⁺ run, and
  RaftOR's safety invariant holds at the lift of every state of it.

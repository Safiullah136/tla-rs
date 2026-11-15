# The framework as it stands, and the revisions §4 needs

Date: 2026-11-13. Scope: the paper's §4 (`Reflex/Section/verification-framework-grouping.tex`, last
change 2026-11-08), read against the library and the ten case proofs. §4.4 (concurrency) is left out
on purpose. Companion edits to §2 and §3 are listed at the end.

Two kinds of statement appear below and are kept apart:

- **Model**: how the paper should describe the framework. Parts of it are a presentation choice.
- **Code**: what the library and the cases do today, with the file that shows it.

## 1. The framework in one paragraph

The implementation records its effects in an append-only ghost log as it produces them. Each spec
action that the code performs has a *ticket*. The proof writes down the
action's *permission*: the action's name, the state changes it makes and the messages it sends. Every
effect recorded for the ticket must be one the permission lists, at all times. Until the ticket is
certified the permission may be extended, so it always lists at least the effects recorded so far;
when the ticket is certified it is complete and fixed. The ticket is
*certified* when the proof shows that the permission is one legal step of the spec from the state the
already certified actions leave. Certification happens when the action closes, or earlier, before
the first of its messages leaves the node. The ticket *closes* when everything in the permission has
happened. At every step boundary the certified actions, in the order they were certified, form a
legal spec execution, and the log agrees with the implementation's state and communication.

## 2. Terms

| Term | Meaning |
|---|---|
| Effect | A spec-relevant event: `Set` (state change), `Send`, `Recv` |
| Ticket | Identifies one execution of one spec action; effects are recorded under a ticket |
| Permission | The ticket's declared content: action name, state changes, messages (actual and abstract) |
| Segment | The effects recorded under one ticket |
| Certified | The permission has been proved to be a legal spec step at its place |
| Closed | Every effect in the permission has been recorded |
| Certified sequence | The certified segments in certification order; this is what refines the spec |

A segment is in one of three states: open and not certified, certified and still open, closed. A
closed segment is always certified.

## 3. Life of a ticket

| Moment | What happens | Who guarantees it |
|---|---|---|
| Create | The permission is started with what is known: at least the ticket's first effect, at most the whole action | The developer writes it |
| Extend the permission | Items are added; none is removed. Allowed only before certification | Precondition of `extend` (library) |
| Record an effect | The event must be listed in the ticket's permission, before and after certification | Precondition of `record` (library) |
| Certify | The permission is completed and fixed: it lists every effect recorded so far and every effect still to come. `GroupValid` and `LogLegal` are shown to hold with this segment added to the certified sequence | The certification lemma, one per action |
| Close | Every item of the permission has been recorded | Precondition of `Close` (library) |
| Every step | `StateMatch`, `IOMatch`, `GroupValid`, `LogLegal` | The step contract |

Certifying earlier than required is always allowed. OpenRaft certifies at creation.

## 4. Rules

**R1. When to certify.** At the latest when the segment closes. Earlier if one of its messages
leaves the node before that: the certification then precedes the send. In the paper's running
example the acknowledgement and the close are in the same step, so certification is at the close.

**R2. Order.** The certified sequence is ordered by the moment of certification. If action B read a
write of action A, A is certified no later than B. This is not a separate check: B is certified from
the state of the certified sequence, which does not contain an uncertified write, so B's proof fails
unless A is already in the sequence.

**R3. What the permission must contain at certification.** The whole action: every effect already
recorded for the ticket, and every effect that has not happened yet, computed from the current
state. Before certification the permission may be incomplete and may grow, but it always lists the effects already recorded (the precondition of `record`). If a message is about to
leave and the remaining effects cannot be determined, the permission cannot be completed, the ticket
cannot be certified, and by R1 the send does not verify; the code or the spec has to be looked at
(see §7).

**R4. What may stay open.** A segment may remain open at the end of a step only if the
implementation has not yet produced one of its effects. An action with no pending effect, a state-only action
in particular, is certified and closed in the step that records it.

**R5. Matching against the permission.** Two links, kept apart:

- every effect recorded under a ticket is listed in its permission (log against permission);
- the implementation's state equals the replayed log, and every message the code sends has a `Send`
  in the log (`StateMatch`, `IOMatch`; implementation against log).

An abstract send sits between the two: it is in the permission and in the log, and the code does
not send it.

**R6. Multiplicity and order of messages.** These are set by the spec's network model, and
`IOMatch` is instantiated accordingly. Where the spec's network may duplicate and reorder (Raft),
`IOMatch` asks that every sent message has a record. Where the spec assumes ordered channels,
`IOMatch` is stated over the sequence of sends (Timely's progress channel: the sent sequence equals
the log's sends).

## 5. The predicates

| Predicate | Definition | Change from §4 today |
|---|---|---|
| `StateMatch(c, H)` | The implementation's view equals the replay of the whole log, uncertified effects included | None |
| `IOMatch(io, H)` | Every message sent has a `Send`; every `Recv` was received | None; add the sentence of R6 |
| `group(H)` | Brings each certified segment together, orders them by certification, keeps uncertified effects after them | "closed" becomes "certified"; the order is stated |
| `GroupValid(H)` | `replay(s0, H ++ pending(H)) == replay(s0, group(H ++ pending(H)))`, where `pending(H)` is the effects listed in certified permissions and not yet recorded, in certification order | The log is completed with the pending effects before it is compared. When only sends are pending, as in every case today, this is the present formula |
| `LogLegal(H)` | Every certified segment, from the state the segments before it leave, is its named action with its messages | "closed" becomes "certified" |

Contracts:

- **Step contract**: unchanged. `StepInv` before and after, the log grows.
- **Certification contract** (today's "closing-proof contract"): requires `Legal(log)` and that
  `next` is `log` with the ticket's `Cert` appended; ensures `Legal(next)`. The ticket's permission
  is what the lemma reasons about, which is the fact the present closing lemma lacks.
- **`record`** gains the precondition of R5. **`Close`** gains the precondition "every item of the
  permission is recorded" and needs no lemma.

## 6. Where the code stands

| Part of the model | In the code today |
|---|---|
| Effects recorded in order, segments interleave | `protocol/ghost_log_tickets.rs`: the raw history |
| Regrouping with a commutation condition | `swap_ok` in `ghost_log_tickets_bridge.rs`: a record moved past another ticket's pending record must be a `Send`. Stricter than the paper's `GroupValid` formula |
| Legality checked when a group joins the certified log | `ticket_close_group` requires the group to be its action from the certified state |
| Permission written at creation | OpenRaft: `Open { sets, sends, label, .. }` in `ports/openraft/coupling/tickets.rs` |
| Certification before any send | OpenRaft: `tl_group_open` requires `segment_ok` from the state after every earlier ticket, so every ticket is certified at creation |
| Recorded sends are the permission's | OpenRaft: `tl_release` records exactly the ticket's `sends` |
| Order of the certified sequence | OpenRaft: opening order, which is its certification order; only the earliest ticket closes |
| "Nothing closable stays open" (R4) | OpenRaft: `settled_now`. Other cases: the history is fully closed at every call boundary |
| A separate `Cert` event | **Not in the code.** The library has one event, `Close(label, ..)`, which certifies. The split into `Cert` and `Close` is the paper's presentation of "certified at creation, closed at the flush" |
| Certification in the middle (after creation, before close) | **Not implemented, no case needs it** |
| Composition over certified-but-open segments | On `main` since `be2e68e9` (2026-11-13): `theorem_exec_openraft` (`ports/openraft/exec_bridge.rs`) schedules every segment of the nodes' views, open tickets included, and the safety invariant holds after every step, for runs without a restart. Runs with restarts: `theorem_exec_openraft_crash` (branch `openraft`, O13, 2026-11-13), over the final views (what each restart kept, its `LFlush` and `LRestart`, the last incarnation's segments), under three rows at a crash (R0, R1, the residue; `openraft/roadmap.md` §0.6). The older `theorem_openraft_safety` (`compose_bridge.rs`) still reads closed tickets only |

Send boundary, by case (audited 2026-11-13; OpenRaft, Qdrant, Timely, TiKV `execute`, smoltcp
`dispatch` and delta-rs `put_opts` read directly, the rest from the audit reports):

| Case | How output leaves | Where the match is checked |
|---|---|---|
| OpenRaft, raft-rs, Mako, kad, quinn, smoltcp `process` | Queue, buffer or return value drained by the host | At the step boundary; nothing leaves before the step returns |
| TiKV engine write | Direct call | Precondition of the call |
| TiKV client reply | Direct callback | The reply is recorded before the callback by `ghost_store_reply`, whose precondition is that the store's history matches it (`reply_matched`); the callback itself has no contract |
| smoltcp `dispatch` | Direct `emit` | Record pushed before the call (`log_push`, whose precondition is the endpoint step); a checked assertion at the call states that the log's last record is this packet's emission (SB-2, 2026-11-14) |
| Qdrant response | Direct call (`notify_operation`) | The operation's segment is recorded before the call, and the call requires the response to be the one the history's last segment reads (SB-1, 2026-11-14) |
| Timely progress | Direct call (`ProgressChannel::push`) | The `SendUpd` is recorded before the call and the call requires the batch to read as the recorded message; the record is provisional, since whether a batch goes out is decided inside `Progcaster::send`, and is taken back when none did (SB-3, 2026-11-14) |
| delta-rs put | Direct call (`put_opts`) | The writer's guarantee `lands(K, h.take(v), b)` is a precondition of `commit` and of `put_opts` (SB-4, 2026-11-14; branch `delta-rs-sb` off `delta-rs`, not on `main`). The store's own record of the put is the store's (`grows_except`) |

So no direct send is checked only at the function's return any more: each is preceded by its record, or
carries its authorization as a precondition. Four interfaces enforce it by a contract on the send itself
(Qdrant, Timely, delta-rs; TiKV's engine write); for smoltcp's `emit` and TiKV's reply callback the record
precedes the call and the check stands at that program point, since the callee is the host's closure.

### 6.1 The three rules, by case (2026-11-15)

The rule agreed on 2026-11-14 replaces "certification at the close, or at the first send that is not in the
closing step": certification always comes first.

1. **Certified before recorded.** A `Send` is recorded only in a segment already shown to be a step of the
   specification. (A state change may be recorded before; an action without a message is certified before its
   close.)
2. **Recorded before handed out.** A message is handed to the queue, the buffer or the network only after its
   `Send` stands in the log.
3. **The close shows nothing about the action.** It checks that what the permission lists was recorded.

Two interfaces carry them: the log's record (rule 1) and the send interface (rule 2). A ticket table with
several open segments exists only in OpenRaft; in every other case one action is opened and closed inside one
call, the table has one entry, and the permission is a value given once.

| Case | Rule 1 | Rule 2 | Rule 3 |
|---|---|---|---|
| OpenRaft | a group is recorded whole, and only as its action from its place (`tl_group_open` requires `segment_ok`) | `EngineOutput::hand_out` requires the message recorded in the view; `push_command` refuses a command that carries a message (O14) | a close moves a ticket into the certified log; its premise is the library's (`swap_ok`, the io flushed) |
| raft-rs | `ghost_send_cert` requires the open segment certified with a permission and the message to be the permission's next (A22) | `RawNode::hand_out` is the one place where messages leave the node (the queue is taken for the `Ready` and joins the I/O record `sent`); it requires `wire_ok`: every queued message recorded. `RaftCore::send` only fills the internal queue, which the host never sees; the leader's appends and heartbeats are recorded when their sender returns, before any `Ready` | `close_seg_cert`: the state and the messages are the permission's |
| kad | a segment is recorded whole, with `gl::lemma_full_seg`, whose premise is `node_step` | `hand_out` requires `entry_ok` at the node's log (six wire sites) | no separate close |
| smoltcp | `log_push` requires `endpoint_step` | `process`: recorded before the reply is returned; `dispatch`: `emit_recorded` is the one call of the host's `emit`, and requires the log to end with the packet's record | no separate close |
| Timely (progress) | the `SendUpd` segment is shown to be `local_step` before the transport call (for a lawful type, inside the gate, while exact: the case's standing hypotheses) | `ProgressChannel::push` requires the batch to read as the recorded message; the record is provisional and taken back when no batch went out | no separate close |
| Qdrant | the operation's segment is recorded, and the history shown to refine, before the response is handed out | `notify_operation` requires the response to be the one the history's last segment reads | the event log's `Close` is recorded after; it carries the grouping proof (QD5d), not the response's |
| TiKV | the engine write takes the new history as a ghost argument and requires it to extend the old one legally | the write and its record are one call; a client reply is recorded by `ghost_store_reply` (requires `reply_matched`), and every reply leaves through `SchedulerTaskCallback::execute_recorded`, which requires the result handed to the client to be what the recorded reply says (`reply_says`) | no separate close |
| Mako | not changed (left out by decision) | | |
| delta-rs, quinn | not on `main`; delta-rs done on `delta-rs-sb`, quinn not started | | |

**Where a rule is kept by the order of the code, not by an interface.** kad's and Timely's records are ghost
assignments preceded by the lemma that certifies them (no function stands between). The send side now has an
interface with a precondition in every case on `main` but Mako (W-1 to W-3, 2026-11-15: smoltcp
`emit_recorded`, raft-rs `RawNode::hand_out`, TiKV `execute_recorded`).

**What TiKV's reply interface does and does not say.** The reply the step recorded reaches the interface as a
ghost value handed down by the caller; the interface checks that the result is what that reply says, not that
the value is the one in the host's record (the concurrent host has given the record back under its lock by
then). Only a commit's status at its transaction's primary has a recorded reply; an error, a prewrite's answer
and a status check's answer are handed out with no reply (`None`), as before.

**Not under the rules.** Messages the specification does not have: OpenRaft's and
raft-rs's Pre-Vote traffic, Timely's data messages, quinn's two `BLOCKED` frames. kad's `pending_rpcs` path
(KG20). Effects that are not messages (Qdrant's storage write is recorded after its call).

## 7. What the framework rejects or does not cover

- **Content not determined at the send.** If a message must leave and the rest of the action depends
  on later events, there is no permission to write. Verification stops at that send. The signal does
  not say whether the code is wrong, the spec too coarse, or the proof incomplete.
- **A write to a field on which a certified segment has a pending write.** `GroupValid` (§5) fails for
  such a step: the new record does not commute with the pending one. The same holds for a read of that
  field by an action being certified (R2). No case has a pending write today, so this path is
  unexercised.
- **An action that must be placed before an action certified earlier.** The certified sequence only
  grows at its end. The library's insertion rule (`close_ok`, `lemma_path_ok_insert`) exists and is
  unused.
- **Reordering two writes.** `swap_ok` moves only sends.
- **Crash.** A certified segment whose message has left must survive a crash before its close.
  OpenRaft proves this (`keep.rs`, O12-3) with invariants specific to OpenRaft. The paper's §4 does
  not discuss crashes.
- **Trusted hosts.** For queue-based cases the host is assumed to send only what the queue holds,
  after the step returns.

## 8. The six review points

| Point | Answer under this model |
|---|---|
| 1. Incompatible permissions | A permission is certified from the state after every earlier certified action, pending effects included. A second grant of one resource cannot be certified |
| 2. Combination of messages | A permission is one chosen action with a fixed sequence of messages, not a set of possible outputs. Multiplicity and order: R6 |
| 3. Starting state against place | The state a permission is certified from is the state at its place, and the place does not move afterwards |
| 4. Open segments in the composition | `LogLegal` covers certified segments and the run theorem reads them (`theorem_exec_openraft`, on `main`), for runs without a restart; with restarts, `theorem_exec_openraft_crash` (branch `openraft`, O13) |
| 5. Check at the send boundary | Queue-based cases: covered at the step boundary. Direct sends: recorded or authorized before the send in every case (SB-1 to SB-4, table in §6) |
| 6. State-only action never closed | R4. Besides, an action that reads the uncertified write cannot be certified (R2) |

## 9. Edits to §4

Status: every edit can be made now. The edits marked **run theorem** rest on `theorem_exec_openraft`,
merged into `main` on 2026-11-13 (`be2e68e9`); it covers runs without a restart. Runs with restarts are
covered by `theorem_exec_openraft_crash` (O13, branch `openraft`), with the crash rows of
`openraft/roadmap.md` §0.6.

| # | Where | Edit | Status |
|---|---|---|---|
| E1 | §4.1 "Segments and closing" | Introduce the ticket and its permission here: created with the first effect, lists the action's state changes and messages. Add R4 (what may stay open) | now |
| E2 | §4.1 "Recording effects" | `record` takes the ticket and requires the event to be in its permission | now |
| E3 | §4.1 | Add the `Cert` event and separate it from `Close`: certified = proved legal, closed = all effects recorded. State R1 | now |
| E4 | §4.2 "Network correspondence" | Add the sentence of R6. Keep "the interfaces' contracts provide ghost records"; do not write "authorised before the send" | now |
| E5 | §4.2 "Grouping validity" | `group(H)` orders the *certified* segments by certification and keeps uncertified effects after them | run theorem |
| E6 | §4.2 "Action legality" | `LogLegal` checks each *certified* segment | run theorem |
| E7 | §4.3 "Closing-proof contract" | Rename to certification contract and certification lemma. The lemma is invoked where `Cert` is recorded. `Close` has a library precondition and no lemma | now |
| E8 | §4.3 "Events grouping" and "Action checking" | "closed segments" becomes "certified segments"; `A_i` is the action named by `Cert` | run theorem |
| E9 | §4.3, new paragraph | Early certification: when a message leaves before the other effects are complete, `Cert` moves before that send; the pending effects are computed and listed; later effects are checked against the permission by `record`. OpenRaft does this for every ticket | run theorem |
| E10 | Figure (a) | Comment on `LogLegal`: "each certified segment" | run theorem |
| E11 | Figure (c) | `close_contract` becomes `cert_contract`; `is_close(close)` becomes `is_cert(cert)` | now |
| E12 | Instrumented example | Lines 28–37: `record(.., Send(ack(k)))`, then `record(.., Cert(Append))`, `lemma_cert_append(..)`, `record(.., Close)`. The permission is written where the ticket is created (line 11) | now |
| E13 | §4.5 | `LogsRefine` reads `LogLegal` over certified segments. No change to the theorem's form | run theorem |
| E14 | §4.6 audit | Add a third audit question: is every way an effect leaves the node recorded as output. Re-measure the table (Grouping reads 3,774; the three files total 3,744 today) | now |

Not changed: the four predicates and their roles, the step contract, the composition theorem's
statement, the claim that action checking depends only on the log and the spec.

## 10. Open decisions

- **D1. Where the permission match lives.** Recommended: as the precondition of `record` (E2), in the
  library, so `StateMatch` and `IOMatch` stay "implementation against log" and the audit claim of
  §4.6 is unchanged. Alternative: strengthen `StateMatch` and `IOMatch` with the match. Same
  guarantee; the alternative makes the match part of each implementation's definitions.
- **D2. State changes pending at certification: decided 2026-11-13, no restriction.** A certified
  segment may still have pending writes. `GroupValid` compares the log completed with the pending effects (§5);
  `StateMatch` stays `c@ == replay(H)`, so the implementation's state is the spec state minus the
  pending writes. What a step must then show: its new records commute with every pending write, which in
  practice means it does not write a field on which a certified segment has a pending write. OpenRaft's
  invariant `raw_state(tl) == replay(view(tl))` is this formula with only sends pending; pending writes are
  not implemented anywhere.
- **D3. OpenRaft positional `IOMatch`: form reached with A20-7** (`raftrs/roadmap.md`, "Occurrences").
  Replies (vote, the three append replies, snapshot) are positional: one reply per step, a send in
  that step's own suffix of the view, so the map from replies to sends is injective and keeps the
  order. Vote requests, replication streams and heartbeat workers remain membership; a stream may
  resend a request by design. Under R6 nothing more is required for Raft.

## 11. Companion edits outside §4

- **§2.3**, the paragraph on tailored proofs: the criticism moves from "auxiliary state needs human
  insight" to "the mapping, and with it the statement proved, is redesigned for each optimization".
  Our own proofs keep a permission that plays the role of the owed set.
- **§3**: add that the two obligations are the same for every implementation and optimization, and
  that optimization-specific reasoning stays inside their proofs.

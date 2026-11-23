# The openraft line: claims, scope, schedule

> Started 2026-10-05 on branch `openraft` (worktree `.claude/worktrees/openraft`). This is the plan for proving
> that the protocol core of [databendlabs/openraft](https://github.com/databendlabs/openraft) refines our
> abstract Raft spec with the ghost-log method. Phases are the **O line** (O0–O9); boundary rows are **K1–Kn**;
> transformation categories new to this port are **TO1–TOn** (the shared categories T1–T9 of
> `../raftrs/port-audit.md` §2 apply unchanged). None of these clash with the raft-rs A line, B rows or the
> Timely D line and G rows (`../README.md` §6–§7). Nothing below has been ported, specified or proved; §1 is
> the only record of progress. The planning inputs (2026-10-05) were two measured studies, a port sizing and a
> spec gap analysis; their numbers are quoted here and the scripts and probes are not kept in the repo.

## 0.1 Status: the line is closed (2026-10-09)

The user closed the line on 2026-10-09 after O6, and reopened it the same day for O8 (membership changes, §4 O8). The branch `openraft` was merged into `main` on 2026-10-29 (a fast-forward, with O10 through O10-15 and the F-O1 witness).

**Done.**

| Phase | Result |
|---|---|
| O0 | RaftOR, the widened copy of the spec and its safety proof |
| O1–O3 | The port: 186 seeded files, 92% verbatim, inside `verus!`; panic-freedom |
| O4 | The coupling: every Engine entry point and carrier method requires and ensures `inv` |
| O5 | The composition: `theorem_openraft_safety`, `theorem_openraft_read_output` |
| O6 | Fidelity and cost (below) |

The last whole-crate rolling run has 4,040 items verified.

| O6 evidence | Result |
|---|---|
| openraft's unit tests on the port | 336 pass, 7 fail by design (`port-audit.md` §11) |
| Differential harness at the `RaftCore` boundary | 288/288 runs byte-identical (§12; 224 before the O8-4 membership mixes) |
| Engine-level cost | 0.90–1.07 of the original's |
| Runtime host: a fork running openraft's runtime over the verified port | 0.96–1.08 of the original's end-to-end throughput on `benchmarks/minimal` (§13) |

**Findings** (`findings.md`):

| Finding | Status |
|---|---|
| F-O2 | Witnessed on the pinned upstream (20/20), flagged first by the verifier. A restored leader reuses a lost entry's log id, and the state machines diverge |
| F-O1 | Witnessed on the pinned upstream (20/20, one pause in the window), flagged first by the verifier (finding row 3). A replication stream can pair an old term's entries with a newer term's commit; a follower applies an overwritten entry. Fix checked (commit read before the leader check) |
| F-O3 | Witnessed on the pinned upstream (20/20, 2026-10-31; over a pipelined stream): an acknowledgement credited with a later, entry-less request's sending time; a ReadIndex read answered with no RPC sent after it acknowledged. Fix: a response answers the oldest unanswered request, proved across calls (the first fix, e1e00652, was wrong; `fixes.md` §2) |
| F-O4 | Witnessed on the pinned upstream (20/20, 2026-10-31), flagged first by the verifier (finding row 4). From a committed joint parent, `change_membership` in a later term proposes a child that does not intersect the earlier term's child, without the own-term barrier; one index is committed with two entries, two memberships are in force. Fix checked (the barrier `append_membership` takes) |

The findings are reported upstream only when the line is done (user's rule); the decisions below are open.

**Left open.**
- **Boundary rows.**
  - K rows 28–50 (host contracts) stay as assumptions by design.
  - B rows 37, 38, 40 and 47 are cross-node facts that the spec's cluster invariants carry. Discharging them is
    plumbing through the composition; it was judged not worth doing, since raft-rs keeps its B1–B49 the same
    way.
  - B row 39 cannot be discharged: F-O1 breaks it.
  - B row 51 and the snapshot-cursor row are local and cheap, and are left undone.
- **Done after the closing (2026-10-10):** O8 (membership by log; §1, `coupling.md` §2.13) and O9
  (`raft-rs spec ⊑ RaftOR`, `theorem_subsumption`; `../spec/openraft-spec.md` §3), which gives claim 1 below
  ("one abstract spec refined by two implementations") across the two specs: raft-rs refines Raft, and every
  Raft behavior is a RaftOR behavior under the state map. O8-5 (F-O4's witness) done 2026-10-31 with the
  user's agreement. Still out: K8 (log reversion).
- **Not done in O6:**
  - openraft's integration tests on the fork (option B);
  - the fork's 4–8% end-to-end deltas, not attributed;
  - the lifted request builder in the fork (TO5 is synchronous).
- **Decisions for the user:**
  - done 2026-10-31: F-O1 and F-O3 posted as #2245 and #2246 (`reports/upstream-drafts/openraft/`, re-checked on
    upstream `main` 1aa68b0, 20/20 each, with the verified fixes). F-O2 was reported by others (#2167) and fixed (#2236), F-O4 was fixed
    (#2194) before our witness: nothing to report for those two (`findings.md`, 2026-10-31);
  - when `main` takes the `membership_induction` rolling fix (34745c6b; `main`'s Raft spec has the same
    regression);
- **Toolchain.** Verus 0.2026.10.08 rejects the port's front end; the line uses verus-1004.

## 0.2 O10: the proof on the shared framework (started 2026-10-26, branch `openraft-reflex`)

**Status (2026-10-29).** Done through O10-15 and merged into `main`; the step branches (`openraft-reflex`,
`openraft-tickets`, `openraft-t2`, `openraft-k5`) are folded into `openraft` and deleted. Every step proves the
three clauses of Reflex §4 (§3b of `coupling.md`): Couple at every Engine entry point and `RaftCore` method;
IOMatch for the inbound requests, the leader's streams (entries, O10-14), the heartbeats (O10-15) and the replies
(T7, T7b); LogRefines for every certified group, with the composition theorem over the certified logs. What the
proof still rests on:
- the K rows (host contracts), by design;
- B rows 37, 38, 40 and 47 (cross-node facts the cluster invariants carry, not plumbed), and B row 51 and the
  snapshot-cursor row (local, not done);
- finding rows 1 and 2 (F-O2), 3 (F-O1, the stream's commit: the one IOMatch gap) and 4 (F-O4). F-O1 and F-O2 are
  witnessed defects, so the code as it stands does not refine the spec at those points.

Optional, none needed for the claims: the port-side fixes of F-O1 (read the commit before the leader check; the
order of the two watch channels would become a host fact) and F-O2, each removing its finding rows; B row 51 and
the snapshot-cursor row. F-O3 and F-O4 were witnessed on 2026-10-31 (`findings.md`; `scripts/bench/openraft/witness/run_f_o3.sh`,
`run_f_o4.sh`, 20/20 each, both fixes checked by control runs). F-O3 needs a pipelined stream (the test router got
the gRPC example's shape); F-O4's run has F, a holder of the term-1 child, lead at term 3 instead of the cut-off A
(a leader never campaigns), which is what the 2026-10-29 attempt lacked. All four findings are now witnessed
defects. Upstream, checked 2026-10-31: F-O2 was reported by others on 2026-10-17 (#2167) and fixed on 2026-10-30
(#2236); F-O4 was fixed on 2026-10-20 (#2194, the barrier on `change_membership`); F-O1 and F-O3 were still on
`main` 1aa68b0 (both re-witnessed there, 20/20) and were reported on 2026-10-31 as #2245 and #2246 (texts in
`reports/upstream-drafts/openraft/`). **Branch `openraft-fix` (2026-10-31):** both
fixes made in the port and verified (finding row 3 deleted; the F-O3 crediting proved; negative controls reject
upstream's code), checked on upstream `main` with upstream's `make verify` (`fixes.md`). The first F-O3 fix was wrong
(it still dropped covered requests whose responses had not arrived) and is replaced by per-response attribution,
proved across calls; on upstream `main` it passes `make verify` (671 library tests) and the three suites, and the
witness control fails the read as it should.

The user asked (2026-10-26) for the openraft proof restructured as the paper's S4 framework states it: every
code step keeps `Couple` and `IOMatch`, every `Close` certifies one action, the records of one action may be
spread over several steps and are connected by a ghost *ticket*, the four earlier lines' library is reused,
and the library is extended for interleaving. The work is on branch `openraft-reflex` (worktree
`.claude/worktrees/openraft-reflex`), cut from `openraft` at da349e33; `openraft` itself is untouched.

**Toolchain.** `main` merged in (5fdf0274: 500 files, four conflicts in docs, the diff-2 lint and `ports/mod.rs`,
resolved by union; three std specs that kad's shims already state removed from `shims/verus_glue.rs`). The
merged crate verifies on Verus 0.2026.10.12 (`~/.local/verus-shim/verus-1012`, `main`'s rolling release):
6,440 verified, one rlimit near-miss in raft-rs's `lemma_comp_after` (given `rlimit(30)`). The note in §0.1
that 0.2026.10.08 rejects the port's front end no longer applies; the line now verifies on 1012, as `main`
does. The pre-merge baseline on verus-1004 was 4,422 verified, 0 errors, as recorded.

**Done.**

| Step | Content | Commit |
|---|---|---|
| O10-1 | `src/protocol/ghost_log_tickets.rs`: the `single-action-close` experiment lifted onto `LogProtocol`/`LocalInv`. Records `Eff(entry) | Close(label, ids)`; `pending`, `certified_from` (the certified actions in closing order), `close_ok` (a valid selection, the exchange that moves the group ahead of the other pending effects, a segment's shape, `action_holds` from the certified state), `log_refines_from`; `lemma_accounting` (the raw replay is the certified state followed by the pending effects), `theorem_tickets_refines` (the certified states are a behavior); the `Book` ledger and `ticket_record`/`ticket_mark`/`ticket_close`. 38 verified, 0 trigger notes | 58c97ee2 |
| O10-2 | RaftOR's log layer as an instance of the library, `main`'s T1/T6 transformation replayed on the copy: `RaftOrP: LogProtocol + LocalInv`, `Entry = Entry<RaftOrP>`, the field types generated from `ghost_log_schema.json` (the four RaftOR fields added), replay/boundaries/segments/`log_inv` as wrappers of the core's, the composition through `ghost_log_compose` (`ComposeProtocol`); the two read labels' extra parameters kept. 49 verified | a1699051 |
| O10-3 | `RaftState` as the library's `LogNode`; `open_recv`/`open_tick`/`ghost_set`/`ghost_send`/`close_seg` call `open_group`/`record_set`/`record_send`/`close_group`. `gstate` + `segment`: 26 verified. The O9 `hide(accepted_after_step_aside)` in `follow.rs` replaced by an rlimit attribute: with the log layer an instance, the function is outside the module's reachable set and Verus 0.2026.10.12 panics on hiding it (ill-typed AIR, fuel variable) | 4b1a59ed |
| O10-4 | `src/protocol/ghost_log_group.rs`: one closed group appended at once (`group`, `group_ok_at`, `lemma_group_closed`), openraft's `segment.rs` generalized; `segment.rs` to become its instance | in progress |

**The finding, and the rule it led to (2026-10-26).** The one action of the verified scope whose code is
spread over several steps is the follower's AppendEntries: accept (`append_entries`), the storage flush
(`handle_local_io`), the reply (`Respond { when: IOFlushed }`, built at the accept from `stream_result` and
sent by the host after the flush). Today the proof closes `LFollowerAppendEntries` at the accept, with
`durable_len := log.len()` and the reply's `Send` recorded there, under K3/K12/K41; a lossy follower crash is
out of scope.

A ticket that opens at the accept and closes at the flush does not work if the certified sequence is the
*closing* order: `LFollowerAppendEntries` folds the step-down in (`ae_term >= s.current_term`,
`current_term := ae_term`); a higher-term vote between the accept and the flush closes `LStepDown` in its
own call, the certified term passes `ae_term`, and the append's guard fails at its close. The pipelined
second append (its prev check) and `LLearnCommit` (it reads `accepted`) depend on the first append for the
same reason.

The rule that fixes it, from the discussion: **a ticket is certified at the position it opened at, not at
the position it closed at.** `Close(label, ids, at)` inserts the action at `at`, the number of certified
actions when the ticket opened; `close_ok` checks the action from the certified state at `at` and
re-validates every action certified after `at` from its shifted pre-state (its guard still holds and its
group still produces its writes; the writes are concrete values, so the replay is unchanged). For the
follower append this is exactly the real order: the accept happened before the vote. `LStepDown` reads
only the term, which the append writes idempotently (`ae_term` is the current term); the pipelined append
and `LLearnCommit` sit after `at` and now see the first append's entries and `accepted`, which is what their
guards need. At a crash before the flush the ticket is open: its writes are pending, `durable_len` was not
advanced (that `Set` is recorded at the flush), and `LRestart` keeps the durable prefix: the lossy follower
crash is in scope. The two code facts the rule rests on were checked: the reply is fixed at the accept;
`last_log_id()` is `log_ids.last()`, the log with its accepted entries, so a vote or a campaign in between
reads the state the insertion gives it. This is the state-dependent form of `ghost_log_defer`'s rule
(`theory/log-abstraction.md` §8.6, C1); the unconditional form served kad.

**Plan (O10-5 to O10-12).**

| Step | Content | Estimate |
|---|---|---|
| O10-5 library | **Done 2026-10-26** (45e44a64): `ghost_log_tickets` certifies at the open position. The ticket number is the position (`Book::begin` issues them in opening order); `Rec::Close(label, ids, t)`; the certified groups `cert_groups` are kept sorted by ticket (`insert_sorted`, split as `below`/`above` at `pos`); `path_ok` over the sorted groups; the accounting (raw replay = certified state + pending effects, each enabled) is a conjunct of `log_refines` rather than a lemma; `close_ok` = valid selection, fresh ticket, `path_ok` after the insertion, accounting after it; `lemma_path_ok_insert` reduces the path clause to the new group at its place plus the groups above re-validated from their shifted pre-states, `lemma_path_ok_append` to the sequential case; `theorem_tickets_refines` (the certified states are a behavior); the `Book` ledger also mirrors the retired tickets as the certified ones. 54 verified, 0 trigger notes. Negatives not yet ported | done |
| O10-6 library | **Done 2026-10-26**: `ghost_log_tickets_bridge`: `lift` reads a sequential log as a ticket history (every entry an effect, each `Close` certifying its segment's pendable positions under the next ticket); `theorem_sequential_is_ticketed`: `wf ∧ routed ∧ log_inv` plus `opened` (a segment's first non-mark entry is an opener), `non_empty_segments` (no `Close` at a boundary) and `enabled_total` ⇒ `log_refines` of the lift, same raw replay, pending = the open tail's pendable positions, certified state = the replay of the closed prefix. Insertion is always an append, nothing is re-validated. 24 verified. The four instances satisfy the three hypotheses (every group is opened by `Recv`/`Tick`); stating that per instance is bookkeeping left for when an instance uses the ticket theorems | done |
| O10-7 library | **Partly done 2026-10-26**: the reverse bridge `flatten` (`theorem_flatten`: the certified groups laid out as a sequential log satisfy `log_inv ∧ wf ∧ routed ∧ fully_closed` and replay to the certified state; so the existing composition theorem applies to a ticket history through its flattening) and `ticket_group` (a whole group opened, recorded and closed as one fresh ticket on a quiescent history: what `record_segment_if` becomes). The pair rule stays with the instance (O10-9): a generic footprint rule needs field read-sets the library does not have; `lemma_path_ok_insert` already states the obligation per group above | done / O10-9 |
| O10-8a openraft | **Done 2026-10-26, withdrawn the same day** (see O10-8b; the commit ee2f8cf0 keeps the verified artifact; the files were restored to fe465495's) (the representation): `gs.log` is a `TLog { hist, book }`, a ticket history with its ledger; `glog()` is the *certified log* `cert_log(hist)` (the certified groups flattened), which under O4's discipline (`quiescent`, in `log_ok`) has exactly the shape the proofs were written against, so `replay`, `recorded`, the `segment` shapes, the read witnesses and the composition are untouched. Writers: `record_segment_if` through `ticket_segment`; the builders that compute their new log as a value (`ghost_send_all`, `record_batch`, `ghost_accept_comps`) through `extend_by` = `ticket_extend` (each new segment the next ticket); `ghost_init`, `ghost_campaign`, `ghost_flush_all` through `record_segment_if`; the five entry-by-entry operations and the `LogNode` instance are gone. `layer_ok` gains the shape `seq_disc` (openers at segments, no empty segment, no marks; opaque), carried by `lemma_segment`. `lemma_node_cert` reads the certificate off `lemma_log_ok_props`. Gate after the switch: 6,520 verified, 10 errors all in the new library lemmas' rlimits and three proof gaps; fixed, the gate at ee2f8cf0 is 6,530 verified, 0 errors, 0 trigger notes | done, withdrawn |
| O10-8b (withdrawn 2026-10-26) | The follower's append as a ticket open from the accept to the flush. Withdrawn before it was built: every action that runs in between (a vote's reply carries `last_log_id`, `LLearnCommit` and the heartbeat reply write `durable_len := max(durable, commit)`, `LTimeout` needs the log durable) would have to be certified from a state that lacks the open ticket's writes, or be deferred to the flush with it; both are the cascade the rule was meant to avoid. The remainder of the append after the accept is *known* at the accept (`Set(DurableLen, len)`, the reply), so the sound reading is the early certification with owed effects (`theory/log-abstraction.md` §8.3 R3–R5, §6.4), which is what the proof does; what it lacked was the record of the effects being honored. The representation switch of O10-8a is therefore also withdrawn for openraft (a ticket history buys nothing while no ticket is open across calls; the bridge theorem states that the sequential log *is* a ticket history); the library modules stay | withdrawn |
| O10-9 openraft | **Done 2026-10-26** (854086de, 2a9e1725, the restart commit): durability as certificates, raft-rs's A11 pattern. `coupling/certs.rs` is the `CertProtocol` instance (`LDurable` = the spec's term, grant and commit; `cert_local_ok` also carries the streams' `sends_ok` and `view_conf_ok`, the view's configuration being its log's, which a resume needs). `coupling/marks.rs`: a `Ready` mark at the end of **every** step (each Engine entry point's and each `RaftCore` method's exit, 36 sites; `Engine::mark_ready` / `mark_ready_owed`), numbered by the io the Engine has accepted by then (`io_num_g`, `next_io_g`: numbers in accept order, a step that accepts no io repeats the last); a `Persisted(n)` mark in `handle_local_io` for a numbered io (openraft reports a vote io under `IOId::Vote`, the Engine accepts `IOId::Log(vote, last)`: such a flush records nothing and the certificates stay pending until a later log io flushes). `certs_ok` is a conjunct of `log_ok` and of `sends.rs`'s `layer_ok`, so every recording keeps it with no per-site proof: the library's group lemmas gained 'a group carries no mark', `lemma_segment` concludes `certs_ok` for the segment, the entry-by-entry operations use the broadcast push lemma. **The restart** (`restart.rs`): `restart_ok(k, n)` replaces K row 41's `restart_ok(prev)`: the host names the certificate `k` it restarts from (one of the crashed incarnation's `Ready` marks, or its crash state) and the stored log length `n` (`durable_len ≤ n ≤ log.len()`); the ghost state is read off `k` (`gs_of_cert`), the rebuilt code state is required to couple to `k`'s durable log through the port's own clauses (`log_ids_agree`, `gate_log`, `log_mono`, `commit_in`, `snap_in` against `dv`, as raft-rs's `store_log_agrees`), `lemma_restart_logs` is gone. `ghost_restart` records `Ready(0)`/`Persisted(0)`, `LFlush` to `n`, then `LRestart`; it ensures the new incarnation's durable certificate is `k`. **What the row now says and what it does not.** Row 41 becomes: *the host restarts from the last certificate after which it held every recorded message* -- for a follower or candidate the step of the last flushed io (its reply waits for `IOFlushed`, its vote request for `SaveVote`, K11), for a leader its crash state (its streams send before its own flush; its `durable_len` is honest, advanced at the flush report), since the notification lag means the ghost's `durable_cert` can trail what the host knows. Two narrow lossy windows remain rows: a step whose vote io flushed but whose log io did not (openraft's `SaveVote` is synchronous, the append asynchronous; the certificate's term then disagrees with the stored vote: raft-rs's B46 has the same mid-Ready exclusion), and a conflicting append whose `TruncateLog` reached the disk but whose `AppendInputEntries` did not (the stored log is a prefix of neither certificate's; it loses only conflicting entries, which Raft never counted, but `LRestart` keeps exactly the durable prefix). Modules verified: certs/marks/restart/segment/commit 56/0, engine_impl/protocol/marks 70/0; whole-crate gate in O10-11 |
| O10-10 openraft | **Done 2026-10-26**: `IOMatch` for the follower's reply, as a per-step postcondition (the `Respond` command carries no request, so it cannot be a `wire_ok` clause): `handle_append_entries` ensures the queued `Respond`'s value `r` has `recorded(glog, ae_reply_view(u, me, vote, r))` (`view.rs`: a success is the spec's `AppendResponse` with the match index the last log id's, a conflict a failure at the request's term, a higher vote a failure at this node's); `append_entries` ensures it of its result (`stream_of`), the three recording operations ensure the recorded reply (`reject_resp`, the last component's `fae_resp`), carried by `lemma_fae_seg`/`lemma_comps_log`/`ghost_accept_comps`. Two contract clauses (`update_vote`'s refusal names this node's vote; `ensure_log_consecutive`'s is a conflict) and three port rewrites (port-audit §14: `LogSegment::last` without closures, `map_err(Into::into)` and `Respond::new` written out, their `From`s having no spec). Verified: follow/view/marks/engine_impl/vote_handler/following_handler/log_segment/command 168/0. The leader's streams stay eager under K5; the snapshot reply carries only the vote |
| O10-11 | **Done 2026-10-26**: whole-crate gate on 1012 at 36b4a921 (O10-10 tree): 6,560 verified, 0 errors, 0 trigger notes (14m41s); `coupling.md` §3b states the proof as Couple / IOMatch / LogRefines per step and where each is proved, §4 the persistence as built; `port-audit.md` §12.2's lossy-crash rows restated (in scope since O10-9 but for the two named windows), §14 the O10-10 rewrites; `scripts/ci_local.sh --report format test lint rolling drift` at 07f02617: format pass, lint pass, rolling pass (6,560 verified, 0 errors, notes 0, trigger choices 0), drift pass (on a sequential re-run), test pass (on a re-run: in the parallel run the `test` and `drift` jobs, and the integration tests among themselves, race on the transpiler's cargo target -- `rust-lld: cannot open .../build_script_build` -- and the race left truncated rlibs in `DPOR_based_model_tla_rs_checker/target` that made rustc `SIGBUS` until a `cargo clean`; nothing of the openraft tree is involved; the status posts failed (no GitHub token), logs under `ci-local/20261026-05*`) |
| O10-12 paper | **Drafted 2026-10-26 (text below; the tex is the user's).** What S4 should say, from the four cases and this port: (1) *The closing point is early certification with owed effects.* A step closes its segment when the code decides the action (the follower's append at the accept; the leader's proposal at the append), and the effects the host delivers later (the reply after `IOFlushed`, the durable prefix after the flush) are *owed*: IOMatch binds each physical effect to the recorded one when it happens, and the effect's content is fixed at the close (openraft builds the reply at the accept; `last_log_id()` includes the accepted entries). This is the rule all four cases use; no case needed an interleaving of two open actions. (2) *Certificates make owed durable writes sound across a crash.* Every step's end is a certificate (a `Ready` mark with the summary the host persists by then); a flush report covers the certificates up to its io; a restart resumes from a certificate the host names, and the new incarnation's log starts there. The spec's `durable_len` may run ahead of the disk between a close and its flush; the certificate is what a crash falls back to. (3) *Certification at the open position is the generalization* for an action whose remainder is not known at its close (the library's ticket module and its bridges; kad's maintenance would be the instance): a ticket closes later, is inserted at the position it opened at, and every action certified after it is re-validated from its shifted pre-state (the state-dependent form of the deferral rule). It is stated and proved in the library but used by no case, because openraft's follower append is not such an action (every in-between action reads its writes). (4) *What the three clauses leave implicit*: the host rows that bind the owed effects (openraft: K3/K4/K11 and the restated row 41), the two narrow lossy windows, and that the composition reads the final incarnation's log |
| O10-14 IOMatch at the stream | **Done 2026-10-28 (branch `openraft-k5`)**: the entries half of K5 for the replication stream is a theorem. `next_request` ensures that every component the follower may read its request as (`ent_comp` per entry in the view, `first_comp`, `empty_comp`) is a `Send` to the target recorded in the leader's ghost log at a state of the stream's vote (`coupling/stream.rs`: `stream_snapshot`, `stream_sent`, `lemma_stream_sent`, `lemma_comp_sent`; the leader's eager record `sends_ok` read backwards, field by field). Trusted: K row 57 (the request's `prev` and entries come from one state of the leader at the stream's vote: where the values come from, not that they were recorded) and K row 53 stated in full (consecutive entries). The commit half stays O4-8's (K row 52, finding row 3 = F-O1); K5 now covers only the heartbeat worker. This puts the stream into the paper's interface case: the network call after `next_request` only has to send the request it is given (coupling.md §2.12). GATE GREEN at 5540b640 (2026-10-28, `scripts/ci_local.sh --report`, rolling on Verus 0.2026.10.18): 6,635 verified / 0 errors, notes 0, trigger choices 0; format, lint, test, drift pass. K row 57 is stated through `boundary_row`: a new trusted proof fn for it, in `shims/` or in `coupling/stream.rs`, tipped `IOId::partial_cmp` and two RaftOR lemmas over the solver's edge |
| O10-15 IOMatch for the heartbeats | **Done 2026-10-28 (branch `openraft-k5`)**: `broadcast_heartbeat` lifted into the carrier (T3: the iterator chain as a loop; the fork keeps upstream's, the method is not in `LIFTS`); the events it hands the host are proved IOMatch's queue (`coupling/heartbeat.rs`: `hb_events_sent`, `lemma_hb_sent`): the entry-less component at each follower's matching and the shares up to the commit are recorded sends. New invariant clause: a follower's matching is in the leader's shadow log at its term (`leader_ok`), from K row 34 stated in full (`ack_ok`). Trusted: K row 58 (a worker sends its last event as `AppendEntries` under its leader's vote) and boundary row 59 (a cluster commit from an earlier vote lies within the local commit: Raft's election restriction). K5 is retired. Hardened on the way: `lemma_responses_agree_old_self_install` hides the six invariants it only passes through, `lemma_leader_event_facts` rlimit 30 + spinoff (both had tipped when unrelated items were added), and `lemma_acc_agree` hides the invariant parts a follower's accept does not read (it tipped once `leader_ok` grew). GATE GREEN at bb204aca (2026-10-28, rolling on Verus 0.2026.10.18): 6,639 verified / 0 errors, notes 0, trigger choices 0; format, lint, test, drift pass. With O10-14 the AppendEntries path's IOMatch is complete but for the stream's commit (finding row 3, F-O1) |

**O10-13 (branch `openraft-tickets`, 2026-10-26): the follower as S4's ticket + swap, literally.** The user's
decision after the O10-9/O10-10 review: make openraft exhibit the paper's closing rule rather than the owed
rule. The reply is recorded where it is sent (the flush report), not at the accept; the accept opens a ticket
whose group is the segment without its `Send`; the flush report records the `Send`, pulls it back into the
ticket's group (the swap: a `Send` commutes with everything after it, the spec's network being a set) and
closes the ticket; every follower step that read the pending entries defers its close to the same flush (its
outputs wait for that flush anyway: replies on `IOFlushed`, vote requests and replies after `SaveVote`, which
completes after every earlier log io, K11/K28). Consequences: the certified log is the flushed prefix by
construction, so `Ready`/`Persisted` marks and `durable_cert` go; the restart resumes from the certified state.
What was checked before starting (the feasibility table in the session record): no follower step has an output
that depends on unflushed state and leaves before the corresponding flush; pre-vote traffic reads as
`CommitInfo{0/0}`, independent of the log. Two findings the analysis produced: (i) a conflict reject's reply
leaves at once (`when: None`) while earlier appends are pending; it depends on no pending state, but its
truncation does, so under a crash before those appends flush neither design can certify it (row 41 is then
unsatisfiable: a hidden exclusion of O10-9, now explicit); (ii) the Engine accepts a vote io as
`Log(vote, last)` while the host reports `Vote(vote)`, so ticket closes on vote ios must match by vote.
The leader keeps the immediate rule (its streams send before its own flush); a node has open tickets only as
a follower or candidate, and by K11/K28 they are all closed by the time it leads -- the close is driven at the
next step's entry by those rows (the `Persisted` notification lags the flush), not by the notification.

**As built (2026-10-26/27, T1–T4).** One rule for every step, not two regimes: a step opens a ticket that
names two ios -- `Open.dep`, the io whose flush *certifies* the step (the accepted io, or the last open
ticket's if that is later, so the dependencies are monotone by construction, `next_dep`), and `Open.rel`,
the io whose flush *releases* the step's sends (the host's condition on the reply: `IOFlushed{accepted}`
for the append reply and the echo, `IOFlushed{IOId::new(vote)}` for a vote reply and the stale-snapshot
refusal, none when the host sends at the step). It records its opener and writes now; its sends when a
flush report covers `rel` (`Open.sent`: where they were recorded; `None` = still owed). A settle
(`ghost_settle`, after every ticket operation and at `handle_local_io`) first records the sends of
*every* open ticket whose `rel` is covered (`tl_release`), then closes, in opening order, the leading
tickets whose `dep` is covered (`tl_close_first`, the swap: the sends, recorded above later tickets'
writes, are pulled back into the group); with monotone dependencies that prefix is every closable ticket
(`lemma_settle_all`). The two ios are distinct for a vote refusal behind unflushed appends: the host
releases it when the current vote's io is flushed, long before the appends' io certifies its ticket
(the misalignment the 2026-10-27 review found when both were one field). A leader's eager sends are
tickets with `rel = None`, released at the step and closed at its own flush. Representation: `gs.tl: TLog { hist,
book, opens, open }` (`coupling/tickets.rs`); `glog()` is the *sequential view* `view(tl)` (the certified log,
then every open group as if closed, owed sends included), which replays to the raw state (`tl_ok`), so every
Couple clause and every step lemma that computes a log as a value is unchanged; `gcert()` = `cert(tl)` is
what the refinement, the composition and a restart read; `raw_recorded(tl, m)` is the honest IOMatch
fact (a `Send` of `m` in the raw history). The builders' values are read back as groups by `tl_extend`
(one ticket per segment; `layer_ok` now carries `seq_disc ∧ canonical`, writes before sends, which
`lemma_segment` threads through the ~15 recursive constructions as O10-9's `certs_ok` did). `Ready`/
`Persisted` marks, `certs.rs`, `marks.rs` and the 36 `mark_ready` sites are gone; the restart
(`restart_cert`) settles the crashed ghost log up to the io the host finds durable and resumes from its
certified log, under the explicit row "every message the crashed incarnation sent is in that log"
(finding (i)); the leader's lossy window is the same row. Residual early record: the snapshot-install reply
(`Condition::Snapshot`, a cursor the ticket's io does not express) is recorded at the step. The vote reply's
deferral lives in host code (`port_prelude.rs`), so its `rel` (`IOId::new(vote)`) states the host's rule.

| Step | Content |
|---|---|
| T1 library (DONE a61c10e0) | `ghost_log_tickets_bridge`: open a group without closing (`ticket_open_group`: opener + sets recorded under a fresh ticket, the label and the owed sends kept by the caller), `ticket_add_sends` (record sends into an open ticket), `ticket_close_group` (close when every earlier ticket is closed: `lemma_path_ok_append`, no re-validation), `ticket_extend_open` (a closed sequential suffix recorded as open tickets, one per segment: what lets the follower builders stay), the raw view `effs_of` and its replay, `ticket_settle_upto` (close the open tickets with dependency ≤ n in order) |
| T2 port representation (DONE, as built above) | `gs.log: TLog { hist, book }` + `open: Map<Ticket, Open { dep: u64, label, pre: LState, opener, sets, sends }>`; `glog()` = the raw entries (Couple), `gcert()` = `cert_log(hist)` (refinement, composition); `log_ok` = `ticket_ok ∧ open_ok` (every open ticket's group holds from the raw state at its opener, the opens are in dependency order, the certified groups are exactly the tickets whose io flushed) |
| T3 follower append (IOMatch clauses `reply_bound`/`reply_bound_when`/`released` written; the queue-time owed claim and the flush-time recorded claim are linked only through the host's `IOFlushed` rule, see T4) | `ghost_accept_comps` records k open tickets (opener + sets, dependency = the accepted io); `handle_local_io(io)` records each released reply's `Send`, closes the tickets with dependency ≤ io in order, and binds the queued `Respond` to the recorded `Send` (IOMatch at the send) |
| T4 (DONE 2026-10-27, 2568a63d) | the `dep`/`rel` split (the 2026-10-27 review's item 3: a vote refusal behind unflushed appends is released on the vote's io, certified with the appends'); dependencies monotone by construction (`next_dep`) with `io_le` transitivity (`lemma_io_le_trans`), so a settle closes every closable ticket (`lemma_settle_all`) and `settled` holds after every operation; `released` at `handle_local_io` (every ticket whose release io is covered has its sends raw-recorded), `reply_bound` on `handle_vote_req`, `bounds_kept` across operations (`tick_post`), `try_flush`'s cursor clause. The queue-to-send binding (review item 2) is T7; the vote io id naming, finding (ii), is now harmless for the refusal (its `rel` is the host's io) | heartbeat reply, `LearnCommit`, vote request/reply, snapshot install, the conflict reject: open tickets with dependency = the accepted (or vote) io; closes at the flush report or at the next step's entry by K11/K28 |
| T5 restart (DONE as built: `restart_cert`, the explicit row for finding (i)) | `restart_ok(k)` with k = the certified state (`certified_from`); marks and certificates removed; finding (i) recorded as a row |
| T6 | gate (pending), coupling.md §3b/§4 restated (done 2026-10-26), S4 note revised (below) |
| T7b batch message map (DONE 2026-10-28, branch `openraft-t2`; the second review's item 4, one message -> k spec receives as an explicit proposition) | `recvs_of` (library `ghost_log_bind`: the messages of a log's `Recv` records in order, with push/concat lemmas) and, in follow.rs, `batch_map(u, v, seg, t0)` (the request's spec components past `t0`, or the one empty component), `step_down_recv`, `ae_recvs(u, v, seg, s0, r)` (the step's receives by the stream outcome: refusal on a lower vote = the first component; conflict = step-down (if the term rose) + first component; accept = step-down + batch map); `lemma_recvs_of_segment` (a segment adds its opener's receive only), `lemma_batch_map` (the components log adds exactly the batch map); ensured by `ghost_reject`, `ghost_ae_low_vote`, `ghost_ae_conflict`, `ghost_ae_vote`, `ghost_accept_comps`, `ghost_ae_accept`, `append_entries` (against `stream_of(r)`) and `handle_append_entries` (against the queued reply's value); coupling.md §2 "The spec steps" |
| T7 queue binding (DONE 2026-10-27, branch `openraft-t2`; the second review's items 1 and 2) | **The reply binding is an invariant, and it reaches the host's send point.** `Engine::resp_ok` (view.rs) is a clause of `inv_g1`: every `Respond` in `output.commands` and every reply waiting in `pending_responds.on_log_io` is bound under its condition (`resp_ok_at(tl, universe, constants, commands, pending)`, opaque over its explicit arguments so that a step which keeps them keeps the clause by equality and the quantifiers stay out of every step's context -- open, they pushed `ghost_vote_req` and `lemma_campaign_coupled` over rlimit 200; `resp_bound`: an AppendEntries reply is `reply_bound_when` of `ae_reply_view` at some vote, a vote reply of `vote_resp_view`; snapshot and initialize replies are outside the binding). It is kept by every step through `out_frame` (now over message commands *and* replies, with the pending queue unchanged) or `out_frame_but_last` (the three functions that queue a reply: `handle_append_entries`, `handle_install_full_snapshot`, `accept_vote`, whose contracts name the reply they queued last; `Respond::new`'s variant is stated by the trait `RespondOf`, trusted on the one-line `From` dispatch), and transported across the ticket operations by `raw_grows ∧ bounds_kept`, which every ghost operation now ensures (`lemma_tick_grows`, `lemma_moved_same/trans`). The host's queue code got its contracts: `postpone_command` (a reply on `IOFlushed{io}` joins `on_log_io` with that io), `pop_if_satisfied` (the front reply leaves only once the actual cursor is at or above its io; closure contract on `into_respond`), `lemma_resp_ok_postpone/pop` (the invariant across the move). `theorem_respond_release` is the statement at the send: under `inv` and `quiet` (every ticket operation's postcondition, `settled_now ∧ released_now`), a pending reply whose io the flushed cursor covers is a message in the raw history -- `lemma_bound_released` turns "bound on a flushed io" into `raw_recorded`. The host loop that calls `pop_if_satisfied` and sends (`RaftCore::send_satisfied_responds`) is not ported; the theorem is what it would discharge at each pop. GATE GREEN at eb1fe3e9 (2026-10-28, `scripts/ci_local.sh --report`): rolling 6,625 verified / 0 errors, notes 0, trigger choices 0 (869s); test, drift, format, lint pass (format/lint and drift on re-runs: the first run's cargo targets were corrupted by the parallel DPOR-checker builds, and the scratch toolchain lacked rustfmt/clippy). The rolling shim is Verus 0.2026.10.18 now: the 2026-10-27 reboot wiped `/tmp` (the Verus installs) and the 10.12 rolling release is gone from GitHub; 10.26 drops vstd's `into_iter_remaining`, which the kad port uses, so 10.18 is the newest the crate compiles on; two RaftOR lemmas needed `rlimit(30)` on it (eb1fe3e9) and `Arc::clone`'s shim rustc 1.99's `AllocatorClone` bound |

**S4 note, revised for O10-13 (2026-10-26; the tex is the user's).** What S4 should say, from the four cases and
the two openraft branches: (1) *Two moments, two ios.* A step records its opener and writes when it runs, and its sends when the host
sends them: a ticket names the io whose flush *releases* its sends (`rel`, the host's reply condition) and the
io whose flush *certifies* it (`dep`, the accepted io; monotone in opening order). A flush report records the
sends of every ticket whose `rel` it covers and closes, in opening order, every ticket whose `dep` it covers,
pulling the recorded sends back into the group (the swap rule: a `Send` commutes with every effect recorded after the group's writes; proved once, in
the library, `ticket_close_group` under `swap_ok`). Steps that read the pending writes are later tickets and
close at the same flush, in opening order, so no ticket is re-validated: insertion is an append. openraft's
follower append is the instance (one message, k entries, k tickets, k replies owed; one physical reply, the
last). (2) *The certified log is the durable prefix by construction*, so persistence needs no marks and no
separate certificate: a restart settles the crashed history up to the io the store holds and resumes from its
certified log, under one explicit row -- every message the crashed node sent is certified -- whose failures are
exactly the lossy windows the early-certification reading had to exclude by hand. (3) *Early certification with
owed effects is the other reading of the same code* (branch `openraft-reflex`, O10-9/O10-10): close at the
accept, record the reply early, bind it at the flush, and certify every step's end with a `Ready` mark. Both
readings share the step lemmas (the sequential view `view(tl)` is the early-certified log); the difference is
where the `Send` sits and what a crash falls back to. The ticket reading is literal S4; the other needs the
fourth clause (certificates) the paper's three do not state. (4) *What the three clauses leave implicit*: the
host rows that bind an owed send to its ticket's io (`IOFlushed`, K3/K4/K11, row 41), the residual early
record of a reply held for a cursor the ticket's io does not express (the snapshot install), and that the
composition reads the certified logs of the final incarnations.

**Risks (O10-9, resolved).** The `Ready` number is a ghost counter in accept order, not the io id (which is not a number); the restart proof was rewritten around the certificate (the 'prefix of a coupled log is coupled' lemma became a host clause against the certificate's log, the same trust as before, stated in spec terms). **Open after O10-9.** The io numbering reaches a flushed vote io only when the Engine accepted it under the same id (`IOId::Vote`), which `elect` does and a step-down does not; the per-step `Ready` marks make every step end a certificate, which is the paper's closing point (S4), at the price of two marks where a `RaftCore` method wraps an Engine entry point.

**Risks (O10-5, kept for the record).** The `at`-ordered fold costs more than the closing-order fold (a sorted insertion in a spec
function; keep `certified` recursive on the history with an insertion step and prove accounting over
it); rlimits in `close_ok` once re-validation unfolds several groups (keep `revalidated` opaque, one lemma
per group); the pair lemmas may fail where openraft reads the flushed cursor rather than the accepted log
(then the spec or the K rows have the gap, which is the kind of finding the line is for).

**Superseded.** The earlier plan A (durability at the flush as a follower `LFlush`, the action closed at
the accept) and plan B (in-flight send tokens) are both subsumed: the action stays atomic in the spec and
closes at the flush, and the reply's `Send` is recorded when the host sends it.

### 0.3 A18-5: the run theorem (2026-10-30, branch `run-theorem`)

The composition's schedule-level premises (`sched_ok`, `causal`) are derived by the library's run theorem
(`src/protocol/ghost_log_run.rs`, `../raftrs/roadmap.md` §3 A18): `RaftOrP: RunProtocol`,
`RaftOR/ghost_log_compose.rs::theorem_run_safety` and `compose_bridge.rs::theorem_run_openraft_read_output`
ask only that each node runs one segment at a time (C1) and that every message a segment consumed was
emitted to that node by a closed segment that began earlier (C2).

C2 is where openraft's IOMatch lands. A message the host sends is raw-recorded by the time it leaves
(`coupling.md`'s IOMatch row): the refusals, the vote request and the leader's streams at the step, and
the follower's held replies at the flush that releases their ticket, after the settle has closed the
covered prefix (`theorem_respond_release`). So the segment that records a sent message is closed when
the message leaves. The known exception is F-O1 (finding row 3): a stream paused between its leader
check and its commit read sends a commit no recorded `Send` carries, so for that message C2 fails at
the port, which is what the finding row excludes. Crash and restart are as in §2.1 (S8). RaftOR compose
and the openraft bridge: 34 items, 0 errors.

### 0.4 O11: the step contract (2026-11-06, branch `openraft`)

The paper's code-step contract asks every step to restate the invariant and the log to only grow
(`../theory/contract-framework.md` §8.2, the cross-case check `scripts/locality/step_contracts.py`). The check
found openraft's steps restating `inv` (or `inv_owed`, the append path's owed commit) and recording their sends,
but none stating the growth, and the receive half stated on the append path only.

**O11-1, the growth (done).** `RaftState::log_grows(pre, post)` (`coupling/gstate.rs`): the certified log
`gcert` only grows (the log the refinement, the composition and a restart read) and every send stays
raw-recorded (`raw_grows`). The view `glog` is not the right `H` here: it shows the open tickets as if closed.
Stated at all 28 steps (17 `Engine` entry points and the 11 methods of the carrier `CoreProtocol`, whose steps the
check now counts too) and on the functions between them and the ghost operations, which already proved both
halves; chained by `coupling/grows.rs` (reflexivity, transitivity; broadcast in the modules that use it, not in
the ones it reads). Two vote recordings (`ghost_vote_req`, `ghost_vote_resp_reject`) write spec fields after the
ticket log and ran out of rlimit on the chain: they state it step by step. `leader.rs` takes no module-level
broadcast (a lemma at its rlimit edge tipped). Verified module by module: coupling, engine, handlers, carrier,
0 errors.

**O11-2, the receive half (open; not pursued for now, decided 2026-11-06).** The append path states its receipts exactly (`recvs_of(glog') ==
recvs_of(glog) + ae_recvs(..)`). The other message steps (the vote and pre-vote requests and responses, the
snapshot install, the carrier's notification dispatch) and the spontaneous steps (no receipt) do not. Two
decisions stand before it: the reading of each notification kind the carrier dispatches, and whether the
leader's receipt of an append response, `ack_msg(s, f, mi)`, built from the leader's state, counts as a reading
of the response.
Set aside because what it adds is modest against its cost: the ten-odd recording sites build their opener from the
entry's own parameter (auditable one by one, as raft-rs's were before A19), the append-response receipt would rest on
a trusted boundary row anyway, and the work is about the size of raft-rs's A19-4. Taken up again if the paper claims
the full template for every case or a review asks.

### 0.5 O12: every send belongs to a certified action (started 2026-11-11, branch `openraft`)

**The requirement.** The exposure rule: a message the host has sent must belong to an action whose effects a
restart keeps. In the ticket reading that is `raw_recorded(tl, m) ==> recorded(cert(tl), m)`. O10-13 does not
have it as an invariant: it is the restart's explicit row (finding (i), `restart_ok`'s clause
`raw_recorded(k0, m) ==> recorded(kl, m)`). The row fails to be a theorem for a ticket whose release io (`rel`)
is covered while an earlier ticket's dependency (`dep`) is not:

| Send released while an earlier ticket is open | `rel` | Status |
|---|---|---|
| vote refusal behind unflushed appends | `IOId::new(vote)` | O12-1 mechanism done; O12-2 coverage open |
| repeated grant (the vote unchanged) behind unflushed appends | `IOId::new(vote)` | open: `LGrantVote` writes (`accepted`, `sent_len`, `pending_reads`), so it does not commute for free |
| a leader's eager `AppendEntries` | none (sent at the step) | open, not analysed |
| snapshot-install reply | `Condition::Snapshot` | open, not analysed (the residual early record of O10-13) |

**Why the early ticket is not closed out of order.** The library could do it (a group with no write commutes
with every pending effect; `swap_ok` generalizes from `Send` to "not a `Set`"). But `glog()` is the sequential
view `view(tl) = cert ++ open groups`, which every Couple clause and every step lemma reads as a value, and a
close ahead of an open ticket would move the closed group in front of the open ones: the view would no longer
grow by extension, and `ghost_settle`'s `glog() == old(glog())` would be false. So the early ticket stays open,
in place, and the invariant states what makes its send legal: its action holds from the certified state too.

**O12-1, the mechanism (done 2026-11-11; `coupling/ahead.rs`).**
- `Open.early`: the host may release this ticket's sends while earlier tickets are open. Set by `tl_mark_early`
  under `can_mark`: the label is `RejectVote`, the ticket writes nothing, its sends are still owed, and every
  earlier open ticket that changes the term has `dep ⪯` this ticket's `rel`. `record_ticket` (`segment.rs`)
  marks a new ticket whenever `can_mark` holds, before the settle that may release it; no caller changed.
- `early_ok` (kept by every ticket operation): the three facts above, for every early ticket.
- `ahead_at(tl, c, i)`: the `i`-th open group is its labelled action from the certified state *and* from the
  state after each earlier open ticket (`view_upto(tl, j)`, `j <= i`). The quantification over `j` is what a
  restart needs: it closes a prefix of the open tickets and drops the rest.
- `lemma_ahead`: at a settled history, a released early ticket has `ahead_at`. The argument: a still-open
  earlier ticket is not closable (`settled_now`); if it changed the term its `dep` would be below the early
  ticket's `rel`, which is flushed, so it would be closable (`lemma_releasable_below`); so the term is the same
  at every `view_upto(tl, j)`, and an unguarded refusal that writes nothing is the same action from any state
  of the same term (`lemma_reject_moves`).
- `sends_acc`: every raw-recorded message is in the certified log or among the recorded sends of a ticket that
  is still open. `sent_ahead`: every early ticket whose sends are recorded has `ahead_at`.
- `ahead_ok = early_ok ∧ sends_acc ∧ sent_ahead` is a clause of `RaftState::log_ok`, kept by `settle_tickets`,
  `extend_tickets`, `record_ticket`, the empty log and the restart's fresh history.
- `theorem_sent_ahead`: under `ahead_ok`, every message sent is certified, or it is a recorded send of an open
  ticket, and if that ticket is early its action holds from the certified state.

**Cost on the existing proofs.** `ahead_ok` is opaque (one atom in `log_ok`); open, it pushed `ghost_vote_req` and
`lemma_commit_guard` over their limits. With it opaque, four functions that sat at their limits needed more:
`ghost_vote_resp_reject` and `ghost_ae_echo` (default to 30), `lemma_append_coupled` (30 to 90),
`ghost_read_answer` (60 to 500). The last one is out of proportion (150 was not enough) and unexplained: to be
profiled. Whole crate on verus-1018, local invocation: 9,037 verified; the only failures are two smoltcp
functions (`Assembler::add_at`, `process_payload`) that fail the same way on a clean copy of `main` with this
invocation, so they are not this change's.

**Gate.** O12-1 at `4c3ec3e6`: six jobs green, rolling 9,039 verified / 0 errors, no trigger notes (2026-11-11;
the two smoltcp functions pass there).

**O12-2, coverage (done 2026-11-12; `coupling/cover.rs`).** O12-1 marked a refusal only when `can_mark` held;
now it always holds at `ghost_vote_req`'s refusal. The fact needed: at a refusal, every open ticket that changes
the term has `dep ⪯ IOId::new(current vote)`. It is true because a term change is a vote change, a vote change
resets the accepted io to the new vote's io, and the vote only grows. It is kept as an invariant,
`cover_ok(tl, vote, accepted)`, a clause of `RaftState::log_ok`:

- the accepted io's vote part is at most the vote, or it is the stored io of a vote demoted at a restart
  (`io_demoted`, F-O2's exception; this is `RaftState::wf`'s clause restated so that a recording has it);
- (J1) the same for every open ticket's `dep`;
- (J2) every open ticket that changes the term has `dep ⪯ IOId::new(vote)` in the full order;
- before any io is accepted, no open ticket has a `dep` (so `initialize`, which may set any vote of term 0 on
  a fresh store, keeps the invariant: `lemma_cover_revote`).

J1 is on the vote part because "every open `dep` is at most the accepted io" in the full order is not
available: `accept_log_io` checks the vote part only. It is what a term-changing recording needs of the tickets
before it: the vote has just grown strictly, so every earlier `dep` is below the new vote's io
(`lemma_cover_raise`, which also gives `all_below`, carried to the recording).

What keeps it:

| event | how | where |
|---|---|---|
| a ticket is opened | the new `dep` is the accepted io or an earlier one: bounded (`lemma_next_dep_dvl`). A label outside `may_raise_term` keeps the term by the specification (`lemma_label_keeps_term`); `GrantVote`, the follower's append family and `InstallSnapshot` may raise it in the specification and never do here (the step down is its own ticket), which the site shows (`RaftState::rec_ok`) | central: `record_ticket`, `record_segment_if` |
| a term-changing ticket is opened (`StepDown` ×5, the campaign) | the state is `raised`: the accepted io is the vote's and every open `dep` is below it | `lemma_vote_moved` before the recording, one line per site |
| the vote grows / the accepted io moves under the same vote | monotone (`lemma_cover_raise`, `lemma_cover_acc`) | `establish_leader`, the leader's batch, the follower's append, the snapshot install |
| a multi-segment step (`ghost_extend`) | it keeps the term (`ext_ok`), so no new ticket changes it (`lemma_term_mono`) | central; three sites |
| release, close, settle | `dep`s unchanged | central |
| the restart | a fresh history; its tickets are all on the stored vote's io and keep the term (`flat`, carried across the two recordings), so the invariant holds at the demoted vote (`lemma_cover_demote`) | `ghost_restart`, `lemma_restart_demoted` |

**The coverage statement.** `record_ticket`: under `cover_ok`, a refusal that writes nothing and is held on the
vote's io satisfies `can_mark` (`lemma_cover_can_mark`) and is marked early; so a recording leaves no open
refusal unmarked that was not there before (`no_new_plain_reject`, an ensures of `record_segment_if`).
It is *not* stated as the invariant "every open refusal is early": the tickets a multi-segment step opens are
read back from a log, and that none of them is a refusal would be a fact about each of the three logs
(the leader's batch, the streams' sends, the follower's components). None is; proving it is three inductions
that buy nothing the one refusal site does not already have.

**Cost.** `establish_leader` 30 to 100 (30 is not enough with the vote-raise step). Whole crate on verus-1018,
local invocation: 9,071 verified, no trigger notes; the one failure is smoltcp's `Assembler::add_at`, which
fails the same way on `main` with this invocation.
**Gate.** O12-2 at `5b4ef033`: six jobs green, rolling 9,072 verified / 0 errors (2026-11-12).

**The other classes (analysis 2026-11-12; nothing proved yet).** After a settle, an open ticket whose sends are
recorded has `rel` strictly before `dep` (its `rel` is covered, its `dep` is not). So the classes to look at are
exactly the recordings with `rel ≺ dep`, or `rel` none and `dep` pending.

| class | `rel` / `dep` | reading | route |
|---|---|---|---|
| vote refusal | vote's io / pending appends | writes nothing, depends on the term only | early (O12-1, O12-2): done |
| vote grant | vote's io / accepted io | at a strictly greater vote the state is `raised`: `dep` *is* the vote's io and every earlier `dep` is below it. At an equal vote the vote is uncommitted, so by J1 every open `dep` has a vote part at most an uncommitted vote, and an io with that vote part is at most the vote's io in the full order (a vote io names no log position). Either way `dep ⪯ rel`: released means closable | not an early send at all; to prove: `dep ⪯ rel` at the grant, one lemma from `cover_ok` (the demoted state needs a look: the stored io is above the demoted vote's) |
| snapshot refusal (`snap.rs:158`) | vote's io / accepted io | like the vote refusal: no writes, the reply carries the term | early, after widening `can_mark` from `RejectVote` to "writes nothing and is the same action from any state of the same term" |
| leader's eager sends (`sends.rs`, `rel` none) and its batch | none / the leader's unflushed append | the leader sends entries its own disk does not hold yet. This is legal Raft and legal in RaftOR: `LClientRequest` leaves `durable_len` alone, `LSendAppendEntries` reads the log, and `LRestart` cuts the log to `durable_len`. The specification already models the loss; the ticket waits for the flush only because every ticket gets the accepted io as `dep` | not early marking. The restart certificate may keep these tickets: O12-3 |
| snapshot-install reply (`snap.rs:664`, `rel` none) | none / accepted io | recorded at the step because the reply's real condition (`Condition::Snapshot`) is a cursor the ticket's io does not express. The host has not sent it yet when the model says so | a modelling residue (the model sends earlier than the host), not an exposure of the code; needs a second kind of release condition |

The useful distinction is which tickets *claim durability*: a vote ticket (the term and the vote survive
`LRestart`), a follower's append (`durable_len` is set to the new length when the reply is sent). Those must wait
for their io, and the host does hold their sends on it. A ticket that claims none (a leader's proposal and
sends, a read, a commit advance, a refusal) loses nothing in a crash that `LRestart` does not already take away.

**O12-3, the restart (design 2026-11-12; in progress).** `restart_cert` closes the prefix the durable io covers
and drops the rest; the row (i) then assumes that nothing the dropped tickets sent was sent. The new
certificate keeps more, with no reordering:

> `restart_cert'` = the open tickets up to the first one that *claims durability* and is not covered by the
> durable io, followed by the released early tickets after it.

A ticket claims durability when `LRestart` keeps what it wrote: a step down, a grant, a campaign (the term and
the vote), a follower's append and a snapshot install (`durable_len`). Everything else (a leader's proposals
and sends, a read, a commit advance, a refusal) writes only what `LRestart` cuts or resets, so keeping it in
the certificate is the specification's own account of the crash. The prefix is a prefix of the sequential
view, so it is a legal log (`lemma_fold_ok`); the early tickets after it are appended with `ahead_at`.

What turns the row into a theorem is the classification of the tickets that are sent and still open:

| step | statement | status |
|---|---|---|
| S1 | (D) every open `dep` is at most the accepted io, in the full order | **done 2026-11-12** (`deps_acc`, a clause of `cover_ok`; no site needed a new line; a new ticket's `dep` is now exactly the accepted io, `lemma_next_dep_dvl`). Provable after all: `accept_log_io`'s postcondition is "the greater of the old and the new io", so the accepted io only grows; O12-2's design note that this was unavailable read the precondition only. D gives J1 and `all_below` at once |

**Revised 2026-11-12 (S2–S5 below replace the first cut).** Two observations make the rest smaller.

*The crash reads the disk, not the report.* `restart_cert` is taken at the durable io `io`, a parameter of
the restart, not at the flushed io the Engine was told of. The campaign's `RequestVote` leaves after
`SaveVote` completed (the runtime runs the two commands in order) but before the Engine hears of the flush,
so in the ticket history the campaign's ticket is open with its sends recorded, and at a crash it is covered
by `io`. Holding the request on the reported flush would be dishonest the other way (a message on the wire the
model has not sent). So the row is not removed for it; it is narrowed to what K row 28 says, at the crash:

> (R1) an open ticket that claims durability and whose sends are recorded is covered by `io`.

*A leader's tickets sit behind a sent claiming ticket.* The last durability-claiming ticket before a leader's
sends is its campaign, whose sends are recorded; by R1 it is covered, and so is everything before it (the
`dep`s are monotone). No boundary row at `establish_leader` is needed, and no label of the tickets a
multi-segment step opens: those tickets are sent at the step (`hold` none), which is all the argument uses.

| step | statement | status |
|---|---|---|
| S2 | `claims(o)`: the label is one of `may_raise_term`'s and the ticket writes something. Spec lemma: any other action keeps a follower a follower | done (`keep.rs`) |
| S3 | (LC) the last open claiming ticket has its sends recorded, or the node is a follower. Kept centrally: a claiming ticket is recorded with `hold` none or leaves the node a follower (a grant, a follower's append); a non-claiming one keeps a follower a follower | done: `keep_ok` is a clause of `log_ok`; every site but one proved its part unaided (`ghost_accept_comps` needed "an io is accepted" as a precondition and rlimit 40) |
| S4 | (PS) an open ticket that is sent at its step (`rel` none), has sends, is not claiming: every open claiming ticket before it has a claiming ticket with recorded sends between it and the ticket. From LC when it is recorded by a node that is not a follower (the leader's sends) | done, same clause. Plain = sent at the step, with sends, a label outside `may_raise_term` and not `ShareCommit` |
| S5 | ticket level: `theorem_plain_kept`, under R1 no claiming ticket before a plain one is uncovered by the durable io | done. The message-level statement over `restart_cert'` goes with S6 |
| S6 | `restart_ok`, `ghost_restart` and `lemma_restart_demoted` over `restart_cert'`: row (i) becomes R1 and the residue | **done 2026-11-12**. `restart_cert` is `view_upto(k0, keep_count(k0, io))`; `restart_ok` no longer assumes "every message sent is certified": it assumes the crashed incarnation's `ahead_ok` and `keep_ok` (invariants, proved), R1 (`out_claims_durable`) and `residue_ok`; `Engine::lemma_restart_sends` (from `keep::theorem_restart_sends`) gives the old row. Nothing else in `restart.rs` changed |

**State after S6.** The leader's eager sends and its batch are out of the assumed row. What `restart_ok` still
assumes of the sends: R1, and the residue's four kinds. The early vote refusals are in the residue only because
the certificate is still a prefix: appending the released early tickets after it (they have `ahead_at`) removes
them (next). Local, whole crate: 9,088 verified, no trigger notes.
**S7 (done 2026-11-12): the released early tickets are in the certificate.** `restart_cert` is now
`keep_log(k0, io)`: the kept prefix with the group of every released early ticket after it appended
(`with_early`). An early ticket writes nothing and has `ahead_at`, so the result is a legal closed log with the
prefix's state (`lemma_with_early`), and nothing else in `restart_ok` moves. The vote refusals leave the
residue, which is now: the snapshot refusal, a follower's sends at the step that write nothing (an append
refusal, the snapshot reply), the pre-vote's commit share. Local, whole crate: 9,090 verified.

**Gate.** S1–S5 at `187669ea`: six jobs green, rolling 9,082 verified / 0 errors (2026-11-12). S6 at `15bde16a`: six jobs green, rolling 9,089 / 0. S7 at `9082b02d`: six jobs green, rolling 9,091 / 0.

**Residue (stays assumed, each named).** A ticket held on an io (`rel` some) that is released ahead and is not
a vote refusal: the snapshot refusal (`snap.rs:158`). A follower's send at the step that claims nothing: the
pre-vote's `CommitInfo` (`vote.rs`, `LShareCommit` at commit 0). Both depend on the term only and belong with
the early tickets once `can_mark` is widened from `RejectVote`. The snapshot-install reply (`snap.rs:664`) is
recorded at the step while the host holds it on the snapshot's cursor; its label claims durability, so R1
covers it, which is what the host's condition says.

**The residue, kind by kind (2026-11-12).**

| kind | what its guard reads | can it join the early tickets |
|---|---|---|
| snapshot refusal (`install_stale`) | the term only; no write; the reply carries the term. The same shape as a vote refusal | yes, optional: the label `InstallSnapshot` also has the installing branch, so `can_mark` would add "the snapshot's term is below the term". About ten lemmas of `ahead.rs` generalise from "the label is `RejectVote`" |
| pre-vote's commit share | the term only | not provable: it is sent at the step and waits for nothing, and a follower may send it right after a step down whose vote is not saved yet. This is the code's behaviour, not a gap of the proof: a pre-vote message carries the new term before that term is durable. It changes no state at the receiver, so it is harmless to the protocol, but it is an exception to "a message sent belongs to an action a restart keeps" |
| append refusal without a cut | the log (whether the previous entry matches) | no: not a function of the term |
| snapshot-install reply | recorded at the step; the host holds it on the snapshot's cursor | a modelling residue; its label claims durability, so R1 already speaks for it |

**O12-4, the wording (done 2026-11-12, this section).** Three statements the paper and the other documents
should use, in place of "a step is verified when it is recorded" and "every message sent is certified":

1. *At a step* the code reports what it wrote and what it will send, and the proof establishes the ticket's
   invariant: the group is its labelled action from the state the certified log and the open tickets before it
   reach (`segment_ok` at `view_upto`). *At a close* the group joins the certified log, and that the certified log
   is a legal execution is proved there, from the invariant at index 0 (`lemma_segment`). The check is made at
   the close against the closed log; the reasoning it uses was done at the step.
2. *A permission is a ticket*: the messages (destination and every field) and the io whose flush releases
   them. A send is checked against it twice: when the ticket is opened (the message is an output of the
   action) and when the host releases the held reply (its view is the ticket's message,
   `theorem_respond_release`).
3. *At a restart* the certified log is the open tickets up to the first that claims durability and that the
   disk does not cover, then the vote refusals released since. Every message sent before the crash is in it,
   given (R1) the host sent a campaign's request after the vote was saved, and the residue above.
   `restart_ok`'s other clauses (the disk agrees with the certificate's state) are read against this longer
   certificate: it may hold a leader's entries the disk does not, which `LRestart` cuts.

**The negative cases (2026-11-12; `coupling/negatives.rs`).** A reviewer's question: checking each message
against a permission is weaker than showing that all of them fit one legal execution; six ways it could fail.
A ticket is a recorded transition (its writes and its exact list of sends are one action from the state the
certified log and the earlier open tickets reach, and the next ticket starts from its post-state), which
answers most of them; four are now theorems, verified with the port:

| case | answer | where |
|---|---|---|
| 1. two permissions for incompatible results | after a grant to `a`, no group is a grant to `b ≠ a` at that term, closed or not | `lemma_no_second_grant` |
| 2. a permission that admits both outputs of a choice | a group that answers a vote request sends exactly one reply, granted under `GrantVote`, refused under `RejectVote` | `lemma_vote_reply_is_one` |
| 3. a reply justified from a state that is not its place in the history | a refusal carrying another term than the state's is not a legal group | `lemma_no_stale_refusal` |
| 4. open tickets missing from the composition | the composition theorem reads the certified logs; the sequential view is a certificate too (`lemma_node_cert`). Being changed elsewhere, not here | — |
| 5. the check at the send | the Engine does no io: it queues commands the host runs after the handler returns, and a held reply is checked again when released (`theorem_respond_release`). Rests on that structure | — |
| 6. a state-only step outside the specification | a group that would move the commit index beyond the log is not a legal `AdvanceCommitIndex`; an unrecorded change breaks the coupling every handler ends with | `lemma_no_commit_beyond_log` |

**Open, of case 2: occurrences.** The match of the Engine's output to the log is membership (`cmd_ok`: the
command's message is recorded in the view), not a count: the same message sent twice by the code passes. Sound
for a network that may duplicate and reorder, which is the model here; tracking each recorded send against one
command would restate `wire_ok` over positions and touch every command proof. The held replies
are the exception: a ticket's sends are released once.

*Form reached with A20-7 (2026-11-13, on `main` at `be2e68e9`; `../raftrs/roadmap.md`, A20-7, "Occurrences").*
The replies (vote, the three append replies, snapshot) are positional: the reply a step hands out is a send
in that step's own suffix of the view, one reply per step, so the map from handed-out replies to sends is
injective and keeps the order. It is the conjunction of the per-step statements, not one invariant over the
output queue. Still membership: the vote requests (`wire_ok`), the replication streams and the heartbeat
workers; a stream may send a request it built more than once, so membership is their natural form. With the
duplicating, reordering network of the specification nothing more is needed; the item is closed at this form.

### 0.6 O13: the run theorem for runs with a restart (started 2026-11-13, branch `openraft`)

**The gap.** `theorem_exec_openraft` (A20-7) covers runs without a restart: a node's view grows by extension
from call to call, and the run model (`protocol/ghost_log_exec.rs`) reads that. A restart replaces the view by
`keep_log(k0, io)` followed by the restart's own segments (`LFlush`, `LRestart`): a subsequence of the old view's
entries, in order (the kept prefix, then the groups of the released early tickets), not a prefix of it. O12-3
proved what the restart keeps; this step puts it under the run theorem.

**The model.** A node's run is a sequence of calls; a call is a step or a restart. Each call comes with the
positions of the old log it keeps (`keep[c]`: every position for a step, `keep_pos(k0, io)` for a restart), so
every entry of the final log has a birth call (`born`), traced back through the restarts. A segment's stamp is the
start of the call that bore its first record.

- C1 holds because the kept positions are increasing: births do not decrease along the log.
- C2, receiving side, as before: a `Recv` of the final log stood in the log right after its birth call, where
  the receive half of IOMatch reads a message handed in by then.
- C2, sending side, is the exposure rule: the message a call handed out and the network delivered is recorded in
  the sender's *final* log, at an entry born no later than that call. Without a restart this is the send half of
  IOMatch. Across a restart it needs the restart to keep the position.

**What is assumed at a crash** (the rows, each about the crashed incarnation's ghost log `k0`):

| row | statement | status |
|---|---|---|
| R1 | an open ticket that claims durability and whose sends are out is covered by the durable io | as O12-3 (K row 28 at the crash) |
| R0 | a message that left the node stood, at some call boundary after the call that handed it out (when the host sent it), in the view at a position that was *out* (in the certified log, or in an open ticket whose sends are recorded) and that was recorded no later than that call | new, explicit; the host's sending rule. It was implicit in O12-3's reading of `raw_recorded` as "sent". The host sends a message a step hands out for sending at once after the step, and a held reply only after the flush report that releases its ticket (the premise of `theorem_respond_release`). That the position is still out at a later crash is proved (O13-6), not assumed |
| residue | no ticket beyond the kept prefix is out, has sends, and is neither claiming, plain nor early | O12-3's residue, by position instead of by message: the membership form lets a second, later record of the same message stand in for the dropped one, which C2 cannot use |

**Why by position.** Membership is not enough for C2: if the ticket through which a message left were dropped
and a later ticket recording the same message kept, the receiver's segment could be stamped before the only
emitting segment left in the sender's log. So the restart theorem is restated per position: under R1, the
residue row and `keep_ok`, every out position that holds a `Send` is one of `keep_pos(k0, io)`.

**Steps.**

| step | content | status |
|---|---|---|
| O13-1 | library, `protocol/ghost_log_crash.rs`: `CrashRun` (a `NodeRun` with `keep`), `kept_ok`, `born`, monotone births, the trace of an entry to its birth boundary, `theorem_crash_run_ok` (`run_ok` for the birth stamps, given the exposure of every delivered message) and `theorem_crash_run` (with A18's schedule) | **done 2026-11-13** (`144e8261`): 12 verified. The exposure rule is a premise of the library theorem (`exposed`, in `cnet_ok`); an instance proves it |
| O13-2 | `coupling/kept.rs`: `out_at`, `keep_pos`, `keep_log` is the old view read at `keep_pos` (`reads_at`, `lemma_keep_pos`), `residue_none`, `theorem_out_kept` (every out `Send` position is kept) | **done 2026-11-13** (`213cbeeb`): 13 verified |
| O13-3 | `restart.rs`: `ghost_restart` also ensures what the run reads (the view continues `restart_cert`, records no receipt past it; the universe and the constants stay) | **done 2026-11-13** (`8d5c4d01`) |
| O13-4 | `exec_bridge.rs`: a run with restarts as a `CrashRun`, the exposure from R0 and O13-2, `theorem_exec_openraft_crash` | **done 2026-11-13** (`8d5c4d01`, `b3c46852`): the module 29 verified. A call is `OrKind::Step` (`or_call`, as A20-7) or `OrKind::Restart(io)` (`or_restart`: what `ghost_restart` ensures, R1 and the residue row; `lemma_restart_or` derives it from `restart_ok`); `or_left` is R0, inside the network premise `or_cnet_ok`; `lemma_or_reach` carries a wire's record from the boundary after its call to the final view (a step keeps the position, a restart keeps it by `theorem_out_kept`); the theorem's conclusion is A20-7's, over the final views |
| O13-5 | documents (`contract-framework.md` §5.5, the S4 revision notes), gate | documents done 2026-11-13; gate below |
| O13-6 | R0 without its stability half. `kept::outs_stay(tl, r)`: every out position of `tl`'s view is out in `r`'s. It is a clause of `RaftState::raw_grows`, so every step's growth (`log_grows`, `log_grows_in`) carries it; proved once at the three ticket computations (`record_ticket`, `settle_tickets`, `extend_tickets`) from two lemmas: a recording, a release or a mark keeps the old tickets at their places with their recorded sends (`lemma_outs_front`), a close certifies the leading tickets (`lemma_outs_closed`). A restart keeps an out position that holds a send inside the new incarnation's certified log (`lemma_restart_keeps`). R0 (`or_left`) then speaks of one boundary, the one at which the message left, with no mention of a crash; `lemma_or_reach` carries the position to the final view. `out_at` is opaque: the clause costs one atom per position | **done 2026-11-13** |

**Local check (2026-11-13).** Whole crate with the rolling shim (0.2026.10.18) at the default rlimit, at
`8d5c4d01`: 9,235 verified, no trigger notes; the one failure is smoltcp's `Assembler::add_at`, which fails the
same way on `main` with this invocation and passes in the gate.

**Gate green** at `57ee0e03` (2026-11-13: format, test, lint, rolling 9,238 verified / 0 errors, drift, mako; no
trigger notes; logs `~/gate-logs/o13-57ee0e03`). With O13-6, **gate green** at `ba267f69` (2026-11-13: the six
jobs, rolling 9,243 verified / 0 errors, no trigger notes; logs `~/gate-logs/o13-ba267f69`). Merge is the user's
decision.

**Negative controls** (scratch copies, not committed). (a) `assert(false)` after the library theorem's call in
`theorem_exec_openraft_crash`: fails. (b) `or_restart` without the residue row: `lemma_or_reach` no longer
verifies. (c) R0 without "the position is out": `lemma_or_reach` no longer verifies. So the theorem uses both
rows and its premises are not contradictory on their face.

Rerun on the final form (after O13-6, at `32d43898`): (a) the assertion fails; (b) without the residue row
`theorem_out_kept`'s precondition is not met in `lemma_restart_keeps`; (c) a step without `outs_stay`:
`lemma_or_reach`'s postcondition is not proved.

**What the theorem does not say.** (1) R0 is the host's sending rule; the loop that sends
(`RaftCore::send_satisfied_responds` and the runtime's command executor) is not ported, so it stays a contract
row. (2) The residue row excludes a crash after one of the four residue kinds left behind an uncovered claiming
ticket (§0.5); the pre-vote's commit share among them is the code's behaviour, not a gap of the proof. (3) The
theorem is over the final views: a segment a restart dropped is not an event of the run, and no message of it
was delivered (R0, R1 and the residue row are what make that so).

### 0.7 O14: certified before sent (2026-11-14, branch `openraft`)

**The rule.** For every message: (1) the segment it belongs to is certified; (2) its `Send` is recorded in the log;
(3) it is handed out. Each step is guarded by the next one's interface:

| interface | precondition | what it keeps |
|---|---|---|
| the log's record | the event is in the ticket's permission; if the event is a `Send`, the ticket is certified | the log is legal |
| the send interface | the message stands in the log as a `Send` | the I/O record matches the log (IOMatch), at the send |

A state change may be recorded before the certification; an action without a message is certified before its
close. The certification is a step of its own: the close proves nothing about the action.

**In the port.** Steps (1) and (2) are one call: a group is recorded whole (`record_segment_if`, `tl_group_open`),
and that call requires the group to be its action from its place (`segment_ok`). So the record interface already
has both properties, and the rule is about the order of that call and the hand-out.

- *The send interface* is `EngineOutput::hand_out(state, cmd, Ghost(m))`: it requires `msg_cert(*state, cmd, m)`
  (`m` is the command's reading and is recorded in the view). `push_command` and `prepend_command` now refuse a
  command that carries a message (`net_cmd`: `SendVote`, `SendPreVote`, `Respond`), so no message enters the
  queue another way.
- *What was already in order:* the follower's append reply (`append_entries` records before
  `handle_append_entries` queues the reply) and every reply returned as a value (`handle_vote_req` records before
  it returns). The streams' requests and the heartbeats are built from recorded sends (`stream_sent`, `hb_sent`).
- *What was reordered* (ghost code moved before the hand-out; no executable statement moved):
  the campaign's vote request (`do_elect`: `LFlush` and `LTimeout` recorded first; `lemma_campaign_req`), the
  snapshot-install reply (`ghost_snap_install` first), and the stale-snapshot refusal, which `accept_vote` queues:
  `ghost_snap_stale` is called before `accept_vote` with the refusal's condition read off the state before the
  call (`cond`; when it is false nothing is recorded and the Engine is as it was), and `accept_vote` takes the
  refusal's message as a ghost argument.
- *The exception:* a Pre-Vote request (`SendPreVote`) is not a message of the specification; `msg_cert` asks
  nothing of it. The same exception as O12's.
- *Membership, not position.* `msg_cert` says the message is recorded in the view, not that it is recorded in the
  current step's own segment: the interface does not know where the step began. The per-step contracts state the
  position (`sent_from`, A20-7).

**Not done here.** The queue has no lifetime I/O record (the messages handed out so far): the run theorem's
`outs` are still tied to the queue by the step contracts, not by a record the interface maintains.

**Status.** Modules `engine_impl`, `engine_output`, `vote_handler`, `coupling::{snap, view, vote}` at the default
rlimit: 139 verified, no trigger notes. **Gate green** at `5ed96aac` (2026-11-15: format, test, lint, rolling 9,246
verified / 0 errors, drift, mako; no trigger notes; logs `~/gate-logs/o14-5ed96aac`). Not merged.

### 0.8 A21-2: the ticket history behind an interface (2026-11-15, branch `log-handle`)

`GhostState::tl` is a `Tracked<TlHandle>` (`coupling/tlh.rs`: the rule, and the handle the common
`guarded_resource!` of `src/protocol/ghost_log_handle.rs` defines for it; the account is in
`docs/ghost-log/raftrs/roadmap.md` §3 A21). The code no longer assigns the ticket
history: it changes by `update` (the three writers; the rule is "`tl_ok` kept, and the view, the certified log,
the recorded and owed messages and the out positions only grow"), by `rollback` (the snapshot refusal that did not
happen) and by `reset` (the restart). What the user's four classes of ticket-map invariants ask (ticket and
segment correspond; recorded events within the permission; certification status; pending events and the close) is
`tl_ok` and was already kept by every step; every change of the history now has to show it (`tl_rule_step`), so no step
can leave it, also not between its two ends.

### 0.9 The ticket library: GroupValid and LogLegal named apart (2026-11-20, branch `ticket-predicates`)

A reorganisation of the library, no change of strength, asked for so that a reader can point at one definition
per predicate of the paper.

- **Before.** `group_holds = group_shape_ok && action_holds`; `path_ok` its recursion over the groups;
  `log_refines_from = sorted && path_ok && accounted`; `ticket_ok = log_refines_from && b.wf(h) && groups_opened`.
- **After.** `log_legal(s0, h, c)` (the action half: `legal_path`, `group_legal`); `group_valid_hist(s0, h)`
  (`sorted`, `shapes_ok`, `accounted`); `group_valid(s0, h, b)` (`group_valid_hist`, `b.wf(h)`, `groups_opened`);
  `log_refines_from = group_valid_hist && log_legal`; `ticket_ok = group_valid && log_legal`.
- **Which clause is whose.** LogLegal: `action_holds` only. GroupValid: ticket order, the groups' shapes
  (including `label_compatible` and the routing `dst_ok`), the accounting, the ledger, the openers. Routing is
  counted with GroupValid: it is a condition on the recorded sends given the label and the trigger, not on the
  specification's action.
- **Why two layers of GroupValid.** `theorem_tickets_refines_from` takes only a history, so the part the history
  decides (`group_valid_hist`) is separate from the part that needs the ledger.
- **The path taken: the fallback.** `path_ok` is kept, with its lemmas (`lemma_path_ok_insert`, `_concat`,
  `_append`), and `lemma_path_ok_split` proves `path_ok == (shapes_ok && legal_path)`. Redefining `path_ok` would
  have meant restating those lemmas twice over. The proofs that use the split: eight functions by a function-level
  `broadcast use` of `ghost_log_tickets_split::lemma_path_ok_is` (three in `ghost_log_tickets`, five in the
  bridge), the environment module by a module-level one. The lemma is in a module of its own because a module
  cannot broadcast, at module level, a lemma about its own recursive definitions (Verus reports a cycle); in the
  bridge a module-level use pushed `lemma_first_segment` over its limit, hence function level there.
- **Untouched.** `close_ok` (what a close owes) still says `path_ok` of the groups after the insertion; `th_ok`
  (`ghost_log_tickets_env`) still says `log_refines_from && book.wf`: it has no `groups_opened`, so it is not
  `group_valid`. The users (OpenRaft's `tl_ok`, Qdrant's `events.rs`, the relay) needed no change. The sequential
  log's definitions were not renamed; the correspondence is in `../verification-guide.md` §7.
- **Controls.** `scripts/ticket_predicates_negative_controls.sh`: LogLegal without `action_holds` fails at
  `lemma_path_ok_split`; GroupValid without `accounted` fails at `lemma_complete_accounting` and four other places.

### 0.10 A24: the I/O records (2026-11-21, branch `openraft-io`; phase 0, the design)

Why: `theory/contract-framework.md` §8.5. OpenRaft has no I/O record. The run theorems (`theorem_exec_openraft`,
`theorem_exec_openraft_crash`, `exec_bridge.rs`) take what each call was handed and handed out as free parameters
`ins` / `outs`, constrained per call by `or_call`: every `Recv` the call recorded reads one of `ins`, every one of
`outs` is recorded in the log. That is sound for the theorem: a run whose `outs` hold a recorded message that never
left only makes the network premise easier to meet, and the receiver reads a certified send either way. What it
leaves outside the proof is the instance: that a real run's `outs` are what the code handed out and its `ins` what
it was handed. That argument is in the step contracts (`recorded`, `sent_from`, `log_grows_in`), read by hand; the
records make it a statement.

**Where messages cross the verified code.** OpenRaft's Engine performs no I/O; it hands commands and return values
to a runtime that is not ported, and two kinds of task (replication streams, heartbeat workers) build and send
messages from the Engine's state.

| Route | Built by | Handed out through | Recorded in the log before? |
|---|---|---|---|
| vote request, Pre-Vote request, replies (`SendVote`, `SendPreVote`, `Respond`) | the Engine | the command queue, `EngineOutput::hand_out` (`msg_cert`) | yes (O14); a Pre-Vote request is not a spec message |
| replies as return values (`handle_vote_req`, `handle_pre_vote_req`, `append_entries`) | the Engine | the return value | yes (`recorded`, `sent_from`) |
| AppendEntries requests | a stream task, `StreamProtocol::next_request` (verified) | the stream's return value, after the Engine queued `Replicate` | yes, at some Engine state (`stream_sent`, trusted row 57) |
| snapshots | host code not in the port | after the Engine queued `ReplicateSnapshot` (`push_command`, not `hand_out`) | the spec's `LSendSnapshot`; to check |
| heartbeats | the carrier, `CoreProtocol::broadcast_heartbeat` | `HeartbeatWorkersHandle::broadcast` (trusted, a premise only) | yes (`hb_sent`, rows 59) |

Receive: the arguments of the Engine's handlers and of the carrier's `handle_notification` /
`handle_append_entries_request`. Each states `log_grows_in(.., allowed)`: the receipts it recorded are among the
readings of what it was handed (an upper bound); the append path states an equation on the log's receipts.

**Decisions (2026-11-21, with the user).** The shape is raft-rs's: verified code builds a message and hands it to
a network module that is not verified (the runtime, its stream and heartbeat tasks); the wrapper is where it is
handed over. What differs is that two verified objects hand messages over, the Engine and a replication stream.

1. *The send records are real hand-overs.* `EngineOutput::gsent` (`IoRec<Io>`, `Io = (destination, LRaftMessage)`,
   a component as the run model reads it) gains a command's message in `hand_out`, a returned reply where the
   handler returns it, a heartbeat where the carrier passes it to the workers. `StreamProtocol` has a record of its
   own, which gains a request's components where `next_request` returns it.
2. *A stream's hand-over is not a call of the Engine.* The run model needs no change for it: a component a stream
   hands out at time `t` was recorded by the Engine at some boundary reached before `t` (the stream reads the store,
   which holds what earlier calls appended: K row 57), so it can be counted with the call that ended at that
   boundary; that call ended before `t`, hence before any receipt of it. The run theorem over the records states
   this premise for the streams and instantiates the theorem that is there (whose `ins` / `outs` stay free).
3. *Snapshots* are built by host code: the port has only the Engine's command `ReplicateSnapshot`. No wrapper is
   possible in the port; it stays a host contract, stated as such.
4. *Receipts are read off the log.* A receive record in `GhostState` would break the thirty-odd frames that say
   "only the ticket history changed", and its content would be the log's receipts in any case (as quinn's). The
   run model's `ins` become the receipts a call recorded; `log_grows_in(.., allowed)`, which every step that is
   handed a message states, says they are readings of what it was handed.
5. *Fixed on the way*: the commented-out clause of `handle_install_full_snapshot`.

**Order.** (a) the Engine's record and the queue; (b) returned replies and heartbeats; (c) every step states the
send direction (`sent_gains` / `sent_same`); (d) the stream's record; (e) the run theorem over the records, with
and without restarts; (f) the checker (strict for the send direction), the lint, negative controls, the audit
index, the gate.

**As built (2026-11-22).**

- *Records.* `EngineOutput::gsent` and `StreamProtocol::gsent`, both `IoRec<(int, LRaftMessage)>`. Four functions
  extend one (`scripts/io_boundary_lint.py`): `EngineOutput::hand_out` (a queued command's message, to each of its
  destinations: a vote request to every rank, a reply to its asker, a Pre-Vote request to none, it is not a spec
  message), `Engine::handle_vote_req` (the reply it returns), `CoreProtocol::hand_heartbeats` (`hb_wires`, what
  the heartbeat events stand for), `StreamProtocol::next_request` (`stream_wires`, the components the follower may
  read the request as).
- *The steps.* All 28 state the send direction, checked strictly (`step_contracts.py`, `strict_io=['send']`): 12
  state `sent_same`; `handle_vote_req` and `broadcast_heartbeat` state the gain itself; 14 state
  `Engine::sent_step(pre, post)`: the record gained some `ws` and the log holds every one of `ws` to its destination
  (`outs_recorded`). `sent_step` is what a step that may or may not start an election can state (`startup`, the
  tick, a Pre-Vote quorum), and it is exactly what the run theorem reads.
- *The run theorems.* `theorem_exec_openraft_rec` and `theorem_exec_openraft_crash_rec` (`exec_bridge.rs`): a call
  is `or_rec_call`, which has no `outs`; what it handed out is `rec_out(a, b)`, the gain of the Engine's record
  between the two boundaries, followed by `sw`, what the node's streams sent during the call. `lemma_rec_call` turns
  `sent_step` into the old call's `outs_recorded`, and the theorems are the old ones at that `outs`. A restart
  hands nothing out and its Engine's record starts anew.
- *What stays a premise.* (i) `sw`: that a stream's requests are recorded in the node's view by the end of the
  call they are counted with (K row 57; `next_request` proves the gain and that they are recorded at the Engine
  state it read). (ii) The host drains the queue and sends what the commands say, nothing else. (iii) Snapshots:
  built and sent by host code. (iv) Receipts: `ins` is still a parameter of the run, bounded per call by
  `recvs_seq`; there is no receive record (decision 4).
- *Negative controls.* `scripts/openraft_io_negative_controls.sh`, nine (see its header). The first run found one
  statement too weak: the heartbeats' record was extended inside `broadcast_heartbeat`, whose contract said "the
  record gained the wires of *some* batch, each recorded in the log"; the empty batch meets that, so a record left
  unchanged verified while heartbeats went out. Fixed by a wrapper, `CoreProtocol::hand_heartbeats(events, e)`,
  whose equation names the batch it hands to the workers, and by the lint's `RAW` check: the workers' `broadcast`
  is called only there. The same kind of gap was closed in `hand_out`: its destinations were a free ghost argument
  (an empty list would record nothing); they are now fixed by the command's kind (every rank for a vote request,
  one for a reply, none for a Pre-Vote request).

**Phase 2 (2026-11-22, with the user): what the two ends record must agree.** Found while adding a receive
record. The run model's network premise (`net_ok`) asks that every component a node is handed was handed out by
its sender. With the sends read off the records, four kinds of component a receiver records are in no send
record: (1) a Pre-Vote reply, read as the responder's commit share at 0/0 (`prevote_resp_view`), while
`handle_pre_vote_req` stated `sent_same`; (2) the commit share a follower learns from an AppendEntries request
(`learn_recv`), while a stream's record holds the entry components only (`stream_wires`); (3) the read probe a
follower echoes (`echo_msg`, the request's read context `x`, K row 36), while the records carry `read_ctx: 0`; (4)
the read acknowledgement the leader reads (`ack_recv`), while the follower's reply record carries `read_ctx: 0`.
Nothing proved is false, but `theorem_exec_openraft_rec` and `_crash_rec` assume a network that real runs with
Pre-Vote, a commit learned from a request, or a linearizable read do not meet; the negative controls could not see
it (they check that a wrapper records what it says, not that it says all its receiver reads). Three steps:

1. *Send menus.* Each send wrapper records every component the physical message stands for at its sender: a
   stream's request, `stream_wires` + the commit shares up to its `leader_commit` + the read probes of the pending
   reads (the leader's eager sends, `sends.rs`); a heartbeat, `hb_wires` + the probes; the AppendEntries reply,
   its view + the echo's acknowledgement with the request's context (the carrier, after `ghost_ae_echo`); the
   Pre-Vote reply, its share.
2. *The receive record.* `EngineOutput::grecvd`; every entry that is handed a message records the precise
   readings of what it was handed (not the wider set a contract allows: a vote response is read one way, not
   both), and states `recvd_gains` and `recv_step` (every receipt it wrote is one of them). The run theorems take
   each call's `ins` from the record; the checker is strict both ways.
3. *Agreement.* Physical records `(peer, PMsg)` beside the component ones; a wrapper crosses both, the component
   record being the physical message's menu by construction. For the readings the payload determines (votes,
   Pre-Vote, the entry components, the reply's view, a higher vote) the two ends use one function, so the
   receiver's reading is the sender's by construction. The readings that depend on a node's own state (the term
   of a learned commit share, a read's context at either end) are an annotation of the physical message whose
   cover is a named row. Theorem: if every physical message handed in was handed out to it earlier with the same
   payload and a covering annotation (`pnet_ok`), then `net_ok` holds.

**Phase 2, steps 1 and 2 as built (2026-11-22).**

- *Send menus (step 1).* `handle_pre_vote_req` records its reply's share (it stated `sent_same`); `ghost_ae_echo`
  is a send wrapper for the read acknowledgement that rides the append reply (`echo_out`); a stream's request
  records `stream_menu` = `stream_wires` + the commit shares at its `leader_commit` (`share_wires`) + the probes of
  the pending reads (`probe_wires`), and K row 57 gains the clause that its `leader_commit` is the view's
  (`stream_commit_in`); a heartbeat records its probes too (`hb_wires_one`). Each is the leader's eager-send
  menu of `sends_ok`, so what the follower may read is in its sender's record.
- *The receive record (step 2).* `EngineOutput::grecvd`, `IoRec<(sender, LRaftMessage)>`. Eight functions extend
  it (`io_boundary_lint.py`): the Engine's five handlers that are handed a message (`handle_vote_req`,
  `handle_vote_resp`, `handle_pre_vote_resp`, `handle_install_full_snapshot`, `append_entries`), the carrier's
  `handle_notification` (a response the Engine is not handed, a stream's refusal, a progress or heartbeat
  acknowledgement), and the two helpers of the carrier's AppendEntries entry that write a receipt:
  `ghost_learn_commit` (the commit share, when the commit moved) and `ghost_ae_echo` (the read probe, when it
  echoes). The readings are in `coupling/recv.rs`; those the payload fixes use the sender's functions (`ae_comps`
  for both ends of an AppendEntries request). A vote response is read one way (`vote_resp_rx`), not the two a
  contract allows.
- *The steps.* Each states `recvd_gains` with `Engine::recv_step(pre, post)` (opaque: the record only grows and
  every receipt the step wrote is one of its gain) or `recvd_same`; the checker is strict both ways (28 steps;
  `take` lists the Engine's six entries that are handed a message and the carrier's `handle_notification`; the
  carrier's AppendEntries entry is `pub(super)`, called from its dispatcher, and states `recvd_gains` and
  `recv_step` all the same).
- *The run theorems.* `or_rec_call(a, b, sw)` requires `recv_step` as well, and `theorem_exec_openraft_rec` and
  `_crash_rec` read each call's `ins` off the record (`rec_ins`, `rec_cins`: the gain between its boundaries; a
  restart is handed nothing). `ins` is no longer a parameter of a run.
- *Readings that depend on state* (each is the receiver's reading under the condition its step records it under;
  step 3 names the rows that tie it to the sender's): the term of a learned commit share (B row 39), the read
  context `x` of an echo (K rows 36, 49), a stream's progress (K row 34) and a heartbeat's acknowledgement, which
  host code produces.
- *What it cost.* The carrier's AppendEntries entry went over its limit (the ticket library's `canonical` was
  instantiated 1.7M times in its context) while it crossed the record itself; the crossings moved into the two
  helpers that write the receipts, and the entry only chains their statements (`lemma_ae_request_recv`).
- *Controls* (`scripts/openraft_io_negative_controls.sh`, fourteen; the receive ones): a vote request unrecorded,
  a vote response recorded narrower than it is read, an AppendEntries request unrecorded, the commit share
  unrecorded, a run's call without `recv_step`.


**Phase 2, step 3 as built (2026-11-22): agreement.**

- *Tags, not a second record.* Each entry of the three records is `(peer, component, PMsg)`
  (`coupling/wire.rs`): the component with the physical message it belongs to. A physical record beside the
  component one would have needed a frame at every step and helper that keeps the records; a tag rides the frames
  that are there. The run model still reads the components (`proj`).
- *One reading function for both ends.* `pread(u, src, pm, r)`: a vote request is read as `vote_req_view`, a vote
  response with its voter's rank, a Pre-Vote reply as the share at 0/0, an AppendEntries request (a stream's, or a
  heartbeat's: no entries, at the event's matching, K row 58) as its components (`seg_comps`; the follower's
  `ae_comps` is the same function, `lemma_ae_comps_seg`). Anything else (an AppendEntries reply, a snapshot reply, a
  Pre-Vote request) has no payload reading (`PMsg::Other`).
- *The sender's half.* `sent_step` now also states that the gain is `closed`: for each message handed out, every
  payload reading of it is in the gain, to the same destination. The wrappers prove it: `lemma_cmd_closed` (the
  queue: a command's message is its one reading), `lemma_closed_one` (the returned vote and Pre-Vote replies),
  `lemma_stream_menu_closed` (a stream's request: its menu begins with the entry components), `lemma_hb_twires`
  (each heartbeat event: its entry-less component). The streams' premise in `or_rec_call` states the same of `sw`.
- *The receiver's half.* `recv_step` now also states `read_ok`: each reading of a physical message is one of its
  payload readings (`lemma_ae_trx_ok`, `lemma_recv_step_tg1`).
- *The rows.* A reading that depends on the receiver's own state is tagged with the row that ties it to its sender
  (`PMsg::Ann(row)`): the learned commit share (B row 39), the echoed read probe (K row 36), a stream's progress and
  a heartbeat's acknowledgement, which host code turns into notifications (K rows 34, 49), a refusal's higher vote
  (K row 44), a snapshot, built and sent by host code (K row 47). `scripts/io_boundary_lint.py` keeps the list
  (`ANN`: file, function, rows), so a payload reading cannot be moved to the rows unseen.
- *The theorem.* `theorem_exec_openraft_pnet` (`exec_bridge.rs`) is `theorem_exec_openraft_rec` with the premise on
  components (`net_ok`) replaced by `pnet_ok`: a physical message a call of node `i` was handed from `src` was
  handed out to `i`, the same message, by a call of `src` that returned before; and `ann_ok`: a row's reading is a
  component its sender handed out to it before. `lemma_pnet_one` proves `net_ok` from them: the receiver's reading
  is a payload reading of the message (`read_ok`), the sender's gain holds every payload reading of it (`closed`), so
  the same component was handed out, by the same call.
- *What `pnet_ok` asks of the host and the network*: authenticated delivery of the values unchanged (a
  `VoteRequest`, a `VoteResponse` with the responder the host names, an AppendEntries request's vote, previous id
  and entries), and the heartbeat worker's request built from its event (K row 58).
- *Not done*: the theorem with restarts (`theorem_exec_openraft_crash_rec`) keeps its premise on components. Its
  network clause also asks that the component left before a crash (`or_left`, about that component's ticket), which
  a premise on physical messages does not name.
- *What it cost.* `handle_install_full_snapshot` 40 to 60, with `lemma_sent_step_one` on both of its paths;
  `lemma_orc_kept` (the crash bridge) hides `Engine::coupled`, as `lemma_or_kept` does (the records' entry type grew
  its context). The first gate run failed on one function this step did not touch, `ghost_vote_req` (rlimit 200,
  not met at 800 either): the ticket library's `canonical`, a quantifier with two triggers over the log's entries,
  was instantiated 2.4M times there, as in the carrier's AppendEntries entry in step 2. The function hides
  `canonical` and verifies at 200 again. `canonical` is open in the library and can do this to any step that
  records several segments; making it opaque there is the durable fix (not done: it is shared by every case).
- *Controls* (`scripts/openraft_io_negative_controls.sh`, 16 verified and 3 lint): a stream's request with no
  entry components, a heartbeat with no entry-less component, a run's streams without closure, `recv_step` without
  `read_ok`, and the lint: an AppendEntries request's components tagged as a row's. Found on the way: two receive
  controls (8, 10) ended their replacement with a line comment that cut off the rest of the line; the syntax error
  was reported as ACCEPTED. They use a block comment now.
- *Gate.* `1cc021e4`: all green, 10,491 verified, 0 errors, 0 trigger notes; the 19 controls all rejected. Merged
  with `origin/main` (TiKV's records, the StateMatch formats) at `577d5a6b`: all green, 10,560 verified, 0 errors,
  0 trigger notes (`io_boundary_lint` keeps TiKV's listed crossings beside OpenRaft's raw hand-overs and row tags).
- *Against the log, in the library's form (2026-11-23, branch `iomatch-step`; theory/contract-framework.md §8.6).*
  `sent_step` is the library's `sent_among` (every component the send record gained is recorded in the log, to its
  destination) with the gain's closure; `recv_step` is the library's `recvd_among` (every receipt the step wrote
  reads a component the receive record gained, `rx_reads`) with `read_ok`. The old bodies stay as `sent_parts` /
  `recv_parts`, proved the same, and the proofs go through them. The step check (`log_io`) then found three steps
  that stated the gain without the log: `handle_vote_req`, `append_entries`, `broadcast_heartbeat`. Each had the
  facts in its contract (`sent_from`, the batch message map, `wires_sent`) and now states the predicate
  (`lemma_ae_recv_step`, `lemma_hb_sent_step`; a heartbeat's batch holds no read reply, `lemma_hb_wires_kind`).
  With that, the contract of every listed step gives the run model's `or_rec_call` as written. No executable line
  changed. Controls 16 (restated), 20 to 23 in `scripts/openraft_io_negative_controls.sh`.
  *Gate* on `7187e6af`: all six jobs pass, 10,594 verified, 0 errors, 0 trigger notes. *Controls* on the same
  commit: 23 of 23 rejected (three of them, 2, 8 and 10, by the function running out of its resource limit, not by
  a named clause). Logs in `~/gate-logs/iomatch-step-7187e6af`. Not merged into `main`.

## 0. Claims and the structure of the artifacts

**What the case study is for.**
1. **One abstract spec, a second implementation by other authors.** openraft gets its own copy of the Raft spec,
   safety proof and method layer (`src/protocol/RaftOR/`, user's decision 2026-10-05), widened for what openraft
   does; raft-rs's spec in `src/protocol/Raft/` stays frozen, so its finished proof is never disturbed. A
   spec-to-spec theorem (O9) then shows that every step of the raft-rs spec is a step of the widened spec. By
   transitivity raft-rs refines the widened spec too, and the paper can still say that one abstract spec is
   refined by two independent implementations: its answer to "was the spec tailored to the code?". O9 is also
   the abstraction check: an openraft-shaped tightening would make it fail.
2. **A bug story in live code.** openraft received a run of safety fixes in 2026, mostly reported by outside
   users: #1802 (commit without a quorum, latent since 2023 in every release up to 0.9.24), #1808, #1795,
   `cecb5de8d`, #1892, #2118; #2116 is still open (`../case-studies/survey/round7/consensus.md`, openraft
   section). Its core changed by about half since July 2026.
3. **Production use.** Databend's meta service (openraft `=0.10.0-alpha.29`), RobustMQ (0.9.24), hiqlite and
   Rauthy (0.9.25), CnosDB (0.9.18, dormant). All of them run the **adv** leader-id mode.

**Target claim**, two parts, as for raft-rs:

```
③c:     [the port of openraft's Engine and its protocol modules] refines RaftOR, the widened copy of the Raft
        spec (§2); N nodes under any causal schedule satisfy its safety invariant   ← full-strength proof
spec:   the raft-rs spec refines RaftOR (O9), so raft-rs's existing result carries over to RaftOR
bridge: port fidelity (diff-1 ledger + differential testing, including openraft's own engine tests)
```

**Shape.** openraft separates an `Engine` (synchronous, sans-IO, `step(event) → Vec<Command>`) from an async
`RaftCore` runtime that executes the commands. The Engine is the verified region; the runtime is the host, as
raft-rs's caller is. Two complications that raft-rs did not have:
- About 380 lines of protocol decisions sit in `core/raft_core.rs` (follower commit adoption at `:1689`,
  `handle_tick_election`, read admission, membership-change admission, `does_vote_match`, 13 direct writes to
  `engine.state`). They must be lifted into the verified region.
- AppendEntries contents are not built in the Engine. `Command::Replicate` carries only a `LogIdRange`; the
  async replication task (1,372 lines) reads the entries from the log store and sends them. E1 must therefore
  be stated at that task; for the first cut it is a host contract (K5, user's decision 2026-10-05).

**Sources, pinned.**

| Source | Version | Use |
|---|---|---|
| openraft | `main` at `49488dd5` (2026-10-04, `v0.10.0-alpha.36-6`), pinned exactly | the verification target (O1–O6) |
| quorum-set | 0.2.0 (2026-09-03; `Cargo.toml:40`; newest release) | holds `VecProgress` and the quorum sets since 2026-09; part of the verified region |
| openraft | 0.9.24 (and 0.9.25) | bug re-injection only (O7): 0.9.24 still has #1802 and #1808 |
| Our Raft spec, safety proof and method layer | `src/protocol/Raft/` (22.9K lines incl. the proof) | frozen for raft-rs; copied to `src/protocol/RaftOR/` in O0, and the copy is widened |

Why `main` and not 0.9.25: it is what the largest user is closest to (Databend runs alpha.29, 54 core commits
behind), and it is where the 2026 bugs were fixed and where new code lands (Pre-Vote 2026-06, joint quorum as
`Vec<BTreeSet>` 2026-06, read queue 2026-08, single-step `append_membership` 2026-08, `quorum-set` 2026-09).
Core churn is falling (35 commits in July, 18 in August, 9 in September); the exact pin removes it from the
proof. 0.9.25 is the fallback if `main` becomes unstable.

**Size of the verified region** (non-blank, non-comment code lines; `*_test.rs`, `tests/`, `testing.rs` and
`#[cfg(test)]` items excluded):

| Part | Lines |
|---|---|
| Protocol modules: `engine` 3,123, `raft_state` 1,034, `vote` 744, `progress` 533, `membership` 485, `proposer` 308, `log_id` 300, `entry` 337, `utime` 134, `node` 83, `change_members` 81, `log_id_range` 43, `quorum` 3 | 7,208 |
| `quorum-set` 0.2.0, the part openraft uses (`progress/`, `quorum/`, lib) | 700 |
| `raft_core.rs` protocol slice (the decisions listed above) | 378 |
| Read queue (`core/linearizable_read`, `raft/linearizable_read`) | 457 |
| **Verified region** | **≈ 8.7K** (raft-rs: 7.3K) |
| Boundary types named by the core (`type_config`, messages, errors, config, storage traits, replication types), as shims | ≈ 1.5K of 2.7K |

Without a cut, the import closure of `engine/` is the whole crate (21.9K lines), because `raft_core` pulls in
the runtime, replication, storage, metrics and network.

## 1. Progress

| Phase | Content | Status |
|---|---|---|
| O0 | Copy the spec, safety proof and method layer to `src/protocol/RaftOR/`; widen the copy for the first cut (S2–S8, including persistence, restart and leader restore); safety proof of the copy | **Copy done 2026-10-05**: `src/protocol/RaftOR/` = `src/protocol/Raft/` with its crate paths rewritten (216 references), `raft_transpile.toml` left out; verifies unchanged on the pinned Verus (441 items, 0 errors, 0 trigger notes, 1 min 38 s). Widening: **S2–S7 and S8-1 done 2026-10-05** (`../spec/openraft-spec.md` §1; S6 = the accepted prefix, a new state field, invariant and commit range; S7 = the read index as a parameter, prefix acknowledgements; S8-1 = the durable and sent prefixes, `LFlush`, the self-count rule and the three invariants a lossy resume needs). **S8-2 done 2026-10-05**: `LRestart` (a crash keeps the durable prefix and the saved committed index; a leader resumes under `sent_len <= durable_len`), the ghost term log redefined as the leader's published prefix, `ResponsesAgree` on the durable prefix, the abstraction on the ghost committed log; T1 (no append or snapshot to oneself) in the packet invariants: the copy's one tightening, accepted by the user 2026-10-06 (O9 shows raft-rs never takes the self-addressed step); K13 (the saved committed index) recorded as boundary row K13 (user decision 2026-10-06). **O0 complete**: 530 items, 0 errors, 0 trigger notes on the pinned and the rolling release |
| O1 | Port compiles in-crate, verbatim (A1 analogue) | **Done 2026-10-05** (`port-audit.md`). O1a: the tier, quorum-set, the boundary types and the runtime-trait crate seeded from the pinned sources into `src/ports/openraft/`; O1b: the protocol decisions of `raft_core.rs` (23 items, 742 original lines: commit adoption, election timing, read admission, membership-change admission, vote matching, local I/O and state-machine results, plus the leader-handler and write helpers they call) lifted by name into the carrier `core/protocol.rs`, with the read queue seeded. 186 seeded files, 24,021 original lines, 92.2% verbatim; 26 port-own files; the whole port is regenerated by `scripts/port_seed_openraft.py --force`; `verus --no-verify` builds the crate with 0 errors |
| O2 | Inside `verus!`, exec obligations discharged (A2 analogue) | **Done 2026-10-06: the whole region, the lifted carrier included, is inside `verus!` and verifies — 708 items, 0 errors, 0 trigger notes on the pinned and the rolling Verus** (`port-audit.md` §8 the region and the Verus limitations, §9 the obligation inventory and how each kind was discharged; the trusted base of O2 is listed at the end of §9.1; step 4 = TO3, the handler borrow rewrite, §9.2: handler methods are associated functions over the Engine's fields, so that Engine-level facts can enter the handlers in O3/O4; step 5 = the carrier inside `verus!`, §9.3: its host bookkeeping (read queue, responder queue, runtime flags, stats) opaque with trusted operations; 81.3% verbatim) |
| O3 | Panic-freedom and the core's structural invariants (A5 analogue) | **Done 2026-10-07 (merged from `openraft-o3`)**: 724 verified, 0 errors on pinned and rolling, no auto-chosen triggers. Every routed panic site is discharged; `Engine::wf` is required at every entry point and preserved along the election and leader-establishment paths; protocol-level facts inside the handlers are 27 numbered boundary rows (B/K/S, `port-audit.md` §10.2), to be discharged by O4. The remaining entry points' `ensures self.wf()` moves to O4 by the user's decision (O4's per-step proof of the coupling invariant includes it) |
| O4 | Instrumentation and coupling: the ghost log, views, E1; every action closes (A3 analogue) | **In progress (started 2026-10-07)**: design `coupling.md` (ghost state on `RaftState`, the shadow log for the entries the Engine does not hold, `enc` terms, the grant record, E1 on commands, two committed indexes, certificates; steps O4-1…O4-7, about five weeks); also takes over from O3 `ensures self.wf()` on the non-election entry points and the 27 boundary rows. **O4-1 done 2026-10-07** (scaffolding: `src/ports/openraft/coupling/`, the base case `ghost_init`, the diff-2 lint for openraft; 742 verified, `coupling.md` §8). **O4-2 done 2026-10-07**: the election path end to end (campaign, vote request and response, Pre-Vote, establishment with the blank entry; 790 verified; boundary rows 30/31 and pending rows 2–5 open, `coupling.md` §9–§10); new step O4-Q (`VecProgress`'s quorum soundness) before O4-3. **O4-Q's election half done 2026-10-07**: `VecProgress`'s invariant is proved (update, construction) and carried by the candidate; the tally's `true` answer is the spec's majority, so boundary row 30 shrinks to the static-voters gate (815 verified); the leader's half goes with the commit rule in O4-3 **O4 done 2026-10-08** (exit reached: every Engine entry point and carrier method requires and ensures `inv`; the read path S7 coupled end to end, O4-7 R1–R4; snapshots and purge O4-5; restart and leader restore O4-6; 962 verified pinned and rolling). Open rows: K rows 28–50 (host contracts), B rows 37–40, 47, 51 and the snapshot cursor row, F-O2 (witnessed), F-O3 (candidate, K row 49). |
| O5 | Composition: N node certificates + a causal schedule ⇒ safety (A4 analogue) | **Done 2026-10-08** (`src/ports/openraft/compose_bridge.rs`): `lemma_node_cert` (an Engine holding `inv` certifies its ghost log, the constants the cluster's: the static universe as the index space, the initial configuration a non-empty subset of it (O8-4; all of it before membership changes), the rank as the index); `theorem_openraft_safety` (N such Engines over one universe, any causal schedule ⇒ `RaftSafetyInvariant` after every step, from RaftOR's `theorem_compose_safety`); `theorem_openraft_read_output` (every read the leader answers names a ready read of the cluster with that context and index, linearizable: raft-rs A13 F2's local half), with `ghost_read_answer` leaving the witness segment (`local_read_seg`) and the witness surviving growth. 974 verified pinned and rolling. |
| O6 | Fidelity and cost: differential testing, benchmarks, a runtime running the verified Engine | **First item done 2026-10-07**: openraft's own unit tests run against the port (`scripts/openraft_tests/run.sh`): of the 411 tests of the verified region, 343 run, 336 pass, 7 fail by design (they expect a run-time check the port proves instead), 68 cannot run (other type configurations, removed generic APIs, async runtime; `port-audit.md` §11). **Differential harness and cost done 2026-10-09** (`scripts/bench/openraft/diff/`, `port-audit.md` §12): one simulated cluster compiled against the pinned original and the port, at the boundary `RaftCore` calls; 224/224 runs byte-identical (3 and 5 nodes, drops, partitions, crash-restart, pre-vote, reads, external commands, transfer leader, snapshots with purge, transmission, install and restart); the port's protocol code costs 0.97–1.07 of the original's in the simulation and 0.90–0.99 on openraft's `leader_append_entries` benchmark. Not covered: membership changes, the lossy crash, the lifted request builder beyond its completion rule (§12.2). **Runtime host done 2026-10-09** (`scripts/bench/openraft/fork/`, `port-audit.md` §13): a fork of the pinned workspace whose `openraft` crate is openraft's runtime (`RaftCore`, replication, heartbeats, state-machine worker, storage helper, `Raft` API) over the verified port mounted verbatim (runtime monomorphized to `C`, 81 adapter edits at changed call sites); it runs openraft's `benchmarks/minimal` workload at 0.96–1.08 of the original's end-to-end throughput. Not done: openraft's integration tests on the fork (option B: memstore and the tests need the same monomorphization) |
| O7 | Bug re-injection: the 2026 bugs put back, each flagged by a named obligation | **Dropped (user, 2026-10-09)**: the line found new defects instead (F-O1 flagged by the verifier, F-O2 witnessed, F-O3 at K row 49), which is the stronger evidence; the table in §4 stays as a record of what each would hit |
| O8 | Membership changes: S9 (configuration as a function of the log), the gate lifted | **Started 2026-10-09** (§4 O8; K8 deferred, F-O4 witnessed after the verifier flags it): 8–11 weeks; motivated by candidate F-O4 (`change_membership` without the own-term barrier from a joint parent). O8-0, O8-1, O8-2 done 2026-10-09 (RaftOR with S9 verifies, 674 items, pinned and rolling); O8-3 and O8-4 done 2026-10-10 (coupling.md §2.13; F-O4 flagged at finding row 4; the harness's membership mixes 288/288 identical): O8-3a (a `SetConfig` entry applies unchecked, legality an invariant; `../spec/openraft-spec.md` S9 §4d) and O8-3a' (the knowledge rule at commit only, `EagerCommitted`; S9 §4e) done 2026-10-09, 705 items; O8-3b (the port's views and `mem_ok` under the gate; `coupling.md` §2.13) and O8-3c (quorums of the effective membership, boundary row 30 retired; no generic proof reads the gate) done 2026-10-09, whole crate 4238; O8-3d parts 1–2 done 2026-10-10 (the follower's accept, the snapshot install and the restart take configuration entries; `gate_log`'s no-change clause dropped; `coupling.md` §2.13); S9 §4f 2026-10-10 (the known-committed configuration entry, openraft's committed membership, as spec state; its invariant and the port's recordings; whole crate 4287); next O8-3d part 3 (the leader's batch, boundary row 33, F-O4's finding row) |
| O9 | Spec subsumption: every step of the raft-rs spec is a step of RaftOR (`raft-rs spec ⊑ RaftOR`) | **Done 2026-10-10** (`src/protocol/RaftOR/subsumption/`, `../spec/openraft-spec.md` §3): `theorem_subsumption` lifts every prefix of a clean raft-rs behavior to a valid RaftOR behavior ending in relation with its last state, `theorem_subsumption_safety` RaftOR's safety invariant at the lift; the state map keeps every raft-rs field and chooses RaftOR's four history variables along the way, `conf_eager = false`; each raft-rs step is one RaftOR step after an optional `LFlush`; the one hypothesis is T1 on the behavior (`clean_step`: no step addresses its own node). One non-widening found and reworked: `LStepAside` reset a follower's accepted prefix (S6 revised). 126 items, whole crate 4,422 on the pinned Verus, no trigger notes |

Planning done 2026-10-05 (this file); O0's copy and O1 landed the same day.

## 2. The spec: what openraft needs

Our spec admits most of openraft through views, as raft-rs needed V1–V5. Mapping of Engine entry points to
`LNextAtomic` (27 branches):

| openraft | Spec action | Status |
|---|---|---|
| `do_elect` | `LTimeout` | adv: widen (a term jump, below) |
| `pre_elect`, pre-vote request/response | zero-component messages; a refusal carrying a higher vote reads as `LShareCommit` with commit 0/0, the receiver takes `LStepDown` | view (raft-rs A7's device; B26 does not arise, no commit is attached) |
| `handle_vote_req` | `LGrantVote` / `LRejectVote` | view: `voted_for` becomes a ghost "granted at this term" record, because openraft's `vote` field is also overwritten by AppendEntries and adopted responses. Lease refusals fit `LRejectVote`, which is unguarded (B1) |
| `handle_vote_resp` | `LReceiveVoteGranted` / `LStepDown` | view |
| `establish_leader` | `LBecomeLeader` + `LClientRequest` (the blank entry) | as is |
| `leader_append_entries` | k × `LClientRequest` | as is |
| `handle_append_entries` + follower commit adoption | `LFollowerAppendEntries` (BR1/BR2), `LRejectAppendEntries` | widen ×3 (below) |
| heartbeat (no entries, carries committed) | `LSendAppendEntries` / `LFollowerAppendEntries` with no entry | as is, apart from commit adoption |
| `update_matching`, `try_commit_quorum_accepted`, `update_conflicting` | `LHandleAppendResponse`, `LAdvanceCommitIndex`, `LHandleAppendReject` | as is; the leader counts its own match only up to flushed entries, which is stricter |
| `install_full_snapshot` | `LInstallSnapshot` | widen: the reply's match may be any value in [index, commit'] |
| purge, trigger snapshot | none (the ghost log view of raft-rs A10) | view |
| `change_membership`, `append_membership`, `add_learner` | `LProposeConfChange` | outside the first cut (O8); a learner-only entry reads as a no-change entry |
| `refresh_server_state` | `LStepAside` | as is |
| `transfer_leader` | zero-component message + `LTimeout` | view; `elect_by_leadership_transfer` skips the voter check (K10) |
| reads (`get_read_log_id`, `handle_get_linearizer`, read queue) | `LReadRequest`, `LReadRecvAck`, `LReadAnswer` | widen (below) |
| `initialize` | `LLoadConfig` | view: entry 0 (the initial membership at `(0, initializer)`) is dropped from the view; exactly one node initializes (K2) |
| `startup` | `LRestart` (S8): the durable vote and log prefix survive; a node whose durable vote names it as committed leader may resume as leader only if its durable log holds every entry it sent under that leader id | widen (S8), in the first cut; K7 |

**Leader identity.** In **std** mode a `LeaderId (T, N)` is compared by term, and two ids of the same term and
different nodes are incomparable; the committed leader id is the term. In **adv** mode (the default, and what
every user runs) `(T, N)` is ordered lexicographically, and the committed leader id is `(T, N)`. adv allows
several leaders per term (`(T,1)` then `(T,2)`), but at most one per `(T, N)`. With a static universe (the
analogue of B34), `enc(T, N) = T·|U| + rank(N)` is an order embedding: the vote order, the LogId order,
`candidate_log_ok` and the commit check all become plain integer terms. **adv is standard Raft over ballots**,
ElectionSafety per committed leader id is our ElectionSafety on `enc` terms, and nothing in the proof that ranks
by term breaks. This corrects `../case-studies/survey/openraft.md` §4, which said ElectionSafety does not
transfer to adv mode. The one gap: `elect` jumps from `enc(T, M)` to `enc(T+1, self)`, so `LTimeout` must
accept any higher term, not only `current_term + 1`. std mode is then a different view function on the same
spec.

**Spec changes, by cost** (weeks of proof on the ~17K-line safety proof):

| # | Change | Why openraft needs it | raft-rs spec step still admitted (O9)? | Proof touched | Cost | In |
|---|---|---|---|---|---|---|
| S1 | Views only: std ghost vote, adv `enc`, Pre-Vote, transfer, blank entry, purge, initialization entry | — | — | none | 0 | O4 |
| S2 | `LTimeout` to any higher term | adv's term jump | yes (special case) | 19 uses of `current_term + 1` in the term/vote induction and message invariants | 3–5 days | O0 |
| S3 | A rejection may truncate at ≥ commit and echo `read_ctx` | the follower truncates at `prev` on a conflict; a conflicting heartbeat still acks the read clock | yes | ResponsesAgree, LeaderSelfAgrees | ~1 week | O0 |
| S4 | `prev < commit` counts as matching, the reply carries the segment end | `has_log_id` treats a prev below committed as present | yes | the H4 argument, `truncate_ok` | ~1 week | O0 |
| S5 | Snapshot reply match in [index, commit'] | the reply is `{vote}`, the leader records match = snapshot index | yes | `SnapshotPrefixOk` arms | 2–3 days | O0 |
| S6 | A per-node `accepted` prefix: the part of the log acknowledged to the current-term leader, reset on a term change; invariant `log.take(accepted) == term_log[current_term].take(accepted)`; a follower may commit up to it | under pipelining or a heartbeat at an old match, the follower adopts a commit beyond what this request carried, which `LLearnCommit` cannot absorb | yes (raft-rs's accepted = its matched prefix) | AcceptedAgrees, feeding into SCP | 1.5–2 weeks | O0 |
| S7 | Reads: `LReadRequest` takes any index in [commit, len] whose entry has the current term; answers are local only; `read_ctx` becomes a sequence number with prefix acks | the read index is `max(blank entry, committed)` and can be uncommitted; no `committed_at_current_term` guard; no ReadIndexResp; one ack covers every read queued before it | yes | ReadsBlocked, ReadyReadsOk, `ack_ok` | 1.5–2 weeks | O0 |
| S8 | Persistence, restart and leader restore in the spec (§2.1): a durable vote and durable log prefix per node, `LRestart` that keeps only the durable state, resume-as-leader guarded by "the durable log holds every entry sent under this leader id", `replicator_set` counting the leader only up to its durable index | **the leader replicates unflushed entries by design**, which breaks B45's premise; and leader restore is on by default | yes (raft-rs: durable = everything, restart = `LStepAside`) | `replicator_set`, `term_commit_quorum`, commit transfer / ARVote, SCP, plus restart arms in every induction | 3–4 weeks | O0 |
| S9 | Membership as a function of the log: a node's quorum configuration is the fold of its log to the last or second-to-last configuration entry, with at most one uncommitted | openraft's configuration takes effect on append and reverts on truncation; it commits a leave-joint entry under the new quorum before applying it and elects under uncommitted configurations; no view bridges this to raft-rs's apply-time rule | yes (raft-rs is the "second-to-last" case) | A9's chain and both certificate maps, ConfCommitted, L1/L2, the three-case `lemma_commit_transfer`, the read-side `ack_ok`; plus a shared-constituent lemma for the single-step path | 5–8 weeks | O8 |

**The rule for changes.** All of them are made in the copy, `src/protocol/RaftOR/`; `src/protocol/Raft/` is not
edited. Every change must be a widening of the raft-rs spec, which O9 checks once for all of them: if a change
cannot be shown to admit the raft-rs step it replaces, it is an openraft-shaped tightening and is reworked. Each
change is recorded with its reason in a new `../spec/openraft-spec.md`, in the style of `../spec/raft-spec.md`.

### 2.1 S8 in detail: persistence, restart and leader restore

**Why it is in the first cut** (user, 2026-10-05). openraft has two departures that are each reasonable alone:
the replication task sends entries that are submitted but not yet flushed (`replication/stream_state.rs`,
`get_log_id_range` reads `io_submitted`), and a node whose durable vote names it as committed leader restarts as
leader under the **same** leader id (`engine/engine_impl.rs:187`, `enable_leader_restore` defaults to true,
`config/config.rs:674`). Together they suggest a scenario, read in the code and **not witnessed**:

1. leader `(T, N)` writes entry 10 = X, sends it before the flush, and two followers persist it;
2. the leader crashes and loses X; it restarts as leader `(T, N)` with a log ending at 9;
3. it writes a new entry 10 = Y, whose log id `((T, N), 10)` equals X's;
4. a follower holding X sees the same log id, keeps X and reports a match at 10;
5. the leader commits index 10 on a quorum: Y on the leader, X on the followers.

Raft's Log Matching rests on "one log id, one entry", which this breaks. openraft's own documentation warns
about restore only for a stale state machine (`config.rs:565-580`); a search of its issues (13 hits for leader
restore) found no report of this scenario.

**How the spec models it.** A spec that admitted unconditional restore would not be safe, so the spec states the
safe general rule and lets the code try to meet it:
- per node, a durable vote and a durable log prefix; storage actions move the durable prefix forward (and
  truncate it with the log); a granted vote is durable when the grant is sent (K11 carries this to the code);
- sends may carry entries beyond the durable prefix (openraft's design, a widening);
- `LRestart(n)`: the node keeps its durable vote and durable log prefix, and its persisted committed index if any;
  it resumes as leader **only if** its durable log holds every entry it sent under its current leader id (a ghost
  record of the longest prefix sent); otherwise it restarts as a follower, which is raft-rs's `LStepAside` case;
- the leader counts itself in a commit quorum only up to its durable index (openraft already does this).

**What we expect.** At `startup`, the code restores without any check of what was sent. The coupling must prove
the resume guard, and on the reading above it cannot: the verifier should flag the restore path, and only then is
a witness written on upstream (the raft-rs rule, §4 O3). If the guard turns out provable (a protection we did not
see), the restore path is verified and the lead is closed. Either outcome is reported.

## 3. Scope of the first cut, and the boundary rows

**Gate for O1–O7** (configuration and API, not code edits, as raft-rs's gate):
- adv mode, one concrete type config (NodeId = Term = u64, Node = (), Batch = Vec, opaque payload);
- static voters from initialization; learner-only membership entries allowed; voter changes outside (S9);
- `enable_leader_restore` at its default (on, inside the gate; §2.1); `allow_log_reversion = false`, no
  `loosen-follower-log-revert`;
- LeaseRead outside (clock); ReadIndex-style linearizable reads inside;
- Pre-Vote, transfer leader, snapshots and purge inside.

**Boundary rows** (initial list; each becomes either a run-time check at the verified entry points or a stated
host contract, as raft-rs's B rows):

| Row | Content | Kind |
|---|---|---|
| K1 | Static universe: all node ids belong to the initial membership (rank space for `enc`) | caller contract (B34's analogue) |
| K2 | Exactly one node calls `initialize` | caller contract |
| K3 | Command executor: a completion is reported only after the IO is durable (the flushed cursor is coupled to the spec's durable prefix, S8); commands run in order except for postponement on `when`; entries in (applied, upto] stay readable until applied (the open #2116 breaks this last clause) | host contract, until the executor is ported |
| K4 | `handle_local_io` receives a flush only after the storage callback | host contract |
| K5 | The replication task (`replication/stream_state.rs`, async) sends, for each request, the leader's vote, a `prev_log_id` immediately before the first entry, exactly the leader's log entries in (prev, last], and a `leader_commit` no larger than the leader's committed index; in pipeline mode it also picks the next range itself from the submitted log id | host contract for the whole first cut (user, 2026-10-05); #1795 lives here, so it stays outside the claim |
| K6 | The leader's clock is monotonic (read-queue clock progress) | host assumption |
| K7 | ~~`enable_leader_restore` on (default); restart closes `LRestart` and resume-as-leader must meet its guard (§2.1)~~ [fix, F-O2, branch `openraft-fix`, 2026-11-02] dropped with upstream #2236 ported: no resume (`fixes.md`) | inside the gate since 2026-10-05. The **candidate finding** (a restarted leader reissues log ids that followers hold with other payloads) is expected to surface as an unprovable obligation at `startup` |
| K8 | `allow_log_reversion = false` | gate |
| K9 | LeaseRead out of scope | permanent (as raft-rs's B33) |
| K10 | A transfer-induced election checks voter status | to decide in O4 |
| K11 | SaveVote finishes before the next command runs (`vote_handler/mod.rs:215-222` states this assumption); with S8 this is what makes a sent grant durable | host contract. Upstream enforces it, given the storage contract (checked 2026-10-31, `contract-audit.md`): `run_engine_commands` awaits each command, `save_vote` is durable when it returns, and a reply waits on the vote's `IOFlushed` |
| K13 | The saved committed index a node restarts with covers every superseded configuration entry of its durable log (`LRestart`'s `superseded_conf_committed`), and a resuming leader's saved committed index is its current one. openraft reads its committed and effective membership off the last two membership entries of the log at startup, whichever its saved committed index says; `save_committed` is optional, so a host that does not save it (or whose save lags) has no restart step in the model until it raises the saved index to that entry (which is committed: `ConfCommitted`) | host contract (user decision 2026-10-06: recorded as a boundary row, `LRestart` unchanged; the alternative, a restart configuration read off the durable log itself, stays open for O8) |

## 4. Phases

The order is spec work in parallel with porting, then the "foundation" (exec obligations and panic-freedom),
then the ghost log and refinement, then composition, fidelity and the bug experiments.

```
O0 copy + widen RaftOR (S2–S8) ───────────────────────────────┐
O1 port compiles ─► O2 exec obligations ─► O3 panic-freedom ─► O4 log + coupling ─► O5 compose ─► O6 fidelity
                                                                                              └─► O7 re-injection
O9 raft-rs spec ⊑ RaftOR (after O0; redone after O8)
O8 gate widening (S9 membership, K8 log reversion) after the first cut
```

### O0: copy and widen the spec (parallel with O1–O3; 8–10 weeks, the critical path)
- Copy `src/protocol/Raft/` (spec, `refinement_proof/`, `ghost_log.rs`, `ghost_log_compose.rs`, 22.9K lines) to
  `src/protocol/RaftOR/`; the copy verifies unchanged before any edit.
- S2–S7 of §2, then S8 (§2.1). Start with S2 (adv), since the port is monomorphized to adv. S2–S7 are cheaper
  than first estimated (5–7 weeks), since no raft-rs re-verification follows each change.
- Exit: RaftOR's safety proof verifies with no `assume`; `../spec/openraft-spec.md` records each change with its
  reason and states the model-checkability review by inspection (as `../spec/timely-spec.md` did).

### O1: the port compiles (≈ 1 week)
- Vendor the pinned sources into `src/ports/openraft/` with a fetch script and a lock file, as raft-rs and
  Timely (`third_party/openraft.lock`, `scripts/fetch_openraft.sh`).
- Cut at the boundary: the protocol modules verbatim; the 37 boundary files as shims (Timely-style); the
  ≈ 380 decision lines of `raft_core.rs` lifted into a port-owned file. The lift is a new transformation
  (**TO1**), because a verbatim `raft_core.rs` drags in the 22K-line closure; it must keep statement order and
  be diffed against the original line by line.
- Shims for about ten crates (`tracing`, `validit`, `display_more`, `derive_more`, `anyerror`, `thiserror`,
  `openraft_macros`, `maplit`, `rand`, `quorum-set` vendored as source). The 33 `#[tracing::instrument]` and
  63 `#[since]` proc-macro attributes cannot be shimmed by `macro_rules` and are deleted (**TO2**). Six
  let-chains are rewritten for edition 2021 (T3).
- Exit: the port builds in-crate; the diff-1 ledger starts.

### O2: exec obligations (1.5–2 weeks)
- Monomorphize to the one config (T4, forced: Verus rejects the GATs in `RaftTypeConfig`, `Batch<T>` and
  `Responder<T>`; about 313 signature lines, against raft-rs's 31).
- `C::now()` (12 sites) becomes an explicit input through an `external_body` clock; the one `rand` site is host.
- Spec impls for the 8 hand-written `PartialOrd`/`Ord` impls (vote and leader-id orders), as pure additions.
- 158 iterator chains and 64 closures: T3/T6 where Verus rejects them (`position`, `slice::swap`,
  `sort_by` in quorum-set); VecDeque, BTreeMap/BTreeSet lookups and `impl Iterator` arguments already verify.
- **Main risk:** handler structs holding `&'a mut` fields into the Engine (10 structs, 29 fields). The probe
  compiled the pattern with a by-value receiver; two `&mut self` idioms failed. If this does not yield, a
  registered transformation (**TO3**) rewrites the handler borrow, keeping the call graph. *Outcome: the
  fields verified as they are, but no Engine-level fact can cross them; TO3 applied 2026-10-06
  (`port-audit.md` §9.2), call graph unchanged.*
- The `unsafe` repr cast in `log_id/std_log_id.rs:17` disappears with the adv monomorphization.
- Exit: every module of the verified region inside `verus!`, 0 errors on the pinned and rolling Verus.

### O3: panic-freedom and the structural invariants (2–3 weeks)
- 83 sites in the core (25 `unwrap`, 1 `expect`, 1 `panic!`, 7 `unreachable!`, 4 `assert!`, 45
  `debug_assert!`) plus about 10 in quorum-set become obligations; `abort` carries `requires false` (A5's
  rule; `debug_assert` counts as `assert`, since it is a stated invariant the code relies on).
- The invariants they need are the foundation the refinement proof reuses:
  - `VecProgress`'s descending order (the #1802 class: a broken order made the scan commit a value two of five
    voters held);
  - `IOProgress` monotonicity, accepted ≤ submitted ≤ flushed;
  - `membership_state`'s committed/effective relation, `leader_log_ids`, `RaftState::validate()` (the 16
    `validit::less_equal!` checks in 7 `Validate` impls become the type invariants);
  - the `Valid<T>` wrapper (about 47 writes through `DerefMut`) is reasoned about through its invariant.
- Rule kept from raft-rs: the verifier flags a site first, a witness on upstream comes after. Flagged sites go
  into a findings file with the raft-rs format.
- Exit: 0 trusted panic sites in the verified region, except those listed as host contracts.

### O4: the ghost log and the coupling (3–4 weeks)
- Ghost operations next to the Engine's statements (pure additions, diff-2, the raft-rs lint).
- Views: `enc` for leader ids; the ghost grant record for `voted_for`; V1/V2 (role-frozen votes, leader-frozen
  matches) carried over; the `accepted` prefix (S6); the read queue to `pending_reads` (S7).
- E1 at the output: messages in `Command::SendVote` / `SendPreVote` / `BroadcastTransferLeader` are covered
  directly. For `Replicate`, E1 is stated at the Engine's command (the range and the leader's vote) and K5 maps
  it to the wire message. Porting the payload construction is deferred (user, 2026-10-05): it is mechanism
  around the protocol, though not free of safety consequences (#1795), and it is async.
- Persistence (S8): the flushed cursors of `IOProgress` are coupled to the spec's durable vote and log prefix
  through certificates (raft-rs A11's `certs.rs` is the template), with K3/K4 as the storage's honesty; the ghost
  record of the longest prefix sent under the current leader id is kept by the coupling.
- `startup` closes `LRestart`; the resume-as-leader guard is the obligation where the candidate of §2.1 is
  expected to show.
- Every Engine entry point closes its actions; the lifted `raft_core` decisions close theirs.
- Exit: `inv` holds at every entry point; every action of §2's table closes, or a flagged site is recorded with
  its reason.

### O5: composition (≈ 1 week)
`theorem_compose` is reused; the bridge supplies node certificates over `enc` ranks. Exit:
`theorem_compose_safety` for the openraft port.

### O6: fidelity and cost (1–2 weeks)
- Differential testing at the Engine boundary: the same events into the port and the pinned original, compare
  the command streams and state field by field. openraft ships 5.5K lines of pure-state Engine tests
  (`engine/tests/`, `handler/*/…_test.rs`): run them against the port.
- A runtime host: openraft's own `RaftCore` driving the verified Engine through the cut, running openraft's
  integration tests and, if feasible, its turmoil simulation and Jepsen suite.
- Benchmarks of the Engine paths, port vs original.

### O7: bug re-injection (≈ 1 week)
Put each fixed bug's pre-fix code back into the port and record which obligation fails. 0.9.24 supplies #1802
and #1808.

| Bug | Expected to fail | Phase |
|---|---|---|
| #1802 (VecProgress skipped `move_up`) | quorum-set's order invariant; then `LAdvanceCommitIndex`'s quorum guard | O3 / O4 |
| #1808 (stale membership after snapshot) | the configuration coupling at install (needs S9's view, or the static gate makes it vacuous: say which) | O4 / O8 |
| `cecb5de8d` (stale pipelined acks advanced `matching`) | V2's match monotonicity; harmful only under log reversion | O4, with K8 relaxed |
| #1892 (higher-term snapshot at a lower index kept a conflicting tail) | no `LInstallSnapshot` outcome fits; the fixed code's asserts become panic obligations | O3 / O4 |
| #2120 (out-of-order acks regress matching; fixed on main) | V2's match monotonicity, and the debug assert at `progress/entry/update.rs:144` | O3 / O4 |
| #1795 (`prev_log_id = None` gap) | AppendEntries contiguity; in the replication task | outside the first cut (K5) |
| #2118 (unflushed IO marked flushed) | the flush certificate (S8 coupling, K3/K4) | O4 |
| leader restore (candidate, §2.1; not a re-injection: it is in the pinned code) | `LRestart`'s resume-as-leader guard | O4 |
| #2116 (open: `unwrap` on a purge/apply race) | K3's readability clause | host; in the proof only if the executor is ported |
| #2095, #2117 | client semantics, liveness | outside the method |

**Mechanisms of the 2026 bugs** (read in the fixes at `49488dd5`, 2026-10-05; line numbers at that commit). Which
layer each lives in decides which phase can catch it:

| Bug | Fixed code | Mechanism | Layer | Invariant it broke |
|---|---|---|---|---|
| #1802 | now in `quorum-set` (last in-tree: `7c9d04bc^:progress/vec_progress.rs:291-294`); caller `replication_handler/mod.rs:215-229` | `update_with` re-sorted a voter only when it crossed `quorum_accepted` from below; one already above it that advanced was left out of order, and the prefix scan then counted a value held by 2 of 5 | Engine, progress | entries above `quorum_accepted` stay in descending order; the accepted value is held by a quorum |
| #1808 | `membership_state/mod.rs:237-249`; call sites `following_handler/mod.rs:214,310` | snapshot install compared membership log ids by index only, so a stale uncommitted effective membership at a higher index survived the purge | Engine, following handler + membership state | effective membership = the last one in snapshot ∪ log, backed by an entry that still exists |
| #1795 | `replication/mod.rs:178-190`, `stream_state.rs:74-81` (fatal on read error), `:102-109` (debug assert on contiguity) | a storage read error made `next_request` look exhausted; the retry recomputed the range with `prev = None` across the purged prefix; the first returned index is still not checked in release builds | runtime, replication stream (K5) | `entries[0].index == prev_log_id.next_index()` |
| `cecb5de8d` | `progress/entry/update.rs:127-135`, `inflight/mod.rs:171-173`, `replication/mod.rs:275,523,532` | pipelined acks share one inflight id; after a reversion cleared it, queued acks still advanced `matching`; a pending watch notification replayed a consumed command | Engine progress + runtime | `matching[f]` never exceeds what f holds |
| #1892 | `following_handler/mod.rs:263-283` (two release asserts), `storage/helper.rs:163-172`; crash site `replication_handler/mod.rs:428` | a snapshot at a higher leader id but lower index than the committed tail compared "greater" (log ids order by leader id first) and the conflicting tail stayed; restart adopted the hole | Engine + storage recovery | log ids monotone in leader id; a snapshot's last id ≤ the installer's vote and > committed |
| #2095 | `raft_core.rs:2447,2469` (`LogEntryDiscarded`) | a truncated or purged entry's responder got `ForwardToLeader`, which promises "never appended" | RaftCore responders, client semantics | a retry-inviting error implies the write cannot commit |
| #2116 (open) | `raft_core.rs:2493` (`get_log_id(..).unwrap()`); command from `engine_impl.rs:893-905`; `PurgeLog` from `log_handler/mod.rs:62` | under load `SaveCommittedAndApply` runs after a snapshot install dropped the log ids and queued `PurgeLog`, so the apply range starts below the purge boundary | RaftCore executor (K3) | the apply range stays inside the in-memory `log_ids` |
| #2117 (open, rejected) | `engine_impl.rs:428-440` | a vote request rejected on log recency does not adopt the higher term; intentional in openraft, since a vote names a candidate | Engine | none of openraft's; classic Raft's "adopt any higher term" (liveness) |
| #2118 | `vote_handler/mod.rs:215-223`; consumers `raft_core.rs:2347-2356`, `:2067-2068` | `become_leader` emitted `UpdateIOProgress { when: None }`, so a `LocalIO` notification marked the log flushed before any write completed; safe only under the store's ordering contract | Engine ↔ RaftCore ↔ storage (K3/K4, S8) | `log_progress.flushed ≤` what is durable |
| #2120 (open; fixed on main by `8c790e54f`, `26f75780`) | `progress/entry/update.rs:139,144`; `replication/mod.rs:411-418` | an older ack carrying the live inflight id skipped the monotonicity guard, so `matching` moved backwards (debug assert; silent in release) | Engine progress, from the network ordering contract | `matching` monotone per follower |

Pure Engine bugs, which the refinement sees: #1802, #1808, `cecb5de8d` (progress half), #1892, #2120. Runtime: #1795, #2116.
Storage contract: #2118. Client semantics: #2095. Liveness: #2117.

### O8: membership changes (plan of 2026-10-09; proposed, not started)

**Why now.** A survey of openraft's membership code on 2026-10-09 turned up a likely safety defect outside the
first cut's gate. `change_membership` skips the own-term commit barrier (`ensure_leader_log_committed`) that the
single-step `append_membership` takes. The stated reason does not hold from a committed joint parent.
- The claim (`core/raft_core.rs:570-573`) is that both proposals are joint and share a voter set.
- From `[C1, C2]`, `Membership::change` → `bridge_to` returns the uniform `[C1]` (a rollback) or `[C2]` (any
  voter-neutral change, e.g. `add_learner`).
- Two leaders of different terms can each extend the same committed parent with a different one of these. When
  `C1` and `C2` have disjoint majorities, so do the two children.

A concrete four-step run (two leader changes, an operator rollback and a pending no-op) commits two entries at
one index. This finding is not witnessed and is recorded as candidate F-O4. The same survey counts about 31
genuine membership bugs in openraft's history, 11 of them safety-class (most recently #1808, latent for four
years). The new single-step path is about six weeks old.

**Goal.** Bring membership changes inside the verified region, so that the verifier, not a reader, flags F-O4,
and the proof covers what openraft deployments do (add and remove nodes, learner promotion, joint and single-step
changes).

**Scope.**
- In: K1 relaxed to "every node id ever named is in a fixed universe" (B34's analogue; the universe stays the
  rank space).
- Out: K8 (log reversion) stays a gate. It is independent of membership and is deferred.

#### The spec change: S9, membership as a function of the log

RaftOR inherits raft-rs's model (A9): a node's quorum configuration is its *applied* configuration
(`config`/`outgoing`/`conf_index`), moved by `LApplyConfChange` once an entry is committed and applied.
openraft's is *use-at-once*:
- a configuration takes effect when its entry is appended, and reverts when the entry is truncated;
- candidates campaign under an uncommitted configuration;
- a leave-joint entry is committed under the new quorum;
- restart and snapshot install rebuild the configuration from the last two configuration entries.

No view bridges the two, so the spec widens. Following the abstract-spec rule, the widening is general, not
openraft-shaped:

1. **Configurations.** A configuration entry carries a list of voter sets (one set is uniform, two are joint).
   A quorum is a majority of every set. This generalizes `LConfChange` (`EnterJoint`/`LeaveJoint`/single-voter
   changes) to "set the configuration to X", with the joint shape as data.
2. **The active configuration is a function of the log.** It is the configuration of some configuration entry
   of the node's log at or after its last committed one. The node may advance it over its own log's
   configuration entries (`LActivateConf`), and truncation pulls it back.
   - raft-rs is the case "advance only to committed and applied entries";
   - openraft is the case "advance at once to the last entry".

   This is what makes O9 possible after O8: raft-rs's `LApplyConfChange` becomes an `LActivateConf`.
3. **The proposal guard** (the step F-O4 hits). A leader may append a configuration entry only if:
   - its log's previous configuration entry is committed (as now); and
   - the new configuration is a *safe successor* of that parent, or the leader has committed an entry of its
     own term (Ongaro's barrier).

   "Safe successor" is a relation on configurations such that any two safe successors of one parent have
   intersecting quorums: entering joint from `[C]` (any `[C, D]` keeps `C`), leaving joint from `[C1, C2]` to
   `[C2]` only, or an unchanged voter set. Any other change (a rollback, a single-voter change) needs the
   barrier. The relation is a parameter of the spec with this one obligation, so a different system can supply
   its own. This is the standard reconfiguration condition in the literature's form, from the public record:
   - Ongaro's single-server barrier;
   - Adore's (PLDI 2022) R1+ and own-term commit;
   - MongoRaftReconfig (CPP 2022).
4. **Elections and commits** count the active configuration's quorum, as the code does. Read leases (S7) do
   the same.
5. **Snapshots and restart.** A snapshot carries its last configuration (it is part of the log prefix the spec
   already keeps). Restart recomputes the active configuration from the durable log (this replaces K13's
   `superseded_conf_committed` side condition).

**The proof.** The safety invariant gains one clause:
- *configuration intersection*: two configurations that are active, or may become active, at any two nodes in
  terms where both could elect or commit, have intersecting quorums.

It is maintained by the proposal guard and the "previous configuration committed" knowledge step (A9's L1/L2,
reused).

What changes: `membership_invariants.rs` and `membership_induction.rs` (2,700 lines, rewritten around the active
configuration), the configuration cases of `commit_transfer.rs` (the three-case `lemma_commit_transfer`
becomes "the committing quorum and the electing quorum intersect"), and the read side's `ack_ok`.

What stays: the rest of the log and vote proofs (they consume "the quorums intersect", which the new clause
supplies), S5 to S8, and the ghost-log composition (the label set gains `ActivateConf`).

#### The coupling

The coupling (`coupling.md`, new §2.13) relates:
- `MembershipState`'s effective membership to the active configuration (the last configuration entry of the
  log);
- its committed membership to the last configuration entry at or below the commit.

The work splits over the code that changes the membership:
- the leader's `append_membership` and `rebuild_progresses`;
- the follower's append, truncate and snapshot install (`following_handler`, `MembershipState::{append,
  truncate, install_membership_snapshot}`, the #1808 fix);
- the carrier's `change_membership`, `append_membership` and `ensure_leader_log_committed`;
- restart (`startup` over the rebuilt state).

`VecProgress`'s quorum soundness (O4-Q) extends from the static configuration to the joint `LeaderQuorumSet`
(`Vec<BTreeSet>`, a majority of every set). `static_ok` and boundary row 30 are retired.

**Expected outcome:**
- `change_membership` meets the proposal guard on every path but one: from a committed joint parent to a
  non-successor without the barrier. That one becomes a finding row (F-O4), as F-O1 did at row 3.
- The two debug-only assertions the survey found become panic obligations (O3's discipline):
  - a removed leader's `append_membership`;
  - a snapshot-conflict truncation below the inferred committed membership.

  Each is either proved unreachable or recorded.

#### Steps and schedule

| Step | Content | Estimate | Exit |
|---|---|---|---|
| O8-0 | Design | 1 week | `../spec/openraft-spec.md` S9 written: configuration type, active configuration, the safe-successor relation and its obligation, the proposal guard, snapshot/restart rules, the raft-rs special case (checked by inspection against `LApplyConfChange`); `coupling.md` §2.13 drafted |
| O8-1 | Spec | 1 week | S9 in `src/protocol/RaftOR/` (types, `LActivateConf`, the generalized `LProposeConfChange`, quorums from the active configuration, snapshot/restart); the old proof breaks only where expected |
| O8-2 | Safety proof | 3–4 weeks | `RaftSafetyInvariant` with configuration intersection verifies pinned and rolling, no trigger notes. **Done 2026-10-09**: one discipline per cluster (`conf_eager`), the eager transfer, election safety and reads (`../spec/openraft-spec.md` S9 §4b–4c); 674 items, pinned and rolling 0.2026.10.04, no trigger notes |
| O8-3 | Port coupling | 2–3 weeks | Every entry point keeps `inv` with the gate lifted; the change-membership paths coupled; F-O4 flagged at a named finding row; row 30 and `static_ok` gone. **Done 2026-10-10** (O8-3a/a'/b/c/d, `coupling.md` §2.13): the gate's no-change clause and rows 30/33 gone; the follower's accept, the snapshot, the restart and the leader's batch recorded with configuration entries; S9 §4f (`conf_committed`); F-O4 = finding row 4 on `change_membership`'s path, proved on `append_membership`'s (`lemma_barrier`); V2 and the clock clause per progress entry (learners promoted keep theirs); 4296 items pinned, 0 trigger notes |
| O8-4 | Composition and fidelity | 1 week | `theorem_openraft_safety` re-verified; the diff harness gains membership events (`change_membership`, `add_learner`, `append_membership`, joint and single-step) and stays byte-identical; the unit tests of the membership handlers rerun. **Done 2026-10-10**: the composition takes the initial configuration as a non-empty subset of the universe (`ghost_init`'s `cfg0`, `cluster_ok`), not every node; four membership mixes (14–17) in the harness, 288/288 identical with 6,825 membership requests (690 applied); openraft's membership-handler tests pass (402 ok, 7 by design) |
| O8-5 | F-O4 | ≤ 1 week, with the user's agreement | **Done 2026-10-31**: a router witness of the four-step run on upstream, 20/20 (`findings.md` F-O4; the term-3 leader is a holder of the term-1 child, not the cut-off leader) |

The total is 8–11 weeks; the core (O8-1 to O8-3) is 6–8 weeks. O9 follows O8 (1–2 weeks) and maps raft-rs's
apply-time rule to `LActivateConf`.

**Stop conditions:**
- O8-2 over 5 weeks: the first cut stands on static voters, S9 is reported as designed but unproved, and F-O4
  stays a survey candidate.
- O8-0 finds no general safe-successor relation that covers openraft's accepted changes without the barrier:
  the spec takes the barrier for every change, and the spec note records that openraft's barrier-free joint
  changes are a widening the spec does not need. The coupling still flags F-O4, since the code then has no
  barrier at all for `change_membership`.

**Decisions (user, 2026-10-09).**
- The line is reopened for O8 on branch `openraft`.
- K8 (log reversion) is deferred.
- F-O4 is witnessed only after the verifier flags it (O8-3), in O8-5.

### O9: spec subsumption (1–2 weeks; after O0, redone after O8)
**Done 2026-10-10** (§1 O9 row; `../spec/openraft-spec.md` §3). The plan below stands as written, with one
departure: S9 maps raft-rs's apply-time rule to the at-commit discipline (`conf_eager = false`), not to a
"second-to-last" case (O8-2 replaced the per-entry rule by one discipline per cluster).

Prove `raft-rs spec ⊑ RaftOR`: for every action of the frozen spec, the same step (under a state map) is a step
of RaftOR. S2–S7 are guard implications, mostly by unfolding. S8 maps raft-rs's state with the durable prefix equal
to the whole log and its restart to `LRestart`'s follower case. S9 (after O8) maps raft-rs's apply-time
configuration to the "second-to-last" case. Composed with the existing raft-rs refinement, raft-rs refines
RaftOR. Exit: the theorem verifies; a failure means a change in RaftOR was not a widening and is reworked.

**Total.** First cut (O0–O7, O9): about 14–16 weeks, with O0 the critical path and O1–O3 alongside it. Full
coverage (O8, then O9 again): another 7–10 weeks.

## 5. Risks and stop conditions

| Risk | Mitigation / stop condition |
|---|---|
| The `&mut` handler idiom does not verify | TO3, a registered borrow rewrite; if it changes the call graph, stop and re-plan the cut. *Applied 2026-10-06 for the Engine-level facts O3/O4 need; the call graph is unchanged (`port-audit.md` §9.2)* |
| The AppendEntries payload is built in async code | kept outside as K5 and stated in the claim; porting it is a later option |
| S9 (membership) proves more expensive than 8 weeks | the first cut stands on static voters; S9 is reported as future work, as raft-rs's A9 was scheduled late |
| RaftOR drifts towards openraft's shape | O9 fails for that change: rework it in RaftOR; `src/protocol/Raft/` stays frozen |
| Two copies of a ~17K-line proof | the raft-rs copy is frozen; a fix found in one is carried to the other by hand and recorded |
| S8 costs more than 4 weeks (it is on the critical path) | fall back to restore off (K7 as a gate) and S8 in O8; the first cut then has no leader-restore result |
| The leader-restore lead is wrong (a protection we did not see) | the restore path is verified instead; the bug story rests on O3 panic sites and O7 re-injection |
| Churn on `main` | exact pin; re-pinning is a separate, recorded step |
| Single maintainer, alpha API | the claim is about the pinned commit; Databend's alpha.29 is the deployment we name |
| Overlap: Specula ran TLC on openraft (0 violations); Antithesis reports unspecified bugs | our claim is an unbounded proof of the code; prior-work statements from the public record only |

## 6. Decisions taken and open

Taken 2026-10-05: pin `main` at `49488dd5`; adv mode; 0.9.24 for re-injection; spec work in parallel with
porting; the first-cut gate of §3.

Taken by the user, 2026-10-05: openraft replaces noraft in `../case-studies/selection.md` §0 (direction 2,
noraft the fallback); the replication task's payload construction stays outside for the first cut (K5);
openraft gets its own copy of the spec (`src/protocol/RaftOR/`) with a spec-to-spec theorem (O9) instead of
widening the shared spec; persistence and leader restore (S8, K7) move into O0 and the first cut.

Open, for the user:
- Whether to report the leader-restore candidate (K7) and the K11 assumption upstream once witnessed (so far no
  upstream reports, by decision).

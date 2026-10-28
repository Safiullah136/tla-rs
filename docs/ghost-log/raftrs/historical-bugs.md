# raft-rs's historical bugs, and which of them a refinement proof flags

Survey date: 2026-10-01. Question asked (Shuai): go through tikv/raft-rs's issue history, pick out
the bugs where the implementation did not implement Raft's logic correctly (the kind a refinement
proof would catch), and verify the corresponding versions to see whether the proof finds them.

## 0. Summary

- **Source material.** All 287 merged PRs and 172 issues of tikv/raft-rs, pulled through the GitHub
  API; 51 fix-like PRs filtered by title; 27 issues/PRs read in full with their fix diffs and the
  maintainers' closing comments. Only `src/` changes count.
- **Every merged fix predates the pin.** The port is pinned at upstream `ad13f3d9` (2026-05-13, PR
  #589). Each fix below merged between 2018-02 and 2024-12 and is an ancestor of the pin, so the
  pinned port carries the fixed code. "Verifying the old version" therefore means **re-injecting
  the pre-fix code into the pinned port and running the verifier** (bug injection, the way
  `scripts/bench/raftrs/conformance/read_mutation.sh` already does for the audit's read-output
  mutation), not porting a 2019 tree, which would need its own coupling.
- **How many are Raft-logic bugs.** Few. raft-rs is a port of etcd/raft, whose protocol logic was
  battle-tested before the port, so its own history is dominated by host-interface mistakes,
  panics on unexpected input, and liveness/efficiency fixes. Of the 27 candidates:
  - **1 merged protocol-safety fix** the spec flags directly: #221/#225 (campaigning on
    `MsgTimeoutNow` without the pending-configuration scan).
  - **1 safety-relevant family** the verifier has already flagged in the current version: the
    term-0 sentinel (#205, #213/#214, #511 → B10/B16/B25, Finding 3).
  - **1 host-side safety fix** (#128/#372, `must_sync`) that the current proof does not see, and
    that a one-clause extension of the Ready certificate would catch.
  - **2 panic fixes** at sites that are proof obligations in the port (#543; and #595, still open,
    = Finding 2).
  - The rest are liveness/efficiency (a safety refinement cannot flag them), host misuse, or code
    that no longer exists (old joint-consensus implementation).
- **Bugs we found ourselves in the pinned version** are not in this list; they are Findings 1–8 in
  `findings.md` (two witnessed panics, #511's B25, the pre-vote commit shortcut B26, the
  self-removal and campaign aborts).
- **Proposed experiments** (§3): five re-injections, each a patch on a temporary copy of `src/`
  with an expected verifier failure, plus one negative control whose re-injection must still
  verify.

Classes used below: **S** safety/protocol logic (the spec or the coupling has a clause the bug
contradicts); **P** panic/robustness (the abort site is a proof obligation in the port); **H**
host interface (the bug is in what raft-rs tells the host, or in how a host used it); **L**
liveness/efficiency (no safety clause can flag it).

## 1. The candidates

| Issue / fix | Fix merged | What the code did wrong | Class | What flags it today | Re-inject? |
|---|---|---|---|---|---|
| #221 → PR #225 (commit `2672ac5`, "#226") | 2019-05-07 | A follower that received `MsgTimeoutNow` called `campaign(CAMPAIGN_TRANSFER)` directly, skipping the scan for committed-but-unapplied configuration entries that `MsgHup` performed. The candidate then counted votes against a stale configuration. Reported as "wrong number of agree votes, election failure"; the guard is a safety rule once configurations change by joint consensus (a node whose log already holds a committed `C_new` must not win with a `C_old` majority). The fix routes both paths through `hup()`. | **S** | Spec: `timeout_ok` (membership.rs) requires `committed_confs_applied`. Port: `campaign_kind` requires `log_conf_free(log, conf, committed)`, which only `hup`'s scan discharges (raft.rs, the proof block after `has_unapplied_conf_changes`). | **Yes, E1.** Replace `self.hup(true)` in the follower's `MsgTimeoutNow` arm by `self.campaign_kind(CampaignType::Transfer)`. Expected: precondition `log_conf_free` not satisfied. |
| #205 → PR #213 (not merged) / PR #214 (`2ebbed55`) | 2019-04-12 | `RaftLog::term(idx > last)` returns 0, so `match_term(log_term = 0, idx > last)` was true: a snapshot or append with log term 0 at an unreceived index was accepted as matching, then `truncate_and_append` panicked. #214 moved the initial storage term from 0 to 1 in the test harness; the sentinel itself stayed. The same sentinel produced #511 (a term-0 node rejecting a pre-vote sends term 0) in 2023. | **S** (Log Matching at the sentinel) | Boundary rows B10 and B16 (the spec refuses the input: a real leader never sends a term-0 prev at a real index), B25 and Finding 3 for #511. The verifier flagged the family; the port refuses the input at the boundary instead of proving raft-rs's handling. | No. Already covered: Finding 3 is this family in the pinned version. Worth one paragraph in the paper as a recurring source (2019 → 2023). |
| #128 → PR #372 (`2f5d963b`) | 2020-06-16 | `Ready.must_sync` was true only when the term or vote changed; a Ready carrying new entries but no hard-state change said "no fsync needed". A host that honours the flag acknowledges entries it never made durable: a crash loses an entry the leader counted. | **H** (host-side safety) | Nothing today. The durable certificate (A11) takes persistence from the host's `advance`/`on_persist_ready` call, whatever `must_sync` said; `must_sync` is not in any contract. | **Yes, E2**, after a one-clause extension: `ready()` ensures `rd.must_sync == (hard state changed ∨ entries non-empty ∨ snapshot)`. Then re-inject the pre-#372 computation. Expected: postcondition not satisfied. The extension is worth keeping: it turns the flag the host relies on into a proved output. |
| #543 (`a76fb6ef`) | 2024-04-03 | With `max_apply_unpersisted_log_limit > 0` the host may apply entries past `persisted`; `advance_apply_to` still rejected `applied > min(committed, persisted)` with a fatal, so a legal apply aborted the node. | **P** | `RaftLog::applied_to`'s fatal (raft_log.rs) is a proof obligation under `requires idx <= committed`; A12 lifted B44 so applies past `persisted` are inside the gate. | **Yes, E3.** Restore the old guard `idx > min(committed, persisted)`. Expected: the fatal becomes reachable (the obligation fails) for `applied ∈ (persisted, committed]`. |
| #167 → PR #169 (`e6784ab5`) | 2019-02-25 | `handle_heartbeat_response` answered the read-index requests that a quorum had acknowledged through a single `Option<Message>`; when several were ready in one round, each assignment overwrote the previous and only the last request was answered. The others were removed from the pending queue and never answered. | **L** at face value (requests silently dropped), but the pending queue is coupled | The coupling maps `read_only.pending_read_index` to the spec's `pending_reads` (`reads_view_of`, coupling.rs); a request removed from the queue must be matched by an `LReadAnswer`. Dropping without answering leaves no spec action for the removal, so `coupled` should fail in `answer_reads`. | **Yes, E4**, to confirm the coupling catches it: keep only the last message in the port's `answer_reads` loop. Expected: loop invariant / `coupled` fails. If it verifies instead, the coupling is weaker than thought and that is a finding about our proof. |
| #555 → PR #557 (`2fbeee5b`) | 2024-12-06 | In Probe state a delayed reject response could set `next_idx` below `matched + 1` (the clamp was `next_idx < 1`); the leader re-sent entries the follower had already acknowledged. Raft's `nextIndex > matchIndex` is a sanity invariant, not a safety rule. | **L** (efficiency) | Nothing: `LHandleAppendReject` accepts any `new_next ∈ [1, len + 1]` (B8 clamps), and `Progress::wf` says only `next_idx ≥ 1`. | **Negative control, E5.** Restore the old clamp; the port must still verify. Shows the method flags protocol deviations, not every sanity invariant. |
| #417 (`7e7322b6`) | 2021-03-09 | After async persistence (PR #410): with two snapshots in flight, reporting the first one persisted could not advance `persisted` because `first_index` had moved and the term check failed; `persisted` stalled, so the node's acknowledgements and (as leader) its own match index stalled. | **L** | Nothing for a stalled `persisted` (a lower bound may lag). The dual, a `persisted` ahead of what the host wrote, is exactly what the A11 durable certificate refuses. | No. |
| #428 | closed 2021-04-14, no fix | A former leader kept rejecting the new leader's appends after a conflict at the same index. Maintainers: the reporter's build was not a released tree and TiKV's storage differed; gengliqi suspected the #417-class `persisted` stall behind it. No fix merged. | **H** / unresolved | The port's `maybe_append` lowers `persisted` to `conflict − 1` on a conflict (raft_log.rs) and the A11 certificate pins the relation between `persisted`, the store and the acknowledgements. | No (no identified code change to invert). |
| #595 (open) | — | A `MsgReadIndex` with no entries makes the leader index `entries[0]` and abort. | **P** | Finding 2; the boundary refuses the message (`step_pre`: `MsgReadIndex ⟹ entries non-empty`). | Already done (Finding 2's witness). |
| #489 → PR #490 (not merged) | — | `become_leader` asserts `last_index == persisted`; qdrant hit it under load (2022-10). A maintainer first suspected a raft-rs bug (`persisted` not reset after a conflict); the other explained the assertion holds when the host persists before sending vote requests and suspected the reporter's `Storage::term`; the reporter then found a bug in its own storage implementation, the panic stopped, the issue was closed and the PR (removing the assertion) closed unmerged. So a host bug, not a raft-rs bug. The thread did not consider asynchronous persistence (see `findings.md`, "Candidates", 2026-10-28). | **H** | B23 keeps the assertion and states the host contract (`singleton_persisted`). | No; our position matches upstream's. |
| #320, #392 | — | Hosts that let the applied index run ahead of the stored commit index; the first `advance()` aborts. | **H** | Finding 1, B49. | Already done. |
| #21 → PR #30 (`d7d36bfc`) | 2018-02-24 | `send` set the term of a (pre-)vote **response** from the responder's own term rather than the term the request carried, so a node at a smaller term could not complete a pre-vote election. | **L** (pre-vote round) | Nothing: the pre-vote round changes no modeled state (B24); the spec models only the real vote's reply term. `send`'s precondition in the port only says a vote-type message carries a non-zero term. | No. |
| #143 → PR #146 (`6f6afc59`) | 2018-11-30 | The leader's own `Progress` stayed in Probe after `become_leader` (etcd PR 10279). | **L** / cosmetic | Nothing: the spec has no probe/replicate state (V2 keeps only `match_index`). | No. |
| #164 → PR #165 (`24280e8f`) | 2019-01-18 | `handle_transfer_leader` tested whether the **leader** was a learner instead of the transferee; a transfer to a learner was started (the learner then ignores `MsgTimeoutNow` since it is not promotable, so the transfer stalls). | **L** | Transfer is not modeled (B28/B29); the transferee's `promotable` check is the port's `hup` precondition (B36). | No. |
| #343 → PR #346 (`c82696c9`) | 2020-03-23 | A follower did not advance its commit index from a `MsgReadIndexResp` (it waited for the next heartbeat): read latency. The fix adds `maybe_commit(m.index, m.term)`, a term-checked commit. | **L** | The added path is proved (`LLearnCommit` on the `MsgReadIndexResp` arm); its absence violates nothing. | No. |
| #345 → PR #363 (`513b82ce`) | 2020-05-21 | When a configuration change shrank the quorum, read requests that already had enough acknowledgements were not re-checked until the next heartbeat. | **L** | Nothing (the re-check after a change is proved as `LReadAnswer`, the delay is not a safety matter). | No. |
| #140 (lease reads), #452/#462 (async entry fetch), #192/#349/#290 (the pre-2020 joint-consensus implementation) | various | Lease-based reads depend on clocks; async fetch and the old joint code are outside the gate or no longer exist. | out of scope | B33 (lease) and the gate table in `port-audit.md` §3.3. | No. |
| #241, #373, #570, #571, #426 | — | Reporter misuse or intended behaviour per the maintainers; bookkeeping. | not bugs | — | No. |

## 2. What this says about the "find bugs by refinement" plan

- **The history does not hold a reservoir of undiscovered-by-testing logic bugs.** One merged fix
  (#225) is a protocol rule the spec states; the others that touch safety are the term-0 sentinel
  family (already Finding 3) and a host-facing flag (#372). This is the expected shape for a
  port of a mature implementation.
- **What the method does catch, it has already caught in the pinned version**: Findings 1–8 came
  from verifier-flagged sites with upstream witnesses. The historical survey adds confirmation
  that the same families (sentinel terms, host contracts, aborts on unexpected input) are the
  ones that bit upstream users.
- **The re-injection experiments are still worth running**, for a different reason than finding
  new bugs: they are the paper's evidence that a real historical regression (E1, E3) or a
  near-miss (E4) fails the proof at the clause one would predict, that a certificate extension
  (E2) buys coverage of a host-side safety flag for one clause, and that a non-protocol fix (E5)
  verifies either way. Each is a patch of a few lines on a temporary `src/` copy and one
  `--verify-function` run, the same shape as `read_mutation.sh`.
- **A residue to note.** `Raft::campaign(&'static [u8])`, the byte-string entry point, is
  `external_body` with weaker preconditions than `campaign_kind` (no `log_conf_free`). Hosts go
  through `RawNode::campaign`, which steps `MsgHup` into the verified `hup`, so the gap is only
  reachable by calling `Raft::campaign` directly. Either give the wrapper `campaign_kind`'s
  preconditions or route it through `hup`.

## 2b. The sibling implementation: etcd/raft's recent safety issues (added 2026-10-04)

raft-rs is a port of etcd/raft, so etcd/raft's issue tracker is a second history for the same code. Its
recent safety-relevant issues, checked against our proof:

| etcd/raft issue | What it says | In raft-rs at `ad13f3d9` | What our proof says |
|---|---|---|---|
| #392 (2026-02, closed by #397 and #398, 2026-03) | With retried or duplicated `ReadIndex` requests (same context), a late heartbeat echo validates the whole pending queue; a read at a deposed leader is answered with a stale index. Contributed to etcd-io/etcd#20418 (Antithesis: stale reads under process pauses). Fixed by making heartbeat contexts unique per-leader indices. | **Present.** `read_only.rs` is the old design; witnessed as **Finding 9** (`witness_readindex_ctx.rs`). | Flagged independently at A8 (2026-09-23) as the spec guard `!pending ∧ !served` on `LReadRequest`; carried as caller contract B31. Refinement-level: without the guard, `ReadsLinearizable` fails. |
| #456 (2026-06, open) | etcd's own TLA+ model lacks the "no committed, unapplied configuration entry" campaign guard and so permits split-brain during joint changes; the Go code has the guard. | Guard present (`hup`, the fix of #225). | This is E1's guard: `timeout_ok` in our spec, load-bearing in `lemma_conf_lag_inductive`. Our spec has what etcd's TLA+ model is missing. |
| #234 (2024-10, closed) | Split brain under async storage writes when a follower's apply lags a membership change. | Same code. | Maintainers: the campaign guard prevents it (a node with a committed, unapplied conf entry cannot campaign). Same guard as above; our proof covers the argument they gave by hand. |
| #372 (2026-01, closed by the reporter) | `EnterJoint` lets `{1,2,3}` → `{3}` without quorum overlap; could lose committed entries. | Same code. | Not a bug: leaving the joint state needs a joint quorum, so node 3 must have caught up first. Our Changer verification (A13) proves `change_legal` per step; the joint-quorum commit rule is in the spec. |
| #280 (2025-03) | Figure 8: a leader elected without all committed entries. | — | Expected Raft behaviour (the entries were not committed); the spec's `LAdvanceCommitIndex` commits only with a current-term entry. |
| #197, #138 (open) | Follower panics on a commit-index regression after disk loss; lagging follower commit after message drops. | Same code. | Host misuse (lost state) and liveness. |
| PR #300 (2025-05, closed; resolved in etcd-io/etcd#20055) | `MustSync` should be true when `HardState.Commit` changes, otherwise a restart finds `applied > commit`; a reviewer suggests `Commit = max(Commit, Applied)` at restart instead. | raft-rs's `Ready.must_sync` has the same rule (E2's #372 fixed entries, not commit); raft-rs docs say the commit need not be stored. | Our certificate contract requires the LightReady commit to be stored before sending (f64fac95), i.e. etcd's maintainers' position; B49 / Finding 1 is the `applied > commit` consequence. |

Reading: etcd/raft's 2026 history contains one genuine safety bug (#392), and it is one our verifier had
flagged on raft-rs seven months later without knowing of it. Its "spec bug" #456 is a guard our spec
already carries because the safety proof needs it.

## 3. The experiments (not yet run)

Each experiment is one patch under `scripts/bench/raftrs/historical/` applied to a temporary copy
of `src/` and verified with `--verify-only-module ports::raftrs::<module> --verify-function <fn>`;
the runner follows `conformance/read_mutation.sh`. Expected outcomes are the acceptance criteria.

| Id | Bug | Patch (on the pinned port) | Function(s) verified | Expected |
|---|---|---|---|---|
| E1 | #221/#225 | follower `MsgTimeoutNow` arm: `self.hup(true)` → `self.campaign_kind(CampaignType::Transfer)` | `step_follower` | FAIL: precondition `log_conf_free(..., committed)` not satisfied |
| E2 | #128/#372 | (a) extension: `ready()` ensures `rd.must_sync == (hs changed ∨ entries ≠ ∅ ∨ snapshot)`, prove it; (b) re-inject the pre-#372 computation (`must_sync` from term/vote only) | `RawNode::ready` | (a) verifies; (b) FAIL: postcondition not satisfied |
| E3 | #543 | `applied_to`: guard `idx > committed` → `idx > min(committed, persisted)` | `RaftLog::applied_to`, `commit_apply` callers | FAIL: the fatal's obligation (`applied ∈ (persisted, committed]`) |
| E4 | #167/#169 | `answer_reads`: keep only the last message / read state of the round | `answer_reads` | FAIL: loop invariant or `coupled` (confirms the pending-read coupling) |
| E5 | #555/#557 | `maybe_decr_to`: clamp `next_idx < matched + 1` → `next_idx < 1` | `Progress::maybe_decr_to`, `handle_append_response` | PASS (negative control: the spec constrains no `next > match`) |

Order of running: E1 and E5 first (smallest patches, one function each), then E3, E4, E2.

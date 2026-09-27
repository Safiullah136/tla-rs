# Ghost-log refinement: docs map and master numbering table

> The directory was restructured on 2026-09-22. The three numbering schemes that used to be scattered
> across 16 files (phases A1–A4, milestones M1–M4, items 0/0b/0b-0/0b-1) were merged into a single
> A line. Record-keeping material (completed checklists, day-by-day progress) was deleted and the
> conclusions kept. Earlier versions are in git.

## 1. Docs map

| Directory | File | Contents | Read it |
|---|---|---|---|
| `method/` | `method/design.md` | The ghost-log method itself: motivation, the formal correspondence between log and spec, the interface contract, what it buys, what can be claimed, its limits | First |
| | `method/failure-patterns.md` | Why direct refinement fails: eight classes of pattern, three ingredients (history / prophecy / mover), three machine-verified specimens | For the paper's motivation |
| | `method/related-work.md` | Map of prior work and the net novelty statement | For the paper |
| `spec/` | `spec/raft-spec.md` | The atomic Raft spec: action-by-action table against raft.tla, modeling choices, history of the three hardening rounds, architecture of the safety proof, gaps | Before reading the proof |
| `raftrs/` | `raftrs/roadmap.md` | The raft-rs line: claims, A0–A10 progress and schedule, technical points of the remaining phases, non-goals | To see what comes next |
| | `raftrs/port-audit.md` | The port ledger: discipline, allowed transformations T1–T9, the configuration gate, the item-by-item ledger of diff-1, A2 contracts, the A5 contract ledger, differential tests, benchmarks | To look up what was changed |
| | `raftrs/coupling.md` | A3's coupling design: field correspondence table and views V1–V3, message field mapping and E1, per-path sites, boundary conditions B1–B35 (§5), usage conventions and trusted base (§7: what the caller must satisfy for the proof to hold) | When reading the proof; read §7 before using the port |
| | `raftrs/composition.md` | The A4 composition theorem: the rank index space, routing, `theorem_compose`, the list of assumptions | When reading the proof |
| | `raftrs/findings.md` | raft-rs defects flagged by the verifier and witnessed upstream (fit to share outside the project) | For outside readers |
| `case-studies/` | `case-studies/slate.md` | The four case studies and the reasons for choosing them | |
| | `case-studies/spec-sourcing.md` | Where the spec comes from: route A (prove it ourselves) vs route B (plug in the authors' model-checked TLA+) | |
| | `case-studies/survey-specula-rust.md`, `case-studies/survey/` (including `rust-raft-impls.md`: immature Rust Raft implementations, for bug hunting) | A system-by-system survey of the 12 Rust systems in the Specula table and of the candidates | For evidence |

Counterparts in the code: the method layer is `src/protocol/Raft/ghost_log.rs` and
`ghost_log_compose.rs`; the spec is `src/protocol/Raft/raft.rs` (plus `raft_composite.rs` and
`raft_refinement.rs`); the safety proof is `src/protocol/Raft/refinement_proof/`; the port is
`src/ports/raftrs/` (coupling layer `coupling.rs`, bridge `compose_bridge.rs`, α view `alpha.rs`);
the witness tests are in `scripts/bench/raftrs/origbench/tests/`.

**Reading order** (for the structure of the whole proof): `method/design.md` §2–§3 →
`spec/raft-spec.md` §1 → `raftrs/coupling.md` §1–§4 → `raftrs/composition.md` → in the code,
`inv` in `coupling.rs` and `theorem_compose` in `ghost_log_compose.rs`.

## 2. The only phase numbering: the A line

All work on the raft-rs line is laid out in time order as a single A line. The old numbers (Phase 0,
A0.5, M1–M4, 0/0b/0b-0/0b-1) are no longer used; read the old labels in code comments using the key
below.

| ID | Content | Status | Recorded in |
|---|---|---|---|
| A0 | Three rounds of spec hardening: filling gaps against raft.tla, adding the actions raft-rs needs to close, truncation and old-term replication; rebuilding the safety proof | Done 2026-09-08 | `spec/raft-spec.md` §3–§4 |
| A1 | Port: raft-rs compiles inside the crate, with 98% kept verbatim | Done 2026-09-07 | `raftrs/port-audit.md` §1–§4 |
| A2 | Move into `verus!` and discharge the exec-level obligations (overflow, out-of-bounds, unwrap); refinement not proved | Done 2026-09-07 | `raftrs/port-audit.md` §5 |
| A3 | Instrumentation and coupling: the ghost log is embedded in the code, and all 17 actions close | Done 2026-09-08 | `raftrs/coupling.md` |
| A4 | Composition theorem: N per-node certificates + a causal schedule ⇒ distributed safety | Done 2026-09-08 | `raftrs/composition.md` |
| A5 | Panic-freedom (`abort` carries `requires false`) + witness tests for the sites the verifier flagged | Done 2026-09-22 | `raftrs/port-audit.md` §6, `raftrs/findings.md` |
| A6 | Runnable host (five processes over TCP) + diff-2 lint (CI) + final ledger + measured burden | Done 2026-09-23 | `raftrs/port-audit.md` §7, §10, §11 |
| A7 | Cheap extensions outside the gate: relaxing the rule for gated-out messages, pre-vote + priority, group commit, forwarding / transfer / check_quorum, batching | Done 2026-09-22 (`batch_append` / `skip_bcast_commit` stay outside the gate) | Same as above; ledger in `raftrs/port-audit.md` §6.1–§6.5 |
| A8 | ReadIndex (Safe mode, the strong tier: the spec gains read actions and linearizable reads are proved as `ReadsLinearizable`; `read_only.rs` enters the verified region) | Done 2026-09-23 (lease read permanently out of scope) | Same as above; ledger in `raftrs/port-audit.md` §6.6, theorem in `spec/raft-spec.md` §4 |
| A9 | Membership change + learners (touches the foundations: the rank index space, c_bound) | To do | Same as above |
| A10 | Snapshot / compaction + request_snapshot (depends on A9) | To do | Same as above |

Key to code labels: `[A2 R1]` is the A2-era marker for "function body not yet verified"; `R2c` is the
third batch of A2 records (the ReadIndex entry precondition takes its name from it); `[A3]` and
`[A4 …]` mean A3 and A4; `[0b-0 …]` and `[0b-1 …]` mean A5. These labels stay in the code unchanged.

## 3. Other numbering schemes (each a separate system, no overlap)

| Scheme | Meaning | Source |
|---|---|---|
| B1–B30 | Trust boundary conditions: points where the code and the spec do not line up and that are handled by an assumption or by the choice of view. Often cited: B1, the vote-rejection guard relaxed to `true`; B6, one entry per append (retired in A7-5); B7, trusted abort (withdrawn in A5); B12, wire messages carry the term; B20, modeled messages come from a configured voter; B22, the heartbeat commit stays in bounds; B23, the log is already persisted when an election is won; B24, a granting pre-vote response carries commit 0/0; B25, raft-rs #511 (a term-0 node rejecting a pre-vote); B26, commit-by-vote from a higher-term PreVote; B27, `group_id > 0` for `assign_commit_groups`; B28, a transfer message's term is not above this node's; B29, a forwarded TransferLeader reaches only the named leader; B30, `batch_append` stays outside the gate; B31, a read context is used once per term (caller precondition); B32, the read context is non-empty; B33, LeaseBased reads are out of scope | `raftrs/coupling.md` §5 |
| T1–T9 | Categories of transformation allowed in the port (T3 equivalent rewrite, T4 monomorphization/Deref, T5 removing unsafe, T9 one-off rewrites) | `raftrs/port-audit.md` §2 |
| E1 | Emission rule: every component of every wire message of a **modeled type** in the queue has a matching Send in the ghost log whose content equals the view of the state at that time; messages of unmodeled types are zero-semantics messages and lie outside the certificate (A7-1); an append carrying k entries is k components (A7-5 BR1) | `raftrs/coupling.md` §2 |
| V1–V4 | View conventions: role-frozen votes_granted, leader-frozen match_index, next_index as a ghost shadow, (A8) the `ReadOnly` queue ↦ `pending_reads` with `served_ctxs` as a ghost shadow | `raftrs/coupling.md` §1 |
| H1–H8 | Eight raft-rs behaviors uncovered by the third hardening round of A0 | `spec/raft-spec.md` §3 |
| BR1–BR3 | The three method-level rules for batching: bundle view, ghost decomposition, modify-is-resend (formerly R1–R3, renamed BR because the names clashed with the A2 record numbers) | `raftrs/roadmap.md` §3 |
| diff-1 / diff-2 | Port diff (original code → compilable version) / instrumentation diff (added lines only) | `raftrs/port-audit.md` |
| ③a / ③b / ③c | The three tiers of guarantee for the third clause of the interface contract: static analysis / runtime assertions / Verus proof. This project does only ③c; the first two tiers are the method's fallback paths to a weaker guarantee | `method/design.md` §4 |

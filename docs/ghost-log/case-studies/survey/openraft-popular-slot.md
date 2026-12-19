# openraft — re-score for the **popular** slot (axes 9 & 10 only)

Sections 1-8 are **not** repeated. Read them in
`openraft.md` (identity, engine/runtime split, code-shape
metrics, Specula bug list, effort table, verdict Optional).
This file adds only the two RUBRIC2 axes and re-reads the round-1 verdict
against the *popular-slot* weighting (user base and production use dominate;
crisp safety property and portable code shape required; a protocol family
different from Raft is preferred).

Numbers below that are new (not in `openraft.md`) carry their command.

---

## 9. Bug-likelihood assessment — **2 / 5**

### Maturity signals

| signal | value | source |
|---|---|---|
| release status | **`0.10.0-alpha.34`** (stable line is 0.9); still pre-1.0 after 4 years | `gh api repos/datafuselabs/openraft`, workspace `Cargo.toml` |
| age of protocol-critical code | `engine/` was introduced in the 2022 "Engine" refactor; the crate itself forks async-raft (2021) | `openraft.md` §1 |
| activity | `pushed_at 2026-09-08`, daily commits, 2045 stars, 29 open issues | `gh api repos/datafuselabs/openraft` |
| test suite vs core | `cloc openraft/tests openraft/tests-turmoil` = **18,134 Rust code lines / 162 files**, plus **5,517 lines in 34 pure-state engine unit-test files** (`engine/tests/*_test.rs`) against ~9.5K LOC of protocol code ⇒ **≈ 2.5 : 1 test : core** | `cloc` |
| deterministic simulation in CI | **yes** — `tests-turmoil/` checks 12 named invariants tagged to Ongaro's dissertation and Vanlightly's `raft-tlaplus` (Election Safety, Log Matching, Leader Completeness, State Machine Safety, Committed-On-Quorum, Committed-Immutable, state ordering, monotonicity) | `openraft.md` §4 |
| Jepsen in CI | **yes** — `openraft/jepsen/`, 8 nemeses on every push to `main` | `openraft.md` §4 |
| fuzzing | no cargo-fuzz / OSS-Fuzz target found | round-1 search |
| prior formal-methods study | **yes, and it found nothing**: Specula model-checked 447M+ states across 5 configs with **0 violations**; Antithesis reports (2026 blog) bugs without details; no TLA+/Ivy/Coq artifact of openraft's own protocol exists | `openraft.md` §4-5 |

### Structural signals

- **Own invention vs well-trodden reference.** This is the axis that mattered in
  raft-rs, and openraft scores *badly for bug-hunting but well for confidence*:
  the trunk is Raft, but openraft deliberately deviates in ways that are its own
  design — vote = `(LeaderId, committed)` with a **partial order**, leader
  identity `(term, node_id)` allowing **two leaders per term** in the default
  `leader_id_adv` mode, leader **leases** gating vote granting, leader survival
  across restart, N-way joint consensus over `Vec<BTreeSet>`, and a
  local-committed vs cluster-committed distinction. That is a lot of
  own-invention surface — which is precisely why Specula's `Trace.cfg` had to
  **drop ElectionSafety** ("openraft allows multiple leaders per term via vote
  ordering"). But 447M states over that surface produced zero violations, and
  the deviations are documented in `docs/protocol/*.md` rather than accidental.
- **TODO/`debug_assert`-only guards** (the residual risk): 21 `unwrap()`,
  3 `panic!`, 3 `unreachable!`, **26 `debug_assert`** inside `engine/`
  (counts from `openraft.md` §3). Four of these were flagged by Specula's code
  audit as guards that silently no-op in release
  (`engine_impl.rs:691-692`, `engine_impl.rs:833`,
  `replication_handler:177`, `following_handler:168`, `leader_handler:53`).
- **Rarely exercised paths**: `leader_id_adv` vs `leader_id_std` type-config,
  joint membership with >2 sub-configs, snapshot install racing log truncation,
  the linearizable-read (`handle_get_linearizer`) path, restart-with-persisted-leader.
- **Protocol decisions outside the Engine** — ~250-300 lines in
  `core/raft_core.rs`, notably `self.engine.state.update_committed()` called
  directly at `raft_core.rs:1662`, i.e. a follower commit step that bypasses the
  state machine the maintainers themselves say all transitions must go through.
  This is the single most promising structural smell in the codebase.

### Property signals

Crisp and standard: Election Safety, Log Matching, Leader Completeness, State
Machine Safety — already enumerated by openraft's own `tests-turmoil/README.md`.
No problem here; but ElectionSafety has to be restated per `CommittedLeaderId`
in adv mode, and that restatement is new proof work, not reuse.

### Score

**2 / 5.** Mature-enough Raft trunk, 2.5:1 test ratio, deterministic simulation
*and* Jepsen in CI, and a 447M-state model-checking campaign that found nothing.
The `0.10.0-alpha` label overstates the immaturity — 0.9 is what people run. The
residual bug surface is concentrated in release-silent `debug_assert`s and in the
protocol steps that leaked out of `Engine`, i.e. mostly panic-class, not
safety-class.

### Three prove-or-find targets

1. `openraft/src/core/raft_core.rs:1662` — `self.engine.state.update_committed(committed)`
   executed outside `Engine`, on the follower's append-entries response path.
   Obligation: the ghost segment for `LFollowerAppendEntries` must close with the
   committed index advanced only up to `min(leaderCommit, lastLogIndex)` *of the
   log the same segment just wrote*. If the direct write can outrun the log write
   (out-of-order RPC, `commit.md`'s local-vs-cluster committed), the segment does
   not close.
2. `openraft/src/engine/engine_impl.rs:691-692` — `establish_leader()` ignores the
   result of `update_vote(committed)` behind a `debug_assert!`. Prove-or-find:
   panic-freedom obligation in the port, plus the refinement obligation that the
   post-state `vote` equals the committed self-vote.
3. `openraft/src/engine/handler/vote_handler.rs` + `proposer/` — the partial-order
   vote comparison in `leader_id_adv` mode (two leaders per term). Prove-or-find:
   state a `CommittedLeaderId`-indexed Election Safety and try to prove it; this is
   the one place where openraft's own invention, not Raft, carries the safety
   argument, and it is the part Specula's trace config gave up on.

---

## 10. What would our result look like?

**(a) Everything closes.** "We ported openraft's 9.5K-line `Engine` into Verus,
wrote an atomic Raft spec matching openraft's `(LeaderId, committed)` vote order,
and machine-checked that every one of its 15 handler entry points refines that
spec, discharging 21 `unwrap` and 26 `debug_assert` sites as proof obligations;
this is the first end-to-end machine-checked safety certificate for a Raft engine
that permits two leaders per term, and it confirms Specula's 447M-state result
with an unbounded proof."

**(b) Something does not close.** "The follower's direct `update_committed` call
in `raft_core.rs`, which bypasses the `Engine` that openraft's own documentation
designates as the sole owner of protocol transitions, cannot be shown to refine
any commit action of the spec under out-of-order append-entries responses."

Honest reading: **(a) is the likely outcome and it is not "nothing to report" —
but it is the *same* report as raft-rs.** Two "we proved a mature Raft engine
safe and found no safety bugs" results is one result told twice; the second one
would have to be sold on the adv-mode multi-leader-per-term invariant being
genuinely new, which is a proof contribution, not a bug-finding one. For the
*popular* slot the rubric explicitly says the bug story may be thin — the
disqualifier here is not the thin bug story, it is that **the protocol family is
Raft again**, which the popular slot explicitly asks us to avoid, and that
sections 6-7 price the spec+proof fork at 2-3 weeks *before* the port starts
(~7-9 wk total in std mode, 12-16 wk in adv mode) rather than the near-zero the
raft-rs reuse suggested.

## Popular-slot re-verdict: **No for this slot** (unchanged Optional overall)

Best-in-class code shape among async Raft crates and a real production user base
(Databend meta-service, CnosDB; not GreptimeDB, see `openraft.md`; 717,869 recent crates.io downloads
— `curl crates.io/api/v1/crates/openraft`, higher than raft-rs's 152,509). But it
fails the popular slot's two tie-breakers at once: same protocol family as the
case study we already have, and a result that reads as a duplicate of it. Keep it
as the fallback if every non-Raft candidate turns out to be unportable.

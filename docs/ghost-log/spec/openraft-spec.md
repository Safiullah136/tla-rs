# RaftOR: openraft's copy of the Raft spec, and every change made to it

> Started 2026-10-05 (branch `openraft`, `../openraft/roadmap.md` §2, phase O0). `src/protocol/RaftOR/`
> is a copy of `src/protocol/Raft/` (the spec, its safety proof and the method layer), taken at the state of
> the raft-rs line on 2026-10-05 and verified unchanged (441 items). The raft-rs spec is frozen; openraft's
> widenings are made here, one numbered change at a time, each recorded below with its reason, what it
> touched in the proof, and why it is a widening (so that O9, the theorem `raft-rs spec ⊑ RaftOR`, can be
> proved once at the end). The format follows `raft-spec.md` §3's hardening rounds.

## 0. Rules

- Every change is a **widening**: the set of behaviours grows. A change that would shrink it is an
  openraft-shaped tightening and is reworked (`../openraft/roadmap.md` §2, the rule for changes; O9 checks it).
- The spec stays model-checkable by inspection (`feedback`: abstract spec, judged by inspection). Where a
  change introduces an unbounded choice, the bound a model checker would use is stated.
- No `assume`. Every change re-verifies the whole `RaftOR` tree on the pinned Verus, with zero auto-chosen
  trigger notes.

## 1. Changes

### S2 — a timeout may jump to any higher term (2026-10-05)

**Change.** `LTimeout(s, s_, c, new_term, sent_packets)` takes the new term as a parameter, with the guard
`new_term > s.current_term`, in place of the fixed `s.current_term + 1`; the `RequestVote` it sends carries
`new_term`. `LNextAtomic`, the composite dispatcher and the distributed model's two action-dispatch sites
quantify over `new_term`; the proof's step kinds carry no parameters, so they pass `s_.current_term` as the
witness.

**Why openraft needs it.** In adv mode a node that was following `(T, M)` campaigns at `(T + 1, self)`.
Under the ballot encoding `enc(T, N) = T·|U| + rank(N)` (`../openraft/roadmap.md` §2), that is a jump
from `enc(T, M)` to `enc(T + 1, self)`, over the ballots of the other nodes of term `T`.

**Why it is a widening.** raft-rs's step is the special case `new_term = s.current_term + 1`.

**Proof impact.** 21 sites relied on `+ 1`; all of them only need "strictly above the old term":
`lemma_action_request_vote_implies_timeout` now ensures `term == s_.current_term > s.current_term`;
the Timeout clauses of the vote and term inductions (`log_induction_votes.rs`, `log_induction_terms.rs`)
and the RequestVote uniqueness and integrity arguments in `invariants.rs` use the inequality. One lemma,
`lemma_configs_in_universe_inductive` (`membership_induction.rs`), hit its `rlimit(30)` with the new
quantifier shape; per the project rule it was split, not raised: the stepping server's configuration case
analysis is now `lemma_stepping_server_config_in_universe`.

**Model checking.** `new_term` ranges over the bounded term set a checker uses for Raft (raft.tla's
`MaxTerm`), as the other term-valued parameters do.

### S3 — rejections may truncate and echo the read clock (planned)

### S4 — a prev below commit counts as matching (planned)

### S5 — the snapshot reply's match is a range (planned)

### S6 — the accepted prefix (planned)

### S7 — reads: an uncommitted current-term read index, local answers, prefix acks (planned)

### S8 — persistence, restart and leader restore (planned)

## 2. Verification status

| Date | Change | Items | Errors | Time |
|---|---|---|---|---|
| 2026-10-05 | copy, unchanged | 441 | 0 | 1 min 38 s |
| 2026-10-05 | S2 | 442 | 0 | 1 min 46 s |

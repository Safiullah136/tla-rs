# Round-2 rubric addendum — "will we actually find a bug?"

Base rubric: `/home/users/zihao/ghost-log-refinement/docs/ghost-log/case-study-survey/RUBRIC.md`
(sections 1-8; read it first — it defines the method, its hard constraints, and the output format).
Round-1 results for the 12 Rust systems in Specula's Table 1 are in the sibling files of that
directory and are summarised in `../case-study-survey-specula-rust.md`.

Decision this round implements (user, 2026-09-09): **4 case studies = 2 with real user bases +
2 young / not-well-developed ones whose explicit purpose is to FIND BUGS.** raft-rs is one of the
"popular" two and is already done. So we are choosing 1 more popular system and 2 young ones.

Keep all 8 sections of the base rubric, and ADD these two sections to every file:

**9. Bug-likelihood assessment** — the new primary axis. Be concrete and evidence-based:
   - Maturity signals: age of the protocol-critical code (`git log --follow` on the core files),
     release status (0.x? alpha? 1.0?), test suite size vs core LOC (`cloc` on tests), presence of
     fuzzing / deterministic simulation / Jepsen / model checking in CI, number of closed
     correctness bugs in the issue tracker (`gh search issues --repo X label:bug` and grep titles
     for consistency/safety/data-loss words), whether the project has ever been the subject of a
     formal-methods study (search: TLA+, Ivy, Coq, Verus, Kani, Loom, Jepsen, Specula).
   - Structural signals: how much of the protocol logic is the project's OWN invention vs a
     translation of a well-trodden reference implementation (this is the single strongest signal —
     in raft-rs the etcd-translated trunk had zero safety bugs while every Specula finding was in
     tikv's own additions or in etcd's own TODOs); presence of `TODO`/`FIXME`/`unimplemented!`
     comments in protocol paths (grep and count, quote the interesting ones); features that are
     rarely exercised (config-gated paths, recovery paths, membership change).
   - Property signals: does the system HAVE a crisp safety property that a spec can state
     (linearizability, log matching, session/key agreement, TCP segment ordering)? If the only
     failures are liveness/performance, our method cannot find them and the candidate is out.
   - Output: a 1-5 score with justification, plus a short list of the 3 most promising
     "prove-or-find" targets inside the codebase (file:function level).

**10. What would our result look like?** — write the two sentences we would be able to put in the
   paper if (a) everything closes, (b) something does not close. If (a) reads as "nothing to
   report", say so; that is a reason to reject a candidate for the young slots.

Scoring the two slots differently:
- **Popular slot**: user base and production use dominate; the bug story may be thin. Must have a
  crisp safety property and a portable code shape. Ideally a different protocol family from Raft.
- **Young slot**: bug likelihood dominates. Small (core ≤ ~5K LOC so the whole pipeline fits in
  weeks), has a real safety property, is genuinely used by someone (not a paper artifact with zero
  users — "not well developed" means young/immature, not abandoned), and preferably has NOT been
  model-checked before (or has, so we can compare).

Same working rules as round 1: shallow clones under
`<scratchpad>/repos/<name>`,
`cloc` + greps for every quantitative claim, `gh api repos/<owner>/<repo>` for stars/pushed_at,
WebSearch/WebFetch for specs, proofs and prior formal-methods work. Never modify anything under
/home/users/zihao/ghost-log-refinement. Write one file per system into
`<scratchpad>/survey/`.
State clearly what you could not determine.

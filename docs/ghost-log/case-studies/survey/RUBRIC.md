# Case-study suitability survey — rubric

Context. We verify Rust distributed-protocol implementations in Verus with the
"ghost-log refinement" method: the existing code is ported (near-verbatim) into a
Verus crate, a hand-written atomic protocol spec (TLA+-style state machine in
Verus) plus a machine-checked distributed safety proof exist for the protocol,
handlers are instrumented with a ghost log whose closed segments refine spec
actions, and a composition theorem lifts per-node certificates to cluster safety.
Reference case: tikv/raft-rs (pure synchronous state machine, `Raft`/`RawNode`,
~6K LOC core, no async, no unsafe, no atomics; spec + safety proof pre-existed).

Hard constraints of the method (Verus):
- Core protocol logic must be **sequential handler code**: no `async fn` in the
  core state machine, no tokio channels inside the logic (an event loop around a
  sync core is fine and is treated as host).
- No `unsafe`, no `std::sync::atomic` with orderings, no weak-memory reasoning.
- Crypto/hashing/serialization may be treated as trusted `external_body` if they
  are behind clean function/trait boundaries.
- We need (or must write) an **atomic spec** of the protocol and a **safety
  proof** (inductive invariant) in Verus. Existing TLA+ specs (incl. the one
  Specula generated, in the specula-case-studies repo under
  `systems/<x>/modules/*/runs/*/spec/*.tla`) are useful starting material but not
  a proof.
- The method proves **safety** only (no liveness, no crash-recovery model unless
  added to the spec). Bugs we can "find" are: (a) safety violations (code does a
  step the spec forbids) — surfacing as an unclosable action; (b) panics/unwraps
  — via Verus panic-freedom, if aborts are made proof obligations.

For each system produce a markdown file `<system>.md` in this directory with:

1. **Identity**: repo URL, what it is, stars, last commit date, maintenance
   status (active/archived/superseded), successor if any, language mix.
2. **Core protocol module(s)**: which crate/files hold the consensus/protocol
   state machine; LOC of that core (use `cloc` on those files; also give total
   crate LOC); whether the core is separable from I/O (a `step(msg) -> outputs`
   shape like raft-rs `RawNode`, or logic interleaved with network/storage).
3. **Code-shape metrics** on the core (give counts with the grep used):
   `async fn`, `.await`, `tokio::`/`futures::` usage, `unsafe`, `Atomic*`/
   `Ordering::`, `Arc<Mutex`/`RwLock`, `unwrap()`/`expect(`/`panic!`/`assert!`,
   trait objects/generics, crypto crate usage (ed25519, blake, sha, bls, …),
   serialization inside logic, `HashMap` iteration order dependence.
4. **Spec & proof availability**: is there a published TLA+/Ivy/Coq/Isabelle
   spec or safety proof for this exact protocol (cite); what Specula's generated
   spec looks like (file names, LOC, invariants named in `.cfg`); does OUR repo
   have anything reusable (only Raft: atomic spec + full safety proof).
5. **Specula's bug list for this system** (from
   `systems/<x>/overview.md` and `.../spec/confirmed-bugs.md` /
   `bug-report.md` in the specula-case-studies checkout, plus the paper's
   Table 1 numbers): classify EACH bug as safety-violation / panic /
   liveness / crash-recovery / weak-memory / other, and say for each whether our
   method would surface it (and via which obligation) given a suitable spec.
   Also note how many were found by model checking vs code review, and
   confirmation status / upstream issue links.
6. **Effort estimate** for our pipeline, split into: spec writing, safety proof,
   Verus port (with the specific blockers found in 3), ghost-log
   instrumentation, composition (mostly reusable). Compare to raft-rs where
   port+instrumentation+composition took ~1 week with spec+proof pre-existing,
   and the Raft spec+proof itself took several weeks.
7. **Story value**: protocol family (is it a different family from Raft?),
   notability of the project, overlap with Specula's evaluation (direct
   comparison on the same code), whether the bugs are safety-typed.
8. **Verdict**: one of {Recommended / Optional / No} with a 3-5 sentence justification, and
   the single biggest risk.

Method: shallow-clone the upstream repo into
`<scratchpad>/repos/<name>`
(`git clone --depth 1`), run `cloc` and greps there. The Specula case-study
records are already checked out (sparse) at
`<scratchpad>/specula-cs/systems/<x>/`
(run `git sparse-checkout add systems/<x>` there if a directory is missing).
Use `gh api repos/<owner>/<repo>` for stars / pushed_at. Use WebSearch/WebFetch
for published specs/proofs. Do NOT modify anything under
/home/users/zihao/ghost-log-refinement. Be quantitative and cite file paths /
commands for every claim. Write the file even if partial; say what you could
not determine.

# Immature Rust Raft implementations: case-study candidates for bug hunting (2026-09-24)

**Goal: show that refinement can find bugs in real code.** The core of raft-rs is a translation of etcd, so
its protocol layer is unlikely to yield further bugs that refinement can catch (our only refinement-specific
finding, finding 4, also arises from the interplay of two optimizations that TiKV added itself). The odds of
finding a bug depend on "how many places in the code are the authors' own protocol decisions", so this survey looks
specifically for Rust Raft implementations whose **protocol logic the authors wrote themselves and which
are still immature**.

Why Raft:

1. The spec and the safety proof already exist, so switching implementations only takes porting,
   instrumentation and hookup; the most expensive part has already been paid for.
2. As a side effect, it tests whether "the spec is abstract enough and not tailored to raft-rs": any place
   where a second implementation fails to match shows where the spec still has the shape of raft-rs
   (this and the "spec simplification" item before A9-2 in `raftrs/roadmap.md` cross-check each
   other).

This track does not take any of the four slots in `slate.md` (that slate deliberately has no second Raft,
since it is meant to answer "does the method only work for Raft?").

## Selection criteria

- The protocol logic is implemented in-house, not a wrapper around raft-rs / openraft;
- The core is synchronous (our method is expensive for async code; async is cheap only when "the wait
  happens at the start of an action"; see the discussion in the roadmap);
- It has some users or following, and is not a zero-user paper prototype or course project.

## Method

We took the top 60 results of `gh search repos raft --language=rust --sort=stars`, shallow-cloned a dozen or
so of them, and counted non-test `.rs` lines, `async fn` / `.await` occurrences, Cargo dependencies (whether
they depend on raft / openraft / tokio), feature keywords, and in-repo `.tla` files. The feature assessments
come from keyword counts and READMEs; **the code was not read closely**. The first step before starting work
is to read the core files and confirm how far the protocol variant is from our spec. The clones are under
`raftsurvey/` in the session scratchpad.

## Candidates

| Project | Non-test code | Structure | Features | Status |
|---|---|---|---|---|
| **sile/noraft** | About 6,000 lines (`node.rs` 2,699, `log.rs` 1,509, `quorum.rs` 617) | Synchronous, `no_std`, no I/O: the node only emits a sequence of actions (set timeout, save term / vote, broadcast / send message, append to log, install snapshot) for the caller to execute, a shape close to raft-rs's Ready | Membership changes (74 joint-related keyword hits), snapshots, read requests | Published on crates.io 2026-02 (0.7.1, about 4,400 downloads), successor to the author's 2024 `raftbare` (about 9,000 downloads); 54 stars; describes itself as "a direct implementation of the Raft paper, apart from a few optimizations"; has property-based tests (`pbt/`) |
| **erikgrinaker/toydb** | Raft part about 3,600 lines (`node.rs` 2,219, `log.rs` 691) | Synchronous, a `step`-based state machine, 0 async | Elections, replication, read requests; no membership changes, no snapshots | 7,300 stars; a distributed SQL database for teaching, by an author who worked on CockroachDB; high code quality, thorough scenario tests |
| **frugalos/raftlog** | About 3,800 lines | Synchronous, but built on futures 0.1 | Membership changes, snapshots | Used in the frugalos distributed storage system; unmaintained since 2021; 49 stars |
| **andreev-io/little-raft** | About 1,300 lines | Synchronous | Basic features + snapshots | 450 stars; few features |
| **deventlab/d-engine** | About 44,000 lines | async (478 `async fn`, 698 `.await`) | Very complete: membership changes, learners, snapshots, read requests | **The author wrote a 661-line TLA+ spec** (`tla/Raft.tla`); created 2025-03; 53 stars |

Excluded: minikv (depends on raft-rs), rockraft / octopii (depend on openraft), sorock, spacewalkhq/raft-rs,
raft-lite, one-file-raft (async with no TLA+, or too small); for openraft and async-raft see `openraft.md` /
`async-raft.md`.

## Recommendation

1. **First choice: noraft.** Its shape is almost the same as raft-rs, so the method applies directly; the
   protocol logic is entirely the author's own, including the author's own optimizations; it is young and
   maintained by one person, but has real downloads; 6,000 lines, estimated at 1–2 weeks (less if we do
   only elections and replication).
2. **Second: toydb.** Its structure fits just as well and it has fewer features, so the odds of finding a
   bug are low; but it has many readers, so any problem we find would be convincing.
3. **d-engine as the fallback.** Its draw is the author's own TLA+ spec, which would let us try the "use the
   authors' spec directly" route (route B in `spec-sourcing.md`); its large async codebase makes it
   expensive.

## Scheduling dependencies

- Schedule this after the raft-rs "spec simplification": first tidy the spec into an abstract form, then
  check it against a second implementation; only then does the result show that the spec is not tailored
  to raft-rs.
- noraft's membership change is joint-style, so including membership changes has to wait until after
  raft-rs's A9-2; elections and replication alone can start as soon as the spec simplification is done.

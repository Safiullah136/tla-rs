# Case-study slate: 2 popular + 2 young (decided 2026-09-09)

## Selection criteria (fixed 2026-09-29)

These criteria supersede the slot structure below for every new choice. The paper targets OSDI, and
verifying multi-threaded code is a follow-up project, not part of this paper. Criteria 1–9 are required;
10 and 11 are preferences that break ties.

**Can we do it at all?**

1. **Code shape.** The protocol core is a single-threaded state machine that handles one input at a time.
   No `unsafe`, no atomics, no memory shared across threads. `async` may appear only in the layer around the
   core, which is treated as host.
2. **A crisp safety property.** It can be stated as "no execution ever reaches a bad state". Convergence,
   liveness and performance properties are out of reach of the method.
3. **A source for the spec, and a spec that can stay abstract.** A normative standard, the authors' own
   model, or a published protocol. The spec must be model-checkable and must not follow the code's
   structure; implementation detail is absorbed by the coupling, as in raft-rs.
4. **A manageable size.** A core of a few thousand lines (raft-rs's 6K is the reference), so that the port,
   the spec and the proof fit in a few months.

**Is it worth doing for OSDI?**

5. **Practical impact.** We can name who uses it: large deployments, downloads, dependent projects. The
   project is maintained; a stalled one weakens the case.
6. **An evaluation in a real system.** The verified code can replace the original in a real system under
   real load, and performance does not drop.
7. **A bug story.** Bugs of the kind the proof excludes have occurred in practice, with issues as evidence.
   Ideally the method finds a new bug, or reproduces a known one: the original shows it, the verified version
   excludes it. What "everything closes" and "something does not close" would each let us write is known
   before we start.
8. **Distance from prior work.** No code-level verification of this code exists. If the authors have a model,
   it is usually bounded; we give an unbounded, code-level proof.

**How do the case studies fit together?**

9. **Different protocol families and different spec sources** across the set, answering "does it only work
   for Raft?" and "was the spec trimmed to fit the code?".
10. *(Preferred.)* Each case study shows a different side of the method.
11. *(Preferred.)* The set tells one story, for example TiKV from replication to transactions.

## The 2026-09-09 slate

User decision, 2026-09-09: there will be **4 case studies = 2 with many users + 2 with few users and immature
code**, and the explicit goal of the latter two is to **actually find bugs**. This document is the slate that
came out of three rounds of surveying (the 12 Rust systems in Specula's Table 1, candidates for the popular
slot, and candidates for the young slot plus the discovery pass). The per-system evidence is in `survey/`
(24 files, about 4.6K lines); the scoring criteria are in `survey/RUBRIC.md` and `survey/RUBRIC2.md`
(axis 9: bug likelihood; axis 10: what each of the two outcomes would let us write).

## 0. The slate

| Slot | System | Core LOC | Code shape | Spec source | Users | Bug likelihood | Estimate |
|---|---|---|---|---|---|---|---|
| Popular 1 | **tikv/raft-rs** (done) | 6K | Synchronous, 0 async/unsafe/atomic | Ours (aligned with raft.tla) | tikv | — | Done |
| Popular 2 | **smoltcp** `socket/tcp.rs` | **2.9K** | `process(&mut self, ip_repr, repr) -> Option<reply>`, 0 async/await/unsafe/atomic/Arc/Vec/HashMap, 5 unwraps | Ours, anchored to **RFC 9293** (a normative document) | **1.58M recent downloads**, 4,592 stars, 105 reverse dependencies, Redox/embassy/esp-wifi | 3/5 | 3–5 months (the port itself only 2–3 weeks) |
| Young 1 | **oxidecomputer/omicron** `trust-quorum/protocol` | **3.7K** | `Node::handle(msg)`, **0 async/await/unsafe/atomic/panic!** | **Their own** in-repo TLA+ (39KB, bounded: 5 nodes / 3 epochs / cryptography abstracted) | The rack control plane Oxide ships | 4/5 | TBD (best shape, spec already exists) |
| Young 2 | **apache/iggy** `core/consensus` | ~6.5K non-test | 26 async fn (without tokio), 38 `panic!`, 0 unsafe | **None** (only a deterministic simulator) | ASF top-level project, 4,835 stars, clustering not yet released | **5/5** | TBD |

Alternates: the **tendermint-rs light client** (runner-up for the popular slot: 2.4K LOC, the lowest cost at
2.5–4 months, in-repo TLA+ already available); **slatedb** (runner-up for the young slot: 3.2K LOC, real
users, can be compared head-to-head with Specula on the same commit).

## 1. Why these four

**Four protocol families, no repeats**: consensus (Raft), transport (TCP), key escrow and reconstruction
(threshold secret sharing + epoch configuration), replication (VSR). The question reviewers are most likely
to ask, "does your method only work for Raft?", therefore has a direct answer.

**One example of each of the three kinds of spec provenance.** This matters more than the protocol families,
because "you trimmed the spec to fit the code" is the most common line of attack on this kind of work:

1. **A normative external document**: smoltcp's spec is anchored to RFC 9293 §3.10.7; we write the spec, but
   we are not free to trim it;
2. **A formal model written by the system's own authors**: trust-quorum's TLA+ lives in their repository
   (PR #8347), and all we do is turn its bounded model checking into an unbounded proof; the spec is not ours
   at all;
3. **No spec at all**: iggy wrote VSR from scratch and has only a deterministic simulator; this case answers
   "what does the method cost when no spec exists?".

raft-rs falls into category 2.5 (we wrote the spec, aligned with raft.tla).

**How bug likelihood is ranked** (RUBRIC2 axis 9): the strongest signal is "whether this protocol logic is
the project's own invention, or a translation of some reference implementation that has been tested over and
over". This is exactly what raft-rs showed: the trunk translated from etcd had zero safety bugs, and all four
bugs Specula found were in code tikv added itself or in places where etcd itself had left a TODO. By this
measure: iggy (VSR written from scratch, 10 months) > trust-quorum (in-house protocol, since 2025-04) >
smoltcp (the RFC is 50 years old, but the implementation is their own, and its state machine has never been
model-checked) > raft-rs (a translation).

## 2. Bug leads already found during the survey (not yet verified)

These turned up while reading code during the survey, and can be chased before formal work begins:

- **smoltcp #815** (confirmed at HEAD): `process` in `socket/tcp.rs` has no `(Established, Syn)` arm, so such a
  packet falls into `_ => { net_debug!("unexpected packet"); return None; }`, whereas RFC 9293 §3.10.7.4
  requires a challenge ACK in reply. There is also #851 (`accepts` accepts an RST addressed to a different
  socket).
- **omnipaxos** `util.rs:36`: `PromiseMetaData::partial_cmp` is not a valid partial order; two distinct nodes
  with equal `(n_accepted, accepted_idx)` satisfy both `a < b` and `b < a`. (omnipaxos itself was dropped for
  lack of users, but this lead is worth writing up on its own.)
- **omicron trust-quorum**: its issue tracker already has an issue saying that a core function "is probably
  wrong".
- **openraft** `core/raft_core.rs:1662` calls `engine.state.update_committed()` directly, bypassing the Engine
  that the docs claim "owns all state transitions": a structural smell, not necessarily a bug.

## 3. Rejected (with reasons, so they are not surveyed again)

- **openraft**: the best shape of any async Raft (Engine 3.9K, 1 async fn), but it is the same family as
  raft-rs, Specula found nothing across 447 million states, and even std mode would take 7–9 weeks; the
  result would duplicate raft-rs's.
- **LDK**: `channel.rs` is 14,253 non-test lines, about 43K together with
  channelmanager/chan_utils/channelmonitor, 7 times the size of raft-rs; moreover, the safety properties
  depend on what Bitcoin scripts can spend, so the transaction layout enters the invariants and cannot be left
  `external_body`; 9–15 months.
- **xline**: archived by the CNCF in 2025-09, last human commit 2024-12; the CURP fast-path decision lives in
  the async client. A correction to the record: Specula "finding no bugs" on xline is not evidence, since that
  run was `partial-pipeline`, low confidence, generated only a spec, and has no TLC log.
- **vsr-rs**: the cleanest shape, at 1,045 lines, but zero users and only five days of git history, and the
  author already has an 8,391-line Lean 4 draft PR proving `NoPanic ∧ PrefixAgreement ∧ Durability`, which
  coincides exactly with what we would prove.
- **omnipaxos**: an even better shape than raft-rs, with a concrete lead, but zero commits in 2026, last
  release 2023-11, and three of its five reverse dependencies belong to the same hobbyist author; moreover,
  the code to be verified has changed by 1,501+/1,814− since v0.2.2, so it is not code anyone is running. It
  falls foul of "young ≠ unused".
- The rest of Specula's table: async-raft (dead since 2021), HotShot (archived, all async + RwLock),
  Aptos Quorum Store (atomics + DashMap), arc-swap/papaya/kanal/left-right (weak memory, beyond the method's
  reach), Sui (the best bug story, but the DAG proof takes 8–12 weeks, 5–7 months in total), Autobahn
  (17 stars, zero issues, the cryptography is an author's FIXME), AptosBFT (both the shape and the proof
  blueprint fit, but its only bug is a crash window that upstream does not acknowledge).
- The rest of the discovery pass: restate replicated_loglet (120 awaits / 15 atomics), commonware simplex
  (1,204 awaits), turso mvcc (137 atomics), epkv (16 stars, no users), the PGo-generated
  locksvc/dqueue/raftkvs, foca/chitchat/corrosion (no crisp safety property), openmls (33K lines and already
  the subject of extensive formal work).
- **neon safekeeper** (23K stars, 2,205 lines, in-repo TLA+) and **malachite** (a Quint model, but the
  agreement invariant has not yet been machine-checked) were not surveyed in depth; they are kept as
  alternates.

## 3.0 Additional track: immature Rust Raft implementations (2026-09-24, aimed at finding bugs)

This does not take any of the four slots above. The goal is to **show that refinement can find bugs in real
code**: the raft-rs trunk is a translation of etcd, so its protocol layer is unlikely to yield further bugs
that refinement can catch, and we therefore look specifically for immature Rust Raft implementations whose
protocol logic the authors wrote themselves. The spec and safety proof already exist, so only porting,
instrumentation and hookup are needed, and as a side effect this tests whether our spec is abstract enough.
Candidates: **sile/noraft** (first choice: synchronous, no I/O, about 6K lines), **erikgrinaker/toydb**
(second choice), **deventlab/d-engine** (fallback: async, but with the author's own TLA+). It is scheduled
after the raft-rs "spec simplification". Details in `survey/rust-raft-impls.md`.

## 3.1 Which route each candidate takes (details in `spec-sourcing.md`)

Refinement plus the composition theorem needs only a spec, not a safety proof of that spec (the conclusion of
A4's `theorem_compose` is just `IsValidRaftBehavior`). Each candidate therefore has two routes: **A**, we write
the spec and prove inductive safety (the route raft-rs took); **B**, we translate the model-checked model that
the system's own authors wrote, use it as the refinement target, and cite their checking results for safety.
The conclusion of route B has to be split into three statements (refinement is machine-verified and
unbounded / composition is machine-verified and unbounded / the protocol invariants hold within their
bounds), and the costs are that the size bounds do not close, the translation enters the trusted base, and
**we inherit their abstraction blind spots**.

| Candidate | Route | Proof size if route A is taken |
|---|---|---|
| tikv/raft-rs | A (done) | Measured: spec 1,692 lines + distributed safety proof 9,867 lines |
| smoltcp | A, state-machine conformance only | ≈ 0 additional proof (the refinement itself is the result); end-to-end byte-stream properties need a timing model and are listed as future work |
| omicron trust-quorum | **B** | Estimated 4–6K lines if route A is taken (no log, but reconstruction across epochs is the whole protocol) |
| apache/iggy | A | Estimated 6–8K lines (VSR's quorum-intersection argument has the same shape as Raft's, so the structure carries over) |

## 4. Two outcomes, each with a result to write up

Per RUBRIC2 axis 10, every candidate must first have sentences written for both outcomes, "everything
closes" and "something does not close". All four pass:

- smoltcp: everything closes = **the first machine-checked safety proof of a production TCP
  implementation** (the HOL4 work of Bishop et al. explicitly lists implementation-level proofs as a non-goal
  and points to "a fresh implementation in a language with simpler semantics"); something does not close =
  three concrete RFC-conformance findings, of which #815 is confirmed to survive at HEAD.
- trust-quorum: everything closes = lifting the authors' own bounded TLA+ (5 nodes / 3 epochs) to an
  unbounded proof; something does not close = a problem found outside the bounds of their model.
- iggy: everything closes = a from-scratch implementation with no spec at all is proved safe; something does
  not close = a bug found in the unreleased clustering feature.
- raft-rs (done): everything closes has been achieved; finding bugs is the job of the track that widens the
  gate to tikv's own logic (roadmap A7–A9).

**tendermint-rs must be cited even if we do not take it on**: both of its security advisories
(GHSA-6jrf-4jv4-r9mw, high severity: validator addresses were not checked to be derived from the public key,
so votes could be forged; CVE-2022-23507, a missing chain-ID check) fall outside the abstraction of its TLA+
model. That model's comments say it ignores hashes, and it models a commit as a set of node names, with no
signatures and no chain ID. In other words, ten years of Apalache runs could not, even in principle, have
found them. This is the sharpest example of "model checking at the spec level does not mean the
implementation is certified", and it belongs in the motivation whether or not we turn it into a case study.

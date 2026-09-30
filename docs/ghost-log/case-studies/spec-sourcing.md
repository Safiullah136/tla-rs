# Where the spec comes from and how much must be proved: two routes, and tiers for the four candidates

> **Superseded in part (2026-09-30).** The user decided that in every track we prove the spec's safety
> ourselves (route A). Route B below (plugging in an authors' bounded model check) is no longer an accepted
> end point; an authors' model is a spec source and supporting evidence only. See `selection.md` §1
> criterion 3.

Date: 2026-09-09. Scope: the method level (not limited to raft-rs). Companion documents: `slate.md` (the
slate), `survey/` (per-system evidence), `../spec/raft-spec.md` (an example of an alignment record).

## 0. Conclusion

The pipeline was layered all along: **refinement plus the composition theorem needs only a spec, not a safety
proof of that spec**. The conclusion of A4's `theorem_compose` is `IsValidRaftBehavior` (the behavior is a
legal behavior of the distributed model); only `theorem_compose_safety` goes one step further and hooks up
`lemma_invariant_holds_throughout_behavior`. Replace that last step with "this spec has already been checked
by someone else's TLC/Apalache run", and not a single line before it has to change.

So each case study has two routes to choose from:

- **Route A (full chain)**: we write the spec + prove inductive safety + refinement + composition. This is the
  route raft-rs took, and the result is end-to-end safety stated in a single sentence.
- **Route B (plug in an existing model)**: translate the TLA+ (or Quint / FizzBee) model that the system's own
  authors wrote and model-checked into a Verus spec, use it as the refinement target, and for the safety step
  cite their model-checking results.

**Route B is not a compromise; it is a selling point**: the method needs a spec, not a proof. A model that has
been checked is enough to plug into the pipeline, which lowers the barrier considerably. The paper is
therefore structured as "one in-depth example with a fully closed chain (raft-rs) + several examples showing
what it costs to plug in", which is both more convincing and more honest than doing the full chain for all
four.

## 1. The conclusion of route B must be split into three statements

They cannot be merged into one sentence, because the three have different quantifier scopes:

1. Every handler segment of the code refines some atomic action of the spec: **unbounded, covering all
   executions, machine-verified**;
2. N node certificates + a causal schedule ⇒ a legal behavior of the spec's distributed model: **unbounded,
   machine-verified**;
3. The spec violates no invariant within `<their bounds>`: **their model checking, bounded**.

This division of labor is sound: we do the half that model checking cannot do (all executions of the real
code), and they do the half that model checking is best at (protocol reasoning at small scale). It also
composes: if someone later proves statement 3 in TLAPS or Verus, our result upgrades automatically.

## 2. Three costs of route B

**(a) The size bounds do not close.** A deployment might have 8 nodes and hundreds of epochs, while what they
checked is 5 nodes / 3 epochs (trust-quorum) or 7 nodes / 7 blocks / depth 30 (tendermint). That gap stays
open. The defensible argument is that implementation-level bugs are largely independent of N (a handler that
does the wrong thing does it at any N), but this is an empirical argument, not a proof, and it must be stated
as such.

**(b) The translation enters the trusted base.** Translating TLA+ into a Verus spec by hand is an unverified
step; if the translation is wrong, what we refine is not the model that was checked. The mitigation is a
discipline we already have: write an alignment record action by action, following `../spec/raft-spec.md`,
and run their `.cfg` files against the translated model as a regression check.

**(c) We inherit their abstraction blind spots: the most serious cost.** The cautionary example is the
tendermint light client: its TLA+ models a commit as a set of node names, with no signatures and no chain ID
(the model's comments admit that it ignores hashes). If we used it directly as the refinement target, **code
that skips signature verification would still refine it**, and GHSA-6jrf-4jv4-r9mw and CVE-2022-23507 would
slip past us just the same. The blind spots follow whoever drew the abstraction boundary.

**Middle route (recommended)**: take their model as the starting draft, add back the key fields that were
abstracted away, and rerun TLC with their existing `.cfg` files. With the model and the configurations already
in hand, extending it a little and re-checking costs far less than proving from scratch.

## 3. Where route B applies

| Candidate | Existing model | Bounds | Can it be translated directly? |
|---|---|---|---|
| omicron trust-quorum | In-repo TLA+ (`tla/trust_quorum.tla`, 39KB, PR #8347) | TLC, 5 nodes / 3 epochs, cryptography abstracted | **Yes**, the best fit for this route |
| tendermint LC | In-repo TLA+ (`Lightclient_A_1.tla` 444 lines + `Blockchain_A_1.tla` 176 lines) + 11 MC configurations | Apalache BMC, 7 nodes / 7 blocks / depth ≤ 30 | Yes, but the blind-spot problem is the worst here (see §2c) |
| slatedb | In-repo FizzBee model | Bounded | Yes (a different formalism, the same idea) |
| smoltcp | `tcp.tla` from the TLA+ Examples (330 lines, 11 states) | **No sequence numbers** | **No**: once translated it cannot express the properties we want, so the spec must be written ourselves from RFC 9293 |
| apache/iggy | None | — | Not applicable; take route A |

A practical detail: other people's TLA+ is usually written at the whole-system level (the variables are
functions "node ↦ state" plus a set of messages), whereas our architecture has two layers: the single-node
atomic actions of `LNextAtomic`, and the distributed model with the network
(`refinement_proof/state_machine.rs`). Their spec has to be split into these two layers. Fortunately, the
actions in protocol TLA+ are already written as "node i does X", so the split is largely mechanical.

## 4. How much must be proved on route A: three tiers

Calibration (raft-rs, measured 2026-09-09):

| Part | Lines |
|---|---|
| Atomic spec (`raft.rs` 700 + `raft_refinement.rs` 515 + `raft_composite.rs` 407 + `types.rs` 70) | **1,692** |
| Method layer, reused across systems (`ghost_log.rs` 1,775 + `ghost_log_compose.rs` 804) | 2,579 |
| **Distributed safety proof** (`refinement_proof/`, of which `invariants.rs` alone is 2,607) | **9,867** |
| Coupling layer for the port (`coupling.rs` + `compose_bridge.rs`) | 1,805 |

Nearly all of those 9,867 lines do one thing: Raft's consistency is a global property that **emerges** from
the local actions of many nodes, so we have to construct an inductive invariant and carry 8 ghost history
variables (term_log / term_leader / term_voters / term_commit / term_commit_quorum / vote_log /
pre_election_votes / commit_log). This is precisely what determines the cost of the proof: **whether the
property emerges globally or is local.**

**Tier 1: the property is local, the refinement itself is the result, and the extra proof is close to zero.**
- **TCP state-machine conformance** ("every step the code takes is a transition that RFC 9293 allows"): this
  is the very definition of refinement. This is exactly the tier AdaCore tackled with SPARK on CycloneTCP
  (covering 25% of the functions and finding 2 bugs).
- **The tendermint light client's verification predicate**: the property is a conditional statement within a
  single step (given <1/3 malicious within the trusting period), and it does not emerge across nodes.
  Estimated 1–2K lines.

**Tier 2: an existing invariant structure can be borrowed.**
- **iggy's VSR**: the argument that a view change preserves the committed prefix has the same shape as Raft's
  leader completeness (quorum intersection), so most of the structure of our 9,867 lines carries over.
  Estimated 6–8K lines. The risk lies not in the proof but in the fact that theirs is a hand-written variant,
  so the standard invariants may not apply; and that is exactly what we want (wherever they fail to apply is
  a bug candidate).
- **omicron trust-quorum**: there is no log, so the three to four thousand lines of `log_induction_*` simply
  disappear; but configuration reconstruction across epochs, the hardest part of Raft, is the entire
  protocol here. Estimated 4–6K lines. Once the cryptography is axiomatized, the properties reduce to share
  counting.
- **slatedb**: CAS + epoch fencing, the classic lease / fencing pattern (Chubby, the sealing in Delos).
  1–3K lines.

**Tier 3: genuine research.**
- **End-to-end byte-stream integrity for TCP** ("what the receiver delivers is a prefix of what the sender
  sent"): this must handle 32-bit sequence-number wraparound, and also duplicate packets from an old
  connection contaminating a new one. The mechanism that prevents the latter is TIME_WAIT's 2MSL plus
  initial sequence number selection, which **fundamentally relies on timing assumptions**. It cannot be
  proved without a timing model, and adding one makes it a separate paper. **Recommendation: do tier 1
  first, and list tier 3 explicitly as future work.**

## 5. Two general premises

**None of the candidates has a ready-made inductive invariant.** trust-quorum's TLA+ has invariants, but they
have only been checked by TLC within bounds; the two tendermint papers (arXiv:2010.07031, ISoLA 2020) end by
saying "we plan to construct inductive invariants", and then never did; even raft.tla's own invariants are
not inductive, and a sizable share of our 9,867 lines goes into strengthening them into inductive ones. So on
route A every candidate has to redo this step, **and this step is labor-intensive iteration and the place
most likely to overrun; it is not a question of what Verus can do.**

**The real pain point with Verus/SMT is quorum counting, not arithmetic.** In Raft, to get SMT to accept
"the cardinality of this set ≥ quorum", we built dedicated witness-style counting lemmas (the
`lemma_replicator_count` family). trust-quorum's threshold share counting will fall into the same trap.
Conversely, SMT handles things like mod 2^32 sequence-number comparison and window arithmetic much better
than set cardinality, so TCP actually comes out ahead on this point.

## 6. Route choice for the four candidates (recommendation)

| Candidate | Route | Reason |
|---|---|---|
| tikv/raft-rs | A (done) | Spec + proof are in hand; serves as the only in-depth example with a fully closed chain |
| smoltcp | A, but tier-1 properties only | The existing TLA+ has no sequence numbers, so we must write our own; state-machine conformance needs no global inductive proof |
| omicron trust-quorum | **B** (optionally strengthen their model and rerun their TLC) | Their TLA+ is right there in the repo and the spec is not ours at all: the strongest answer to the "you trimmed the spec to fit the code" attack |
| apache/iggy | A | No model of any kind; VSR's invariant structure can be borrowed; also answers "what does starting from scratch cost?" |

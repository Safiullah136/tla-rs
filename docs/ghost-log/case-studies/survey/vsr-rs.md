# vsr-rs — case-study suitability (round 2, young slot)

**Bottom line up front.** The code shape is the best of anything surveyed — 1,045 LOC,
a literal `on_message`/`on_idle`/`drain_messages` state machine, zero async, zero
`unsafe`, zero atomics, zero `Arc`/`Mutex`, zero `HashMap`. And it is nevertheless a
**No**, for two independent and each individually fatal reasons:

1. **Nobody uses it.** The author has never published it to crates.io (the name is held
   by an unrelated 740-byte placeholder crate uploaded by a third party); 0 reverse
   dependencies, 3 watchers, 2 contributors, README says "experimental … not known to
   run in production". The entire git history is **18 commits spanning 2026-09-04 to
   2026-09-08** — the code is *five days old*. It fails RUBRIC2's "genuinely used by
   someone" bar outright.
2. **The maintainer already did our result, in Lean, three days ago.** Open draft
   [PR #11 "Prove replica log safety in Lean"](https://github.com/penberg/vsr-rs/pull/11)
   adds **8,391 lines of Lean** proving `NoPanic ∧ PrefixAgreement ∧ Durability` for a
   handler-for-handler twin of `lib.rs`, plus a differential-testing harness holding the
   model to the Rust, plus a Quint model (`quint` branch), plus a paper draft
   *"Viewstamped Replication Made Live"*. Our deliverable is his deliverable.

---

## 1. Identity

| | |
|---|---|
| Repo | https://github.com/penberg/vsr-rs |
| What | Viewstamped Replication (Liskov & Cowling 2012) as a pure Rust state machine library |
| Author | Pekka Enberg (penberg) — Turso/limbo, TigerBeetle-adjacent |
| Stars / forks / watchers | **131 / 11 / 3** (`gh api repos/penberg/vsr-rs`) |
| Contributors | **2** — penberg (16 commits), cozis (2) |
| GitHub repo created | 2022-10-28 |
| **Git history** | **18 commits, all 2026-09-04 … 2026-09-08** — history was rewritten/force-pushed; the 2022–2023 code is gone from `main` |
| Last push | 2026-09-08 11:47 UTC (yesterday) |
| Status | Active (very), not archived, MIT, no tags, no releases |
| Language mix | Rust only (4,774 Rust LOC total); 297 LOC Python in `scripts/` |
| Branches | `main`, `lean` (Lean proof), `quint` (Quint model) |

**The stars are not for this code.** The pre-rewrite implementation (recoverable via
PR #6's head `2b8848e2`, `src/replica.rs` + `src/client.rs` = **459 LOC**) used
`Arc<Config>`, `AtomicUsize` + `Ordering`, `RefCell`, `crossbeam_channel::Sender`, and
`HashMap` — the shape you suspected, and unsuitable for us. The current `main` has none
of that. So the 131 stars were earned by code that no longer exists, and the code we
would verify has had **five days** of public exposure.

```
$ git rev-list --count HEAD ; git log --format='%ad' --date=format:'%Y-%m' | sort | uniq -c
18
     18 2026-09
```

### crates.io: **not published by the author**

```
$ curl -s https://crates.io/api/v1/crates/vsr-rs
"downloads":1150, "recent_downloads":11, "num_versions":1, "max_version":"0.1.0",
"crate_size":740, "published_by":{"login":"avinassh"}, "created_at":"2024-09-18"
$ curl -s .../vsr-rs/reverse_dependencies   -> {"dependencies":[],"meta":{"total":0}}
```

A 740-byte crate published by `avinassh` (Avinash Sajjanshetty), not penberg, in Sept
2024 — a placeholder/name-hold, not this library. Repo `Cargo.toml` has no
`description`/`license`/`repository` fields, i.e. it is not even publishable as-is.
Real download count for this code: **0**. Reverse dependencies: **0**. Recent downloads
of the placeholder: 11 total in three months (bot traffic).

## 2. Core protocol module(s)

Everything is in one file at the repo root.

```
$ cloc lib.rs
Rust   1 file   84 blank   359 comment   1045 code
```

| Component | Path | LOC (code) |
|---|---|---|
| **Core protocol (`Replica` + `Client` + `Config` + `Message`)** | `lib.rs` | **1,045** |
| Deterministic simulator (VOPR clone) | `simulator/` (8 files) | 2,342 |
| Integration tests | `tests/cluster.rs` | 518 (18 `#[test]`) |
| kvstore example (TCP, Redis-ish protocol) | `examples/kvstore/main.rs` | 869 |
| **Total Rust** | | **4,774** |

**Separability: perfect — better than raft-rs.** The public API is literally the shape
the method wants (`lib.rs` line numbers):

```
540:  pub fn on_message(&mut self, message: Message<SM::Input>)
1245: pub fn on_idle(&mut self)
1480: pub fn drain_messages(&mut self) -> Drain<'_, (ReplicaID, Message<SM::Input>)>
1485: pub fn drain_replies(&mut self) -> Drain<'_, Reply<SM::Output>>
523:  pub fn recover(...)   486: pub fn new(...)
```

README: *"The library provides the consensus state machine and nothing else. It does no
I/O, keeps no clocks, and starts no threads, the way TigerBeetle structures its replica."*
15 private handlers dispatched from `on_message`: `on_request`, `on_prepare`,
`on_prepare_ok`, `on_commit`, `on_get_state`, `on_new_state`, `on_start_view_change`,
`on_do_view_change`, `on_start_view`, `on_recovery`, `on_recovery_response` (+ client-side).

### Protocol coverage — full VSR minus reconfiguration

`Message<Op>` has 11 variants (`lib.rs:146-266`): `Request`, `Prepare`, `PrepareOk`,
`Commit`, `GetState`, `NewState`, `StartViewChange`, `DoViewChange`, `StartView`,
`Recovery`, `RecoveryResponse`. The README's own table:

| Feature | Paper § | Status |
|---|---|---|
| Normal operation | 4.1 | done |
| Client table + request retransmission | 4.1 | done |
| **View changes** | 4.2 | **done**, with exponential backoff |
| **Recovery** | 4.3 | **done**, with a persisted view number (Michael et al. 2017) |
| State transfer | 5.2 | done, without Vanlightly's truncation defect |
| Reconfiguration | 7 | out of scope, membership fixed |

So **view change and recovery are both implemented** — this is not a happy-path toy
protocol-wise. `test_view_change_after_primary_crash`, `test_recovery_after_reboot`,
`test_view_change_timeout_backs_off`, `test_stale_new_state_during_state_transfer`, etc.
all exist in `tests/cluster.rs`.

## 3. Code-shape metrics (core = `lib.rs`)

All counts `grep -c` on `lib.rs`:

| Pattern | core | whole repo |
|---|---|---|
| `async fn` | **0** | 0 |
| `.await` | **0** | 0 |
| `tokio::` / `futures::` | **0** | 0 |
| `unsafe` | **0** | 0 |
| `Atomic` / `Ordering::` | **0** | 0 |
| `Arc<` / `Mutex` / `RwLock` | **0** | 0 |
| `thread::` | **0** | 10 (kvstore example only) |
| `dyn ` | **0** | 5 (simulator `Box<dyn Property>`) |
| `HashMap` / `HashSet` | **0** | 5 / 0 |
| `BTreeMap` / `BTreeSet` | 9 / 6 | 14 / 14 |
| `serde` | **0** | 0 |
| `rand` | **0** | 25 (simulator) |
| crypto (sha/blake/ed25519/bls) | **0** | 0 |
| `TODO` / `FIXME` / `XXX` | **0 / 0 / 0** | 0 |
| `todo!` / `unimplemented!` / `unreachable!` | **0** | 0 |
| `.unwrap()` | 3 | — |
| `.expect(` / `panic!` | 0 / 0 | — |
| `assert!` / `assert_eq!` | 4 / 5 | 18 / 101 |
| `Vec<` | 13 | — |

This is the cleanest core in the entire survey. **`BTreeMap` not `HashMap` is
deliberate** — the `DoViewChange` tie-break iterates the map and the author needed
deterministic order (`CLAUDE.md`, and the Lean model uses "BTreeMaps as sorted
association lists so that iteration order and the DoViewChange tie-break match").
No hash-iteration-order dependence anywhere.

Port blockers: essentially **none**. The only friction points are (a) the generic
`SM: StateMachine` trait and the `Op` type parameter (monomorphise to a concrete op
type, as we did for raft-rs entries), (b) `std::vec::Drain<'_, _>` return types (change
to `Vec`), and (c) modelling `BTreeMap::values().max_by_key(...)` at spec level for the
DVC choice.

## 4. Spec & proof availability

**Published external specs — plentiful, and the author already used them:**

- **Vanlightly, `vsr-tlaplus`** — TLA+ for *VSR Revisited*, including
  `vsr-revisited/paper/VSR.tla` and an `05-replica-recovery/VR_REPLICA_RECOVERY.tla`;
  companion analysis "VR Revisited: An Analysis with TLA+" (2022). vsr-rs's README cites
  it by footnote and says state transfer is implemented *"without the truncation defect
  [Vanlightly22]"*. Directly reusable as the atomic-spec skeleton.
- **pkj415/ViewStamped-Replication-TLA** — safety of VSR modulo reconfiguration.
- Liskov & Cowling 2012 (MIT-CSAIL-TR-2012-021); Oki & Liskov 1988; Michael, Ports,
  Sharma, Szekeres, *Recovering Shared Objects Without Stable Storage*, DISC 2017 — the
  recovery correction this implementation follows.
- **TigerBeetle** ships production VSR and validates it with the VOPR deterministic
  simulator + Jepsen (jepsen.io/analyses/tigerbeetle-0.16.11), explicitly *without*
  TLA+-to-implementation refinement. That is the natural comparison point for us and it
  is a strong one: the "we do refinement, they do DST" argument.

A well-known spec is normally a **plus** for us (less spec writing). Here it is
neutralised by the next item.

**The maintainer's own formal artifacts (this is the decisive finding):**

| Branch/PR | Content | Size |
|---|---|---|
| PR #11 (`lean`, draft, opened 2026-09-06) | Lean 4 model + machine-checked safety proof | **8,391 Lean LOC**, 26 files |
| — `lean/Vsr/Replica.lean` | handler-for-handler twin of `lib.rs` | 526 |
| — `lean/Vsr/Invariant.lean` | 5-part inductive invariant | 671 |
| — `lean/Vsr/Preserve/*` | per-handler preservation proofs | ~4,700 |
| — `lean/Vsr/Safety.lean` | `theorem safety : NoPanic s ∧ PrefixAgreement s ∧ Durability s` | 219 |
| — `verify/` (`vsr-verify`) | differential testing: real `Replica` vs Lean model over seeded traces, diffed after every step | 481 Rust LOC |
| — `proof/` | hand proof: `model.md`, `invariant.md`, `preservation.md` | 833 md LOC |
| — `docs/paper/main.tex` | paper draft *"Viewstamped Replication Made Live"* | 1,795 |
| `quint` branch (2026-09-08) | `quint/vsr.qnt` Quint model checked against the Lean properties | 673 |

PR #11 body: *"No `sorry`; axioms `propext`, `Quot.sound`, `Classical.choice`."*
`Durability` is *"the paper's section 8.1 correctness condition stated per fragment"*;
`PrefixAgreement` is committed-prefix agreement; `NoPanic` is "every Rust `assert!`'s
precondition holds". That is **exactly our property triple**.

**Specula's generated spec** (contrary to the brief, vsr-rs *does* have a
specula-case-studies record at `systems/vsr-rs/`, added 2026-09-05/06, post-dating
Table 1): three runs, `spec/base.tla` 518–614 LOC, `MC.tla` 74–175 LOC, `Trace.tla`
163–209 LOC. `MC.cfg` invariants: `CommittedPrefixAgreement`, `CommitBounded`,
`AppliedPrefix`, `AtMostOnce`, `ReplyCorrect`, `MCTypeOK`, `DurableViewConsistent`
(N=3, MaxView=2, MaxMessages=12). `ClientProgress` explicitly **not enabled**.

**Our repo has nothing reusable** beyond the composition machinery: our atomic spec and
safety proof are Raft-specific. VSR's rank space would be `(view, op_number)` rather
than Raft's `(term, index)` — close but a rewrite.

## 5. Specula's bug list (issues #12–#15, all closed within ~30 h)

All four filed by `Qian-Cheng-nju` on 2026-09-07 against commit `3ac0104a`, all closed by
penberg on 2026-09-08 with a fix. Specula's own `overview.md` states the crucial fact:

> *"These are code-review findings with runtime reproductions; they were **not
> discovered as TLC counterexamples**."*

and `findings.json` is `{"findings": []}` in **all three** runs. Their model checker
found nothing on this system: run 1 no bugs, run 2's constrained baseline completed
without a violation and `MC.cfg` timed out, run 3 timed out before convergence.

| # | Specula ID | Where | Type | Fix | **Would OUR method catch it?** |
|---|---|---|---|---|---|
| **#12** | CR-4 | `examples/kvstore/main.rs` peer receiver | **Data corruption via framing** — `BufRead::lines()` yields an unterminated tail at clean EOF, so a strict prefix of a `PREPARE … PUT key ABCDEFGHIJ` frame decodes as a valid `PUT key ABC`; after failover a fresh client `GET` returns the truncated value | `55ce597` — use `read_line()`, drop a line not ending in `\n` | **No.** Wire framing in the *example*, not the library. Serialization sits behind our trusted `external_body` boundary by construction. Our spec says nothing about how bytes become a `Message`. |
| **#13** | CR-1 | `examples/kvstore/main.rs` startup | **Safety violation** (two views commit different ops at slot 1) caused by a *host-obligation* violation: an unreadable/unparsable `kvstore-node-N.view` was folded into the same `None` case as a missing file, so a returning replica used `Replica::new` instead of `Replica::recover` | `c181efc` — only a *missing* file means first startup | **Partly, and only by choice.** This is exactly the precondition our composition theorem would *assume* about the host ("the owner persists `view_number()` and passes it to `recover`"). If — and only if — we model crash-recovery in the spec and refuse to discharge the host obligation by fiat, it surfaces as an unmet precondition at the trusted boundary. In the default treatment (host is trusted) we would **miss it**. |
| **#14** | CR-2 | `lib.rs` — **the library core** | **Liveness / progress**: a 1-replica config is accepted, `quorum()==1`, the primary records its own ack but only evaluates quorum in `on_prepare_ok`, which can never fire ⇒ request appended, never committed, no reply | `6dcfe82` — `assert!(replicas >= 3)` in `Replica::new`/`Client::new` | **No.** Pure progress failure; nothing unsafe happens. Our method proves safety only. (Ironically the *fix* adds an `assert!`, i.e. a new panic obligation we would then have to discharge.) |
| **#15** | CR-3 | `examples/kvstore/main.rs` sender | **Liveness / availability**: one shared FIFO + one sender thread + blocking `write_all` ⇒ a `SIGSTOP`ped backup head-of-line-blocks `Prepare`s to the healthy backup; a 4 MiB `SET` gets no reply for 800 ms and returns only after `SIGCONT` (7.7 s) | `677b577` — per-peer bounded queue + thread, full queue drops the frame | **No.** Concurrency/scheduling in the host I/O layer; not a state-machine step, not a safety property. |

Also on record but not counted: CR-5 (recovery-nonce reuse across restarts, **MASKED**,
Medium) and CR-6 (false positive). CR-5 is the one that lives inside the library's
`on_recovery_response`, and it is a *freshness* property, again not committed-prefix
agreement.

**Score: 0 of 4 caught outright, 1 of 4 caught conditionally. Three of the four are not
even in the library.** Method-vs-bugs alignment on this system is essentially nil.

## 6. Effort estimate for our pipeline

| Stage | Estimate | Notes |
|---|---|---|
| Atomic VSR spec (Verus) | **1–2 wk** | Vanlightly's `VSR.tla` + `VR_REPLICA_RECOVERY.tla` + penberg's `proof/model.md` (397 LOC, one rule per handler) make this the easiest spec-writing job in the survey. View change + recovery + state transfer must all be in it; reconfiguration is out of scope upstream so out of scope for us. |
| Safety proof (inductive invariant) | **3–4 wk** | Normally the multi-week killer. Here penberg's `Vsr/Invariant.lean` (671 LOC, 5 named parts) and `proof/preservation.md` ("what the induction needed beyond the clauses first written down") hand us a *validated* invariant — invariant discovery, the expensive part, is done. Porting Lean → Verus SMT is still real work. |
| Verus port of `lib.rs` | **2–4 days** | Zero blockers. Monomorphise `SM: StateMachine`/`Op`; replace `Drain` returns; model `BTreeMap::values().max_by_key` in spec. 1,045 LOC, 15 handlers. |
| Ghost-log instrumentation | **3–5 days** | 15 handlers, all short, all `&mut self` + push-to-outbox. Cleaner than raft-rs. |
| Composition | **3–5 days** | Mostly reusable. Rank space `(view, op_number)` instead of `(term, index)`. |
| **Total** | **~6–9 weeks** | vs. raft-rs where port+instrumentation+composition was ~1 week *with spec+proof pre-existing* (and the Raft spec+proof itself was several weeks). |

Port cost is the lowest of any candidate. Spec+proof still dominates, as always.

## 7. Story value

- **Protocol family: different from Raft — but only nominally.** VSR is Raft's ancestor;
  the README itself says Raft "renamed views to terms and the primary to a leader". The
  interesting delta is round-robin primary rotation (no dueling leaders) and an explicit
  `Recovery` protocol Raft lacks. A reviewer *could* fairly say "that's Raft with
  different words".
- **Notability: low.** 131 stars on deleted code, 0 real crates.io users, 3 watchers,
  2 contributors, "not known to run in production".
- **Overlap with Specula: yes, and unfavourable.** vsr-rs now has a Specula record, but
  Specula's model checker found **nothing** here; all four upstream bugs came from code
  review of the *example program*. A head-to-head on this system compares our safety
  proof against their zero MC findings — no shared ground to compare on.
- **Overlap with the maintainer: fatal.** penberg's Lean proof of
  `NoPanic ∧ PrefixAgreement ∧ Durability` plus his paper draft *"Viewstamped Replication
  Made Live"* pre-empts our result on the same code, published ~1 week before we would
  even start.
- **Bugs are not safety-typed:** 2 liveness, 1 framing/serialization, 1 host-contract.

## 8. Verdict: **No**

The code is a dream port target — 1,045 LOC, a textbook `on_message`/`drain` state
machine, full view change and recovery, not one `async`, `unsafe`, atomic, lock, or
`HashMap` — and the pipeline would be the fastest of anything surveyed. It is
nevertheless a reject on both slots. For the *young* slot it fails RUBRIC2's "genuinely
used by someone" clause with no room for argument: never published by its author, 0
reverse dependencies, 3 watchers, and a git history that begins five days ago. For any
slot it fails on novelty: the maintainer's own draft PR #11 already contains an 8,391-line
Lean proof of exactly `NoPanic ∧ PrefixAgreement ∧ Durability` for a handler-for-handler
model of this file, cross-checked against the Rust by differential testing, alongside a
Quint model and a paper draft. And the four Specula-filed bugs are 0-for-4 against our
obligations — three of them are not even in the library.

**Single biggest risk if taken anyway:** we spend six-plus weeks to produce a strictly
weaker-sounding restatement of a result the maintainer published first and can point to,
on a system whose only defence against "why this code?" is 131 stars earned by a
different program.

---

## 9. Bug-likelihood assessment — **1 / 5**

**Maturity signals**

- *Age of protocol-critical code:* `git log` on `lib.rs` — **5 days** (2026-09-04 …
  2026-09-08, 18 commits total). Naively that is maximal bug likelihood. It is not,
  because of the next bullet.
- *Formal-methods coverage, already:* the strongest negative signal in the whole survey.
  A machine-checked Lean safety proof of the same three properties we would prove
  (PR #11, no `sorry`), a Quint model (`quint` branch), a differential-testing harness
  (`vsr-verify`, "forty seeds of two hundred steps on three and five replicas pass,
  reaching view changes, state transfer, and recovery"), a Bool twin of every invariant
  clause evaluated after every simulator step (`Vsr/Check.lean`, 518 LOC), and Specula's
  three TLA+ runs which found **zero** MC violations. Kani harnesses were tried and
  abandoned ("never reached a satisfiable formula on a cluster").
- *Test suite vs core:* `tests/cluster.rs` 518 LOC / 18 tests + `simulator/` 2,342 LOC
  (7 safety properties: `CommitNumberMonotonic`, `StateMatchesCommittedLog`,
  `CommittedPrefixAgreement`, `NoDuplicateOps`, `RepliesMatchCommits`, `Durability`,
  `Convergence`) + `simulator_tests.rs` 5 tests. **Ratio 2.7 : 1 test-and-simulator LOC
  per core LOC.** The simulator is a TigerBeetle-VOPR clone: loses, replays, delays,
  crashes, reboots-without-memory, and checks properties after every tick.
- *Fuzzing/DST in CI:* **yes.** `.github/workflows/smoke_test.yml` runs
  `cargo run --release -p vsr-simulator -- ${{ github.sha }}` on every push and PR — the
  commit hash is the seed. Plus `scripts/simulate --budget 1h` for multi-core random-seed
  sweeps and `scripts/coverage` for LLVM line coverage of the simulator's reach.
- *Closed correctness bugs in tracker:* 19 issues/PRs total, ever. 4 correctness issues
  (#12–#15), all closed in ≤30 h, 3 of them in the example program.

**Structural signals**

- *Own invention vs. trodden reference:* the protocol trunk is a faithful transcription
  of *VSR Revisited* §4.1/4.2/4.3/5.2 **with the published errata already applied** —
  the Michael et al. 2017 persisted view number, Vanlightly's state-transfer truncation
  defect avoided, the `NewState` message carrying `op_number_start` "so the receiver can
  tell a late reply to an earlier request from the one it is waiting for". Per the
  raft-rs lesson (bugs live in the project's *own additions*), the additions here are
  exactly: the `op_number_start` field, exponential view-change backoff, and the
  `catching_up` state-transfer-during-view-change path. That is a very small attack
  surface, and all three are covered by the Lean invariant.
- *`TODO`/`FIXME`/`unimplemented!` in protocol paths:* **zero, repo-wide.**
- *Rarely-exercised paths:* recovery and `catching_up` would be the classic candidates,
  but the simulator reboots replicas without memory and `tests/cluster.rs` has
  `test_recovery`, `test_recovery_after_reboot`, `test_stale_new_state_during_state_transfer`,
  `test_view_change_does_not_start_the_next`. Reconfiguration — the genuinely
  under-tested feature in every consensus implementation — **does not exist here**,
  which removes the single richest bug seam.

**Property signals**

Crisp and already formalised three ways: committed-prefix agreement, durability
(every committed entry survives any view change), at-most-once execution, replies match
commits. Not a problem. The problem is that they are all already proved.

**Residual bug channel.** Exactly one: penberg's Lean proof is about a *model*, held to
`lib.rs` by differential testing over 40 seeds, not by refinement. Our method eliminates
that gap. But a divergence we found would be a bug in **his model**, not in his shipped
Rust — no upstream issue, no paper sentence.

### Three most promising prove-or-find targets

1. **`lib.rs:865`, `Replica::on_new_state`** —
   `assert_eq!(log.len(), op_number_end - op_number_start);` runs on values taken
   straight off the wire, *before* any bound check, and `OpNumber = usize`. A `NewState`
   with `op_number_end < op_number_start` underflows (panic in debug, wrap then failed
   assert in release). Provable only under "every message was sent by a correct replica"
   — which is precisely penberg's `SentWF` lemma and the crash-fault model everyone
   assumes. Verus panic-freedom would force that assumption to be *written down at the
   network boundary* rather than left implicit. This is the best target and it is a
   modelling-assumption finding, not a bug.
2. **`lib.rs:1055`, `Replica::record_do_view_change`** — the heart of VSR safety:
   `do_view_change_from.values().max_by_key(|dvc| (dvc.last_normal_view, dvc.log.len())).unwrap()`
   plus `.map(|d| d.commit_number).max().unwrap()`. The `unwrap()`s are discharged by the
   quorum check above them; the *tie-break* is where the 2012 paper is vague and where
   penberg's Lean explicitly had to model BTreeMap iteration order. Prove-or-find on
   "the chosen log holds every earlier commit".
3. **`lib.rs:1171`, `Replica::on_recovery_response`** — recovery with a persisted view
   (`.max().unwrap()` at 1191, quorum + primary-of-latest-view + view ≥ persisted). Home
   of Specula's MASKED CR-5 (wall-clock-derived nonce reused across restarts lets a
   delayed prior `RecoveryResponse` complete recovery with stale state). A freshness
   property; statable in a spec that models nonces, but it is not committed-prefix
   agreement, and upstream considers it masked by the next `Commit`-driven state transfer.

Honourable mention: `lib.rs:1256`, `self.log[op_number - 1]` in `on_idle` — index
obligation, trivially discharged.

## 10. What our result would look like

**(a) Everything closes.**
> "We ported penberg/vsr-rs's 1,045-line Viewstamped Replication replica into Verus
> essentially verbatim and machine-checked committed-prefix agreement, durability, and
> panic-freedom of the executable Rust against an atomic VSR specification."

**This reads as nothing to report — and worse than nothing.** It restates, in weaker
public terms, a result the maintainer himself published a week earlier: PR #11's
`theorem safety : NoPanic s ∧ PrefixAgreement s ∧ Durability s`, no `sorry`. The only
technical daylight is "we prove it about the Rust, he proves it about a Lean twin held
to the Rust by differential testing" — a real methodological point, but a footnote-sized
one, and one a reviewer will read as us picking the system *because* someone else had
already done the invariant discovery. Add that nobody uses the code (0 crates.io
downloads, 0 reverse dependencies, five-day-old history) and the sentence has no subject
worth verifying.

**(b) Something does not close.**
> "Verus could not discharge the subtraction `op_number_end - op_number_start` in
> `on_new_state` without an explicit well-formedness precondition on `NewState`
> messages, making the implicit non-Byzantine network assumption a stated proof
> obligation."

That is the realistic non-closure, and it is a *modelling-assumption* note, not a bug:
under the crash-fault model that VSR, the Lean proof (`SentWF`), and the simulator all
assume, the precondition holds. There would be no upstream issue to file. Every actual
upstream bug on this repo (#12–#15) sits outside what our obligations can even see.

For the young slot the test is "will we find something?". Here the honest answer is no,
and it is no for the unusual reason that the maintainer got there first — with a Lean
proof, a Quint model, a VOPR simulator in CI, and a paper draft, all within the last
week.

---

*Sources:*
[penberg/vsr-rs](https://github.com/penberg/vsr-rs) ·
[PR #11 Lean proof](https://github.com/penberg/vsr-rs/pull/11) ·
issues [#12](https://github.com/penberg/vsr-rs/issues/12)
[#13](https://github.com/penberg/vsr-rs/issues/13)
[#14](https://github.com/penberg/vsr-rs/issues/14)
[#15](https://github.com/penberg/vsr-rs/issues/15) ·
fixes `55ce597` `c181efc` `6dcfe82` `677b577` ·
[specula-case-studies systems/vsr-rs](https://github.com/specula-org/specula-case-studies/tree/main/systems/vsr-rs) ·
[Vanlightly/vsr-tlaplus](https://github.com/Vanlightly/vsr-tlaplus) ·
[VR Revisited: An Analysis with TLA+](https://jack-vanlightly.com/analyses/2022/12/20/vr-revisited-an-analysis-with-tlaplus) ·
[pkj415/ViewStamped-Replication-TLA](https://github.com/pkj415/ViewStamped-Replication-TLA) ·
[TigerBeetle VOPR](https://github.com/tigerbeetle/tigerbeetle/blob/main/docs/internals/vopr.md) ·
[Jepsen: TigerBeetle 0.16.11](https://jepsen.io/analyses/tigerbeetle-0.16.11)

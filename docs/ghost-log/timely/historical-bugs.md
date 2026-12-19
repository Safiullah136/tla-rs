# Timely's historical bugs, and which of them the refinement proof would flag

> Written 2026-10-05 from the issue and pull-request history of `TimelyDataflow/timely-dataflow`
> (searched for progress tracking, frontier, capability, reachability, `ChangeBatch`, antichain,
> summary, `Subgraph`, panic; 16 issues and 9 fix PRs read in full; the fix-like commits of
> `timely/src/progress/` since 2015 listed) and from reading the diffs of #651 / #658. Companion of
> `../raftrs/historical-bugs.md`, with the same question: of the bugs the project actually had, which
> would a refinement proof of the kind we built reject, and where in our scope do they fall. Nothing
> below has been re-injected yet; §3 lists the experiments.

## 0. Summary

**No historical bug falls inside the verified scope as it stands** (the root-scope progress core:
`Subgraph::schedule`, the tracker's `propagate_all`, `ChangeBatch`, `MutableAntichain`, the
`Progcaster`, the `Builder`'s tables). That is consistent with the proof finding none (`port-audit.md`
§4.6): the record says this code has not had a safety bug since the 2015 rewrite, and the one
verification-born fix (#327) tightened a validator, not behaviour.

The bugs the project did have cluster in four places, three of them named in our plan:

| Where | Bugs | Our phase | What would flag them |
|---|---|---|---|
| **Nested scopes**: the summaries a scope reports to its parent, the scope's initial frontier | #654 (#651 → #658), #383 (#379), #360 (Materialize database-issues#1731), #377 → #378 | **D7** | a contract that `summarize_outputs` / `get_internal_summary` compute the path summaries to the scope's outputs (two bugs with one contract), and the scope's initial view including the external frontier (`c_init` / `outputs_ok` at a scope with inputs) |
| **The capability and counter layer**: which capabilities an operator may use, produced/consumed accounting | #186, #134, #327, #523 → #524, #689 | **D6** | `legal_performop` (G5): minting at a location needs a held capability at or below it in the could-result-in order; a capability used on an unreachable output fails it. #523 is a liveness failure of the counters and is outside safety |
| **Liveness and resources**: stalls, hangs, lingering operators, unbounded batches, progress traffic | #234, #504 → #505, #488, #190, #377, #283, #198 | outside the method | nothing: the property is safety. Timely's user-visible failures were mostly hangs, which this proof does not address |
| **Operator library, logging, construction misuse** | #108, #316, #395, #138, #236, #592 | outside the gate | nothing in the progress core; #236 is the `build()` assertion the port keeps in plain Rust |

Two consequences for the plan:

1. **The "find bugs" value of Timely lies in D7 and D6, not in the core.** The core was selected for the
   method story (an authors' abstract proof connected to real code); the record confirms it is the wrong
   place to look for implementation bugs. If the paper needs a Timely bug link, the cheapest is the
   `summarize_outputs` contract (§3, T-E1 / T-E2): one contract, two historical bugs, about a week, and it
   does not need the rest of D7.
2. **The G1 gap has a history**: #230 / #231 (2019) relaxed the feedback operator to allow zero summaries
   and added the cycle detector as a warning, because "there are reasonable use cases for non-incrementing
   cycles". The port's gated constructor (roadmap G1) turns that warning into a refusal in the verified
   configuration; the warning's justification (asynchronous iteration without blocking on frontiers) is
   exactly a use outside our safety property's premises.

## 1. The candidates

Classes: **N** nested scopes (D7), **C** capability / counter layer (D6), **L** liveness or resources,
**O** outside the progress core (operator library, logging, communication, construction misuse),
**V** validator statement (no behaviour change).

| Issue / fix | Fixed | What the code did wrong | Class | In our scope today? What would flag it | Re-inject? |
|---|---|---|---|---|---|
| #654 ← PR #651 (`d0ea86fb`, 2025-03-15) → revert #656, redo PR #658 (`b43381b1`, 2025-03-26) | 2025-03-26; never in a release (0.19 predates #651, 0.20 has #658) | `summarize_outputs` rewritten for the new `PortConnectivity` representation; the inner loop `for summary in operator_summary.elements()` shadowed the outer path summary, so `summary.followed_by(&summary)` composed an operator summary with itself instead of with the path to the scope output. A nested scope reported wrong output summaries; the parent's debug validator panicked ("Increment … not supported by consumed or internal"). In release the parent's frontier would have been silently wrong | **N** | No: `summarize_outputs` is trusted construction-time code and its tables serve scope outputs only, dead at the root. The `nodes` / `edges` tables #651 also changed *are* covered (`tables_of`, the constructors' contract). Flag: a contract "every entry of `target_summaries[l][o]` / `source_summaries` is `is_path_sum(g, l, output o)`, and every path sum is dominated by an entry"; the shadowed composition is not a path sum | **Yes, T-E1** |
| #383 ← PR #379 (`4a0e4a3`-era "usability and performance tweaks", 2021-04-10) → PR #383 (`79ff074f`) | 2021-04-15 | A pre-allocation refactor of `summarize_outputs` / `Subgraph::get_internal_summary` made the internal summary a scope reports to its parent contain too few elements | **N** | No (same code as #654). Same contract | **Yes, T-E2** (same experiment family) |
| PR #360 (`Accept frontier changes in subgraph set-up`), from Materialize database-issues#1731 | 2021-02-17 | At set-up a `Subgraph` propagated pointstamps and scheduled its operators for the first time **before** accepting the external frontier, so an operator fed directly from outside the scope saw a spurious empty frontier on its first call (a frontier told too early: the safety property) | **N** | No: `accept_frontier` and child 0's sources are dead at the root. Flag: with scope inputs in the model (D7), the initial view's records must include the parent's capabilities at the scope inputs; the first `Propagate`'s `outputs_ok` (`told == frontier(imp)`) fails when they are missing, or `certs_ok`'s initial clause does | **Yes, T-E3, run 2026-10-07**: witnessed on the patched original (12/16 runs, timely's own premature-shutdown panic in all nested ones); the port verifies, since under route B the violated statement is the environment premise G16 (`deliver_ok`), not a code obligation (`port-audit.md` §4.12) |
| #377 → PR #378 | 2021-04-09 | A scope input wired directly to a scope output: the scope was never activated when data entered, so it never reported the record's transit; the dataflow hung | **N / L** | No (nested; liveness) | No: liveness |
| PR #592 (`Remove set_external_summary`) | 2026-03-08 | Removing the set-up call surfaced that `probe` reported incorrect data until its first schedule | **O / N** | No: operator library | No |
| PR #327 (`fix validate_progress in subgraph`, ETH verification, S. Decova) | 2020-05-12 | The debug validator accepted capabilities created from the operator's **input frontier**; a negative pointstamp change may be in flight, so only a **held capability** justifies minting. The maintainer asked whether this fixed a statement or a behaviour; the PR says no operator violated the stricter rule | **V / C** | The stricter statement *is* our spec's guard: `minting_self` requires a held capability `≤ t`, `minting_at` one `< t`, both in `legal_performop` (G5). Enforced at D6 by `capability.rs` (one cannot mint without a `Capability`) | No: no behaviour to re-inject; cite as "the Isabelle requirement is the G5 clause" |
| #186 | 2018-09-06 | A `Capability<T>` was valid for every output of a multi-output operator, including outputs its input could not reach; using it there could make the output's frontier regress | **C** | Hypothesis today (G5). In the Combined model the mint at `(output o2, t)` needs a held capability at or below it in the could-result-in order; a capability at `(o1, t)` with no path `o1 → o2` inside the operator is not, so `legal_performop` fails. D6 (per-output capabilities) discharges it | **Yes, after D6 (T-E4)**: build an operator that reuses a capability across unconnected outputs and show the operator-contract lemma fails |
| #134 → #187 | 2018-09-16 | An unordered input's capability could be used on any open input | **C** | Same clause as #186 | After D6, same family |
| #523 → PR #524 | 2023-05-31 | `give_container` with an empty container recorded a sent message that was never received (the puller's counter only counts non-empty messages); the downstream frontier stalled | **C / L** | No: the pushers' and pullers' counters are D6; the failure is liveness (a produced count never consumed keeps the pool non-empty, which is safe) | No: liveness |
| PR #689 | 2025-08-12 | The capability validity test for input/output capabilities downgraded to `debug_assert` for performance | **C** | Note for D6: the runtime check that enforced part of G5 is debug-only; the type system (`pub(crate)` constructor) carries the rest | Not a bug |
| #230 → PR #231 | 2019-02-12 | `Feedback` panicked on a zero summary; relaxed, with a cycle detector added as a *warning* ("reasonable use cases for non-incrementing cycles") | protocol assumption not enforced (**G1**) | The warning is the G1 gap (`port-audit.md` §4.6): the gated constructor refuses the graph | Not a bug; the G1 story |
| #234 | 2019-02-19 | Operators not notified kept accumulating frontier changes in an un-compacted `ChangeBatch`; memory grew | **L** | No: a leak is not a safety violation; compaction is representation in our contracts | No |
| #504 → PR #505 (`Back MutableAntichain by ChangeBatch`) | 2023-02-21 | `MutableAntichain` consolidated only on frontier changes; updates accumulated | **L** | No; the port verifies the post-#505 `MutableAntichain` (`tracks`) | No |
| PR #488 | 2023-01-09 | Operators that should shut down lingered until the dataflow ended ("all progress information would still be correct") | **L** | No | No |
| #190, #56, #94, #78 | various | Progress traffic volume and performance | **L** | No | No |
| #283 | 2019-08-14 | The notificator did not activate when a notification was requested for a past time; the program stalled | **O / L** | No: operator library | No |
| #108, #316, #395 | 2017–2021 | Notificator ordering semantics, `state_machine`'s guard (not a bug), the notification count always 1 | **O** | No | No |
| #138 → PR #139 | 2018-03-14 | The logging stream dropped the default capability before any data, so a subscriber believed it was done (a wrong progress statement, in the logging operator) | **O** | No: logging is G7 | No |
| #198 | 2018-10-19 | Shutdown deadlock across processes | **O / L** | No: communication layer | No |
| #236 (open) | — | A builder whose `build()` was never called: the `children[i].index == i` assertion fails at construction | **O** | The port keeps that `assert!` in the plain-Rust `build` (T13) | No |
| 2015 commits `af227a30` ("fixed reachability bug in subgraph"), `c93a73fc`, `56217902` | 2015 | Pre-rewrite progress tracking fixes, no issues | prehistory | The code no longer exists | No |

## 2. What this says about the "find bugs by refinement" plan for Timely

- **The core is clean by record and by proof.** Ten years of fixes in `timely/src/progress/` contain no
  safety bug in the root-scope core after the 2015 rewrite; the ITP 2021 model and now our proof agree.
  Presenting Timely as a bug story would misrepresent it; presenting it as "an authors' abstract proof
  connected to the code, with the places where the code does not enforce the model's premises made
  explicit" (G1, G3, D2-1) is what the record supports.
- **The two places bugs did occur are the two places our plan left for later**, and the record ranks them:
  nested scopes (four bugs, two of them wrong frontiers reported to a parent, one found only by a
  production debug validator) before the capability layer (two frontier-regression bugs in 2018, one
  liveness bug in 2023). This reverses the roadmap's order of D6 before D7 *if* the goal is a bug link; it
  keeps it if the goal is discharging G5.
- **The cheap middle:** the `summarize_outputs` contract (T-E1, T-E2) is construction-time graph code,
  provable against `is_path_sum` without the scope-as-operator theorem, and it is where the only
  post-2020 progress-core bug (#654) and the 2021 one (#383) both lived. It is also the code the Isabelle
  model takes as given, which the selection document already identified.
- **Liveness is the blind spot.** Of the user-visible failures, the stalls and hangs (#234, #283, #377,
  #488, #523) outnumber the wrong frontiers. The method does not address them; the paper should say so
  where Timely is discussed.

## 3. The experiments (not yet run)

| Id | Bug | Patch on the pinned port | What is verified | Expected |
|---|---|---|---|---|
| T-E1 | #654 / #651 | state the contract: `target_summaries[l][o]` and `source_summaries[l][o]` are sets of `is_path_sum(g, l, child-0 target o)` summaries, each path sum dominated by one of them; verify `summarize_outputs` (worklist fixpoint); then replace its composition by #651's `summary.followed_by(&summary)` | `summarize_outputs`, its callers in `allocate_from` | **Run 2026-10-05 (soundness half of the contract, `port-audit.md` §4.5): FAIL at `assert(combined == ops[m].spec_followed_by(&summary))`, the composition step; the pinned (#658-descended) version PASSES, 19 items.** The `allocate_from` link (the tables are the frozen rows) is still trusted glue |
| T-E2 | #383 / #379 | the same contract; re-inject #379's `summarize_outputs` pre-allocation (`79ff074f`'s parent) | same | **Run 2026-10-05 (completeness half verified the same day, `port-audit.md` §4.5): the pinned algorithm no longer has #379's shape, so the injection is the planned synthetic drop (a novel element merged into a present key is recorded but not scheduled). FAIL at one obligation, the provenance precondition `inserted ⟹ todo' == todo.push((key, element))` of `lemma_insert_provenance`; soundness unaffected (18 items); the original PASSES (19 items).** Completeness is stated under `single_source`, `node0_blank` and the ghost `exact` flag (G3) |
| T-E3 | PR #360 | after D7 brings scope inputs in: remove the set-up `accept_frontier` | `initialize` / the first `propagate_pointstamps` of a scope with inputs | Planned: FAIL at `outputs_ok` or the initial clause of `certs_ok`. **Run 2026-10-07 (`port-audit.md` §4.12, `scripts/bench/timely/te3/`): the accept moved after the children in `schedule()` (a superset of the set-up bug). Witness on the original: a toy fed from the scope input drops its capability while the parent's frontier is open (12 of 16 runs, cfg 3 / 5), then timely's `Operator prematurely shut down` panic (all 6 nested witnesses); the unpatched original 0 of 16. Verifier: the port PASSES (subgraph, 56 items). The scope's initial view is zero at the external class by construction, so neither planned clause can fail; the run violates G16 (`deliver_ok`: a record delivered while the worker's view at the input is still zero), which route B keeps as a premise. A proof-level FAIL needs route A (G16 derived from the parent's safety)** |
| T-E4 | #186 | after D6: an operator built with two unconnected outputs that mints on output 2 from a capability of output 1 | the operator-contract lemma (`legal_performop` for `builder_rc` operators) | FAIL: `minting_self` has no held capability at or below `(o2, t)` |

The write-up rule is raft-rs's: the verifier first (which obligation fails, on which line), the executable
witness second (#654's validator panic reproduced on `d0ea86fb`, absent on `b43381b1`), and the result
reported as "the proof obligation rejects the historical version", never as a finding of ours.

**Status of T-E1 / T-E2 (2026-10-05).** Both are contract findings, not refinement findings: the
output-summary contract is a premise the abstract model takes as given, stated and proved against the
refinement's spec graph, and the root scope's composition theorem does not read the tables it
constrains. T-E1 rejects the historical line itself; T-E2 rejects a synthetic analogue (#383's shape is
gone since #651's rewrite). They become refinement findings with D7 (nested scopes: the parent's
`propagate` consumes the child's summaries, and `outputs_ok` fails on a wrong one). Wording for the
paper in `port-audit.md` §4.5.

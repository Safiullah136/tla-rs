# The Timely progress-tracking spec: model-checkability review and comparison with the Isabelle model

> Written 2026-10-04, the D3 item "model-checkability review of D0" (`../timely/roadmap.md` §1, row D0/D3).
> Subject: `src/protocol/Timely/` (13 modules, about 5,350 lines; the spec is `exchange.rs`, `propagate.rs`,
> `combined.rs` over the libraries `zmset.rs`, `order.rs`, `justified.rs`, `finsum.rs`, `image.rs`,
> `graph.rs`; the proof is `exchange_inv.rs`, `exchange_mono.rs`, `exchange_safety.rs`,
> `propagate_safety.rs` and the second half of `combined.rs`). Anchor: the AFP entry `Progress_Tracking`
> (Decova, Lattuada, Traytel, ITP 2021), theories Exchange, Propagate, Combined, Graph.
>
> The review is **by inspection**, as the abstract-spec rule asks (`feedback-abstract-spec`): no model
> checker was run. The question it answers is whether the spec, instantiated at a small finite instance,
> is the kind of object TLC or Apalache could enumerate, and whether anything in it was tightened beyond
> the Isabelle model to make the Verus proof easier. §7 is the verdict.

## 1. What "model-checkable by inspection" means here

The spec is parametric in a timestamp type `T`, a summary type `S`, a dataflow `g: Dataflow<T, S>`
(a struct of constants: `nl` locations, `summary(l1, l2): Set<S>`, `results_in`, the two orders) and the
worker count `n`. An *instance* fixes all of these to finite values. The spec passes the inspection if, at
every such instance:

1. every configuration is a finite object whose fields range over finite (or constraint-boundable) sets;
2. every action is a relation `next_x(c0, c1, params)` whose parameters range over finite sets, whose
   guard is a decidable predicate built from bounded quantifiers over the instance, and whose update is a
   computable function of `c0` and the parameters;
3. the initial predicate and the safety property are decidable predicates of the same kind;
4. the hypotheses on the instance (`g.wf()`, `g.no_zero_cycle()`) are decidable over the finite
   constants.

Unbounded integers (multiset counts, queue lengths) are treated the way every TLA+ model of such a
protocol treats them: bounded by a state constraint in the instance, not by the spec. The Isabelle model
has no bound either.

## 2. The state: finiteness of each field

| Layer | Field | Type in the spec | At a finite instance (`TT` the timestamps, `K` a count bound) | Note |
|---|---|---|---|---|
| Exchange `EConfig<P>` | `n` | `int` | a constant | workers are `0..n` |
| | `temp[p]` | `ZMset<P>` | `[TT -> -K..K]` | signed: a worker may have dropped more than it minted since the last send |
| | `msg[p][q]` | `Seq<ZMset<P>>` | sequences of length ≤ `L` of such functions | FIFO per ordered pair; `L` is a state constraint |
| | `glob[p]` | `ZMset<P>` | `[TT -> -K..K]` | the view; genuinely signed (a drop relayed by one worker can arrive before the mint relayed by another). What the proof gives instead is `inv_glob_nonpos_eq_vacant`: no positive entry at or below `t` means no entry at all there |
| | `caps[p]` | `ZMset<P>` | `[TT -> 0..K]` | non-negativity is the invariant `inv_caps_nonneg`, not a type |
| | `data_msg` | `ZMset<(int, P)>` | `[Workers × TT -> 0..K]` | the pool of in-flight capabilities |
| Propagate `PConfig<T>` | `nl` | `int` | a constant, `= g.nl` | locations are `0..nl` |
| | `pts[l]`, `imp[l]`, `work[l]` | `ZMset<T>` | `[TT -> -K..K]` | `imp` non-negative by `inv_imp_nonneg`; `work` is genuinely signed |
| Combined `CConfig<T>` | `exch` | `EConfig<(int, T)>` | pointstamps are `Locations × TT` | |
| | `prop[p]` | `PConfig<T>` | one per worker | |
| | `init[p]` | `bool` | | |

`ZMset<T>` is `Map<T, int>` with the canonical-form predicate `wf` (the domain is the support). At an
instance it is a total function `TT -> int` with the convention `zcount = 0` off the domain; the
canonical form is then invisible, which is why the proof carries it as a lemma (`lemma_add_wf` etc.) rather
than a state invariant. Every construction (`single`, `add`, `sub`, `neg`, `pos`, `restrict`, `slice`,
`timestamps`, `image`, `from_counts`) is pointwise or a finite sum, see §4.

The shapes (`shape_ok`: `n > 0`, all sequences of length `n`, all `PConfig`s of length `nl`) are
invariants over a fixed-shape instance and disappear in a TLA+ encoding with fixed index sets.

## 3. The actions, one by one

The columns give the existential parameters of `next`/`c_next` and their range at an instance, the guard,
the update, and the inspection verdict. Pointstamp order `po` is the instance's partial order on `TT` (for
the combined protocol, could-result-in on `Locations × TT`, §4.5).

### 3.1 Exchange (`exchange.rs`)

| Action | Parameters and their range | Guard | Update | Verdict |
|---|---|---|---|---|
| `next_recvcap(p, t)` | `p ∈ Workers`, `t ∈ TT` | `data_msg[(p, t)] > 0` | `caps[p] += t`; `data_msg −= (p, t)` | finite, local |
| `next_performop(p, neg, mint_msg, mint_self)` | `p`; three multisets `[TT -> 0..K]` (`mint_msg` over `Workers × TT`) | all three non-negative; receivers in `Workers`; `neg ≤ caps[p]` pointwise; `minting_self`: each self-minted `t` has a held capability `≤ t`; each message-minted `t` has a held capability `< t` | `caps[p] += mint_self − neg`; `data_msg += mint_msg`; `temp[p] += timestamps(mint_msg) + mint_self − neg` | finite; the parameter space is large (§6) |
| `next_sendupd(p, tt)` | `p`; `tt ⊆ TT` | `γ = temp[p] ↾ tt`; `justified(caps[p], temp[p] − γ)` | push `γ` on every `msg[p][q]`; `temp[p] −= γ` | finite: `2^#TT` choices of `tt`; `justified` is three bounded quantifiers (§4.3) |
| `next_recvupd(p, q)` | `p, q ∈ Workers` | `msg[p][q]` non-empty | pop the head `M`; `glob[q] += M` | finite, local |
| stutter | | | `c1 == c0` | |

All guards quantify over `TT` or `Workers × TT`; all updates are pointwise additions and a sequence push
or pop. `timestamps(mint_msg, n)` is the sum over receivers `0..n` of the receiver's slice (`sum_range`, a
recursion on `n`): a finite fold.

### 3.2 Propagate (`propagate.rs`)

| Action | Parameters | Guard | Update | Verdict |
|---|---|---|---|---|
| `next_cm(loc, t, n)` | `loc ∈ Locations`, `t ∈ TT`, `n ∈ -K..K \ {0}` | some frontier element of `imp[loc]` is `≤ t` | `cm_result`: `pts[loc] += n·t`; `work[loc] += frontier(pts[loc]') − frontier(pts[loc])` | finite; `frontier` is a bounded filter (§4.2) |
| `next_propagate(loc, t)` | `loc`, `t` | `k = work[loc][t] ≠ 0`; no worklist anywhere holds a `t2 < t` with non-zero count | `propagate_result`: `imp[loc] += k·t`; `work[loc] −= k·t`; every other `l2` gets `work[l2] += after_summary(frontier change of imp[loc], summary(loc, l2))` | finite: the minimality guard is one bounded `forall`; `after_summary` is a sum over the finite summary set of images (§4.4) |
| stutter | | | | |

`cm_result` and `propagate_result` are the "result halves" split out in D3 so that the refinement proof can
compare fields; `next_cm`/`next_propagate` are guard ∧ `c1 == result`, the same relation as before the
split.

### 3.3 Combined (`combined.rs`)

| Action | Parameters | Guard | Update | Verdict |
|---|---|---|---|---|
| `c_next_performop`, `c_next_recvcap`, `c_next_sendupd` | as the exchange action, pointstamps `(loc, t)` | the exchange guard under `cri_po(g)` | the exchange update; `prop`, `init` unchanged | as §3.1; the order is the precomputed could-result-in relation (§4.5) |
| `c_next_recvupd(p, q)` | `p, q` | `init[q]`; the exchange guard | the exchange update; `prop[q] := cm_all(prop[q], M)` | finite: `cm_all` is pointwise over locations, no inner guard (§5, departure 3) |
| `c_next_propagate(p)` | `p` | `propagate_all(prop[p], prop'[p])` holds for some `prop'[p]` | `init[p] := true`; `prop[p] := prop'[p]` | **the one non-local action**: the existential over a chain of `propagate` steps ending with all worklists empty. See §4.6 |
| stutter | | | | |

`c_init`: all `init` false; the exchange `init_config` (`temp` empty, queues empty, `caps ≥ 0`, every
`glob[p]` equal to `records` = all capabilities plus the pool, `data_msg` empty); each worker's propagate
`init_config` (`imp` empty, `work[l] = frontier(pts[l])` as a 0/1 multiset); and `pts = glob` per worker.
Every clause is a bounded quantifier; `records` is a finite sum over workers (§4.4).

`safe_combined`: for every record `(loc1, t)` with positive count, every path sum `s` from `loc1` to
`loc2` and every initialized worker `p`, some frontier element of `prop[p].imp[loc2]` is `≤ results_in(t, s)`.
Decidable at an instance once the set of path sums is precomputed (§4.5).

## 4. The support definitions and how a model checker would read them

### 4.1 Signed multisets

`from_counts(cands, f)` is `Map::new(cands.filter(f ≠ 0), f)`: at an instance, the function `f` itself.
`add`, `neg`, `sub`, `pos`, `restrict`, `slice` are pointwise. `single(t, n)` is the indicator times `n`.
Nothing here needs more than a function update. TLA+: `[t \in TT |-> a[t] + b[t]]` and so on.

### 4.2 Frontiers

`frontier(po, a) = { t ∈ support(a) : a[t] > 0 ∧ ¬∃ s. s < t ∧ a[s] > 0 }`: a set filter with one inner
existential over `TT`. `frontier_mset` is its 0/1 indicator; `frontier_changes(m1, m0)` the difference of
two indicators. TLA+: a set comprehension with `\E s \in TT`. The port's `MutableAntichain` computes the
same set greedily (the D3 contract `tracks`), so the definition is also the one the code realizes.

### 4.3 Justification and minting

`justified(po, c, m)`: for every `t` with `m[t] > 0`, either some `s < t` has `m[s] < 0` (`supported`), or
some `s < t` has `c[s] > 0` (a capability below), or `m[t] < c[t]`. `minting_self` and `minting_at` are
one bounded existential each. `justified_with(po, c, m, n)` (used only by the proof's monotonicity
invariants) is the same shape with a second multiset. All are `forall t ∈ TT. ... \E s \in TT ...`: two
nested bounded quantifiers.

`vacant_upto`, `nonpos_upto`, `supported_strong`, `least_pos`, `cap_below`: proof-side predicates of the
same shape; none appears in an action.

### 4.4 Finite sums (`finsum.rs`, `image.rs`)

`sum_set(s, f)` is defined by recursion on `s.len()` through `s.choose()`; order-independence is proved
(`lemma_sum_set_congr` and the `finsum.rs` lemmas), so the definition denotes the usual sum. It is used by
`image_count` (the count of `u` in `image(f, m)` = Σ over the support of `m` of the counts mapped to `u`),
`after_summary(g, m, ss)` = Σ over `s ∈ ss` of `image(results_in(·, s), m)` (`sum_set_z`, the multiset
form), and the exchange's `timestamps`/`records`/`global_incoming_info` (`sum_range` over workers).
TLA+: `FoldSet` (Community Modules) or a recursive operator over the finite set; TLC evaluates these
directly. Apalache needs the fold form. None of the sums ranges over an unbounded set at an instance:
the supports are subsets of `TT`, the summary sets `summary(l1, l2)` are the instance's constants, the
worker range is `0..n`.

### 4.5 Paths, path sums and could-result-in

`path(g, l1, l2, xs)` is a recursion over a sequence of edges; `path_sum` folds the edges' labels with
`sm.plus`; `is_path_sum(g, l1, l2, s)` is `∃ xs. path ∧ s = path_sum(xs)`. The existential over sequences
is unbounded in the spec. At an instance with finite `S`, the set `{ s : is_path_sum(g, l1, l2, s) }` is a
finite subset of `S` and is the least fixpoint of "`zero` on the diagonal; close under one more edge":
`PathSums(l1, l2)` can be precomputed as a constant relation by iterating that closure until it stops
(it does, since `S` is finite). The same precomputation gives `cri_le(g, a, b)` = `a == b ∨ ∃ s ∈
PathSums(a.0, b.0). results_in(a.1, s) ≤ b.1`, the exchange order of the combined protocol, as a constant
relation on `Locations × TT`. The instance's hypotheses are then decidable too:

- `g.wf()`: `po` and `sm.po()` are partial orders (`Summaries::order_law`), `zero` is least
  (`zero_le_law`), `plus` is monotone and a monoid (`plus_mono_law`, `monoid_law`), no self-summaries
  (`no_self_edge_law`), `results_in(t, zero) = t`, monotone in both arguments, and compositional
  (`results_in_compose_law`): finitely many ground checks over `TT × S`;
- `g.no_zero_cycle()`: for every `l`, every path sum `s` of a non-empty path from `l` to `l`, every `t`:
  `t < results_in(t, s)`. Non-empty-path sums are the closure started from one edge rather than from
  `zero`, again finite.

The spec quantifies over *all* path sums rather than the minimal antichain (Isabelle `path_summary`); see
§5, departure 1.

### 4.6 `propagate_all`: the closure

```
propagate_all(g, c0, c1) == ∃ b: Seq<PConfig>. propagate_chain(g, b) ∧ b[0] == c0 ∧ b.last() == c1 ∧ all_work_empty(c1)
```

This is the reflexive-transitive closure of `propagate_step` restricted to end states with empty worklists,
exactly Isabelle's `NextPropagate'` (`propagate^**` in Combined.thy). It is the one action whose
parameter (the chain) is not a bounded object, and the roadmap named it in advance as "the one place to
watch". Three observations:

1. **It is a correct spec, not a model-checking instruction.** The safety proof covers every chain
   (`lemma_chain_invs` and `lemma_propagate_all_invs` in `combined.rs`: the propagate invariants are inductive over
   single steps, and `safe` follows from `inv_safe` once worklists are empty). The code performs one such chain per `propagate_all` call,
   which D3's refinement establishes (`Tracker::propagate_all` ensures `spec_propagate_all` of the
   Combined view). Nothing about the closure was tightened to help either proof.
2. **An instance can realize it as a recursive operator.** `PropagateAll(c) == IF AllWorkEmpty(c) THEN c
   ELSE PropagateAll(PropagateStep(c, CHOOSE <<loc, t>> minimal))`. TLC evaluates this when the recursion
   terminates on the instance; it then picks *one* chain where the spec allows every chain. The spec's
   `propagate` steps are the standard worklist algorithm on a dataflow without zero cycles and are
   expected to be confluent, but confluence is **not proved** (neither here nor in Isabelle), so the
   instance under-approximates `c_next_propagate`: a violation it finds is a violation of the spec, a
   clean run is not a proof. If termination fails on an instance the recursive operator does not return;
   in the spec the action is then simply disabled from that state (liveness, out of scope, roadmap §3.4).
3. **The alternative encoding is a finer state machine.** Make `propagate` a per-step action with a
   `propagating[p]` phase during which worker `p` takes no other action, and set `init[p]` when the
   worklists empty. This is a refinement of the atomic spec only if the phase blocks the *other* workers'
   actions that read `prop[p]`; none do (`prop[p]` is read only by `p`'s own `c_next_propagate` and
   `c_next_recvupd`, and `safe_combined` looks at `init[p]` only when true), so the interleavings with
   other workers add states but no behaviors of the exchange component. It is the encoding to use if
   confluence is wanted as an explored fact rather than an assumption; it is also larger. Either encoding
   is a choice of the instance, not a change to `combined.rs`.

## 5. Departures from the Isabelle text, and whether any tightens the spec

The abstract-spec rule forbids over-tightening: the Verus spec must allow at least every behavior the
Isabelle model allows (and the behaviors the code needs). Each departure recorded in the roadmap's D0 row
is checked here for direction.

| # | Departure | Direction | Argument |
|---|---|---|---|
| 1 | `is_path_sum` ranges over all path sums; Isabelle's `path_summary` is the minimal antichain | **equal on `cri_le`; stronger as a theorem** | `cri_le` is `∃ s. results_in(t, s) ≤ t'`. `results_in` is monotone in the summary (`results_in_mono_law`), so a witness among all sums gives a witness among the minimal ones whenever the sum lies above a minimal one (always at a finite instance; Isabelle's locale assumes the antichain is a lower-bound set). The actions therefore have the same guards. `safe_combined` over all sums implies it over the minimal ones: the theorem is at least as strong. No tightening. |
| 2 | `cri_le` includes `a == b` by definition | **widening of `le`, `lt` unchanged** | The exchange order has to be reflexive on all of `int × T` for `PO::wf`, and Isabelle's could-result-in is reflexive at every pointstamp whose location is in the graph. `lt` is `le ∧ ≠`, so the guards written with `lt` (`supported`, `minting_at`, `cap_below`, `frontier`) are unchanged; `vacant_upto`/`nonpos_upto` (`≤`) include the point itself, as in Isabelle. |
| 3 | `cm_all` is defined by counts, without the `change_multiplicity` guard (a frontier element of `imp[loc]` at or below the changed timestamp) | **widening** | Isabelle's `RecvUpd'` requires the guard for every change in the message; ours applies the message unconditionally. The invariant `inv_msg_in_glob` (Isabelle `InvMsgInGlob`) shows the guard would have held, which is how the propagate invariants are re-established after `c_next_recvupd` (`lemma_c_next_preserves_invs`). More behaviors admitted, same theorem. Fewer guards for an instance to evaluate. |
| 4 | `propagate_all` as a chain of `next_propagate` steps to empty worklists | **equal** | Isabelle: `propagate^**` and the worklists empty. §4.6. |
| 5 | The forward-implication multiset of a path replaces the inductive `loc_imps_fw` | proof device | A proof-side definition in `propagate_safety.rs`; no action mentions it. |
| 6 | `find_witness_from_frontier` and the `implied_frontier` results not ported | proof device | Not needed for `safe`; no action mentions them. |
| 7 | Binary `justified_add`/`justified_with_add` inductions replaced by one minimal-entry argument each | proof device | `justified` itself (§4.3) is the Isabelle definition; Isabelle's `justified_alt` consequence is `lemma_justified_strong` in `justified.rs`. |
| 8 | D3: `cm_result`/`propagate_result` split out of `next_cm`/`next_propagate` | **equal** | The relations are `guard ∧ c1 == result`, unchanged. |
| 9 | `next_performop` no longer requires a non-empty change; `next_sendupd` no longer requires `γ ≠ 0` (both dropped 2026-10-05, at D4) | **widening** | Both guards are in the Isabelle actions (roadmap §2.1 table) and were kept until D4. The code logs a `PerformOp` for a child that reported nothing, and can send an empty batch (`Progcaster::send` is guarded by `is_empty`, which is one-sided: finding D3-1), so the composition would have had to filter both out of the queues; instead the spec admits them. No proof used either guard (they serve liveness in Isabelle): the D0 proof re-verified unchanged. An empty `PerformOp` or `SendUpd` is now an action whose effect is a stutter of the state (an empty message does travel through the queues). |
| 10 | `c_next_recvupd` requires `init[q]` | **as in Isabelle** | Isabelle `RecvUpd'` has the `init` guard; an uninitialized worker in the code has not yet run `propagate_all` once, which is what D4's composition has to show for the first `schedule()` of each worker (the log's first segment ends with `Propagate`). |

No departure narrows an action relative to the Isabelle model; three (1 as a theorem, 2, 3) widen or
strengthen; the rest are equalities or proof devices invisible to the state machine.

Two things the spec deliberately does **not** model, both inherited from the Isabelle model and both
recorded in the roadmap's gate rows: the capability discipline (which `PerformOp`s a well-behaved
operator may take is the *guard*, i.e. the operator contract G6, not a restriction on the spec), and
nested scopes (D7). Neither affects model-checkability.

## 6. A concrete small instance, for the record

Not run; written so that the shape is checkable by a reader.

| Constant | Value | Why |
|---|---|---|
| `Workers` | `0..1` (`n = 2`) | the smallest instance with a non-trivial exchange |
| `Locations` | `0..2` (`nl = 3`), edges `0 → 1 → 2`, `summary(0,1) = summary(1,2) = {0}`, every other pair `{}` | an acyclic chain; `no_zero_cycle` is then vacuous, which keeps the instance small. A second instance adds the back edge `2 → 0` with summary `1` (see the last row) |
| `TT` | `0..3` as `usize` | the frontier and justification cases need at least three comparable timestamps |
| `S` | `{0}` for the chain; `0..1` with `plus(a, b) = min(a + b, 1)` for the cycle instance | `zero = 0` |
| `results_in(t, s)` | `t` for `s = 0`; for the cycle instance `t + 1` on `s = 1` | monotone and compositional with the saturating `plus` |
| `K` (count bound) | 2 | state constraint on every `zcount` |
| `L` (queue bound) | 2 | state constraint on every `msg[p][q].len()` |
| `PerformOp` restriction | `#neg + #mint_msg + #mint_self ≤ 1` (total magnitude at most one) | an instance choice to tame the `[TT -> 0..K]^3` parameter space. A step with a larger change decomposes into unit mints (each still has its support, since minting never removes a capability) followed by unit drops, each a legal `PerformOp` that reaches the same final state, so the restriction loses no reachable state; this is an inspection argument, not a proved lemma |
| The cycle instance | back edge `2 → 0`, summary `1`, `results_in(t, 1) = t + 1` | `TT` is then not closed under `results_in` at `3`: the instance has to bound timestamps by a state constraint (the counts at timestamps above the bound are simply never minted, since minting needs a held capability below), and the `no_zero_cycle` ASSUME is a genuine check: every path sum of a non-empty cycle is `1`, and `t < t + 1`. The point of this row: `no_zero_cycle` is a hypothesis to check at every instance, not a decoration |

Every action in §3 is then a finite-branching relation; the only operators that are not single
set-comprehensions are the folds of §4.4 and the closures of §4.5–§4.6, each with a standard TLA+ form.

## 7. Verdict

The spec is **model-checkable by inspection**, with one qualification.

- The state is finite at any instance with bounded counts and queue lengths (§2). Non-negativity of
  `caps` and `imp` is a theorem, not a type, which is the right side for a model: an instance can check
  those invariants too. `glob`, `temp` and `work` are genuinely signed.
- All ten actions have finite parameters and local guards (§3), expressed through four operator shapes,
  each with a standard model-checking form (§4): pointwise multiset arithmetic, bounded-quantifier
  predicates (`frontier`, `justified`, `minting`), finite folds (`sum_set`, `image`, `after_summary`,
  `records`), and two closures to precompute as constants (`is_path_sum`, `cri_le`, `no_zero_cycle`).
- **The qualification is `c_next_propagate`** (§4.6): the only action whose witness is an unbounded chain.
  It is the Isabelle model's own `propagate^**`, kept on purpose. An instance realizes it as a recursive
  operator (one chain; under-approximate unless confluence is assumed) or as a finer per-step machine
  (all chains; more states). The spec itself needs no change for either.
- Nothing was over-tightened against the Isabelle model (§5): the departures are equalities, widenings or
  proof devices. The one guard that looks like a tightening (`init` before receive) is Isabelle's and is
  matched by the code (every worker's first action is `initialize`'s Propagate); the two non-emptiness
  guards were dropped at D4 (§5, departure 9).

Items this review hands on:

- **D4**: `c_init` requires `glob[p] = records` and `pts = glob` at the start, and `init[p]` false until
  the worker's first `propagate_all`; the composition must build the initial `CConfig` from the
  constructors (G11/G13) and the first segments. `assemble ⇒ dataflow_of` (the constructor contract) is
  the other open D3 item and is what makes the instance's `g` the code's graph.
- **Evaluation (D8)**: if a model check is ever actually run, use the per-step encoding of §4.6 (3) so
  that confluence of `propagate` is explored rather than assumed, and record the instance of §6 with the
  `no_zero_cycle` ASSUME.
- **Spec**: none. No change to `src/protocol/Timely/` is recommended by this review.

## 8. Isabelle invariant names ↔ Verus names

The D0 acceptance item "a written comparison of every Isabelle invariant to its Verus name".

| Isabelle (Exchange / Propagate / Combined) | Verus | File |
|---|---|---|
| `InvCapsNonneg` | `inv_caps_nonneg` | `exchange_inv.rs` |
| (pool non-negativity, part of Isabelle's `InvCapsNonneg` over `c_data_msg`) | `inv_pool_nonneg`, `inv_records_nonneg` | `exchange_inv.rs` |
| `InvRecordCount` | `inv_record_count` | `exchange.rs` |
| `InvJustifiedII` | `inv_justified_ii` | `exchange_inv.rs` |
| `InvJustifiedGII` | `inv_justified_gii` (`InvJustifiedII_implies_InvJustifiedGII` = `lemma_justified_ii_implies_gii`) | `exchange_inv.rs` |
| `InvGlobNonposImpRecordsNonpos` | `inv_glob_nonpos_imp_records_nonpos` | `exchange_inv.rs` |
| `InvGlobVacantImpRecordsVacant` | `inv_glob_vacant_imp_records_vacant` | `exchange_inv.rs` |
| `SafeGlobVacantUptoImpliesStickyNrec`, `alw_...` | `theorem_exchange_safe` | `exchange_safety.rs` |
| `InvInfoJustifiedWithII` | `inv_info_jw_ii` | `exchange_mono.rs` |
| `InvInfoJustifiedWithGII` | `inv_info_jw_gii` | `exchange_mono.rs` |
| `InvGlobNonposEqVacant` | `inv_glob_nonpos_eq_vacant` | `exchange_mono.rs` |
| `InvMsgInGlob` | `inv_msg_in_glob` | `exchange_mono.rs` |
| `SafeGlobMono` (the view's monotonicity) | `lemma_recvupd_preserves_glob_vacant` | `exchange_mono.rs` |
| `inv_imps_work_sum` | `inv_iws` | `propagate_safety.rs` |
| `inv_implications_nonneg` | `inv_imp_nonneg` | `propagate_safety.rs` |
| `inv_safe`, `safe`, `implications_safe` | `inv_safe`, `safe`, `impl_safe` | `propagate_safety.rs` |
| `alw_inv_safe` | `theorem_propagate_safe` | `propagate_safety.rs` |
| `InvGlobPointstampsEq` | `inv_pts_eq_glob` | `combined.rs` |
| `InvMsgCMConditions` | no named invariant: `cm_all` has no guard (§5, departure 3); its work is done by `inv_msg_in_glob` inside `lemma_c_next_preserves_invs` | `combined.rs` |
| `inv_init_imp_prop_safe` | `inv_init_prop_safe` | `combined.rs` |
| `safe_combined`, `safe_satisfied`, `alw_safe_combined` | `safe_combined`, `lemma_safe_combined`, `theorem_combined_safe` | `combined.rs` |
| the `dataflow_topology` locale | `Dataflow::wf` (opaque laws) + `no_zero_cycle` | `graph.rs` |

## 9. The nested extension (D7, 2026-10-05)

`exchange_ext.rs` and `combined_ext.rs` extend the Combined model for a nested scope. The state is
unchanged. Two classes of pointstamps are *external*, given as predicates: `src`, child 0's sources
(the scope's inputs), and `tgt`, child 0's targets (the scope's outputs). Two actions are added and
two changed:

| Action | Guard / premise | Update |
|---|---|---|
| `Deliver(p, t)` | `t` is `src`; **premise**: every worker's view has a positive entry at or below `t` (`pos_below(glob[q], t)` for all `q`) | the pool gains `(p, t)` |
| `Accept(q, d)` | `d` is supported at `src` pointstamps only; the view stays non-negative there and every positive entry of `d` is at or above a positive entry of `glob[q]`; **premise**: the new view dominates every `src` record `q` has not seen consumed (`records(t) − gii_at(q)(t) > 0`) | `glob[q] += d`; `prop[q] := cm_all(prop[q], d)` |
| `RecvUpd(p, q)` | as before | `glob[q]` and `prop[q]` take the message's *inner* part; the external part is the scope's report to its parent |
| `PerformOp`, `RecvCap` | as before, plus: nothing minted at `src`, nothing dropped or received at `tgt` | as before |

The parent's frontier at an input is the worker's own view at the `src` pointstamps: it is never
exchanged, and the harvested records' consumption travels as the exchanged `−δ` at the source,
which receivers report rather than apply. `harvest_inputs` is then `RecvCap × δ` and one `PerformOp`
of operator 0 (justified by `supported`: the `−δ` at the source lies strictly below the `+δ` at the
targets). The two premises are what the parent's own `safe_combined` at its target `(scope, i)`
provides; discharging them is the composition of the two levels (D7 step 3).

Invariants: `InvRecordCount` for inner pointstamps; `inv_ext_dom` (every `src` record unseen by `q`
is dominated by `glob[q]`); queued and unsent changes non-positive at `src`; views zero at `tgt`,
non-negative at `src`. The laws on the classes (`Ext::wf`): disjoint, `tgt` upward closed and `src`
downward closed in could-result-in. The theorem `theorem_combined_safe_ext` is the flat statement
for every record not at a scope output.

Model-checkability: unchanged in kind. The two new actions are guarded updates with parameters of
the same sorts as `PerformOp`'s; the premises are state predicates over `records`, `gii_at` and
`glob` (finite sums and bounded existentials over the pointstamps present); nothing is quantified
over behaviors. `Deliver`'s premise is a universal over the workers, as `InvRecordCount` already is.
The flat model is the instance with both classes empty, so §6's instance is unchanged.


## 10. The parent with a non-local child (D7 step 3a, 2026-10-07)

`exchange_nl.rs` and `combined_nl.rs` extend the Combined model for a scope whose child is itself a
scope (a *non-local operator*, roadmap §3.3.4). The state gains a **second channel** `d` (per-worker
buffers and queues, an `EConfig` of which `temp` and `msg` are used), and one class `o` of pointstamps
is a per-worker view (the non-local operator's outputs). Four actions are added; the first channel's
actions keep their guards and the class's:

| Action | Guard / premise | Update |
|---|---|---|
| `NLStep(p, neg, mint_msg)` | `neg` held, nothing at `o`; what `p` still holds keeps `p`'s first-channel statements justified (`justified` / `justified_with` against `caps[p] − neg`: a local operator's statement rests on a local operator's capability) | `caps[p] −= neg`, the pool gains `mint_msg`, `d.temp[p] += timestamps(mint_msg) − neg` |
| `NLSend(p, tt)` | the first channel's `SendUpd` guard, on `d` | `d`'s queues from `p` gain the buffer's part |
| `NLRecv(p, q)` | a statement queued on `d` | `glob[q]` and `prop[q]` take it (`cm_all`) |
| `NLInternals(q, dd)` | `dd` at `o` only, the view non-negative there and only advancing | `glob[q] += dd`; `prop[q] := cm_all(prop[q], dd)` |

**The premise** `prem_h`, a state predicate assumed at every state of the behavior: every positive
entry of what is still coming to `q` on the second channel, and of each head statement, lies at or
above a positive entry of `glob[q]`. It replaces the justification the non-local operator cannot
give (it holds no capability at its outputs); step 3b discharges it from the child's side.

Invariants: `InvRecordCount` with two channels off `o` (`records = glob[q] + gii(q) + gii_d(q)`);
nothing but the views at `o`; the views non-negative there; the first channel's justification
invariants unchanged. The vacancy chain gains one case per lemma (a positive second-channel count
below `t`), closed by the premise. Theorem: `theorem_combined_safe_nl`, the flat `safe_combined` for
every record, under the premise at every state. The flat model is the instance with an empty second
channel and an empty class (`lemma_flat_is_nl`; the premise holds there trivially).

Model-checkability: unchanged in kind. The new actions are guarded updates of the same sorts; the
premise is a state predicate over finite sums and bounded existentials, like `Deliver`'s.

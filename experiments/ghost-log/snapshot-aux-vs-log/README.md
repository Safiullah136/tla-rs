# Lamport and Merz's snapshot example, proved with auxiliary variables and with a ghost log

Recorded 2026-11-09. Verus 0.2026.10.18 (`~/.local/verus-shim/verus-1018`); `./verify.sh` with `VERUS_BIN` set.

The example is Section 6 of Lamport and Merz, "Auxiliary Variables in TLA+" (arXiv 1703.05121): the simplified
snapshot algorithm of Afek et al. (`AfekSimplified`, their Figure 20) implements a linearizable snapshot object
(`LinearSnapshot`, Figure 19). It is their one example that uses all three kinds of auxiliary variable, and they
prove in their §6.4 that no refinement mapping exists without a prophecy: a reader's output is fixed only when its
second scan completes, but its linearization point lies earlier, before a write that happened in between.

Both proofs here establish the same theorem over the same two state machines (`model.rs`):

> every valid execution of `A` (AfekSimplified) has a valid execution of `L` (LinearSnapshot) with the same
> sequence of visible events (`Ev`: the begin and end of every operation, the read's output in its end).

| | `logged.rs`: `theorem_log` | `aux.rs`: `theorem_aux` |
|---|---|---|
| Method | one ghost log, no other auxiliary state; the spec execution is read off the log by `explain`, which places a read's `DoRd` at the mark where its first scan completed (retroactive placement, rule R7 of `docs/ghost-log/theory/log-abstraction.md` §8.11) | Lamport and Merz's route: `A` + history variable → `NL` (NewLinearSnapshot, their Figure 21); `NL` + prophecy → `L`; prophecy soundness by constructing the prophecy from the future |
| Lines | 1,412 | 1,444 (NL spec 128, stage 1 history 650, stage 2 prophecy 440, stage 3 soundness 181, composition 25) |
| Verified items | 45 | 45 |
| Verification time | 3.8 s | 4.7 s |
| State machines written | `A`, `L` (shared) | `A`, `L` (shared), plus `NL`, `NL` with prophecy (`NPS`/`NPL`) |
| Invariants | one (`inv`), per reader and writer, over log positions | three: `inv_h` (history), `n_inv`/`np_wf` (NL), `pinv` (prophecy construction) |
| Mappings | `replay` (state) and `explain` (execution) | `n_bar` (A → NL) and `l_bar` (NL+p → L) |
| Look-ahead | `will_end(log, k, i)`: from a mark, is the reader's next mark-or-end an end? | `next_end(ls, t, i)`: from a `BeginRd`, which index does the next `EndRd` carry? |

Mutation checks (copies in a scratch directory, not kept; one more in §3):
- Log, no look-ahead (`M1` always maps to `DoRd`): fails at `lemma_push_neutral` and `lemma_push_end`; an
  abandoned scan would contribute a `DoRd` and the explanation would not be a valid `L` execution.
- Auxiliary, prophecy not checked at `EndRd` (drop the `p[i] == k` conjunct of `np_enabled`): fails at the `EndRd`
  case of `lemma_p_step`; the mapped istate is the predicted element, not the one returned.

## 1. What the two proofs share

- The double-collect argument. A register's write count only grows, and equal counts mean equal values. If the
  two scans agree on every register, the first scan read the memory as it was when the first scan completed. The log
  proof states it over log positions (`lemma_cnt_mono`, `lemma_same_cnt_same_val`, `lemma_double_collect`); the
  auxiliary proof states it over the pair order `before(p, q) = p.1 < q.1 || p == q` and a mark snapshot
  (`lemma_h_double_collect`). Same argument, 60 lines each.
- The linearization point is the end of the first scan, in both. Lamport and Merz's prophecy `p[i]` picks one of
  the memory values `rstate[i]` saw; the auxiliary proof here picks the one at the mark (`n_steps` maps `EndRd` to
  `NLL::EndRd(i, m1[i])`), so the prophecy that stage 3 constructs is also the mark's index.
- Stuttering variables are not needed in Verus. Their `s` adds a step after `BeginRd` or `DoWr` for each `DoRd` the
  mapping needs; here one step maps to a sequence of spec steps (`l_steps`, `lemma_dords` for the `DoRd`s after
  a write). The log proof needs no such sequence: `explain` yields the `DoRd` at the mark's position.

## 2. Findings

1. **Their history variable is not enough for a deductive proof.** Lamport and Merz's `h[i]` is the sequence of
   memory values since the read began, mirroring `rstate`. TLC checks the refinement by exploring states, so
   no invariant is written. The inductive invariant needs two more things: the registers' write counts in each
   snapshot (to run the double collect) and the position of the snapshot at which the first scan completed. So
   `aux.rs` keeps `hist` (snapshots of `imem`, pairs) and `m1` (that position). Both are read off the log for
   free: the count is `cnt` (the `DW` entries), the position is `last_of(log, M1(i))`. The history variable had
   to be designed for the proof; the log did not.

2. **The auxiliary route needs an intermediate specification; the log route does not.** Lamport and Merz
   introduce `NL` so that the prophecy is added to a spec rather than to the algorithm. `NL` costs a third state
   machine, its own invariant and a spec-to-spec refinement (stages 2 and 3: 620 lines, 43% of the file). In the
   log proof, `NL`'s `rstate[i]` is the log's suffix since `BR(i)`, and `NL`'s "choose any element" is
   `will_end`: a mark is the read's `DoRd` when the read ends after it. The role `NL` plays is played by
   `explain`.

3. **Both routes look ahead; the difference is where.** Prophecy soundness (stage 3) scans the label sequence
   forward from each `BeginRd` to its next `EndRd` (`next_end`) and proves by induction that the constructed
   prophecy is checked successfully (`pinv`, `lemma_next_end_hits`). The log proof's `will_end` scans the log
   forward from a mark. The look-ahead is the same; in the auxiliary route it is a separate theorem about a
   separate state machine (`NPS`), in the log route it is inside the one function that defines the spec execution,
   and its effect is local: appending an entry changes the explanation only at the one mark the entry ends
   (`lemma_push_neutral`, `lemma_push_end`).

4. **What the log route pays.** Retroactive placement must be justified: inserting `DoRd(i)` after the prefix
   up to the mark leaves every later step valid and unchanged, because no later step mentions reader i
   (`lemma_step_frame`, `lemma_insert_dord`: 60 lines), and the explanation of the prefix is stable
   (`lemma_ex_range_concat`, `lemma_ex_range_frame`, `lemma_push_end`: 110 lines). This is the proof of R7 for this
   spec. The auxiliary route distributes the same facts over `NL`'s `EndRd` (any seen value may be returned) and
   `l_bar` (the istate is the predicted element).

5. **Sizes are the same; shapes are not.** 1,412 against 1,444 lines, 45 against 45 items. The log proof is one
   invariant and one explanation function over the log; the auxiliary proof is three state machines, two mappings
   and three invariants. A reader of the log proof must understand `explain` and `inv`; a reader of the auxiliary
   proof must understand why `NL` is equivalent to `L`, what `p` predicts, and why the constructed `p` is checked.

6. **Neither route is prophecy-free in substance.** The log's `will_end` is a bounded look-ahead: from a mark to
   the reader's next mark or end. It is admissible because nothing observable depends on the choice before the
   read ends (the read's only visible event after its begin is its end). Lamport and Merz make the same point in
   their §6.4: `NL` "makes a reader wait as long as possible before choosing its output value". The log makes
   the wait the default.

## 3. R7 as a library, and what is left for a reviewer (2026-11-09, later the same day)

`r7.rs` is the placement rule as a generic library, and `snapshot_r7.rs` is the same proof as `logged.rs` written
against it. The whole crate is 168 items, 0 errors, `--no-cheating`.

**The library (`r7.rs`, 942 lines, 39 items, 3.4 s), reviewed once.** Two traits name what an instance supplies.

`R7`: the classification of entries (`is_mark`, `is_end`, `direct`, `deferred`, `mentions`), the spec (`init`,
`enabled`, `apply`, `wf`, `is_part`, `vis_l`) and the split of a spec state (`part`, `rest`, `proj`), with six
obligations the instance proves and the verifier checks:

| | Obligation | In the snapshot instance |
|---|---|---|
| O1 | a step that does not mention p neither reads nor writes p's part | 25 lines: three `=~=` on the updated sequences |
| O2 | the deferred step writes only p's part | 3 lines |
| O3 | a step's effect outside all private parts depends only on the state outside them; the deferred step changes nothing there | automatic |
| O4 | visible events of an entry are those of its step; marks and deferred steps are silent | automatic |
| O5 | a mark is neither direct nor an end; the deferred step mentions exactly its participant | automatic |
| O6 | the initial state is well formed and enabled steps keep it so | automatic |

`Instance`: the implementation's steps (`a_init`, `a_enabled`, `a_apply`, `a_vis`), `entries` and `inv`, with four
obligations: I1 `inv` holds initially, I2 every step keeps it, I3 `inv` implies `valid(explain(log))`
(LogRefines), I4 a step's entries carry its visible events (IOMatch).

The library defines the **replay** once, as the spec run of the log's direct steps, projected away from the
private parts (`replay = proj(run(dex(log)))`), and the **explanation** once (`explain`, with the look-ahead
`will_end`). It proves once: the explanation changes only at the ended mark (`lemma_push_neutral`,
`lemma_push_end`); the deferred step inserted after a prefix keeps the suffix valid (`lemma_insert`,
`lemma_part_stable`); the explanation's projected state is the replay (`lemma_projection`); its visible events
are the log's (`lemma_trace`); and the **theorem** (`theorem::<T>`): every valid execution of the implementation
has a valid spec execution, the explanation of its log, with the same visible events. Nothing in the file names
a reader, a register or a scan.

**The instance (`snapshot_r7.rs`, 1,091 lines, 31 items, 4.7 s).** Line counts are total / without blank and
comment lines.

| Section | What | Lines | Who reads it |
|---|---|---|---|
| §1 instrumentation | `LE`, `entries`, `log_ev` | 45 / 36 | **the reviewer**: what is recorded, including the mark; which entries are visible |
| §2 trait instances | the classification, the split (`PS`, `proj`, `rest_of`), the implementation's steps as one-line wrappers, the obligations O1-O6 and I1-I4, the two bridge lemmas to `model.rs` | 271 / 223 | checked; the classification and wrappers are pattern matching and one-liners |
| §3 coupling | `inv`: `writer_ok`, `r1_ok`, `r2_ok`, `reader_ok`, with `l_valid(explain(log))` as its LogRefines clause | 94 / 75 | **the reviewer**: StateMatch |
| §4-§5 proof | the double collect, the frame lemmas, one lemma per step of A, the bridge of the theorem to the model's terms | 663 / 623 | nobody: checked |

**What a reviewer checks per case: §1 and §3, 139 lines (111 without comments).** With the spec trusted and the
library reviewed once, that is the whole of it: what the code appends to the log, and how the code's state is
coupled to the replay. The replay and the theorem are the library's. The one placement decision of `logged.rs`
(`explain`/`will_end`) is the library's; the instance states R7's two obligations at the end of a read: the read
is valid at the mark (`lemma_double_collect`, checked) and nothing of the reader's follows the mark (`quiet` in
`reader_ok`, part of §3). Dropping `quiet` from `reader_ok` fails the proof at the precondition of
`lemma_push_end` (mutation check, run on the earlier revision of the instance).

Against `aux.rs`, where nothing is a library: the reviewer reads the history variable's design (`Hist`,
`h_apply`, `n_bar`: 60 lines), the intermediate spec `NL` (128 lines), the prophecy machine (`NPS`, `np_enabled`,
`l_bar`, `rst_bar`, `hit`, `dords`: 90 lines) and the prophecy's construction (`next_end`, `lift`, `last_begin`,
`proph_ok`, `pinv`: 50 lines): about 330 lines across four objects, each with its own invariant. Some of it (the
prophecy machine's shape, `NL` for other snapshot algorithms) could also be made generic; it was not here.

Total lines: `logged.rs` 1,412 → 942 (library) + 1,091 (instance). The library is one-time. The instance's §2
(271 lines) is the price of the trait interface: one-line wrappers, the split, the obligations, two bridge lemmas;
a second-level helper for "a participant's part is the i-th element of some sequence fields" would make O1, O2 and
the split generic too. The instance's reviewed part shrank from 269 lines (`logged.rs`'s definitions, with
`explain`) to 139.

**What the library does not do.** One deferred step per participant per segment, one kind of mark; a retry needs
nothing from the library (the next mark supersedes the old one, which `will_end` handles). It is written over
label sequences; in a port the traits would be instantiated with the ghost log's entry type and the code's
step relation. The exposure rule (R3) is untouched: the library has no notion of a visible event between the mark
and the end, because the instance's `quiet` forbids any entry of the participant's there.

## 4. Limits

- The example is Lamport and Merz's simplified algorithm: a read retries until the two scans agree, so a read need
  not terminate. Only safety is proved, as in their paper.
- `logged.rs`'s `explain` is specific to this spec; §3 moves it, the replay and the theorem into a generic library,
  instantiated here once. The library's rule is R7 for one deferred step per segment, not the general placement
  rule of `docs/ghost-log/theory/log-abstraction.md` §8.11.
- Both proofs are over label sequences of state machines, not over executable code. The instrumentation
  (`entries`, `h_apply`) is a function of the step, as it would be in a port.
- The line counts are of proofs written by one author in one session, each on the first attempt that verified;
  neither was minimized.

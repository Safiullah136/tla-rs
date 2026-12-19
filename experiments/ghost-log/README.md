# Ghost Log experiments: checking that the approach is feasible on tikv/raft-rs

For the executable Verus experiment following the contract framework, see
[contract-example](contract-example/README.md): batching, snapshot and recovery
share typed rules, one coupling invariant and one closing theorem.

Companion design document: [`docs/ghost-log/method/design.md`](../../docs/ghost-log/method/design.md)

The numbers in §6 of that document (the early probe) come from this directory. The target is `github.com/tikv/raft-rs` @ `ad13f3d`,
the **consensus-core crate** that TiKV uses, not the TiKV database itself.

---

## Layout

```
instrumentation/
  ir_trace.rs        ghost log recorder (90 lines), copied into raft-rs/src/
  apply.py           automatic patcher: mod declaration + step() wrapper + //@ annotations (idempotent)

extractor/
  Cargo.toml
  src/main.rs        syn-based symbolic-execution extractor (280 lines)
                     runs on UNMODIFIED Rust: no Verus needed, the code only has to parse

analysis/
  analyze_ir.py            determinism check: is the marked state enough to determine behavior?
  analyze2.py              nondeterminism breakdown: does it show up in the state, or only in the output?
  analyze3.py              diff vs assignment; the cost of dropping unmarked state
  difftest.py              ★ guard differential test: this is where the 25.1% unsoundness was found
  collect_annotations.py   design ③: collect the IR from //@ annotations + acceptance check
  assemble.py              assemble the annotations into a full IR + print it as TLA+
  gen_tla_from_trace.py    ✗ negative example: generate the IR from traces. Kept because the way it fails is the argument
```

---

## Reproducing

```bash
# 1. Fetch the target code
git clone --depth 1 https://github.com/tikv/raft-rs.git
cd raft-rs && git log -1 --format=%h        # expect ad13f3d; on another version the anchors may fail to match

# 2. Apply the instrumentation patch (0 lines of protocol logic changed)
cd .. && python3 instrumentation/apply.py ./raft-rs

# 3. Run raft-rs's own tests and collect the log
cd raft-rs
IR_TRACE=/tmp/ir.jsonl cargo test --package harness
wc -l /tmp/ir.jsonl                          # expect ~62,373 records

# 4. Analyze
cd ..
python3 analysis/analyze_ir.py /tmp/ir.jsonl
python3 analysis/analyze2.py  /tmp/ir.jsonl
python3 analysis/analyze3.py  /tmp/ir.jsonl
python3 analysis/difftest.py  /tmp/ir.jsonl          # ★ the 25.1% -> 0% one

# 5. Static extraction (reads only the source file, never the trace)
cd extractor && cargo run -q -- ../raft-rs/src/raft.rs

# 6. The annotation approach (design ③)
cd .. && python3 analysis/collect_annotations.py raft-rs/src/raft.rs /tmp/ir.jsonl
python3 analysis/assemble.py raft-rs/src/raft.rs

# 7. The negative example: watch how it fails
python3 analysis/gen_tla_from_trace.py /tmp/ir.jsonl | grep "term' ="
```

Step 5 deserves a note of its own: **the extractor never touches the trace**. Delete `/tmp/ir.jsonl`, run it again, and the output is identical.
Its only input is the `.rs` source file, and its only dependency is `syn`.

---

## What is marked

```rust
term, vote, role, leader_id, lead_transferee, pending_conf_index   // the 6 scalars of RaftCore
```

**Deliberately left unmarked**: `raft_log` (which spans the `Storage` trait + `unstable`), timers, configuration items.

This choice determines what the model can check: Election Safety, yes; Log Matching / Leader
Completeness / State Machine Safety all depend on the log, so they cannot be checked.

---

## Expected results

| Check | Figure |
|---|---|
| Instrumentation cost | ~140 lines, one wrapper, all 200 of raft-rs's own tests green |
| IR records | 62,373 |
| Adequacy of the abstraction | 23,780 of 24,290 groups fully deterministic (97.9%); 99.8% for the election-related ones |
| Where the nondeterminism lies | output only: 468 groups (1.9%); state: 42 groups (0.2%), concentrated in `MsgAppendResponse` |
| Completeness scan | 17 writes to marked fields; with 3 actions annotated, 16 sites are left unannotated, and the scan catches all of them |
| **guard differential test** | **evaluated on the entry state: 271/362 → 25.1% unsound; after symbolic execution: 301/301 → 0%** |
| Slack of the over-approximation | the static guard admits 429 cases, of which the implementation actually rejects 65 → 15.2% |
| Diff vs assignment | granting a vote splits into 11 classes by diff, but only 2 by assignment |
| Generating from traces | with one entry (`term := term+1`) missing from the vocabulary, the action count goes 26 → 10,591 |
| Annotation approach | 35 lines of annotations → 7 actions + 5 effects; 301/301 reproduced, 0% unsound |

---

## Where the 25% comes from

Copy `can_vote` from `raft.rs:1540` verbatim as the guard, evaluate it on the action's **entry state**,
and it is false for 91 of the 362 grants.

Root cause: before `step()` tests `can_vote`, it has already executed the following, because `m.term > self.term`:

```
become_follower(m.term, INVALID_ID)  →  reset(term)  →  self.vote = INVALID_ID
```

**The guard reads an intermediate state inside the action**, 75 lines and three levels of calls away from the entry.

Both fixes bring it to 0%:

- **Symbolic execution** (`extractor/`): substitute along the call chain and `can_vote` simplifies to `TRUE` automatically
- **In-place annotation** (`collect_annotations.py`): the annotation is written at the site, so it naturally reads the state at that point,
  and by construction it splits the action into two pieces, `StepDown ∘ GrantVote`

This measurement has two implications. Copying a guard by hand, away from where it sits in the code, goes wrong
**systematically**. And the existing test suite is an effective acceptance set: a single 0.36-second run is enough to pinpoint a specific design flaw.

---

## Why "no Verus-verifiability required" is tenable

```
                       all of raft.rs    state+message slice
lines                   2,966             289  (9.5%)
iterator chains           154               1
closures                  103              17
unwrap/expect/panic       202               0
slog macros                87               1
```

Of the 154 iterator chains only 1 falls inside the slice, and of the 202 unwraps not a single one does. None of them touches protocol
state, so slicing by "reads/writes a marked field + sends/receives a message" excludes them as a matter of course.

The extractor marks everything outside the slice as `Opaque` and **drops the guard conjuncts that involve it** (an over-approximation, in the safe direction).
It therefore does not need to understand protobuf-generated types, the `Raft<T: Storage>` generics or closures; it only needs to skip them.

(If `raft_log` were marked as well, the slice would grow from 289 lines to about 2,870, pulling in the whole of
`raft_log.rs` (1,904 lines) + `log_unstable.rs` (556 lines).)

---

## Known issues

- **The anchors in `apply.py` are tied to raft-rs @ ad13f3d.** On another version they may fail to match; the script then reports an error rather than silently skipping.
- **The extractor follows only the `MsgRequestVote` branch**; the two thousand lines of `step_leader` / `step_follower` are untouched.
- **The extractor emits 38 actions, which is too many**: the guards are not simplified (`(m.term > term)` and
  `(term != m.term)` sit side by side, redundantly). Adding implication-based elimination should bring it down to single digits.
- **Dropping Opaque conjuncts is currently silent** (only a one-line count is printed). The ③a analysis (design document §4) is meant to fail
  loudly: each dropped conjunct should be listed individually so that together they form a TCB list; this is still to do.

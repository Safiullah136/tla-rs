# Findings in timely-dataflow from the verified port

Status as of 2026-10-07. Upstream reference: TimelyDataflow/timely-dataflow, commit `9efd0107`
(2026-09-22, `timely-v0.31.0-6-g9efd0107`; `third_party/timely.lock`). Upstream `master` is still this
commit. Ledger with the verification details: `port-audit.md` §4.13–§4.15. Witness and verifier
scripts: `scripts/bench/timely/d6witness/`.

## How a finding is made, and what "found by verification" means here

timely's progress-tracking core (`timely/src/progress/`) and, since D6, its capability and counting
layer (`timely/src/dataflow/{operators/capability.rs, channels/}`) are ported into Verus with no change
of logic, then verified: the progress core by a ghost-log refinement proof against a Verus
formalisation of the Isabelle model of Brun et al. (ITP 2021), the counting layer against the
invariants its own code relies on. A defect is **verifier-confirmed** when an obligation fails on the
code as written and passes once the defect's cause is excluded. A **witness** is a test on the
unmodified upstream code that shows the defect's consequence. The two are separate artifacts: the
verifier names the obligation, the witness shows it matters.

None of the findings below is a violation of timely's frontier-safety property. Every safety
obligation inside the port's gate is proven (`roadmap.md` §3.2 lists the gate rows G1–G18).

## Finding D6-1: records sent under an empty capability set through an exchange are never delivered

**Status:** found while writing the counter's contract, witnessed on upstream, confirmed by the
verifier (2026-10-07). Not reported upstream. Introduced by PR #813 (2026-08-18, "Messages stamped by
sets of capabilities"), which is not in any release.

**Background.** PR #813 replaced a message's single timestamp by a *stamp*, a multiset of timestamps;
a message is accounted in progress tracking once per stamp element. An output session may be opened
with a `CapabilitySet`, whose times become the stamp; an empty set gives an empty stamp, and the
message "makes no progress claims" (#813's description: such messages "are invisible to progress
tracking, and sit outside the frontier-ordered delivery guarantee, including best-effort delivery
near dataflow teardown").

**Site.** `pushers::Counter::push` (`timely/src/dataflow/channels/pushers/counter.rs:20-33`), the
wrapper between an operator's output and the `Tee` that feeds its consumers:

```rust
fn push(&mut self, message: &mut Option<Message<T, C>>) {
    if let Some(message) = message {
        let mut produced = self.produced.borrow_mut();
        for time in message.stamp.iter() {
            produced.update(time.clone(), message.data.record_count());
        }
    }

    // only propagate `None` if dirty (indicates flush)
    if message.is_some() || !self.produced.borrow_mut().is_empty() {
        self.pushee.push(message);
    }
}
```

A `None` is a flush. The gate forwards it only when `produced` is non-empty, on the premise that a
message pushed since the last flush left `produced` non-empty. Before #813 every message carried a
time, so the premise held. A message with an empty stamp updates nothing, so after an operator sends
only empty-stamp messages, the flush its session issues on drop is swallowed.

**Consequence.** A pipeline pusher delivers on push and needs no flush. `pushers::Exchange` does: it
partitions records into per-worker container builders and ships a builder's partial container only
on a flush, or when a message with a different stamp arrives. With the flush swallowed, the records
stay in the builders. If the operator sends nothing else on that output, they are never delivered:
not while the dataflow runs, and not when it completes (the buffers are dropped with it).

**Verifier.** The port's `Counter::push` is verified against the invariant the gate relies on
(`port-audit.md` §4.15): the `produced` cell carries a ghost flag *pending* (records forwarded since
the last forwarded flush) and the invariant "pending ⟹ some count in `produced` is positive", assumed
at every borrow and re-established at its end. On the code as written there is **one failing
obligation**, at the end of the data push's borrow:

```
error: precondition not satisfied
    --> src/ports/timely/dataflow/channels/pushers/counter.rs:72:13
  72 |             produced.release();
1979 |             requires count_inv(self.batch(), self.pending()),
     |                      --------------------------------------- failed precondition
```

A message with records and an empty stamp leaves the counts unchanged, possibly all zero, while
records await a flush. **Control:** with the premise that every message carries a time
(`stamp.len() > 0`, true of every message before #813) the same function verifies, 0 errors. The gate
half (a dropped flush has nothing pending) is proved in both runs. Reproduce:
`scripts/bench/timely/d6witness/verify_d6_1.sh` (raw output excerpt: `verify_d6_1.expected`).

**Witness.** `scripts/bench/timely/d6witness/empty_stamp_exchange.rs`, run by `d6witness.sh` against
the pinned upstream code with two workers. A source operator holds its initial capability (so the
dataflow stays open) and, once, sends `[1, 2, 3]` under `CapabilitySet::new()`; a sink reads through
`Exchange::new(|x| *x)`. The workers step 1,000 times, then the source drops its capability and the
dataflow runs to completion.

| Run | Records received while open | By completion |
|---|---|---|
| empty stamp, `Exchange` (the defect) | 0 of 3 | 0 of 3 |
| control: the held capability (singleton stamp), `Exchange` | 3 of 3 | 3 of 3 |
| control: empty stamp, `Pipeline` | 3 of 3 | 3 of 3 |
| causal check: empty stamp, `Exchange`, `Counter` forwarding every flush | 3 of 3 | 3 of 3 |

timely's own tests exercise empty stamps only through `Pipeline`
(`tests/stamps.rs::zero_capability_stamps`) and multi-element stamps through `Exchange`
(`multi_stamps_exchange`), not the combination.

**Under several workers and through a scope boundary** (2026-10-07, `scripts/bench/timely/fork/stamp_scenarios.rs`
S4 / S5, run by `stamps.sh` with 1, 2 and 4 workers): ten records sent once under an empty set while the
source holds its capability for 100 rounds. Through an `Exchange` (S4): 10 of 10 delivered with one
worker (a one-worker exchange does not buffer), 0 of 10 with two and with four. Entering a `region`
whose first operator exchanges (S5): the same, 10 / 0 / 0. `enter`'s `IngressNub` wraps its `Tee` in
the same `Counter`, so this is a second path to the defect, not a second defect. In the same runs,
multi-element stamps (`{(0,1), (1,0)}`) around a feedback loop with an exchange (S1), into and out of
a nested region with exchanges on both sides (S2), and out of an iterative scope where projection
makes the elements comparable (S3) deliver every record with no frontier violation (the sink checks,
for every message, that its input frontier has not passed every stamp element), on the original and
on the fork alike.

**Kind.** A delivery defect (records lost), not a frontier-safety violation: an empty-stamp message
makes no progress claim, so no frontier is wrong. It goes beyond what #813's description allows,
which confines the loss to teardown: in the witness the records are sent at the first step of a
dataflow that then runs for 1,000 steps.

**Suggested fix.** Gate the flush on "records forwarded since the last flush" rather than on
`produced`: a `bool` in `Counter`, set by a data push and cleared when a `None` is forwarded. This is
the ghost flag of the verified version made real; with it the invariant is not needed and the gate
is exact.

**In the port.** Excluded by gate row G18 ("a message carrying records carries a non-empty stamp"),
one tagged `assume` in `Counter::push` that `verify_d6_1.sh` removes.

**Order of events** (kept as a factual note): the premise was noticed while writing the counter's
contract (`port-audit.md` §4.14), the witness was run next, and the verifier's failing obligation
followed (§4.15), all on 2026-10-07.

## Code–model disagreements that are not defects

`port-audit.md` §4.6 records four places where the code and the model disagree (D2-1 `i64`
accumulation, D3-1 one-sided `is_empty`, G1 zero-summary cycles, G3 `results_in` overflow) and how far
each is argued or proved harmless; `historical-bugs.md` §3 records the re-injection experiments
T-E1–T-E3 (historical bugs, not new findings).

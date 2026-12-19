# Group Commit: Three Verus Proofs

**Source availability:** This README records historical results from a local research prototype.
Its Rust and Python sources and verification scripts are not yet included in this repository.
File references and commands below require those prototype sources.

This experiment uses the example from `Reflex/Figure/instrumentation.tex` and the paper's introduction:

```text
Spec A(e): persist e and send Ack(e.index)
Spec B(r): send Reply(r.len >= entries.len())

Implementation: flush(e1,e2,e3) → B(r) → ack(e1) → ack(e2) → ack(e3)
```

All three proofs call **the same executable implementation**, target **the same atomic spec**, and preserve
**the same observations**. The experiment does not change the paper or claim that ETH-style or direct
refinement cannot verify this implementation.

## Reading order

| File | What to look for |
| --- | --- |
| `common.rs` | Atomic actions `a` and `b`, valid action paths, and the shared `Core` implementation |
| `direct.rs` | A direct proof using `owed` and `alpha` to map each function to a sequence of spec actions |
| `eth.rs` | An explicit intermediate model, before/after checks for transition blocks, and a separate `model_refines` proof |
| `ghost_log.rs` | Faithful replay, local effect conditions, Ack commutation, segmentation, and a spec execution witness for every valid prefix |
| `examples.rs` | The same call sequence under all three methods, with the same final state and client receive history |

Short paper examples can be extracted from each version's `Server::flush/reply/ack` in the prototype
sources. The call sequences in the examples are demonstration clients, not action-aligned wrappers required
by the proofs. Each public operation has its own contract and can be called independently.

## A common observation model

The observations are the messages received by the client, in order. The network is modeled as a message
set that permits delayed, reordered, lost, and duplicate deliveries. Physical send times and the sender's
internal state are not client observations. `Core.sent` retains the physical send sequence; its set view
defines which messages can be delivered. `deliver(slot)` can deliver only a message already sent physically.

An acknowledgment may therefore enter the abstract network before its physical send, provided the
simulated delivery waits until the concrete receive occurs. All three methods preserve the full
`received` sequence, not just the final message set.

A stronger goal that preserves the exact physical send trace would distinguish `Reply_B; Ack` from
`Ack; Reply_B`. None of these three proofs should be read as establishing that stronger property.

## Direct refinement

The developer supplies auxiliary state and a mapping:

```text
owed            = unsent acknowledgments for persisted entries
alpha.entries   = concrete.entries
alpha.sent      = concrete.sent ∪ owed
alpha.received  = concrete.received
```

- `flush(es)` corresponds to a sequence of `A` actions. `batch_refines` proves the path valid by induction on an arbitrary batch length.
- `reply(r)` corresponds to `B`. Abstract and concrete entries agree, so they produce the same reply.
- `ack(i)` moves a message from `owed` into the physical send set, leaving `alpha` unchanged.
- `deliver` corresponds to the same abstract receive: every physically sent message is already in the abstract send set.

There is no event log in this proof. The pending-output mapping is small and direct; this example does
not support a claim that direct refinement is inherently cumbersome.

## An ETH-style proof in two layers

This is a proof structure encoded in Verus. **It does not run RustRef or fully port its library.**

The intermediate `Model { io, owed }` has four actions: `Flush / Reply / Ack / Deliver`. Each code block
saves the preceding model, executes the same `Core` operation, and checks `next(before, after, label)`.
`model.io` must equal the concrete I/O state, so ghost assignments cannot fabricate physical sends.
A separate `model_refines` proof connects the model to the original spec through
`beta(model).sent = model.io.sent ∪ model.owed`.

This demonstrates one viable ETH-style approach, not the only or shortest one. It omits the distributed
guard/LII library, the linear token API for opening resources, and the concurrency reduction checks.
Operations here run in a single thread with exclusive access. Successful Verus verification does not
show that the RustRef tool has accepted this code.

Method reference: [ETH 2025, §§2.3–2.6, 3.1, and 4.4](https://pm.inf.ethz.ch/publications/BilyPereiraMueller25.pdf).

## Ghost logs: recording, segmentation, and observations

The executable code maintains:

```text
wf(log) && replay(log) == concrete.state
```

The position of `Persist(v)` identifies that entry's segment; `Ack(index)` closes it. `Reply` and `Receive`
each form a complete segment. Replay can represent entries that have been updated before their
acknowledgments are sent. `wf` checks local effects without enumerating combinations of open-action
phases: an Ack must follow its persistence event, a segment cannot close twice, a recorded B reply must
agree with the entries at that point, and a receive must be backed by a physical send.

`ack_commutes` states the local commutation conditions. `swap_ack_in_context` lifts them to arbitrary
prefixes and suffixes, and `paper_swaps` verifies the six adjacent swaps in the figure:

```text
P1 P2 P3 B A1 A2 A3  →  P1 A1 P2 A2 P3 A3 B
```

`persist_ack_is_action` checks that a complete segment implements exactly one atomic `A`.

The separate `log_refines` theorem applies to every valid log prefix. It constructs a valid action
sequence while preserving the entries and the complete receive history. For an open segment, it supplies
the missing Ack **only in the abstract witness**; it does not invent sends in the faithful physical log.
Once all segments are closed, the witness's send set also equals the physical replay's send set. The
theorem handles receives and open segments together, so equality of final states after reordering is
not being substituted for a proof about prefix observations.

This normalizer is a reusable proof for this example's effect vocabulary, not an implemented automatic
serializer for arbitrary Rust programs and actions. It lets different batch sizes, function boundaries,
and valid interleavings use the same log theorem. The code maintains local effect conditions and faithful
recording; the commutation rules and action semantics still need proofs.

## Scope

- Batch length and `u64` payloads are arbitrary. Indices are determined by append position, starting at 1.
- The append positions enforce action `A`'s consecutive-index guard. The proof checks the `usize` length bound.
- `B(r)` retains the figure's test `r.len >= entries.len()`; it has not been replaced with a reply independent of state.
- `examples.rs` uses three entries and `r.len = 0`. It delivers `Reply(false)` before any Ack has been physically sent, then delivers `Ack(1), Ack(3), Ack(2)`. All three proofs establish the same client history.
- `Core` is a verified in-memory model. Its `Vec`s represent persistent entries, the sending network, and client observations. `flush` has exclusive access, and its return boundary denotes completed persistence. This does not verify real `fsync` or sockets, crash recovery, concurrent threads, or liveness. No trusted I/O bodies have been added to make those tasks appear complete.
- All code is verified with `--no-cheating`, without `assume`, `admit`, or `external_body`.

## Running the experiment

Use Verus `0.2026.10.04.fc7d32e` with Rust `1.98.1`:

```bash
VERUS_BIN=/path/to/verus ./verify.sh
VERUS_BIN=/path/to/verus python3 check_mutations.py
```

The development environment used for the recorded results can also invoke its installed verifier directly:

```bash
export RUSTUP_HOME=/tmp/verus-test/rustup
export RUSTUP_TOOLCHAIN=1.98.1-x86_64-unknown-linux-gnu
export LD_LIBRARY_PATH=/tmp/verus-test/rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/lib
export VERUS_Z3_PATH=/tmp/verus-test/verus/0.2026.10.04.fc7d32e/verus-x86-linux/z3
export VERUS_BIN=/tmp/verus-test/verus/0.2026.10.04.fc7d32e/verus-x86-linux/rust_verify
./verify.sh
python3 check_mutations.py
```

The negative tests use temporary copies to remove, respectively, the direct proof's `owed` mapping,
the ETH-style proof's Ack precondition, and the log proof's B-reply value constraint. Each test must
produce a genuine verification error; syntax or compilation failures do not count. The original files
are unchanged.

Recorded result, 2026-10-12: `47 verified, 0 errors`. The three mutations produced 2, 1, and 1 verification
errors respectively and were all rejected. These are static Verus results, not runs of a real disk or
network service.

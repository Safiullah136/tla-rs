# Whole and Split Writes Under One Spec: Direct and Log Proofs

**Source availability:** This README records historical results from a local research prototype.
Its Rust and Python sources and verification scripts are not yet included in this repository.
File references and commands below require those prototype sources.

This experiment extends the group-commit example with two implementations under the same spec and
observation model. `lib.rs` imports the preceding experiment's `common.rs` directly; it neither copies
nor changes the spec:

```text
A(e): entries := entries ++ [e]; sent := sent ∪ {Ack(new_index)}
B(r): sent := sent ∪ {Reply(r.len >= entries.len())}
```

Entry values remain `u64`. The new header belongs to the concrete storage representation, not to a new
spec variable or action. A slot's position is its entry index; its header records that the index/validity
information has been written.

## An execution to follow

Each slot contains `header: bool` and `payload: Option<u64>`. Both implementations use the same layout
and the same verified primitives:

```rust
// Impl 1: each call persists a complete entry.
persist(10);             // reserve + header + payload internally
persist(20);
B(0);
ack(1); ack(2);

// Impl 2: independent API calls interleave partial writes to different entries.
i = reserve(); j = reserve();
header(i);
payload(j, 20);
header(j);
payload(i, 10);
B(0);
ack(1); ack(2);
```

The second execution passes through these states:

| After | Entry 1 | Entry 2 | Length of the complete contiguous prefix |
| --- | --- | --- | --- |
| `header(i)` | Header only | Empty | 0 |
| `payload(j,20)` | Header only | Payload only | 0 |
| `header(j)` | Header only | Complete | 0 |
| `payload(i,10)` | Complete | Complete | 2 |

Entry 2 cannot become part of the spec sequence before entry 1: the original spec appends consecutive
indices. The final payload write can therefore correspond to several `A` actions at once. A local write
need not be either stuttering or a single abstract step.

`examples.rs` verifies all four combinations of whole/split implementation and direct/log proof. Each
delivers B's `Reply(false)` before any physical Ack, then delivers `Ack(2), Ack(1)`. The two log versions
also call exactly the same `finish_delivery` and `finish_log`. These functions are demonstration drivers;
each primitive's proof is independent of a caller wrapping every phase.

## What changes in the direct proof

See `direct.rs`.

Whole writes maintain `all_complete(slots)`, allowing every slot to be decoded:

```text
alpha_whole.entries  = decode(slots)
alpha_whole.sent     = physical.sent ∪ acks(0, slots.len())
alpha_whole.received = physical.received
```

The split implementation cannot maintain that invariant. Its mapping uses the complete contiguous
prefix, `ready(slots)`:

```text
alpha_split.entries  = ready(slots)
alpha_split.sent     = physical.sent ∪ acks(0, ready_len(slots))
alpha_split.received = physical.received
```

`split_write_refines` proves that a valid field write preserves the existing complete prefix and explains
any newly completed suffix as zero or more `A` actions. This prefix mapping and simulation argument are
the additional work needed when moving from the whole-write implementation to split writes. The earlier
role of `owed` is expressed as a derived Ack set; the experiment does not artificially introduce another
ghost variable that must be maintained.

`examples::whole_map_fails_on_partial_write` is a **verified counterexample theorem**. Reusing the old
mapping for a slot with a header but no payload, then filling the payload with 10, changes an existing
abstract entry from its default value 0 to 10. Spec actions can only append, so no valid action sequence
can make that change. This establishes more than a failure to convince the verifier.

## What the log proofs share

Both implementations use the same `Logged` interface in `logged.rs`, maintaining only:

```text
wf(log) && replay(log) == disk.raw()
```

Replay includes the actual partial slots rather than interpreting them prematurely as complete spec
states. The payload helper's recording proof, for example, is:

```rust
let ghost before = self.log@;
self.disk.payload(i, v);
proof {
    log_rules::append(before, Effect::Payload(i, v));
    self.log@ = before.push(Effect::Payload(i, v));
}
```

The whole-write helper uses `record_whole` to combine `Reserve / Header / Payload`. That contract checks
concrete before/after states and local effects; it contains no implementation-specific abstraction map.

The shared `log_rules.rs` supplies four pieces:

1. **Local effect checks.** Completed fields cannot be overwritten. An Ack must refer to an entry in the complete prefix, B's reply must agree with the current complete storage, and a receive must come from a physical send.
2. **Segment construction.** When a write extends the complete prefix, reduce the extension to `Persist` events. `lift_one` is proved once per effect kind, not once per implementation, function, or combination of entry phases.
3. **Prefix induction.** `normalize_correct` proves the reduction correct for every valid log, rather than just the fixed execution above.
4. **Reuse of the original spec proof.** Import the previous experiment's unchanged `ghost_log.rs` and call `log_refines` to obtain a valid spec execution and preservation of client observations at every prefix.

The new work is a shared **adapter proof from header/payload effects to Persist**. Both implementations
use it. The experiment does not claim that an event vocabulary containing only `Persist` can handle split
storage without additional semantics.

## What the experiment establishes

The original whole-state mapping cannot be reused unchanged for split writes. The direct proof adds a
contiguous-prefix mapping and its simulation argument. The two log implementations instead share the
recording interface, effect semantics, reduction theorem, and final spec theorem. Implementation code
establishes local effect contracts; a shared layer organizes partial states into actions.

There is an important fairness check: `mappings_agree_on_complete` proves that the new `alpha_split`
agrees with `alpha_whole` on complete states. Once designed, the more general direct mapping can also
serve both implementations. This experiment supports reusable proof infrastructure; it does not show
that direct refinement cannot be unified or that every control-flow permutation requires a new mapping.

Structural lemmas such as `ready_properties / ready_grows` are shared by both approaches. Reusable facts
are not reserved for the log proof. Algorithm semantics, data representation, and effect correctness
still need to be established.

## Scope and verification

- The original observation model is unchanged: preserve the client receive sequence, with delayed, reordered, and duplicate network delivery. Exact synchronization between physical and abstract sends is not required.
- `B` runs only when all currently allocated slots are complete. It may run before any Ack, but cannot expose an unfinished reservation as a complete entry. Both proofs check this condition.
- The generic theorems cover arbitrary lengths, payloads, and interleavings satisfying the local conditions. Two entries are used only for the small demonstration.
- Storage and network are verified in-memory models. There is no proof of real `fsync`, FFI, crash recovery, or concurrent atomicity.
- Verification uses `--no-cheating`. Project code contains no `assume`, `admit`, or `external_body`.
- The recorded result is **84 verified, 0 errors**, including the imported shared spec and log lemmas from the preceding experiment.

Use Verus `0.2026.10.04.fc7d32e` with Rust `1.98.1`:

```bash
VERUS_BIN=/path/to/verus ./verify.sh
VERUS_BIN=/path/to/verus python3 check_mutations.py
```

For the environment variables used on the development machine, see the
[preceding experiment's README](../group-commit-comparison/README.md#running-the-experiment).

Negative tests run in temporary copies. They reuse the old mapping, omit a payload-write record, or let B
expose an incomplete slot. Each test must fail an assertion, precondition, or postcondition; compilation
failures and resource limits do not count. On 2026-10-12, the three tests produced 3, 1, and 1 verification
errors respectively and were all rejected.

## Presenting this in the paper

A useful order is: one spec, two short implementations, two direct mappings, and one set of log interfaces
and rules. Extract executable code from `whole_direct / split_direct / whole_log / split_log`; on the proof
side, show `alpha_whole / alpha_split` and the interfaces of `Logged::payload` and `lift_one`. The partial-state
table explains why the old mapping must change, while the actual shared-theorem calls demonstrate reuse.

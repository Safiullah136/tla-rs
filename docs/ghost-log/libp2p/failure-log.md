# K3 failure log (libp2p-kad)

> The record that roadmap §6 asks for: every obligation that fails during K3 is entered here as it fails, before
> any fix or witness, and then classified. K6 rewrites `findings.md` §4 from it. Started 2026-10-06.

## Format

One entry per failed obligation:

| # | Date, commit | File, function | Clause (spec action, guard or update) | Verus output (excerpt) | Classification | Follow-up |
|---|---|---|---|---|---|---|

Classification is one of:

- **spec too strict**: the code's behaviour is acceptable; the spec is widened, with the reason, in a general
  action (never a code-shaped one);
- **code violates the spec**: a boundary row is added (roadmap §5) so the proof can proceed, and a finding is
  opened or matched (KAD-01 to KAD-10 expected, `coupling.md` §4);
- **proof incomplete**: neither; the proof was missing a step. Kept for the record, so that the log shows every
  failure, not only the interesting ones.

The raw Verus output of each entry is kept under `evidence/`.

## Entries

| # | Date, step | File, function | Clause | Verus output | Classification | Follow-up |
|---|---|---|---|---|---|---|
| 1 | 2026-10-06, K3-2 | `behaviour.rs`, `put_record` (the store half) | `PublishLocal`'s guard `live(expires, now)` | `precondition not satisfied` at `lemma_local_seg` (the segment's `node_step`); split by conjunct, the state update holds and `assert(live(dl, gnow))` fails ([evidence/k3-2-f1-raw.txt](evidence/k3-2-f1-raw.txt)) | **spec too strict.** The code stores whatever record the application hands it, an expired one included. A local write of an expired record is harmless: `Expire` removes it, and `ServeGet` and `StartQuery` keep their liveness guards, so it is neither served nor published by the spec | `PublishLocal` loses the guard (`node.rs`); the spec's 82 items re-verified. Whether the code *publishes* an expired record (it does, with a 1-second wire TTL) is checked against `StartQuery(Put)` in K3-6 |
| 2 | 2026-10-06, K3-2 | `behaviour.rs`, `start_providing` | `StartProviding`: success reports `ProvideOk` only with the key in `provided` and the node's own entry in `providers` | `precondition not satisfied` at `lemma_local_seg`; split by the store contract's two outcomes, after completing the proof of the first: the outcome "stored" closes, the outcome "ignored" (`Ok` returned, the own record not kept) does not ([evidence/k3-2-f2-raw.txt](evidence/k3-2-f2-raw.txt)) | **code violates the spec: KAD-07.** `start_providing` reports success whenever `add_provider` returns `Ok`, and the `RecordStore` contract (its doc comment) lets a store ignore a provider record; `MemoryStore` does so when the key's provider list is full | boundary row KG12: in the gate, a store keeps the owner's own provider record on success (a clause of the trait's contract that `MemoryStore` violates); with it `start_providing` verifies, both paths |
| 3 | 2026-10-06, K3-3 | `behaviour.rs`, `record_received` (the store-error path) | `RecvPut`: every inbound PUT is echoed | `precondition not satisfied` at `lemma_full_seg`; the path sends `HandlerIn::Reset`, not the echo ([evidence/k3-3-f3-f4-raw.txt](evidence/k3-3-f3-f4-raw.txt)) | **spec too strict.** Refusing a record by resetting its stream is the declared widening "a node may reject any inbound record" (roadmap §3.2), which the spec had stated only for refusals that still echo | `RecvPut` lets a record that is not stored go without an echo; the spec re-verified |
| 4 | 2026-10-06, K3-3 | `behaviour.rs`, `record_received` (the store path) | `RecvPut`: the stored deadline is no later than the received one (`no_later(expires, decode(w, now).expires)`) | split by conjunct: the state update and `live(..)` hold; `no_later(..)` holds with a local record TTL and fails with `record_ttl = None` ([evidence/k3-3-f3-f4-raw.txt](evidence/k3-3-f3-f4-raw.txt)) | **code violates the spec: KAD-06.** With no local TTL, `expires.or(None).min(None)` is `None`: a received finite deadline is stored as "never expires", contrary to the comment above the line | boundary row KG13: the gate excludes `record_ttl = None` (`with_config` requires a local TTL); with it `record_received` verifies on all five paths |
| 5 | 2026-10-06, K3-3 | `behaviour.rs`, `provider_received` | `RecvAddProvider`: an accepted entry has a finite deadline | split by the configured provider TTL: a positive TTL closes; `provider_record_ttl = None` stores an entry that never expires ([evidence/k3-3-f5-f6-raw.txt](evidence/k3-3-f5-f6-raw.txt)) | **spec too strict.** How long a node keeps a provider entry is its retention policy, and the configuration documents `None` as "never expire"; ADD_PROVIDER carries no lifetime of its own, so no received bound is erased (unlike KAD-06) | `RecvAddProvider` takes any deadline, `None` included (with #6) |
| 6 | 2026-10-06, K3-3 | `behaviour.rs`, `provider_received` | `RecvAddProvider`: an accepted entry's deadline is in the future | same run: a zero provider TTL stores an entry already expired | **spec too strict.** An expired entry is harmless: `ExpireProvider` removes it and `ServeGetProviders` never sends it | as #5; the spec re-verified (85 items) |

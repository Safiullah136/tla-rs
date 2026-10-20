# TiKV transaction layer: the gate and the relies (T-slice)

> What the certificates assume, row by row, and where each assumption is stated in the code (`roadmap.md` §2:
> the gate is the set of executions the theorem covers; a rely is a hypothesis about what the environment
> produces, written as a `requires` or a trusted contract, never as an axiom over every value). Rows are added
> with the certificate that needs them. The spec-side obligations the composition must discharge (not relies)
> are `coupling.md` §5.

| # | Row | Stated as | Discharge / justification |
|---|---|---|---|
| G1 | Classic optimistic requests: `for_update_ts = 0`, `use_async_commit = false`, `try_one_pc = false`; API V1; `extra_op = Noop`; no shared locks | the request fields the slice's commands read; the excluded branches are `external_body` at the signature level (`trusted.txt`) | the gate (`roadmap.md` §2) |
| G2 | A `Commit` request's keys are encoded and pairwise distinct, and the batch's byte counter has room for them: `commit_gate(keys, view)` (`commands/commit.rs`) | `WriteCommand::gate`, the `requires` of `process_write` | encoded: `Key::from_raw` at the request conversion; distinct: the client's request shape (TiDB sends each key once); the counter bound `commit_keys_cost(keys) <= usize::MAX`: a resource bound, the batch lives in memory |
| RL1 | The peer's in-memory pessimistic-lock table holds nothing for the modeled keyspace | `MvccReader::load_in_memory_pessimistic_lock` ensures `Ok(None)` (`external_body`) | `roadmap.md` §2: no pessimistic producer under the gate; `boundary-study.md` §1 |
| RL2 | The applied MVCC state is well formed and carries none of the excluded features: `view_ok(v)` (`surface/views.rs`): every lock record decodes, is not shared / pessimistic / async-commit / 1PC, has no `for_update_ts`, `rollback_ts`, last-change hint or generation, and its short value is at most 255 bytes; every write record decodes, has no GC fence, last-change hint or overlapped rollback, its start timestamp is at most its position, and its position is a valid timestamp | the `requires` of every reader and action (`view_ok(snapshot.mvcc_view())`) | an invariant of the gated system: the slice's own batches preserve it (`lemma_commit_cert` ensures `view_ok(commit_view(..))`; the prewrite's lemma follows), and no excluded command writes (G1). Stated as a rely until the store contract (§4 of `coupling.md`) carries it as an invariant of `H` |
| RL3 | `SnapshotReader::new_with_ctx` is given the request's `start_ts` and the command's `MvccTxn` the same (`old(txn).start_ts == old(reader).start_ts`) | the `requires` of `actions::commit::commit` | `Commit::process_write` builds both from `lock_ts` |
| C1 | The codec contract (`roadmap.md` §0): `Key`'s encoding is order-preserving and injective, `append_ts` / `decode_ts` / `truncate_ts` invert each other, the engine's order is a strict total order; `Lock` / `Write` parse∘to_bytes = id | `surface/codec.rs`: `uninterp` + `admit` (`axiom_*`); the codec functions `external_body` with their contracts | trusted; the legacy encodings inside the trusted `parse` (`roadmap.md` §7 risk 4) |
| C2 | The cursor contract: a seek lands on the least key at or above the target of the column family (restricted to the builder's range), or reports none / another user key under prefix seek; `next` the least key strictly above | `storage/kv/cursor.rs`: `seek_result`, `next_result`; the cursor's methods `external_body` | trusted (the engine) |
| H1 | `sched_pool::tls_can_enable` is a host parameter | `storage/txn/sched_pool.rs` (T9-subset) | host |

The rows that will join with the prewrite and the read: the `Snapshot` contract (a certified prefix, `roadmap.md`
§3.3 / §3.6 (c)), the concurrency manager's lock table empty (RL1's twin for async commit), the clock.

# The TiKV transaction-layer line: Percolator 2PC and its concurrency control, refined through a ghost log

> Opened 2026-10-20 on branch `tikv-txn` (one working branch for the line; the earlier `work/tikv-2pc`
> stays as the source of the spec and the boundary study and is not developed further). Target: TiKV
> `v8.5.8`, `a1fdd6a59bb9c8a282c15677e1894501a52425cf`, the pin of `work/tikv-2pc`
> (`third_party/tikv.lock`, `scripts/fetch_tikv.sh`, to be brought over in T0).

This is the fifth case and the first whose verified region will contain shared mutable state: TiKV's
transaction layer is a per-key-latched scheduler running a synchronous decision core on worker threads.
The line is written against the proof framework as it stands after the concurrency extension
(`../theory/contract-framework.md` §§1–5, §9, §12; the overview `../theory/framework-overview-zh.md`),
and it reuses the shape the four refactored cases converged on in A16/A17 (`../raftrs/roadmap.md` §3):
a `surface/` directory, a trusted manifest, the gate and the views as schemas, and a generated index
that is the reviewer's entry point.

## 0. Claims, and the shape of the artifacts

**What TiKV's transaction layer is.** Percolator over Raft: the decision core (`src/storage/txn/actions`,
`txn/commands`, `mvcc`) is a set of synchronous functions that take a snapshot and produce a write batch;
the scheduler (`txn/scheduler.rs`, async) runs them on a worker pool behind per-key latches
(`txn/latch.rs`) and hands the batch to raftstore, which applies it and calls back; the concurrency
manager (`components/concurrency_manager`) holds an atomic `max_ts` and an in-memory lock table that the
async-commit and 1PC paths publish to and that reads consult. The commit protocol and the concurrency
control are one protocol: a Percolator lock is at once the 2PC prepare record and the CC mutex, so the
spec states both atomicity (a transaction's primary is decided once, every participant follows) and
snapshot isolation (a read sees the latest commit at or below its snapshot; concurrent writers of a key
cannot both commit).

**The claim, in three stages** (the staged gate of §2):

```
T1  the decision core, classic optimistic requests, verbatim port:
      [port of actions/commands/mvcc] refines the Percolator spec of work/tikv-2pc; each command, run on a
      snapshot of the gated configuration, produces a write batch that is one or more spec actions from the
      snapshot's state (its certificate); point reads satisfy read_correspondence
T2  the latch layer, under the framework's concurrency contracts:
      latch acquisition is the access window of §12 (per-key ownership tokens + a history prefix);
      the apply callback is the commit point (a Mark, the certificate of T1 appended there); a read's
      snapshot is a certified prefix; the scheduler's async skeleton is the host, under a written contract
T3  the gate widened to async commit and 1PC:
      the spec gains the async-commit actions; the concurrency manager (max_ts, lock table) enters the
      verified region as the shared state through which threads make protocol decisions
bridge: port fidelity (diff-1 ledger + differential testing against the pinned original)
```

**Decisions already taken** (2026-10-20, the user's):

| Decision | Choice | Why |
|---|---|---|
| Port or rewrite | **Verbatim port** under the port discipline (`../raftrs/port-audit.md` §1: no logic change, only Verus-rejected syntax, every change in the T ledger) | `work/tikv-2pc`'s core is a rewrite (about 3 % verbatim); its fidelity rests on differential tests alone, which the other four cases do not accept |
| The codec | **Trusted, with a stated contract**: `Key` encoding, `Lock::to_bytes/parse`, `Write::to_bytes/parse` are `external_body`; the contract is (i) the encoded `(key, ts)` order is the byte order (ts descending), (ii) `parse(to_bytes(x)) == Some(x)` and `to_bytes` is injective | protocol-independent, byte-level; the same choice kad made for protobuf; both properties are load-bearing (version seek, lock inspection) and are listed in `trusted.txt` |
| The spec | **Reused from `work/tikv-2pc`** (`src/protocol/TiKV/{model,safety}.rs`, 798 lines, verified) for T1–T2; extended in T3 | it already states both halves (atomicity and the SI visibility rule) for the classic gate; PingCAP's `DistributedTransaction.tla` has no async commit, so T3's spec is ours alone |
| Order | T1 → T2 → T3 | T1 is single-threaded and establishes the port; T2 is the line's reason to exist (the first shared-state instance of §12 on a real system); T3 is where TiKV's bugs live |

**What is not claimed.** Liveness (the latch spin, deadlock freedom), the async scheduler's own code, the
Raft replication and RocksDB durability under it (raftstore is the host; `../raftrs/roadmap.md` §4.1 is the
separate TiKV integration), the byte codec, TiDB's transaction-level isolation (TiKV's interface is an
MVCC key-value store; the spec's SI is the MVCC-level rule, `../theory/contract-framework.md` §1.4's
observation), serializability.

## 1. What exists, and what is reused

| From `work/tikv-2pc` (Shuai Mu, 2026-10-05 → 2026-10-07; reviewed in `review-2026-10-07.md` there) | Reused? |
|---|---|
| `src/protocol/TiKV/{model,safety}.rs`: the Percolator spec (14 actions: Begin, Snapshot, Prewrite, IssueCommit, CommitPrimary, AbortPrimary, Cancel, ResolveCommit, ResolveAbort, PushMin, ObserveStatus, AuthorizeBypass, ReadKey, ReadThrough) with `theorem_safety`, `write_conflict_free`, `read_correspondence`, `repeatable_snapshot`, `theorem_no_reversal`, `lower_bound_excludes` | **yes**, moved as is in T0; extended in T3 |
| `docs/ghost-log/tikv-2pc/boundary-study.md`: the reachable boundary (two lock tables, `update_max_ts`'s real promise, SI's bypass/access lists, command preparation vs durable commit, region/persistence, client gates) | **yes**, as the source of the gate and rely rows (§4); copied into this directory as `boundary-study.md` with its date kept |
| `docs/ghost-log/tikv-2pc/model-plan.md` §7–8: the fidelity ledger of the rewrite, the GC/reply adversarial proofs | as a checklist of which decisions a port must preserve; not as code |
| `src/ports/tikv/*` (11.5k lines, the decoded rewrite) | **no** |
| `third_party/tikv.lock`, `scripts/fetch_tikv.sh` | yes |
| The GC finding (pingcap/tidb#69833, a client-side GC contract gap) | recorded in `findings.md` when the line has findings of its own |

Everything else is new: the port under `src/ports/tikv/` (replacing the rewrite's path), the coupling, the
surface, the latch instance, the scheduler contract.

## 2. The staged gate

Requests carry the protocol variant (`use_async_commit`, `try_one_pc`, `for_update_ts`); one TiKV serves
every variant at once, through the same scheduler, latches and concurrency manager. The gate is the set of
executions the theorem covers; it widens by stage.

| Stage | Inside the gate | Outside, as a rely | Shared state inside the verified region |
|---|---|---|---|
| T1–T2 | classic optimistic requests: `for_update_ts = 0`, `use_async_commit = false`, `try_one_pc = false`; finite-timestamp SI point reads on the leader | the concurrency manager's lock table and the peer's in-memory pessimistic-lock table are **empty** for the modeled keyspace (no async/1PC/pessimistic producer, old locks drained; a configuration bit does not establish this: `boundary-study.md` §1); `max_ts` is bumped (`fetch_max`) and never read for a decision | T1: none (one command on one thread); T2: the latches, `txn_status_cache` (a cache of stable facts), the two empty tables |
| T3 | plus `use_async_commit = true` (and `try_one_pc` if the spec extension covers it) | pessimistic requests (orthogonal; a later stage if ever) | plus the concurrency manager: `max_ts` read for `min_commit_ts`, the lock table published to by prewrite and consulted by reads |

The rely of T1–T2 is of the kind A17 taught us to state explicitly (`../libp2p/roadmap.md` §12.1): a
hypothesis about what the environment produces, written as a `requires` of the entry points, never as an
axiom over every value. T3 turns it into a theorem.

## 3. The proof structure (the framework instantiated)

Following `../theory/contract-framework.md`; the names are the library's (`src/protocol/ghost_log_*`).

**3.1 The log and its replay.** One ghost log per TiKV store (the object whose latches and apply order
are shared), of the library's `Entry<TikvP>`: `Set` on the spec's fields (`locks`, `commits`, `installed`,
`rollback`, `tickets`, `lower`, `reads`, ...), `Close(label)` per spec action, `Mark` for the host
events (a snapshot taken, a batch applied, a reply sent). `replay(s0, H)` is the spec's `State`.
Client steps (`Begin`, `IssueCommit`, `Cancel`, `Snapshot`) are environment actions in the composition's
sense (`ComposeProtocolEnv`, as Timely's `RecvCap`/`Deliver`): the request's arrival is the environment
mark that enables them.

**3.2 Couple.** `Couple(c, H)`: the store's durable MVCC state (CF_LOCK, CF_WRITE, CF_DEFAULT, read
through the `Snapshot` trait) is a representation of `replay(s0, H)|durable`: a persisted lock on `k` is
`locks[k]`, a write record `(k, commit_ts) → start_ts` is `installed`, a rollback record is `rollback`.
The tentative write buffer of a running command (`MvccTxn`'s `Vec<Modify>`) is the open segment's
`Set`s, not yet in `H`'s durable projection (`boundary-study.md` §4: "separate tentative and durable
projections"). In T2 `Couple` is split by ownership (§3 of the framework): a command that holds the
latches of key set `K` is responsible for `view(c[K]) = replay(s0, H).{locks, installed, rollback}|K`.

**3.3 Segments and Close.** One command = one or more spec actions, closed in the same call (the
framework's rule 1, batch expansion, as Mako's `fae_groups`): a prewrite of `n` keys is `n` `Prewrite`
actions (or a refusal with no action); `commit` is `CommitPrimary` / `ResolveCommit`; `rollback` and
`cleanup` are `AbortPrimary` / `ResolveAbort` / `Cancel`; `check_txn_status` is `ObserveStatus`
(+ `PushMin`, + `AbortPrimary` on TTL expiry); `resolve_lock` is a sequence of `ResolveCommit` /
`ResolveAbort`; a point read is `ReadKey` / `ReadThrough`. `action_holds(label, s, s', sent)` is the
spec's `step`. Nothing is reordered: no `Exchange` is expected inside the classic gate.

**3.4 The certificate of a command (T1's theorem shape).** The decision core never sees the log: it sees a
snapshot and returns a `WriteResult`. Its contract is a certificate, as `../raftrs/roadmap.md` §3 A14
line "TiKV 2PC: the log is not stored yet; each command yields a certificate that the top theorem chains"
anticipated:

```
process_write(snapshot, cmd) -> (res)
  requires  snapshot.view() == replay(s0, H_snap).durable        // the snapshot is a certified prefix
            gate(cmd), rely(H_snap)                                 // §2
  ensures   res.write_data == Δ.durable_writes                    // what the batch writes is what Δ sets
            segments(Δ) each action_holds from replay(s0, H_snap ++ earlier segments)
            reply_ok(res.pr, Δ)                                    // the reply reads the last segment (bindings)
```

`Δ` is a ghost sequence of closed segments. In T1 the host (a trusted hook at the apply callback)
appends `Δ` to `H` under this contract: the log is reconstructed at apply, as `work/tikv-2pc` did. In T2
the append is proved: the latches held from before the snapshot until after the apply are the ownership
tokens of `K`, so `replay(s0, H_apply)|K == replay(s0, H_snap)|K` (no other command touched `K`), and
`Δ`'s actions hold from `H_apply`'s state as they held from `H_snap`'s (the frame lemma of §12, keys
outside `K` untouched by `Δ`'s guards: the spec's actions on a key read only that key, the transaction's
primary, and the transaction's own records).

**3.5 The window of T2** (framework §9.1, §12). For a write command:

```
acquire(latches of K)  ->  ownership tokens of K  +  Prefix(H_acq)         [window opens]
snapshot               ->  Mark(Snapshot), H_snap ⪰ H_acq, snapshot.view() == replay(H_snap)|durable
process_write          ->  the certificate Δ (3.4)                          [pure, single-threaded]
async_write → apply    ->  Mark(Applied), H_apply = H_commit ++ Δ            [the commit point: one atomic
                            ghost step at the apply callback, the tokens of K updated]
release(latches of K)  ->  tokens returned; Prefix(H_apply) kept by the command [window closes]
```

Other commands' windows on disjoint keys overlap this one and append between `H_acq` and `H_apply`; the
contract is `operation(H_acq, H_receipt, Δ, any_event)` of §11–12. Reads take no latch: a read is a
window of one atomic step at the snapshot, `ReadKey` closed from `replay(s0, H_snap)` with
`read_correspondence` as the segment proof. The `txn_status_cache` is read as a stable fact (a committed
status never reverts, `theorem_no_reversal`). The two empty lock tables are the rely of §2.

**3.6 The host contract (the scheduler's async skeleton, raftstore, the client).** Written, not proved, in
`host-contract.md` (as Mako's): (a) the latches of every key of a command are acquired before its
snapshot and released after its apply callback (or after a definite pre-submission discard; an
undetermined outcome releases nothing: `boundary-study.md` §4.7); (b) `Engine::async_write` applies the
batch atomically, once, under the region epoch it was prepared for, and calls back `Finished(OnApplied)`
exactly once; (c) a `Snapshot` reads a consistent state at or after every batch applied before it was
taken; (d) the client rules of `boundary-study.md` §6 (fresh finite timestamps, fixed primary and
mutations per start timestamp, all participants prepared before a commit timestamp is issued, commit
timestamp preserved across retries); (e) the GC contract (safe point below every live start timestamp,
pingcap/tidb#69833). The `Snapshot` and `Engine` traits are host traits in the index's sense (as
raft-rs's `Storage`, kad's `RecordStore`): their method declarations are roots, their contracts assumed.

## 4. The audit surface: where a human starts

Built from the first commit in the shape of the refactored cases, so that nothing has to be moved later
(`../raftrs/roadmap.md` §3 A16 and the A17 revisions; `../libp2p/roadmap.md` §12; `../mako/roadmap.md` §7).

| Artifact | Path | Holds | Checked by |
|---|---|---|---|
| Views | `src/ports/tikv/surface/views.rs`, `view_schema.json` → `views_gen.rs`, [views.md](views.md) | the MVCC state as the spec's `State` (CF_LOCK → `locks`, CF_WRITE → `installed`/`rollback`/`commits`), a `Lock`/`Write` record as the spec's, a request as the spec's action parameters | `views_gen.py --check` in the lint job |
| Scope | `surface/scope.rs`, `gate_schema.json` → `scope_gen.rs`, [gate.md](gate.md) | the gate (the request flags), the rely rows (the two empty tables, `max_ts` not read), the client premises, each with the `boundary-study.md` row that explains it | `gate_gen.py --check` |
| Coupling | `surface/couple.rs` | `inv` in the framework's shape: `Couple ∧ log_inv ∧ bindings ∧ wf`; the ownership split of T2 (`couple_k`) | the index |
| Bindings | `surface/bindings.rs` | the certificate shape of 3.4 (`write_data == Δ.writes`, `reply_ok`), `read_correspondence` as the read binding; in T2 the window contract (`operation`, the apply mark) | the index |
| Trusted | `surface/trusted.txt` | every `external_body` / `external_type` / `assume_spec` / `uninterp` / `admit` / `assume` of the port with its reason: the codec (two contracts), the `Snapshot`/`Engine` shims, the clock, the apply hook of T1 | `trusted_manifest_lint.py` in the lint job |
| Index | [audit-surface.md](audit-surface.md) | every definition the theorem's statement depends on, by category; the entry points with their `requires`/`ensures` names; the host traits' method declarations | `audit_surface.py --check` in the rolling job (set-based, tables included) |
| Host contract | [host-contract.md](host-contract.md) | §3.6, row by row, with who owns each | by hand |
| Ledger | [port-audit.md](port-audit.md) | the diff-1 ledger (T1–Tn transformations, each with its reason), the file disposition (ported / shim / excluded), the differential tests | `port_diff2_lint.py` once the port has a baseline |

**Entry points** (the index's roots besides the theorem and `inv`): the `WriteCommand::process_write` of
the seven gated commands and `ReadCommand::process_read` of the point read, `PointGetter::get`; in T2
`Latches::acquire` / `release` and the apply hook. **Host traits**: `Snapshot` (`get`, `get_cf`, `iter`,
`seek`), `Engine::async_write`'s callback. **The instance**: `src/protocol/TiKV/ghost_log.rs`, `impl
LogProtocol for TikvP` (`action_holds` = the spec's `step`), indexed under `instance` as the other
four are.

The reviewer reads, in order: `gate.md` (which executions), `views.md` (what the data means),
`host-contract.md` (what is assumed of the scheduler, raftstore and the client), `trusted.txt`, then the
index for anything else named in an entry point's contract. The proofs are the machine's.

## 5. The steps

| Step | Content | Acceptance | Estimate |
|---|---|---|---|
| **T0** | Bring over the spec, the pin, `fetch_tikv.sh`, the boundary study; `src/protocol/TiKV/ghost_log.rs` (the `LogProtocol` instance over the spec; `action_holds` = `step`); the `surface/` skeleton with empty schemas and manifest; this roadmap in the README map | spec re-verifies on `main`'s Verus; the gate runs with the new case in the lint and rolling jobs (index `--check` on an empty surface) | 1–2 days |
| **T1a** | Port `txn_types` (types, `check_ts_conflict`, the codec as shims), `mvcc/txn.rs` (the write buffer), `mvcc/reader/{reader,point_getter}.rs`; the `Snapshot` host trait | compiles in-crate; `pre-port probe` and T ledger as `../libp2p/port-audit.md` §2 | 1 week |
| **T1b** | Port `actions/{prewrite,commit,cleanup,check_txn_status,common}.rs` and `commands/{prewrite,commit,rollback,cleanup,check_txn_status,resolve_lock,resolve_lock_lite}.rs`, the gate predicate on the request, the excluded branches left in place behind it | compiles; differential test harness against the pinned original on recorded command histories (the eight of `work/tikv-2pc` to start) | 1–2 weeks |
| **T1c** | The certificates (3.4): views, `couple.rs`, `bindings.rs`; `process_write` of each command verified; `PointGetter::get` with `read_correspondence`; the apply hook as a trusted item with the append contract; the index, the tables, the manifest | rolling green at rlimit 10; `audit-surface.md` with the honest own figure; `gate.md` rows each traced to a boundary-study row | 3–4 weeks |
| **T2a** | Framework side first, on `experiments/ghost-log/contract-example`: a multi-key commit at one atomic point while several row locks are held; a commit point separate from the unlock (a Mark written by a callback); an unlocked read bound to a certified prefix | 3 new instances verified with negatives; `../theory/contract-framework.md` §12 extended | 1–2 weeks |
| **T2b** | Port `latch.rs` verbatim and the scheduler's latch-related synchronous parts (`acquire_lock_on_wakeup`, `release_latches`, the task slot); the window contract of 3.5; the apply hook's append proved from the tokens; `txn_status_cache` as stable facts; `host-contract.md` | rolling green; the T1 trusted apply hook leaves the manifest; the own figure updated | 3–4 weeks |
| **T3a** | The spec extension: async commit's `Prewrite` with secondaries and a participant-computed `min_commit_ts`, `max_ts` as state, commit at the maximum of the minima, reads through the lock table; safety re-proved (no TLA+ to lean on: TiKV's design notes and the code are the sources) | `theorem_safety` on the extended model; the classic actions unchanged | 3–4 weeks |
| **T3b** | Port the async branches of `prewrite.rs` (the helper at `929–978` of the pin), `check_secondary_locks`, the read path's `read_key_check`; the concurrency manager: `max_ts` as the atomic window of framework §9.2, the lock table's `KeyHandle` (nine `unsafe` sites) as trusted shims with per-key ownership contracts | rolling green; the rely "lock table empty" leaves `gate.md`; the mixed-history regression #16620 reclassified (inside or outside the widened gate, with reasons) | 4–6 weeks |

The estimates assume the port discipline holds (no redesign of TiKV's types) and the pinned Verus of
`main`. T1c and T2b are the risks (§7).

## 6. Fidelity

As the other ports: the diff-1 ledger (`port-audit.md`), `port_diff2_lint.py` against the baseline once
it exists, and differential testing of the port against the pinned original on recorded command
histories, extended in T2 with interleaved multi-threaded histories (the scheduler's recorded latch
order as the oracle). The rewrite's eight histories and its native-RocksDB conformance harness
(`model-plan.md` §7 of `work/tikv-2pc`) are the starting corpus.

## 7. Risks

1. **The codec contract is wrong in a corner.** Lock-format evolution (fields absent in locks written by
   older versions) sits inside the trusted `parse`. Mitigation: state `parse`'s result for the legacy
   encodings explicitly in the contract; a differential test on recorded CF_LOCK bytes.
2. **The frame lemma of 3.4 fails for some action.** An action whose guard reads a key outside the
   command's latched set breaks the ownership argument. Known: `check_txn_status` reads the primary's
   lock, which is in the command's key set; `resolve_lock` scans a range (it latches the keys it
   touches per batch). To be checked action by action in T1c before T2 relies on it.
3. **Verus and the port's shape.** `MvccTxn` and the readers are generic over `Snapshot`; iterators
   (`Cursor`) and `Cow` values may need shims (kad's `std_specs` is the precedent). Budget in T1a.
4. **rlimit.** The commands' bodies are long match trees; module-mode verification at rlimit 10 is the
   gate (`../raftrs/roadmap.md` §3, the A16 lesson). Split proofs by command, not by raising the limit.
5. **The async skeleton's contract is larger than it looks.** Undetermined outcomes, early responses on
   empty writes, pipelined wakeups: `boundary-study.md` §4 lists them; each becomes a host-contract
   row. If a row cannot be stated without reading scheduler internals, it is a sign the window of 3.5 is
   drawn in the wrong place.

## 8. Non-goals

Pessimistic transactions and the lock manager (`server/lock_manager`), flashback and import paths, the
coprocessor and range scans (the scanner), raw KV, follower and stale reads, GC's range enumeration,
TiDB's transaction-level isolation, deadlock freedom and fairness of the latches, the Raft and RocksDB
layers (`../raftrs/roadmap.md` §4.1), mixed-version lock formats.

# The TiKV line: classic two-phase commit, refined through a ghost log

> Started 2026-10-05 on branch `work/tikv-2pc`. The independent model and decoded
> classic command port now exist. The combined refinement proof passes: **373 verified,
> 0 errors**; native RocksDB conformance also passes. [model-plan.md](model-plan.md) §§7–8 record the
> implementation, adversarial reply/GC proofs, fidelity evidence and explicit limits. [boundary-study.md](boundary-study.md)
> retains the shared-state and storage obligations; it is not an unconditional sign-off.

## 0. Claims and the shape of the artifacts

**What the case study is for.** raft-rs answers "does the method work on a real consensus library".
TiKV 2PC answers "does it work on the transaction layer of the database that raft-rs itself is
embedded in" — the evaluation joins the raft-rs experiment inside TiKV (criterion 11, the TiKV
story). The target claim, in the two-part shape the other lines use:

```
Ⓣc:     [the port of TiKV's classic 2PC txn actions] refines the Verus 2PC spec; the commands of
        the gated configuration, applied under the scheduler/latch/persistence contracts, satisfy
        the spec's safety (a transaction's primary is decided once; snapshot isolation)
bridge: port fidelity (diff-1 ledger + differential testing against the pinned original)
```

**The spec is ours, in Verus (route A).** PingCAP's
[`DistributedTransaction.tla`](https://github.com/pingcap/tla-plus/tree/master/DistributedTransaction)
(891 lines, TLC, ten invariants, optimistic and pessimistic 2PC and `CheckTxnStatus`) is a
**source**: we read it for the protocol's actions and invariants, and as supporting evidence, but the
model is an independent Verus spec with a verified parameterised safety proof — the same
structure as `src/protocol/Raft/` against `raft.tla`, and `src/protocol/Timely/` against the
authors' Isabelle/TLAPS models. A bounded TLC run of the TLA+ never substitutes for that proof
(`case-studies/selection.md` §1 criterion 3).

**The code link is a ghost log.** The port carries TiKV's txn actions (`src/storage/txn/actions`,
~2.0K code lines of synchronous functions over a snapshot reader and the `MvccTxn` write buffer)
with a diff-1 ledger, and the coupling attaches the ghost log and the contracts exactly as
`src/ports/raftrs/` does (`alpha.rs` view, `coupling.rs`, composition bridge; the A5 discipline for
aborts). The verified unit is one command run against the write buffer and snapshot — a
single-threaded state machine (criterion 1) — with the thread pool, latches and persistence as
mechanisms under written contracts.

## 1. The gate: what must be switched off, and the caveat

The whole execution must use classic optimistic requests and compatible initial state:
no async commit/1PC, pessimistic/shared/in-memory locks, or pipelined DML in the modeled
keyspace. Finite-timestamp SI reads remain part of the target. Configuration bits alone do
not establish this gate or drain old locks.

**T0 result:** the literal no-shared-state condition is not met. Write commands indirectly
consult the peer pessimistic-lock table, and SI readers explicitly consult the CM table.
Proceed with the independent model, but hold the implementation sign-off until the
noninterference/epoch, client, snapshot, per-region atomic apply and recovery contracts
in `boundary-study.md` are discharged or explicitly owned. Do not hide protocol decisions
inside trusted wrappers. Coverage is not TiKV's main path as deployed.

## 2. Progress

| Phase | Content | Status |
|---|---|---|
| T0 | Reachable boundary and mechanism/client contracts | source audit complete; client/PD, scheduler/epoch, storage/codec and retained-history obligations have named owners |
| T1a | Independent Verus core: primary/secondary separation, timestamp issuance, status authorization, point snapshots, invariant/history proofs | extended for the decoded implementation and verified with the entire refinement |
| T1b | Model hardening: participant minima, neutral locks, read-through, cancellation, retry echoes, collapse, delayed replies and GC | verified delayed pushed-floor receipt lifetime and key-mode GC point-read preservation; full retirement/mutation lifecycle and range enumeration remain external |
| T2 | Decoded TiKV port with fidelity ledger | implemented; baseline 29 actions / 442 lines and adversarial 47 actions / 19505 lines match native RocksDB; eight command histories pass |
| T3 | Ghost instrumentation, physical representation, source-derived guard proofs | verified in the unfiltered combined root: 373 verified, 0 errors, default resource limit |
| T4 | Client/region/storage composition and original/port fidelity | linked certificates include GC stutters and post-GC point Gets; external client/host/recovery premises remain explicit; no native crash proof |
| T5 | Negative controls and in-scope historical replay | four executable source-guard mutations rejected after their unchanged baselines verified; BTree reference rejected; no mixed-history #16620 replay claim |

## 3. Sources and pins

| Source | Version | Where |
|---|---|---|
| tikv/tikv | `v8.5.8`, `a1fdd6a59bb9c8a282c15677e1894501a52425cf` | `third_party/tikv.lock`, `scripts/fetch_tikv.sh` |
| PingCAP `DistributedTransaction.tla` | source revision `8ae629ddf9f5ad8efc763bff93e3e43ce0a3585d` | source only; known modeling gaps recorded in the boundary study |
| Bug story | 65 `type/bug` + `sig/transaction` issues, ~23 safety-typed by title; #16620 (atomicity, 2024, critical) | `case-studies/selection.md` §3.1, §4.3 |

## 4. Trusted base and claim boundary

`model-plan.md` §7 maps each primitive and external obligation to its owner. The formal target
is the decoded port under explicit contracts, not unmodified native TiKV plus TiDB/PD/RaftKv.
Both shared lock tables require whole-keyspace producer exclusion and valid snapshots/epochs.
Client all-prepared/fresh-timestamp rules, initial minima, cancellation, authentic status and
fenced retries are not server-side checks. Key-mode GC preserves point-read epochs, but it
does not preserve every physical rollback fence. The native old-Prewrite-after-GC counterexample
is a retirement boundary, not a confirmed production bug; see `model-plan.md` §8. CF codecs,
atomic application, client/transport retirement and replicated recovery remain separate obligations.

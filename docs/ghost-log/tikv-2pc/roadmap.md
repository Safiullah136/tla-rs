# The TiKV line: classic two-phase commit, refined through a ghost log

> Started 2026-10-05 on branch `work/tikv-2pc`. The independent model core and its
> parameterized safety proof now exist; no TiKV implementation port/refinement is claimed.
> [model-plan.md](model-plan.md) gives the derivation, invariant list, mapping and acceptance
> gates. [boundary-study.md](boundary-study.md) replaces the earlier premature boundary sign-off.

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
model under verification is a new Verus spec with a parameterised safety proof we write — the same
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
| T0 | Reachable boundary and mechanism/client contracts | source audit complete; unconditional go withdrawn; implementation boundary obligations remain |
| T1a | Independent Verus core: primary/secondary separation, timestamp issuance, status authorization, point snapshots, invariant/history proofs | verified; exact scope and evidence in `model-plan.md` §7 |
| T1b | Full classic-surface model hardening: per-key minima, read-through/scans, response histories, collapse/GC | planned; not covered by T1a's proof |
| T2 | Semantics-preserving TiKV port with diff-1 ledger | not started; boundary sign-off required |
| T3 | Ghost instrumentation, alpha/replay, per-path guard proofs | not started |
| T4 | Client/region/storage composition and original/port fidelity | not started |
| T5 | Negative controls and in-scope historical replay | seven model negative controls exercised; no upstream regression replay claimed |

## 3. Sources and pins

| Source | Version | Where |
|---|---|---|
| tikv/tikv | `v8.5.8`, `a1fdd6a59bb9c8a282c15677e1894501a52425cf` | `third_party/tikv.lock`, `scripts/fetch_tikv.sh` |
| PingCAP `DistributedTransaction.tla` | source revision `8ae629ddf9f5ad8efc763bff93e3e43ce0a3585d` | source only; known modeling gaps recorded in the boundary study |
| Bug story | 65 `type/bug` + `sig/transaction` issues, ~23 safety-typed by title; #16620 (atomicity, 2024, critical) | `case-studies/selection.md` §3.1, §4.3 |

## 4. Trusted base (expected)

The candidate mechanism contracts are enumerated in `boundary-study.md`, including both
shared lock tables, immutable region snapshots, atomic multi-CF publication and replicated
recovery. Client preparation/primary-first/status-certificate rules and TSO/retirement policy
have separate owners. None is discharged by the model-only theorem.

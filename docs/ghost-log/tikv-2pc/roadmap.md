# The TiKV line: classic two-phase commit, refined through a ghost log

> Started 2026-10-05 on branch `work/tikv-2pc`, forked from the line tip that carries the
> case-study docs (`case-studies/selection.md` §3, §4.3). Standing constraints: the paper targets
> OSDI; phase 1 is time-boxed and decides go/no-go; nothing below has been ported, specified or
> proved yet.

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

TiKV's default configuration has three dependencies on memory shared outside the latches:
the `ConcurrencyManager`'s `max_ts` (`AtomicU64`) and lock table; pipelined pessimistic locks; and
in-memory pessimistic locks (both enabled by default, `src/server/lock_manager/config.rs`). The gate
switches off pipelined and in-memory pessimistic locks, async commit and 1PC. Recorded in every
claim: this shrinks coverage and representativeness, so a result here is **not** verification of
TiKV's main transaction path as deployed.

**Stop condition (phase 1, the boundary study).** Stop if the reachable path in the gated
configuration needs the `ConcurrencyManager` or other shared state — i.e. if a protocol decision
cannot be shown to lie inside the latched, single-command boundary. The first question to settle is
whether `prewrite` → `commit` → `check_txn_status` / `rollback` touch `max_ts` or the lock table
even with everything disabled, and whether any such touch is a mechanism under a contract (a
monotone scalar read, e.g.) rather than a decision.

## 2. Progress

| Phase | Content | Status |
|---|---|---|
| T0 | The boundary study: the code boundary and the trusted boundary, every mechanism's contract (scheduler, latch, persistence), and the state inventory of the gated reachable paths with the go/no-go on the `ConcurrencyManager` | started 2026-10-05 (worktree `ghost-log-refinement-tikv-2pc`) |
| T1 | The spec and its safety proof in Verus: the 2PC actions (prewrite, commit, rollback, `CheckTxnStatus`) as an atomic spec, the invariants (primary decided once, snapshot isolation), a parameterised safety proof | not started |
| T2 | The port: `src/storage/txn/actions` + the command layer into `verus!` with the diff-1 ledger, the ghost log and the coupling contracts | not started |
| T3 | Composition: commands under the scheduler/latch/persistence contracts; the boundary rows | not started |
| T4 | Fidelity and evaluation: the gated original as a baseline, a historical regression replayed (#16620's shape, in the gated configuration), and the join with the raft-rs experiment inside TiKV | not started |

## 3. Sources and pins

| Source | Version | Where |
|---|---|---|
| tikv/tikv | to pin at T0 (no pin recorded in `selection.md`) | `third_party/tikv.lock`, `scripts/fetch_tikv.sh` |
| PingCAP `DistributedTransaction.tla` | 891 lines; optimistic and pessimistic 2PC, `CheckTxnStatus`; predates async commit, 1PC, shared locks, pipelined DML | source only (route A) |
| Bug story | 65 `type/bug` + `sig/transaction` issues, ~23 safety-typed by title; #16620 (atomicity, 2024, critical) | `case-studies/selection.md` §3.1, §4.3 |

## 4. Trusted base (expected)

Written at T0/T2 as the ledger's "trusted" column, in the shape of the other lines: the scheduler
and thread pool, the latch manager, the snapshot reader's storage reads, and persistence — each with
its contract, and each checked for protocol decisions hiding inside (the §2 rule of
`case-studies/selection.md`: mechanisms move or store bytes; decisions stay in the verified code).

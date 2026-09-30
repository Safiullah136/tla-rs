# tsoracle — timestamp / sequence oracle with leases and epoch fencing

- **Repo**: https://github.com/prisma-risk/tsoracle, pinned `8fe518e680e82a1114e3e5441ceced83ab824753`
  (2026-09-24). Clone: `repos/other-prisma-risk_tsoracle`. Already surveyed as a young-slot candidate in
  `docs/ghost-log/case-studies/survey/young-slot-candidates.md` §5 (2026-09-09); this is a refresh with the
  lease layer in view.
- **What**: TiKV-PD-style TSO. A leader allocates timestamp windows whose ceiling is persisted through a
  pluggable `ConsensusDriver` (file, openraft, OmniPaxos) before any timestamp in the window is issued;
  gapless sequences; client leases that let a holder stamp timestamps up to a durable bound, with holder
  epochs that supersede older incarnations.
- **Family**: leases with fencing (epochs) on top of a log service.

## Numbers
- 54★, 1 fork, created 2026-05, last push 2026-09-25 (`gh api repos/prisma-risk/tsoracle`).
- crates.io: `tsoracle-core` 43,879 total / 34,572 recent (v2.3.0); `tsoracle-client` 40,994 / 32,450;
  `tsoracle` 1,025 / 244. Reverse deps of `tsoracle-core`: 9, **all the project's own crates** — the
  downloads look automated; no outside user identified.

## Core and shape (`out/other/tools/shape.sh`)
| scope | code | async fn | .await | tokio:: | unsafe | atomics | Mutex/RwLock | Arc< | unwrap | panic-like |
|---|---|---|---|---|---|---|---|---|---|---|
| `crates/tsoracle-core/src` (allocator, lease table, seq, epoch) | 867 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 9 |
| `crates/tsoracle-server/src` (flows, serving core) | 2,737 | 58 | 82 | 55 | 0 | 14 | 25 | 46 | 1 | 3 |

(The earlier survey's 2,144 for the core counted test modules.) The core is a pure prepare/commit state
machine ("Prepare methods are read-only decisions; commit methods apply state the caller has already
persisted", `lease.rs` doc). The server runs each lease flow under `extension_lock`
(`serving_core.rs:356–362`, held for the whole `acquire_lease`/`renew_lease`, `lease_flow.rs:52–184`), with
a fence-side `RwLock` barrier. Shared state across tasks is real, but serialized by that lock.
Testing: fuzzing, failpoints, a nightly stress harness, a `tsoracle-yieldpoint` crate; `Cargo.toml`s pull in
DST-style tooling in 2 places (`grep -rl turmoil|madsim|shuttle|loom|antithesis|stateright`).

## Safety
Strictly increasing timestamps across failover; dense, never-reused sequence blocks; a lease bound is never
above the durable high-water; a superseded lease cannot be renewed. Spec source: TiKV PD's TSO design
(Percolator TSO), the project's docs. No formal model.

## Bug-hunting pass (short)
| check | evidence | verdict |
|---|---|---|
| TOCTOU between lease decision and persist | `prepare_acquire` runs after `extension_slot()` takes `extension_lock` and the slot is held until the end of `acquire_lease` (slot taken at lease_flow.rs:67, function ends at 118) | OK |
| persist before issue | `persist_extension_bound` persists the high-water, then commits (lease_flow.rs:230–250); comment on crash between the two burns a range | OK |
| lease id uniqueness | `lease_id` = acquire-time durable bound; every grant persists a new bound first | OK (not proved) |
No leads in the time spent (~20 min). Bug likelihood **2/5**: very disciplined for its age.

## Scores
C1 pass (core) / partial (server) · C2 pass · C3 weak (young but no identified user) · C4 pass (0.9K + 2.7K)
· bug likelihood 2/5. Effort: 1–2 months. Risk: nothing to find, and no users to point to.

# kube-leader-election — lease-based leader election on the Kubernetes API

- **Repo**: https://github.com/hendrikmaus/kube-leader-election, pinned
  `96fc7bde2957bd7a8683d1380404dfcae4b3d3f6` (2026-06-16). Clone: `repos/other-hendrikmaus_kube-leader-election`.
- **What**: `LeaseLock::try_acquire_or_renew()` — each candidate periodically GETs a
  `coordination.k8s.io/v1 Lease`, renews it if it is the holder, takes it over if it has expired, and reports
  `Acquired`/`NotAcquired`. The API server is the linearizable store; candidates are the distributed nodes.
- **Protocol family**: leader election outside Raft, leases.

## Numbers

| | |
|---|---|
| stars / created / last push | 56 / 2021-07-21 / 2026-06-16 |
| crates.io | 4,513,071 total / 2,192,709 recent, v0.44.0 |
| reverse deps | 1 (`quilkin`, the Embark/Google game-server UDP proxy) |
| issues | 11 in total, none about correctness (`gh issue list -R hendrikmaus/kube-leader-election --state all`) |

Not young (2021) and not large; it is 0.x, lightly maintained (kube version bumps), with no model checking.

## Core and shape

`src/lease.rs` 330 lines + `src/lib.rs` 57. `shape.sh src`: **257 code lines**, `async fn` 6, `.await` 13,
`tokio::` 2, `unsafe` 0, atomics 0, `Mutex` 0, `unwrap()` 0. Tests: `tests/` 191 code lines (need a real
cluster via `cmd_lib`). The decision functions (`are_we_leading` lease.rs:147, `has_lease_expired` 164) are
synchronous; the protocol step is `GET` → decide → `PATCH` inside one `async fn` (101–144). A port would
split it into two handler segments with the API call as host I/O.

## Safety property and spec source

At most one candidate is told `Acquired` for any lease interval (given the clock-skew assumption built into
lease durations). Source: Kubernetes Lease semantics and client-go's `leaderelection` package, which updates
the Lease with its `resourceVersion` (optimistic concurrency). Model: a versioned record + candidates with
local clocks.

## Bug-hunting pass

| # | check | evidence | verdict |
|---|---|---|---|
| K1 | Takeover is a conditional write | `acquire_lease` (lease.rs:212–247) sends a JSON **merge** patch (`Patch::Merge`, 237) whose body carries no `metadata.resourceVersion`, so the API server applies it unconditionally. Two candidates that both GET the expired lease both PATCH successfully and both return `Acquired`; the second write wins in storage, and the loser learns it lost only at its next `try_acquire_or_renew` | **bug, confirmed by a test** against an in-process fake API server |
| K2 | Renewal cannot extend someone else's term | `renew_lease` (250–270) patches only `renewTime`/`leaseDurationSeconds`, again without `resourceVersion`, after a GET that said "we are the holder". If another candidate took over between the GET and the PATCH, the renew succeeds, leaves `holderIdentity` = the other candidate, and `try_acquire_or_renew` still returns `Acquired(lease)` whose holder is not us | suspicious from reading (same mechanism as K1, not run) |
| K3 | `step_down` releases only our own lease | `step_down` (273–319) GETs, checks the holder, then merge-patches `holderIdentity: ""` without a precondition — can erase a successor's fresh acquisition in the GET→PATCH window | suspicious from reading |
| K4 | Expiry uses a local clock against the writer's `renewTime` | `has_lease_expired` (164–186) compares local `now` with the holder's `renewTime` + duration — standard lease assumption (bounded skew), same as client-go | OK (assumption to state) |

### Reproduction (K1)

`out/other/repro/kube_leader_election_ghostlog_split_brain.rs` (+ `kube_leader_election_Cargo.toml.patch`
adding `tower`, `http`, `http-body-util`, `bytes` dev-deps). A `tower::service_fn` fake API server holds one
Lease, answers both GETs before any PATCH (a barrier forces the interleaving), and applies merge patches
without a precondition, as the API server does when the patch has no `resourceVersion`. The candidates use
the public `LeaseLock` API:

```
cargo test --test ghostlog_split_brain -- --nocapture
a: acquired=true holder=Some("a")
b: acquired=true holder=Some("b")
patch sent: {..."metadata":{"name":"l"},"spec":{..."holderIdentity":"b",..."leaseTransitions":1,...}}
patch sent: {..."metadata":{"name":"l"},"spec":{..."holderIdentity":"a",..."leaseTransitions":1,...}}
test two_candidates_both_acquire_an_expired_lease ... ok
```

Both candidates are told `Acquired`; `leaseTransitions` is also lost (both write 1). Not run against a real
API server; the claim that a merge patch without `resourceVersion` has no precondition is Kubernetes'
documented behaviour, not re-verified here.

## Scores

| criterion | score | note |
|---|---|---|
| 1 shape | pass (tiny) | GET/PATCH in one `async fn`, decisions sync |
| 2 distributed, crisp safety | pass | single leader per lease term |
| 3 young | fail | 2021; 4.5M downloads |
| 4 size | too small | 257 code lines — a vignette, not a case study |
| bug likelihood | **5/5** | confirmed split brain |

Effort: days. Useful as a short example ("the proof obligation for the PATCH segment is a CAS that the code
does not perform") or as a bug report; not as a main case study.

# Hiqlite — distributed lock (`dlock` feature) on a Raft log

- **Repo**: https://github.com/sebadob/hiqlite, pinned `e0a6a8e9bdde7afb97156eef13a6e93574324feb`
  (2026-09-25). Clone: `repos/other-sebadob_hiqlite`.
- **What**: embeddable Raft-replicated SQLite + cache (openraft underneath). The `dlock` feature is the
  authors' own distributed lock service built as a replicated state machine on the cache Raft group: lock
  requests are log entries, the ticket is the entry's log index, holders keep the lease alive with `LockAlive`
  entries, waiters queue FIFO.
- **Protocol family**: distributed locks / leases with (potential) fencing tokens; replicated state machine on a
  log service. Consensus itself is openraft and out of scope.

## Numbers

| | |
|---|---|
| stars / created / last push | 504 / 2024-07-18 / 2026-09-25 (`gh api repos/sebadob/hiqlite`) |
| activity | 23 commits since 2026-07-01; 13 contributors |
| crates.io `hiqlite` | 40,813 total / 7,183 recent, v0.15.0; 1 reverse dependency (`hiqlite-macros`) |
| users | Rauthy (1,349★, same author) depends on hiqlite 0.15 with features `cache, cast_ints, counters, dashboard, listen_notify, macros` — **not `dlock`** (`gh api repos/sebadob/rauthy/contents/Cargo.toml`, line 79). Users of `dlock` specifically: not determined |

## Core and shape

Core = `hiqlite/src/store/state_machine/memory/dlock_handler.rs` (handler, 816 lines at the pin; test module
from line 417) + `hiqlite/src/client/dlock.rs` (client, 311 lines). Glue: the memory state machine
(`store/state_machine/memory/`, 1,632 code lines) turns applied entries into handler requests.

| scope | code | `async fn` | `.await` | `tokio::` | `unsafe` | atomics | `Mutex` | `unwrap()` | `expect(` |
|---|---|---|---|---|---|---|---|---|---|
| handler + client | 536 | 5 | 15 | 11 | 0 | 8 (client `AtomicBool is_locked`) | 0 | 15 | 1 |
| handler only | 292 | 1 | 0 | 5 | 0 | 0 | 0 | 15 | 0 |

In-file handler tests: 274 code lines. No spec files, no DST dependency.

Shape: the handler is one tokio task (`handler`, dlock_handler.rs:91) that `select!`s between a flume channel
and a 1 s sweep ticker and calls the **synchronous** `handle_request(req, &mut locks, &mut waiters)`
(119–139) or `sweep_expired` (201–213). All state (`HashMap<String, LockQueue>`, waiters) is local to that
task. Clock reads are inline (`Utc::now()` at 159, 202, 227, 265, 360, 386) and would become inputs. Replies
go through `oneshot` senders (host mechanism). This is a clean criterion-1 core.

## Safety property and spec source

Mutual exclusion under a lease assumption: at any real time at most one client has been told `Locked` for a
key and has not yet been told (or could not yet know) that its lease is over; tickets are granted in
increasing order, so the ticket could serve as a fencing token. No written spec; the source would be the
standard lease-lock model (Chubby / Gray–Cheriton leases, Kleppmann's fencing argument) plus the handler's
doc comments. The model is tiny.

Note: an external "specification pass" over hiqlite already exists (issue #369 by bartekus, 2026-09-21: 47
findings, then 48 more; most fixed in #368). It covers the WAL/openraft contracts, snapshots, config and
network panics; `grep -i 'dlock|lock_await|sweep|Utc::now'` over its text finds nothing about the lock
protocol. PR #352 (2026-08-11) fixed several dlock races (handler panics on late release, permanently
blocked keys, orphaned tickets) and states: "Lock lease semantics are unchanged (leader wall clock, 10 s
lease); the deterministic-timestamp alternative requires a breaking raft entry format change and is
intentionally left as a documented design decision."

## Bug-hunting pass (classic errors for leases/locks)

| # | check | evidence | verdict |
|---|---|---|---|
| H1 | A waiter is granted only by the authority that tracks the holder's lease | `Client::lock_await` (client/dlock.rs:210–222): when the client is embedded in a node (`self.inner.state` is `Some`), it sends `LockRequest::Await` to **that node's local handler**, leader or not. Every node runs `sweep_expired` on its own wall clock (dlock_handler.rs:201–213) and `promote` (158–190) wakes the waiter with `Locked`. A follower that stops applying entries (partition, apply lag > lease − heartbeat) stops seeing the holder's `LockAlive` extensions, expires the holder locally and tells its local waiter `Locked`, while the leader keeps renewing the holder | **bug, confirmed by a handler-level test** (not by a cluster run) |
| H2 | Replicated state changes only through the log | `promote`/`sweep_expired` mutate `current_ticket`/`exp`/queue on each node outside the Raft log, on each node's clock; `handle_lock`/`handle_acquire` decide "grant directly" vs "queue" from local `exp` (`handle_lock` 214, grant test at 230; `handle_acquire` 254, grant test at 272). Two nodes can therefore disagree on who holds a key; after failover the new leader's holder can differ from the one the old leader was renewing. The author's comment (92–99) calls the divergence benign because "the new leader evaluates leases with its own clock", but the divergence is in *who* holds, not only in `exp` | suspicious from reading (mechanism exercised by the H1 test) |
| H3 | Handler cannot be killed by a departed requester | `handle_await` answers with `p.ack.send(..).unwrap()` (dlock_handler.rs at the pin: 391, 395, 406, 412). If the requester dropped its receiver before the handler processed the request (remote `LockAwait` whose WebSocket task was dropped, network/api.rs:992–1008), the handler task panics; every later lock operation then hits `expect("locks handler to always be running")` in the state machine apply path (state_machine.rs:408, 541 and the `tx_dlock.send(..).unwrap()` sites at 842–896) | suspicious from reading, low probability (window = queueing delay of the handler) |
| H4 | Fencing token available to the application | `Lock` exposes only `is_locked()` (client/dlock.rs:55); the ticket `id` is private | design limitation (no fencing possible), not a bug |
| H5 | Duplicate / late release cannot release someone else's lock | `handle_release` (302) checks `current_ticket == Some(p.id)` (311) | OK (fixed in #352) |

### Reproduction (H1)

`out/other/repro/hiqlite_dlock_follower_await.patch` appends an in-crate test module to
`dlock_handler.rs` (the handler is crate-internal, so this is not a public-API driver). Two handlers stand for
leader L and follower F; both apply the same entries (Lock 1 → `Locked(1)`, Lock 2 → `Queued(2)`); the
waiter for ticket 2 registers on F (as `lock_await` does for an embedded client); F then receives no entries
while L keeps applying `Alive(1)` every `LOCK_ALIVE_INTERVAL`:

```
cargo test --lib --no-default-features --features dlock ghostlog_repro -- --nocapture
B told by follower: Some((3.010783705s, Locked(2))); A's lease renewed by leader throughout
test ...ghostlog_repro::follower_local_await_grants_while_leader_holder_is_alive ... ok
```

(debug build: lease 2 s, heartbeat 0.5 s.) What is *not* shown by a run: that a real embedded client on a
real partitioned follower reaches this path; that rests on reading `lock_await` (client/dlock.rs:215) and
`lock` (161–198). After being told `Locked`, B's own heartbeats fail and it marks itself unlocked only after
`LOCK_VALID_SECONDS − LOCK_ALIVE_INTERVAL` (7 s in release, client/dlock.rs:112–125), so the double-holder
window is several seconds.

## Scores

| criterion | score | note |
|---|---|---|
| 1 shape | pass | single-task synchronous handler, clock as input |
| 2 distributed, crisp safety | pass | mutual exclusion under lease/clock assumptions |
| 3 young, some users | weak pass | 2024, 0.x, active; hiqlite has users (Rauthy) but `dlock` users not identified |
| 4 size | pass | 536 code lines core, 1.6K with state-machine glue |
| bug likelihood | **4/5** | recent race fixes (#352), new divergence bug reproduced at handler level |

Spec: write a lease-lock model with replicated log, per-node clocks and local waiters. Effort: small (weeks)
for the core; the interesting result is that refinement **cannot close** without changing the design (clock
readings and promotions must enter the log, or awaits must go to the leader), which the author has declined
for compatibility. Biggest risk: impact — too small and too narrowly used to carry a case study alone.

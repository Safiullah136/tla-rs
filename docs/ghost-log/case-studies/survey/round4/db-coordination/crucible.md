# oxidecomputer/crucible: Upstairs/Downstairs replicated block storage

Surveyed 2026-09-29. Clone: `<scratchpad>/cat2/repos/crucible` (`git clone --depth 1`), HEAD 310808d
(2026-09-29 13:34 -0400). Test modules stripped with `<scratchpad>/cat2/tools/notest_db.py`
(brace-matched `#[cfg(test)]` items, plus `test.rs` / `dummy_downstairs_tests.rs` dropped); line counts
are `cloc` code lines of the stripped copies under `<scratchpad>/cat2/nt/crucible`.

## Identity
- https://github.com/oxidecomputer/crucible: 262 stars, pushed 2026-09-29, not archived, MPL-2.0
  (`gh api repos/oxidecomputer/crucible --jq '.stargazers_count,.pushed_at,.archived'`).
- Activity: 18 commits since 2026-06-29 (`gh api 'repos/oxidecomputer/crucible/commits?since=2026-06-29T00:00:00Z' --paginate`);
  top human contributors leftwo 393, mkeeter 276, jmpesp 159 commits.
- Not on crates.io. Production: every VM disk on an Oxide rack (propolis links the Upstairs; the
  Downstairs runs on each sled's storage). Issue #1980 cites `oxidecomputer/customer-support#1775`.
- Design documents (public, "published" state): RFD 60 (design outline, 6.4K words) and RFD 177
  (implementation overview, 6.1K words: extent metadata = generation number, flush number, dirty bit;
  activation with generation; reconciliation source selection). RFD 444 records the refactor of the
  Upstairs from "eight async tasks sharing data behind sync/async locks" to a "synchronous state
  machine core, async at the edges"; its appendix names property tests / kani as the intended way to
  check such cores.

## Protocol
One Upstairs (the only writer) drives three Downstairs replicas of a region.
- Activation: the Upstairs presents `(upstairs_id, session_id, gen)`; a Downstairs keeps at most one
  active Upstairs and replaces a lower-generation connection with a higher one
  (`downstairs/src/lib.rs:2450-2480`); the Upstairs checks the echoed generation
  (`upstairs/src/client.rs:1402`, `NegotiationError::GenerationNumberTooLow`).
- IO: jobs with explicit dependencies; ack rules in `Downstairs::ack_check`
  (`upstairs/src/downstairs.rs:498-570`): read after 1 `Done`, write after 2 (writes are "fast-acked"
  when submitted), flush after 2 (3 when deactivating or snapshotting), barrier / live-repair jobs after 3.
- Reconciliation at activation: collect `(gen, flush, dirty)` per extent from the three replicas, pick
  the source by max gen, then max flush, then dirty (`mend.rs`, RFD 177 "Reconciliation"), copy.
- Live repair while active: extent-by-extent close / repair / reopen jobs interleaved with guest IO
  (`Downstairs::check_and_continue_live_repair`, `downstairs.rs:1197`; `start_live_repair`, `:1484`).
- Per-client state machine with an explicit legal-transition table that panics on violation
  (`DownstairsClient::checked_state_transition`, `client.rs:887`).

## Core code (non-test code lines)
| file | code | role |
|---|---|---|
| `upstairs/src/downstairs.rs` | 2,677 | job table, ack/retire, reconciliation and live-repair orchestration over 3 clients |
| `upstairs/src/upstairs.rs` | 1,534 | `Upstairs::apply(action)` dispatcher (l. 544), guest requests, activation, flush timer |
| `upstairs/src/client.rs` up to `struct ClientIoTask` (`DownstairsClient`; first 2,150 lines of the stripped file) | 1,469 | per-replica state machine, negotiation, IO completion |
| `upstairs/src/client.rs` rest (`ClientIoTask`) | ≈400 | host: TCP/TLS IO task per replica |
| `upstairs/src/active_jobs.rs` | 356 | active job map + dependency tracking |
| `upstairs/src/deferred.rs` | 203 | FIFO of work offloaded to rayon (encryption / hashing), results re-enter as actions |
| `upstairs/src/mend.rs` | 127 | reconciliation source/destination choice |
| **Upstairs sync core** | **≈6,370** | the rows above minus `ClientIoTask` |
| `downstairs/src/lib.rs` | 2,776 | Downstairs runner, connections, negotiation, work queue |
| `downstairs/src/region.rs` / `extent.rs` / `repair.rs` | 826 / 523 / 205 | extent IO (trusted), repair server |
| `protocol/src/lib.rs` | 763 | message types |

`cloc` of the whole upstairs crate is 12,186 (incl. `volume.rs` 1,486, `lib.rs` 1,161 guest API, `block_io`,
`pseudo_file`, `notify`, `stats`); downstairs crate 7,905 (incl. `dump.rs` 861, `extent_inner_*` 1,776).

### Shape
`<scratchpad>/cat2/tools/shape.sh` = `grep -oE` counts of `async fn`, `\.await`, `tokio::`, `\bunsafe\b`,
`Atomic[A-Za-z0-9]*`, `Ordering::(SeqCst|Relaxed|Acquire|Release|AcqRel)`, `\b(Mutex|RwLock)\b`,
`thread::spawn|spawn\(`, `Arc<`, `\.unwrap\(\)` on the stripped files.

| slice | async fn | .await | tokio:: | unsafe | Atomic | Ordering:: | Mutex/RwLock | spawn | Arc< | unwrap() |
|---|---|---|---|---|---|---|---|---|---|---|
| Upstairs sync core (upstairs, downstairs, client.rs up to `ClientIoTask`, active_jobs, mend, deferred) | 5 | 6 | 8 | 0 | 8 | 4 | 1 | 3 | 16 | 58 |
| Downstairs core (lib, region, extent, repair) | 27 | 48 | 31 | 4 | 0 | 0 | 2 | 8 | 1 | 21 |

The 5 `async fn` in the Upstairs core are all event-loop plumbing: `Upstairs::run` / `Upstairs::select`
(`upstairs.rs:472,494`), `Downstairs::select` (`downstairs.rs:472`), `DownstairsClient::select`
(`client.rs:234`), `DeferredQueue::next` (`deferred.rs:61`). No handler awaits. The atomics:
`UpstairsConfig::generation: AtomicU64` ("mostly invariant", written only in `apply` for
`GoActiveWithGen`, `upstairs.rs:1052`; the field comment at l. 293-297 says the op is "only used in unit tests") and
`client_delay_us: Arc<AtomicU64>` (an artificial-delay knob read by the IO task, `client.rs:1761,1766,2549`).
The one Mutex mention is a doc comment. `Arc<UpstairsConfig>` is shared read-only with rayon workers
for the encryption context. The 4 `unsafe` are in `region.rs` (Downstairs storage IO), outside the
protocol.
The Downstairs runner is a single task (`Downstairs::run`, `downstairs/src/lib.rs:2659`) that handles
one `DownstairsRequest` at a time, but `on_message_for(..).await` awaits region IO inside the handler,
the same "sync core with awaited trusted IO" shape as neon safekeeper.

## Safety property
With at most one replica lost at a time: (a) at most one Upstairs is active on a region at any time,
the one with the highest generation; (b) data covered by a flush acknowledged to the guest is never
rolled back by reconciliation or live repair; (c) when reconciliation or live repair finishes, the
three replicas agree on every extent (gen, flush number, contents); (d) no client ever takes a
transition outside `checked_state_transition`'s table (i.e. that `panic!` is unreachable).

## Spec source
RFD 60 + RFD 177 (authors' prose design; the generation / flush-number / dirty-bit rules and the
reconciliation source-selection order are stated normatively). No TLA+/Quint/P model in the repo or
found on the web (`grep -rniE 'tla\+|formal|model check|kani|loom|verus|prusti'` over `*.rs *.md`: no
hit; `proptest` is a dev-dependency of `upstairs`). An abstract spec is natural and model-checkable:
3 replicas × N extents holding `(gen, flush, dirty, data)`, one writer with a job queue, crash /
disconnect / replace actions, reconcile and live-repair as atomic copy actions. Category 2.5 in the
slate's taxonomy (we write it, anchored to the authors' published design).

## Bug signal (issue search via `gh api -X GET search/issues`, 2026-09-29)
- `is:issue "live repair"`: 45; `reconciliation`: 33; `corruption`: 6; `panic`: 71 (no `bug` label in use).
- #1146 (2024-02, closed): after `tools/test_fail_live_repair.sh` loop 22, one replica held different
  block data in extent 47 while all three reported gen 44 / flush 167431: property (c) violated.
  Follow-up #1159 "Verify extent under repair is valid after copying files".
- #1555 (2024-11, fixed 2025-10-01): writes were fast-acked OK although two Downstairs were faulted, so
  the write could not succeed: an acknowledgment the protocol cannot back.
- #816 (2023-06, closed): a Downstairs counted errored jobs as completed, giving wrong flush numbers
  and a read hash mismatch.
- #1765 (2025-08, open): customer instance boot disk corrupted after region replacement when two
  sleds were expunged.
- #1980 (filed 2026-09-28, open): production panic `invalid state transition ... Stopping(NegotiationFailed(FailedReconcile)) -> Connecting{mode: Faulted}`
  after live repair fell back to reconciliation on an active Upstairs: property (d) violated in the
  field. Also #1923 (open) "abort_repair called without a valid client state", #1760 (closed).
- Why the method fits: every one of these lives in the synchronous core; (d) is exactly "reachable
  transitions ⊆ table", and #1980 is a reachable state the table's author did not anticipate. "Something
  does not close" would plausibly re-find #1980 or #1146-class divergence; "everything closes" gives the
  first proof that reconciliation plus live repair preserves flushed data.

## Evaluation plan (criterion 6)
CI runs on `ubuntu-latest` (`.github/workflows/rust.yml`), so the stack runs on Linux: `dsc` starts three
Downstairs, `crutest` drives generic / verify / fill workloads, `nbd_server` exposes the volume to the
kernel for `fio`, and `tools/test_fail_live_repair.sh`, `test_repair.sh`, `test_restart_repair.sh`
inject faults (the harness that found #1146). The verified Upstairs core replaces `upstairs.rs` /
`downstairs.rs` / `DownstairsClient` behind the unchanged `select()` loop; compare IOPS/latency with
`measure_iops` and `fio`. An Oxide rack is not available to us; propolis is illumos-only.

## Criteria
| # | | evidence |
|---|---|---|
| 1 | ✓ (Upstairs) / △ (Downstairs) | `Upstairs::apply` is synchronous, single task (RFD 444); 0 unsafe; only atomics are a test-only generation setter and a delay knob. Downstairs awaits storage inside the handler |
| 2 | ✓ | one active writer per generation; flushed data survives repair; replicas agree after repair; legal transitions only |
| 3 | △ | authors' published prose design (RFD 60/177), no formal model; abstract spec is straightforward |
| 4 | △ | Upstairs sync core ≈6.4K (≈ raft-rs); + Downstairs protocol ≈3.5K (`lib.rs` 2,776 + `extent.rs` 523 + `repair.rs` 205) if both sides are verified |
| 5 | △ | ships in every Oxide rack, maintained (18 commits / 3 months), but 262 stars and no crates.io downloads |
| 6 | ✓ | Linux harness (`dsc` + `crutest` / `nbd_server` + `fio`, fault scripts) |
| 7 | ✓ | #1146, #1555, #816, #1765, #1980 (open, filed yesterday, customer) |
| 8 | ✓ | no verification of any kind found |
| 9 | ✓ | single-writer 3-way replicated block storage: quorum ack, generation fencing, flush-number reconciliation; no consensus |
| 10/11 | + | second Oxide system next to trust-quorum ("the rack's storage and its key escrow"); shows a sync core that exists *because* a team refactored for it |

**Verdict: Recommended.**
Biggest risk: the protocol state is large (job dependencies, live-repair extent windows, fast-ack,
barrier / retire), so the abstract spec and the coupling around `ds_active` and live-repair
reservations may cost more than raft-rs; scope to the Upstairs first, with the Downstairs as a trusted
"replica" automaton, and add the Downstairs side only if time allows.

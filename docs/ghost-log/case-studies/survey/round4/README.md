# Round 4: candidates scored against the fixed criteria (2026-09-29)

Three surveys ran in parallel, one per area not covered by rounds 1–3, and scored every serious candidate
against criteria 1–9 at the top of `../../slate.md`:

- `db-coordination/`: coordination protocols inside Rust databases and storage systems;
- `dataflow-workflow/`: dataflow progress tracking, stream checkpoints, workflow and saga engines, control
  planes;
- `infra-embedded/`: routing, smart-home, industrial and embedded protocols, virtualization.

Clones and raw counts lived in the session's temporary directory (`<scratchpad>` in the notes) and were not
kept. Numbers are `cloc` code lines without test modules, `gh api` on 2026-09-29, and the crates.io API.
Two facts were re-checked by hand: Crucible's `Upstairs::apply` is synchronous and only `run`, `select` and
two `await_deferred_*` functions are `async` in production code; timely's `progress/` is 2,186 code lines
with 0 `async fn`, `unsafe`, atomics or mutexes (8 `Rc<RefCell`, within one worker thread), and Materialize's
`Cargo.toml` pins `timely = "0.31.0"`.

## Scores, rounds 3 and 4 together

✓ pass, △ partial, ✗ fail, for criteria 1 (shape), 2 (safety property), 3 (spec source), 4 (size),
5 (impact), 6 (evaluation in a real system), 7 (bug story), 8 (no prior code-level verification),
9 (new family relative to Raft).

| Candidate | Family | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | Main risk |
|---|---|---|---|---|---|---|---|---|---|---|---|
| TiKV transaction layer (round 3) | Percolator 2PC | △ | ✓ | ✓ authors' TLA+ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | async commit, 1PC and in-memory pessimistic locks share memory outside the latches and must be gated out |
| **timely-dataflow progress tracking** | distributed progress tracking | ✓ | ✓ | ✓ authors' TLAPS proof (FORTE'13) and Isabelle proof (ITP'21, AFP) | ✓ 2.1–2.9K | ✓ Materialize, Pathway, Bytewax | ✓ | △ few bugs | ✓ | ✓ | the Isabelle proof's co-author co-leads Verus and named a verified executable timely as a goal; nesting is what the proof does not cover |
| **oxidecomputer/crucible Upstairs** | replicated block storage | ✓/△ | ✓ | △ design RFDs (prose) | △ 6.4K + 3.5K Downstairs | △ Oxide racks only | ✓ | ✓ field bugs incl. customer corruption | ✓ | ✓ | size and state richness; impact argued through Oxide |
| rumqtt: rumqttc state + rumqttd router (round 3 + follow-up) | MQTT QoS | ✓ | ✓ | △ normative standard only | ✓ ≈3.6K | △ client 8.6M downloads, broker less | ✓ | ✓ two leads | ✓ | ✓ | the router's log-and-offset design differs from the standard's session model; QoS 2 support to be checked |
| Temporal sdk-core workflow machines | durable execution | ✓ | △ | △ none, ours | △ 6.7K, subset ≈3K | ✓ every Temporal SDK | ✓ | ✓ | ✓ | ✓ | no spec source |
| TiKV resolved-ts | safe timestamps for stale reads | △ | ✓ | △ authors' TLA+, small and old | ✓ | ✓ | ✓ | △ | ✓ | ✓ | correctness rests on hand-offs across threads |
| sctp-proto (round 3) | SCTP | ✓ | ✓ | ✓ RFC + SPIN model | ✓ | △ | △ | ✓ | ✓ | ✓ | influence depends on str0m |
| smoltcp TCP (round 2) | TCP | ✓ | ✓ local | ✓ RFC | ✓ | △ | △ | ✓ | ✓ | ✓ | end-to-end integrity needs a timing assumption |
| rs-matter session + MRP | smart-home transport | △ | ✓ | ✓ | ✓ | △ | △ | △ | ✓ | ✓ | the sequential cut shrinks the property |
| stepfunc/dnp3 outstation | industrial control | △ | ✓ | ✓ | ✓ | △ | ✓ | ✓ | ✓ | ✓ | non-commercial licence |
| holo BGP | routing | ✓ | △ | ✓ | ✓ | ✗ | △ | △ | ✓ | ✓ | no production users |

Rejected this round, with reasons in the notes: RisingWave barriers (size, spread), Neon generations (repo
frozen, async), Qdrant, Databend, Readyset, libsql (async throughout), TiKV cdc / backup-stream / gc (shape),
steno and Arroyo (shared state across tasks), differential-dataflow (functional property), Hydro and Kubernetes
controllers (prior Verus work), Restate shared core (weak impact; same family as Temporal), maghemite (threads
and atomics; kept for the multi-threaded follow-up), trouble, lorawan-device, usb-device, Firecracker vsock,
virtio-queue (thin, low impact, or prior Kani proofs).

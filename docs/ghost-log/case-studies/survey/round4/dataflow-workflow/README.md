# Category 2 survey: dataflow, stream processing, workflow/saga, control-plane reconciliation

Surveyed 2026-09-29 against the fixed criteria at the top of `docs/ghost-log/case-studies/slate.md`.
Stars and push dates are from `gh api repos/<o>/<r>`, downloads from the crates.io API (total / recent 90 days),
pypistats and the npm downloads API. Line counts are `cloc` code lines with each file cut at its first
column-0 `#[cfg(test)]` (`<scratchpad>/cat2/dw-tools/loc.sh`); shape counts are *lines* matching
`async fn`, `\.await`, `tokio::`, `\bunsafe\b`, `Atomic[A-Z][a-z]|Ordering::(Relaxed|SeqCst|Acquire|Release|AcqRel)`,
`\b(Mutex|RwLock)\b`, `thread::spawn`, `Rc<RefCell` on the same cut (`dw-tools/shape.sh`). Clones are in
`<scratchpad>/cat2/repos/` (depth 1; HEADs in each note).

Notes: `timely-progress.md`, `temporal-sdk-core.md`, `restate-sdk-shared-core.md`, `steno.md`, `arroyo.md`,
`quick-rejects.md` (differential-dataflow, Hydro, Feldera, Vector, kube-rs/Anvil, linkerd2-proxy, Omicron Reconfigurator).

## Summary

| Candidate | Stars / downloads | Core LOC | Shape (async fn / await / tokio / unsafe / atomic / Mutex / spawn / Rc<RefCell) | Safety property | Spec source | Bug signal | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | Verdict |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| **timely-dataflow progress tracking** | 3,649★; 635K / 96K; Materialize (crates.io 0.31.0), Pathway, Bytewax | 2,141 (`progress/`) + 791 capability/counters ≈ 2.9K | 0/0/0/0/0/0/0/34 (intra-thread only; host comm layer: atomic 9, Mutex 9, spawn 2) | a worker's frontier never passes a pointstamp that may still be outstanding anywhere | Abadi et al. FORTE'13 (TLAPS) + Brun et al. ITP'21 / AFP (Isabelle): authors' abstract models | #327 (found by the Isabelle effort), #331, #654→#658 (2025 Materialize crash), #108, #757 | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | △ | ✓* | ✓ | **Recommended** |
| **Temporal sdk-core** (`temporalio/sdk-rust`) workflow machines | 528★; 2.28M / 2.12M crates; core of 4 SDKs: PyPI 37.7M/month, npm core-bridge 13.3M/month | 6,693 machines (+2,634 sync driver) | 0/0/0/0/0/0†/0†/0 (†Mutex 4, spawn 1 only in `#[cfg(test)]` `transition_coverage.rs`; one single-threaded `Rc::new(RefCell::new(..))` at `workflow_machines.rs:289`) | each history event is matched to exactly one pending command of the same kind, else NDE; no double resolution; no command after completion | none formal; API protos/docs, Go server; we write it | 139 bug-labelled; #888, #110, #659, #1231 (open), #803 | ✓ | △ | △ | △ | ✓ | ✓ | ✓ | ✓ | ✓ | **Optional** |
| **Restate sdk-shared-core** (SDK VM) | 7★; 884K / 588K crates; PyPI 285K/month, npm 880K/month; 5 SDKs | 3,755 VM (6,364 crate) | 0/0‡/0/0/0/0/0/0 (‡3 hits are identifiers) | replayed `sys_*` calls must match the journal; a journaled `run` never re-executes; nothing after end | normative prose protocol doc (in-repo 402 lines; `restatedev/service-protocol`) | #61, PR #57, PR #95, PR #84, ts#656 | ✓ | △ | ✓ | ✓ | △ | ✓ | △ | ✓ | ✓ | **Optional** |
| **oxidecomputer/steno** | 170★; 509K / 47K; Omicron only | 3,989 | 41/63/9/0/0/5/0/0; `Arc<Mutex<SagaExecLiveState>>` shared by per-node `tokio::spawn` | undo only after, and at most once per, started action; log recovery never re-runs done nodes | sagas paper + McCaffrey talk | steno #17, #26, #302; Omicron #6069/#6071, #5948 are outside steno | ✗ | ✓ | △ | ✓ | △ | △ | △ | ✓ | ✓ | No |
| **Arroyo** checkpointing | 5,042★; not on crates.io; Cloudflare Pipelines | 1,670 `arroyo-state-protocol` (pure part ≈450) | 30/53/0/0/0/0/0/0 (state-protocol); operator loop 31/64/8/3 unsafe/0/1 | restore = latest committed checkpoint of the current generation; a fenced generation never commits | Chandy–Lamport / Flink ABS; metadata protocol in a Google Doc (PR #1051) | PR #1124 (final checkpoint skipped on recovery), PR #1003 | ✗ | ✓ | △ | ✓ | ✓ | △ | △ | ✓ | △ | No |
| differential-dataflow | 3,014★; 490K / 85K | 11,511 | 0/0/0/1/5/0/0/11 | none of the "bad state" kind (functional correctness) | authors' Lean 4 `formal/` | n/a | △ | ✗ | – | ✗ | ✓ | – | – | △ | – | No |
| Hydro / DFIR | 1,359★; `dfir_rs` 289K / 86K | DSL | – | – | – | – | ✗ | – | – | – | △ | – | – | ✗ (already uses Verus) | ✗ (Paxos/Raft/2PC) | No |
| Feldera DBSP exchange | 2,107★; 96K / 24K | 3,214 (exchange + runtime + checkpointer) | 23/39/12/5/45/21/0/0 | – | – | – | ✗ | – | – | – | – | – | – | – | – | No |
| kube-rs runtime (vs Anvil) | 3,834★; 61M / 13M | 1,908 | 24/26/12/0/0/2/1/0 | controller-specific | – | – | ✗ | △ | – | ✓ | ✓ | – | – | ✗ (Anvil/Welder, Verus) | – | No |
| linkerd2-proxy balancer, Vector disk_v2, Omicron Reconfigurator | see `quick-rejects.md` | 1.6K / 3.6K / 12K planner | balancer 7 async fn, 6 Mutex; disk_v2 59 async fn, 34 atomic, 7 unsafe; planner 0 async | none crisp / shape / not a protocol | – | – | ✗ | ✗/–/△ | – | – | – | – | – | – | – | No |

\* criterion 8 passes on its wording (only an algorithm-level Isabelle proof exists), but see the risk below.

## Ranked top 3

1. **timely-dataflow progress tracking: Recommended.** Clean worker-per-thread shape with only channel
   communication, ≈2.9K LOC, a crisp safety invariant, and the *authors' own* abstract models (TLAPS 2013,
   Isabelle 2021) whose actions (`perf_op`, `send_upd`, `recv_upd`, local propagation) map one-to-one onto
   `Subgraph::schedule`'s steps. It runs inside Materialize unpatched from crates.io, which gives a real-load
   evaluation. It adds a new family (distributed progress tracking by counting) and a new side of the method
   (commutative signed-count messages, no leader, a graph parameter). The Isabelle model is flat and the code
   is hierarchical, and nested scopes are where #327/#331 went wrong, so there is a place for the proof to
   add something. **Biggest risk: overlap with the ETH line of work.** Andrea Lattuada, a Verus author,
   co-wrote the Isabelle proof, and the ITP paper states their long-term goal as "a verified, executable
   variant of Timely Dataflow". Check with them / search for a Verus timely before committing. The second
   risk is the thin record of new bugs (few issues, mostly caught by debug validation).
2. **Temporal sdk-core workflow machines: Optional.** The largest real-world reach in the slice (the Rust core
   under the Python/TS/.NET/Ruby SDKs; 37.7M PyPI downloads a month) and the best bug story (139 bug-labelled
   issues, several safety-typed: double update acceptance #888, duplicate activity resolution #110, commands
   after completion #659, a missed NDE still open #1231). The machines are synchronous with 0 async/unsafe/atomic
   in production code. **Biggest risk: no spec source.** No formal or normative model exists, so the spec
   would be ours (provenance type 3, which iggy already covers). The core is also 6.7K plus a proc-macro DSL and
   prost types, so it needs a subset (≈3.0K).
3. **Restate sdk-shared-core: Optional.** The same family as Temporal (durable execution, journal replay) with
   the cleanest shape seen (sans-IO, 0 async/unsafe/atomic/Mutex/Arc over 6.4K) and a normative protocol
   document to anchor the spec. **Biggest risk: weak criteria 5 and 7.** 7★, about 1.2M monthly package
   downloads through five SDKs, and only a handful of bugs (#57 missed-mismatch check, #95, #61). Pick at most
   one of Temporal and Restate: Temporal for impact and bugs, Restate for shape and spec.

Everything else in the slice fails criterion 1 (steno, Arroyo, Feldera, Vector, kube-runtime, linkerd2-proxy)
or criterion 8/9 (Hydro already uses Verus and its protocols are consensus/2PC; any k8s controller overlaps
Anvil/Welder). Differential-dataflow has no protocol-like core with a crisp safety property, as expected.

## What I could not determine

- Whether the ETH/Lattuada group (or anyone) has an unpublished or in-progress Verus verification of timely's
  progress tracking. The ETH thesis "Modelling and Verification of the Timely Dataflow Progress Tracking"
  (ETH Research Collection) returned HTTP 429, so its author, formalism and any implementation findings are unread.
- Whether the Isabelle exchange model's `send_upd` justification condition exactly admits timely's Demand-mode
  `send_progress` rule. It looks like it matches, but I did not prove it.
- Whether Materialize runs multi-process timely (so that progress messages cross the network) in its production
  cluster replicas, or only multi-thread within one process; either exercises the protocol, but the evaluation
  story differs.
- Cloudflare's use of Arroyo: acquired April 2025 per Cloudflare's blog, but not whether Pipelines runs the
  open-source tree or the new leader-mode checkpoint protocol.
- Arroyo's checkpoint-protocol design doc (Google Doc linked from PR #1051), not accessible.
- How much of `temporalio-sdk-core`'s 2.1M recent crates.io downloads is CI traffic; the PyPI/npm figures are
  the reliable reach numbers.
- The DBSP Lean formalization claim in `quick-rejects.md` is from memory, not re-checked.
- obelisk, golem, windmill, ballista, dora-rs were not measured (stars only).

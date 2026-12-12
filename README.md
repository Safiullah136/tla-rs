# ReFlex

**Verify the Rust distributed systems you already run, without rewriting them.**

[Website](http://130.245.173.105:8000/) ·
[Paper](http://130.245.173.105:8000/#paper) ·
[Verification guide](docs/ghost-log/verification-guide.md) ·
[Agent playbook](docs/ghost-log/agent-playbook.md) ·
[Case studies](#verified-systems)

ReFlex proves that an existing Rust implementation refines an abstract protocol specification, and
therefore inherits the specification's safety properties. The proofs are written in
[Verus](https://github.com/verus-lang/verus) and checked by machine. The code is ported, not
rewritten: its functions, data structures and I/O schedule stay as upstream wrote them.

The method is a **ghost log**. The implementation records its effects (state writes, sends,
receipts) in a proof-only history. The proof shows that the history explains the real state and the
real I/O, and that the history is a sequence of legal spec actions. A shared library supplies the
rules for the hard parts: batching, interleaved actions, compaction, crash recovery, and composing
nodes into a distributed execution.

ReFlex is built to be driven by an AI agent. The proof obligations are uniform across systems, each
has a library interface and a finished case to copy from, and the verifier rejects anything that does
not hold. [One prompt](#verify-your-own-system-with-an-ai-agent) starts the whole pipeline.

## Highlights

Results reported in the paper, over six production systems:

| | |
|---|---|
| **48 bugs found** | 34 of them previously unknown, across all six systems |
| **1 person, 1 Claude subscription** | verified all six systems, in 8 to 42 hours each |
| **≤ 2.2% of the proof needs a human** | agents write the rest; people review where the proof meets real I/O |
| **86–93% of the original code kept verbatim** | and the verified systems perform comparably to the originals |

What the repository adds beyond the numbers:

- **End-to-end theorems.** Each case ends in one theorem: any run of the nodes, under stated premises
  about the host and the network, is a behavior of the distributed spec.
- **A uniform proof shape.** [Six obligations](docs/ghost-log/verification-guide.md#the-shape-of-a-finished-case-six-obligations)
  are the same in every case, so a new system starts from a template, not from a blank file.
- **A small review surface.** A person reviews the spec, the views and the trusted contracts. The
  derivations are the verifier's job.
- **Checks against cheating.** Negative controls, lints over ghost state and I/O sites, and a ledger
  of every line changed in the port.

## How it works

```text
Upstream Rust code ──port (logic unchanged)──▶ Rust code Verus accepts
                                                     │ ghost records at each effect
                                                     ▼
 real state, real I/O ◀── StateMatch / IOMatch ──▶ ghost log
                                                     │ each segment is one permitted spec action
                                                     ▼
                                           per-node spec execution
                                                     │ run model: per-call and per-packet premises
                                                     ▼
                                          distributed spec execution
                                                     │ the spec's safety proof
                                                     ▼
                                               safety properties
```

1. **Port.** Change only what Verus rejects, and record each change.
2. **Record.** Before a step's first effect, the proof fixes a *permission*: the spec action, its
   writes in order, its messages. Each recorded write and message must be the permission's next one.
3. **Match.** The log replays to the concrete state (StateMatch), and the messages the host actually
   sent and received are the ones the log records (IOMatch).
4. **Compose.** The nodes' logs form one behavior of the distributed spec, whose safety is proved once.

The [project overview](docs/ghost-log/README.md) explains the method;
the [contract framework](docs/ghost-log/theory/contract-framework.md) gives the proof rules.

## Verified systems

All of these are on `main` and verify together as one crate. Line counts are produced by
[`scripts/locality/paper_table.py`](scripts/locality/paper_table.py).

| System | Component | Spec and properties | Top theorem | Verified code / proof (lines) | Docs |
|---|---|---|---|---:|---|
| [raft-rs](https://github.com/tikv/raft-rs) † | Raft core: elections, replication, membership, snapshots, restart | Raft; safety and read output | [`theorem_exec_raftrs`](src/ports/raftrs/exec_bridge.rs), [`theorem_crash_run_safety`](src/ports/raftrs/crash_induct.rs) | 6,563 / 21,792 | [roadmap](docs/ghost-log/raftrs/roadmap.md), [summary](docs/ghost-log/raftrs/verification-summary.md) |
| [OpenRaft](https://github.com/databendlabs/openraft) † | Engine and `RaftCore` | Raft (OpenRaft variant); safety and read output | [`theorem_exec_openraft`](src/ports/openraft/exec_bridge.rs) | 10,449 / 25,002 | [roadmap](docs/ghost-log/openraft/roadmap.md), [summary](docs/ghost-log/openraft/verification-summary.md) |
| [TiKV](https://github.com/tikv/tikv) † | Transaction layer: MVCC, commands, latches, scheduler | Percolator; atomicity and snapshot isolation | [`theorem_exec_tikv`](src/ports/tikv/surface/run_model.rs) | 8,196 / 48,973 | [roadmap](docs/ghost-log/tikv/roadmap.md), [summary](docs/ghost-log/tikv/verification-summary.md) |
| [smoltcp](https://github.com/smoltcp-rs/smoltcp) † | TCP socket | RFC 9293 endpoint; robustness to any peer, byte-stream safety | [`theorem_exec_smoltcp`](src/ports/smoltcp/exec_bridge.rs) | 3,342 / 5,318 | [roadmap](docs/ghost-log/smoltcp/roadmap.md), [summary](docs/ghost-log/smoltcp/verification-summary.md) |
| [rust-libp2p](https://github.com/libp2p/rust-libp2p) † | Kademlia: routing, lookups, records, providers | Kademlia; lookup and record properties | [`theorem_exec_kad`](src/ports/kad/exec_bridge.rs) | 4,746 / 13,903 | [roadmap](docs/ghost-log/libp2p/roadmap.md), [summary](docs/ghost-log/libp2p/verification-summary.md) |
| [Timely Dataflow](https://github.com/TimelyDataflow/timely-dataflow) † | Progress tracking | Combined progress model; frontier safety | [`theorem_exec_timely`](src/protocol/Timely/exec.rs) | 2,692 / 10,271 | [roadmap](docs/ghost-log/timely/roadmap.md), [summary](docs/ghost-log/timely/verification-summary.md) |
| [quinn](https://github.com/quinn-rs/quinn) | `quinn-proto` stream layer and flow control | RFC 9000 streams | [`theorem_exec_quinn`](src/ports/quinn/connection/streams/exec_bridge.rs) | 2,406 / 7,549 | [roadmap](docs/ghost-log/quinn/roadmap.md) |
| [delta-rs](https://github.com/delta-io/delta-rs) | Commit loop and conflict checker | Delta Lake commit protocol | [`theorem_exec_delta`](src/ports/deltars/coupling/dist_bridge.rs) | 1,541 / 4,234 | [roadmap](docs/ghost-log/delta-rs/roadmap.md) |
| [Qdrant](https://github.com/qdrant/qdrant) | `ConsensusStateMachine` (cluster metadata) | Metadata operations and the crash rule | [`theorem_exec_qdrant`](src/ports/qdrant/host/dist_bridge.rs) | 3,112 / 11,339 | [roadmap](docs/ghost-log/qdrant/roadmap.md) |
| Mako | Rust Raft core (separate crate) | Raft; safety | [`theorem_mako_run_safety`](src/ports/mako/core/src/coupling.rs) | 3,586 / 7,491 | [roadmap](docs/ghost-log/mako/roadmap.md) |

† Evaluated in the paper.

Each result holds for the listed component at a pinned upstream revision
([`third_party/*.lock`](third_party/)), under the scope and host contracts in the case's documents.
The [case-study index](docs/ghost-log/README.md#4-case-studies) states what each case trusts and
excludes, and links the findings and the fixes.

## Quick start

**Requirements.** Tested on x86-64 Linux.

- Verus `0.2026.10.18.7d82994` with Rust `1.99.1` (the version the numbers below were measured with)
- Python 3 for the scripts; `scons` and .NET 6 only for the full CI build

```bash
git clone https://github.com/reflex-prover/reflex.git && cd reflex

# Verus: a release binary and its matching Rust toolchain
V=0.2026.10.18.7d82994
curl -LO https://github.com/verus-lang/verus/releases/download/release/$V/verus-$V-x86-linux.zip
unzip -q verus-$V-x86-linux.zip -d "$HOME" && rustup toolchain install 1.99.1
export VERUS_BIN="$HOME/verus-x86-linux/verus"
```

**1. Check a small example** (a toy append service with batching, compaction and recovery):

```bash
"$VERUS_BIN" --crate-type=lib src/lib.rs \
  --verify-only-module examples::ghost_log_toy::model \
  --verify-only-module examples::ghost_log_toy::image \
  --verify-only-module examples::ghost_log_toy::server \
  --verify-only-module examples::ghost_log_toy::path
# verification results:: 32 verified, 0 errors
```

This takes a few minutes; most of the time is Verus loading the crate.

**2. Check one case's top theorem** (delta-rs):

```bash
"$VERUS_BIN" --crate-type=dylib src/lib.rs --verify-module ports::deltars::coupling::dist_bridge
# verification results:: 13 verified, 0 errors
```

**3. Check everything** (the library, every spec and safety proof, every case):

```bash
"$VERUS_BIN" --crate-type=dylib src/lib.rs
# verification results:: 11009 verified, 0 errors     (about 17 minutes on a 64-core server)
```

`scripts/ci_local.sh` runs the full CI locally: formatting, transpiler tests, lints, verification,
and drift checks.

## Verify your own system with an AI agent

Open a clone of this repository in a coding agent (Claude Code, Codex, or similar) and give it this
prompt with the blanks filled in:

```text
Read docs/ghost-log/agent-playbook.md and follow it phase by phase to verify this system
with the ReFlex framework in this repository:

  System:     <name and repository URL>
  Component:  <crate, module or files that hold the protocol logic>
  Revision:   <commit hash or release tag>
  Property:   <what must hold, in one or two sentences>
  Spec:       <an RFC, a TLA+ model or a paper; or "write one and show it to me">
  Verus:      <absolute path to the verus binary>

Work from Phase 0 to Phase 8. At the end of each phase, run the phase's check and commit.
Ask me only at the points the playbook lists. You are done when the top theorem
theorem_exec_<case> verifies, the whole crate verifies with 0 errors, the negative
controls are all rejected, and the final report is written.
```

What the agent does, and the finished case to copy from at each step:

| Phase | Work | Output | Copy from |
|---|---|---|---|
| 1 | State the claim, pin upstream | `docs/ghost-log/<case>/README.md`, `third_party/<case>.lock` | [raft-rs gate](docs/ghost-log/raftrs/gate.md) |
| 2 | Write the spec, prove its safety | `src/protocol/<Proto>/` | [Quic](src/protocol/Quic/), [Delta](src/protocol/Delta/) |
| 3 | Port the code, logic unchanged | `src/ports/<case>/`, `port-audit.md` | [quinn port audit](docs/ghost-log/quinn/port-audit.md) |
| 4 | StateMatch: the log behind a handle, view = replay | coupling module, `coupling.md` | [delta-rs writer](src/ports/deltars/coupling/writer.rs) |
| 5 | Record effects under permissions | instrumented entry points | [raft-rs](src/ports/raftrs/raft.rs), [OpenRaft tickets](src/ports/openraft/coupling/tickets.rs) |
| 6 | Wrap sends and receipts, prove IOMatch | send interfaces, I/O records | [quinn](src/ports/quinn/connection/streams/state.rs) |
| 7 | Compose to the top theorem | `theorem_exec_<case>` | [quinn exec_bridge](src/ports/quinn/connection/streams/exec_bridge.rs) |
| 8 | Negative controls, whole-crate run, report | scripts, `verification-summary.md` | [delta-rs controls](scripts/deltars/negative_controls.py) |

What you do: confirm the component and the properties (Phase 1), review the spec (Phase 2), decide on
any finding the agent reports, and review the trusted contracts at the end. The
[verification guide](docs/ghost-log/verification-guide.md) covers each step in depth and is the
reference for doing the work by hand.

The quality of the result depends on the model. Use a strong one, and trust the verifier and the
negative controls, not the agent's summary.

## What a person reviews

A verified theorem holds under its assumptions. Whether it is the right theorem is a human question:

- the **spec** and the properties proved of it;
- the **views** from concrete state and wire messages to spec state and messages;
- the **trusted contracts**: network, storage, clock, codecs, and the host's call sequence;
- the **scope**: features and paths outside the proof;
- the **port ledger**: every line that differs from upstream.

Each case collects these in a `surface/` directory and an audit index. Start with
[raft-rs's audit surface](docs/ghost-log/raftrs/audit-surface.md) and the guide's
[review procedure](docs/ghost-log/verification-guide.md#10-give-reviewers-a-single-starting-point).

## Repository map

| Location | Contents |
|---|---|
| [`src/protocol/ghost_log_*.rs`](src/protocol/) | The shared library: log handle and permissions, tickets, I/O records, persistence, composition, run model |
| [`src/protocol/<Proto>/`](src/protocol/) | Specs and their safety proofs (Raft, RaftOR, TiKV, Tcp, Kademlia, Timely, Quic, Delta, Qdrant) |
| [`src/ports/<case>/`](src/ports/) | Ported implementations with their coupling, I/O bindings and top theorems |
| [`src/examples/`](src/examples/) | The toy append service and a two-node relay |
| [`docs/ghost-log/`](docs/ghost-log/README.md) | Method, guide, agent playbook, per-case records (roadmap, coupling, port audit, findings, fixes) |
| [`scripts/`](scripts/) | Local CI, lints, negative controls, upstream fetch scripts, measurement |
| [`third_party/`](third_party/) | Pinned upstream revisions |
| [`experiments/ghost-log/`](experiments/ghost-log/) | Small focused experiments on the proof rules |
| [`transpiler/`](transpiler/), [`csharp/`](csharp/) | The spec-to-code generator and runtime inherited from tla-rs |

## tla-rs: specifications, examples and tools

This repository was `stonysystems/tla-rs` (the old address redirects here). Everything tla-rs held is
still here and verifies in the same crate: TLA-style specifications written in Verus, proofs about
them, and code generated from them.

| Example folder | Proof coverage |
|---|---|
| [RSL / Multi-Paxos](src/protocol/RSL/) | Protocol-behavior refinement to an abstract replicated state machine. |
| [Raft (tla-rs)](src/protocol/RaftTla/) | Committed-log refinement, agreement, and leader uniqueness, including reboots and joint consensus. Kept apart from ReFlex's Raft spec ([`src/protocol/Raft/`](src/protocol/Raft/)), which the raft-rs, OpenRaft and Mako cases refine. |
| [EPaxos*](src/protocol/EPaxos/star/) | Model safety, recovery, and abstract-history refinement; executable refinement remains open. |
| [CausalMesh](src/protocol/CausalMesh/) | Two-round model: causal and session guarantees over arbitrary finite executions. |
| [Mako-v1](src/protocol/Mako/) | Watermark safety and OCC serializability; composition is conditional and C++ refinement remains open. |
| [Consensus studies](docs/non-bft-consensus/) | Chain Replication, Mencius, Jetpack, Om, Gaios, CORFU, Replicated Commit, and SpecPaxos: scoped safety/refinement proofs, with remaining obligations documented. |
| [Other protocols](src/protocol/) | Paxos, PBFT, Primary-Backup, Vertical Paxos, Two-Phase Commit, and Bully election: action-level implementation contracts; proof depth varies. |
| [TLAPS-Bench](src/protocol/TLAPSBench/) | Nine models: 38/47 invariants and 9/9 liveness goals proved; 6 goals refuted and 3 unresolved. |

Coverage is relative to each model's assumptions, not an end-to-end service guarantee.

Tools:

- [**Code generation**](transpiler/): generate executable Rust and refinement contracts from
  supported, annotated Verus specifications; the output still needs verification.
- [**Lion runtime**](runtime/): native Rust networking and protocol-server integration.
- [**TLA+ to tla-rs translator**](transpiler/src/tla/): import supported TLA+ specifications as Verus
  models; translation alone is not a proof.

[*The tla-rs Book*](docs/tla-rs-book.md) documents this part: specifications, generation,
verification, model checking, TLA+ interchange and running services (Part I), and the transpiler's
internals and generated-code maintenance (Part II).

## Scope and limits

- The proofs are about **safety**. Liveness needs a separate argument.
- A proof covers the **ported component**, not the whole system. Engines, transports and hosts enter
  as stated contracts; if a host breaks one, the theorem does not apply.
- Port ledgers and differential tests are evidence that the port matches upstream. They are not a
  proof of equivalence.
- Shared-memory concurrency is verified where a case models it (TiKV's latches and scheduler). The
  framework does not cover arbitrary concurrent Rust.

## Contributing

- Reuse the library's interfaces and lemmas before adding a proof mechanism.
- Keep ported code's behavior; record adaptations and intended fixes in separate ledgers.
- Propose spec changes with their reason and their effect on the properties.
- Do not hand-edit generated code; see [CLAUDE.md](CLAUDE.md) for how to tell which code is generated.
- Report the command, the Verus version, the commit and the counts with every result.

## Citation

```bibtex
@misc{zhang2026reflex,
  title         = {{ReFlex}: Verifying Real-World Distributed Systems in {Rust} through Refinement},
  author        = {Zhang, Zihao and Yang, Zeyu and Chowdhury, Omar and Xu, Tianyin and Mu, Shuai},
  year          = {2026},
  archivePrefix = {arXiv},
  primaryClass  = {cs.DC}
}
```

## Origins

ReFlex grew out of tla-rs, which brings the methodology of two verified-systems projects to Rust and
Verus: [IronFleet](https://doi.org/10.1145/2815400.2815428)
([code](https://github.com/microsoft/Ironclad/tree/main/ironfleet)), whose specifications, proofs and
runtime structure are ported to Verus, and [AutoMan](https://doi.org/10.1145/3731569.3764822)
([code](https://github.com/stonysystems/automan)), whose specification-to-implementation workflow is
reimplemented as a Rust/Verus transpiler. The transpiler, the protocol examples and the C# runtime come
from that line ([overview](docs/tla-rs-overview.md), [book](docs/tla-rs-book.md)). Parts of the native I/O, marshalling and runtime were adapted from
[IronKV](https://github.com/verus-lang/verified-ironkv).

## License

[MIT](LICENSE). Imported source files keep their own notices.

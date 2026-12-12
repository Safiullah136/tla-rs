# ReFlex

**Verify the Rust distributed systems you already run, without rewriting them.**

[Website](https://reflex-prover.github.io/) ·
[Paper](https://reflex-prover.github.io/#paper) ·
[Demo](https://reflex-prover.github.io/#demo) ·
[Quick start](docs/quickstart.md) ·
[Documentation](docs/overview.md)

## Demo

[![A Claude Code session in which ReFlex verifies OpenRaft's replication stream and finds a bug](docs/assets/openraft-demo.gif)](https://reflex-prover.github.io/#demo)

ReFlex finds a real bug in OpenRaft ([full-size player](https://reflex-prover.github.io/#demo)). In an unedited
Claude Code session, ReFlex is asked to verify OpenRaft's replication stream. Verus rejects the
proof; the cause is a race in OpenRaft
([#2245](https://github.com/databendlabs/openraft/issues/2245)) that could make a follower apply an
entry the cluster had overwritten. The session fixes the code and proves the fix.

## What it is

ReFlex proves that an existing Rust implementation follows its protocol specification, so the code
inherits the specification's safety properties. The proofs are written in
[Verus](https://github.com/verus-lang/verus) and checked by machine. The code is ported, not rewritten:
its functions, data structures and I/O schedule stay as upstream wrote them.

An AI agent does the proof work. You name the system and the property; the agent writes the
specification and the proof; the verifier rejects anything that does not hold.

## Results

Reported in the paper, over six production systems:

| | |
|---|---|
| **48 bugs found** | 34 of them previously unknown, across all six systems |
| **1 person, 1 Claude subscription** | verified all six systems, in 8 to 42 hours each |
| **≤ 2.2% of the proof needs a human** | agents write the rest; people review where the proof meets real I/O |
| **86–93% of the original code kept verbatim** | and the verified systems perform comparably to the originals |

## Verified systems

All of these are on `main` and verify together as one crate. Line counts are produced by
[`scripts/locality/paper_table.py`](scripts/locality/paper_table.py).

| System | Component | Spec and properties | Top theorem | Verified code / proof (lines) | Docs |
|---|---|---|---|---:|---|
| [raft-rs](https://github.com/tikv/raft-rs) | Raft core: elections, replication, membership, snapshots, restart | Raft; safety and read output | [`theorem_exec_raftrs`](src/ports/raftrs/exec_bridge.rs), [`theorem_crash_run_safety`](src/ports/raftrs/crash_induct.rs) | 6,563 / 21,792 | [roadmap](docs/ghost-log/raftrs/roadmap.md), [summary](docs/ghost-log/raftrs/verification-summary.md) |
| [OpenRaft](https://github.com/databendlabs/openraft) | Engine and `RaftCore` | Raft (OpenRaft variant); safety and read output | [`theorem_exec_openraft`](src/ports/openraft/exec_bridge.rs) | 10,449 / 25,002 | [roadmap](docs/ghost-log/openraft/roadmap.md), [summary](docs/ghost-log/openraft/verification-summary.md) |
| [TiKV](https://github.com/tikv/tikv) | Transaction layer: MVCC, commands, latches, scheduler | Percolator; atomicity and snapshot isolation | [`theorem_exec_tikv`](src/ports/tikv/surface/run_model.rs) | 8,196 / 48,973 | [roadmap](docs/ghost-log/tikv/roadmap.md), [summary](docs/ghost-log/tikv/verification-summary.md) |
| [smoltcp](https://github.com/smoltcp-rs/smoltcp) | TCP socket | RFC 9293 endpoint; robustness to any peer, byte-stream safety | [`theorem_exec_smoltcp`](src/ports/smoltcp/exec_bridge.rs) | 3,342 / 5,318 | [roadmap](docs/ghost-log/smoltcp/roadmap.md), [summary](docs/ghost-log/smoltcp/verification-summary.md) |
| [rust-libp2p](https://github.com/libp2p/rust-libp2p) | Kademlia: routing, lookups, records, providers | Kademlia; lookup and record properties | [`theorem_exec_kad`](src/ports/kad/exec_bridge.rs) | 4,746 / 13,903 | [roadmap](docs/ghost-log/libp2p/roadmap.md), [summary](docs/ghost-log/libp2p/verification-summary.md) |
| [Timely Dataflow](https://github.com/TimelyDataflow/timely-dataflow) | Progress tracking | Combined progress model; frontier safety | [`theorem_exec_timely`](src/protocol/Timely/exec.rs) | 2,692 / 10,271 | [roadmap](docs/ghost-log/timely/roadmap.md), [summary](docs/ghost-log/timely/verification-summary.md) |
| [quinn](https://github.com/quinn-rs/quinn) | `quinn-proto` stream layer and flow control | RFC 9000 streams | [`theorem_exec_quinn`](src/ports/quinn/connection/streams/exec_bridge.rs) | 2,406 / 7,549 | [roadmap](docs/ghost-log/quinn/roadmap.md) |
| [delta-rs](https://github.com/delta-io/delta-rs) | Commit loop and conflict checker | Delta Lake commit protocol | [`theorem_exec_delta`](src/ports/deltars/coupling/dist_bridge.rs) | 1,541 / 4,234 | [roadmap](docs/ghost-log/delta-rs/roadmap.md) |
| [Qdrant](https://github.com/qdrant/qdrant) | `ConsensusStateMachine` (cluster metadata) | Metadata operations and the crash rule | [`theorem_exec_qdrant`](src/ports/qdrant/host/dist_bridge.rs) | 3,112 / 11,339 | [roadmap](docs/ghost-log/qdrant/roadmap.md) |

Each result holds for the listed component at a pinned upstream revision
([`third_party/*.lock`](third_party/)), under the scope and host contracts in the case's documents.
The [case-study index](docs/ghost-log/README.md#4-case-studies) states what each case trusts and
excludes, and links the findings and the fixes.

Verified a system with ReFlex? [Send a pull request](CONTRIBUTING.md#add-a-system-you-verified) to add it here.

## Try it

**Feeling lucky?** Open a clone of this repository in a coding agent (Claude Code, Codex or similar)
and say:

```text
Verify <component> of <my system's repository URL> with ReFlex.
Follow docs/ghost-log/agent-playbook.md phase by phase.
```

The [quick start](docs/quickstart.md#verify-your-own-system-with-an-ai-agent) has the full prompt,
which also names the property, the specification and the revision, and says what you review.

**Check a proof yourself.** With [Verus](https://github.com/verus-lang/verus/releases) installed
(the [quick start](docs/quickstart.md) pins the version), one case's top theorem checks with:

```bash
git clone https://github.com/reflex-prover/reflex.git && cd reflex
verus --crate-type=dylib src/lib.rs --verify-module ports::deltars::coupling::dist_bridge
# verification results:: 13 verified, 0 errors
```

## Learn more

- [The paper](https://reflex-prover.github.io/#paper): the method and the evaluation.
- [How it works, what a person reviews, scope and limits](docs/overview.md).
- [Verification guide](docs/ghost-log/verification-guide.md) and
  [agent playbook](docs/ghost-log/agent-playbook.md): verifying a new system, step by step.
- [tla-rs](docs/tla-rs-overview.md): this repository's origin, with its specifications, examples and
  spec-to-code tools.
- [Contributing](CONTRIBUTING.md).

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

## License

[MIT](LICENSE). Imported source files keep their own notices.

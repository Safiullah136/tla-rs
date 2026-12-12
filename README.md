# ReFlex

**Verify the Rust distributed systems you already run, without rewriting them.**

[Website](https://reflex-prover.github.io/) ·
[Paper](https://reflex-prover.github.io/#paper) ·
[Demo](https://reflex-prover.github.io/#demo) ·
[Quick start](docs/quickstart.md) ·
[Documentation](docs/overview.md)

ReFlex is a framework for formally verifying existing distributed systems written in Rust. It proves
that an implementation refines its protocol specification (Raft, for example), so the safety
properties proved of the specification also hold for the code. The proofs are written in
[Verus](https://github.com/verus-lang/verus). The system is not rewritten for verification. We port
it to Verus and keep its functions, data structures and I/O schedule as they are upstream.

Most of the proof is written by an AI coding agent such as Claude Code. A developer picks the
component and the property to verify and reviews a small part of the result. Verus checks every
proof, so a wrong proof from the agent does not get through.

## Demo

[![A Claude Code session in which ReFlex verifies OpenRaft's replication stream and finds a bug](docs/assets/openraft-demo.gif)](https://reflex-prover.github.io/#demo)

This is an unedited recording of a Claude Code session that uses ReFlex to verify OpenRaft's
replication stream. Verus rejects the proof because of a race in OpenRaft
([#2245](https://github.com/databendlabs/openraft/issues/2245)), in which a follower could apply an
entry that the cluster had already overwritten. The agent then fixes the code and proves the fixed
version. The website has a [full-size player](https://reflex-prover.github.io/#demo).

## Results

The paper evaluates ReFlex on six production systems.

| | |
|---|---|
| Bugs found | 48, of which 34 were not known before |
| Effort | one person with one Claude subscription, 8 to 42 hours per system |
| Proof written by a person | at most 2.2% of the proof lines |
| Original code kept verbatim | 86–93% |
| Performance | comparable to the original systems |

## Verified systems

The systems below are all on `main` and verify together as one crate. The line counts come from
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

Each result is for the listed component at a pinned upstream revision
([`third_party/*.lock`](third_party/)). The scope and the assumptions about the host are in each
case's documents, and the [case-study index](docs/ghost-log/README.md#4-case-studies) lists what each
case trusts and excludes, with links to the bugs found and their fixes.

If you have verified a system with ReFlex, please
[send a pull request](CONTRIBUTING.md#add-a-system-you-verified) to add it to this table.

## Try it

### Feeling lucky?

Clone this repository, open it in a coding agent (Claude Code, Codex or similar), and give it this
prompt:

```text
Verify <component> of <my system's repository URL> with ReFlex.
Follow docs/ghost-log/agent-playbook.md phase by phase.
```

The [quick start](docs/quickstart.md#verify-your-own-system-with-an-ai-agent) has a longer prompt
that also gives the property, the specification and the upstream revision, and it explains which
parts you need to review yourself.

### Check a proof

You need [Verus](https://github.com/verus-lang/verus/releases); the
[quick start](docs/quickstart.md) gives the version we test with. This checks the top theorem of the
delta-rs case:

```bash
git clone https://github.com/reflex-prover/reflex.git && cd reflex
verus --crate-type=dylib src/lib.rs --verify-module ports::deltars::coupling::dist_bridge
# verification results:: 13 verified, 0 errors
```

## Learn more

- The [paper](https://reflex-prover.github.io/#paper) describes the method and the evaluation.
- The [overview](docs/overview.md) explains how ReFlex works, what a person has to review, and what
  the proofs do not cover.
- The [verification guide](docs/ghost-log/verification-guide.md) and the
  [agent playbook](docs/ghost-log/agent-playbook.md) walk through verifying a new system.
- This repository used to be tla-rs. Its specifications, examples and spec-to-code tools are
  described in the [tla-rs overview](docs/tla-rs-overview.md).
- [CONTRIBUTING.md](CONTRIBUTING.md) explains how to contribute.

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

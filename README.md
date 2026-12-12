<h1 align="center">ReFlex</h1>

<h3 align="center">
Verify the Rust distributed systems you already run
</h3>

<p align="center">
  <a href="https://reflex-prover.github.io/">
    <img src="https://img.shields.io/badge/website-reflex--prover.github.io-2ea44f.svg" alt="Website">
  </a>
  <a href="https://reflex-prover.github.io/assets/paper/reflex.pdf">
    <img src="https://img.shields.io/badge/paper-PDF-b31b1b.svg" alt="Paper">
  </a>
  <a href="https://github.com/reflex-prover/reflex/actions/workflows/ci.yml">
    <img src="https://github.com/reflex-prover/reflex/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI">
  </a>
  <a href="LICENSE">
    <img src="https://img.shields.io/badge/license-MIT-blue.svg" alt="License: MIT">
  </a>
</p>

<p align="center">
  <a href="https://reflex-prover.github.io/#demo">Demo</a> ·
  <a href="docs/quickstart.md">Quick start</a> ·
  <a href="docs/verified-systems.md">Verified systems</a> ·
  <a href="docs/overview.md">Documentation</a>
</p>

ReFlex formally verifies distributed systems that are already written in Rust. It ports the existing
code to [Verus](https://github.com/verus-lang/verus) while keeping its features, structure and
performance, and proves that the code refines its protocol specification (Raft, for example), so
every safety property of the specification also holds for the implementation.

An AI coding agent (e.g., Claude Code, Codex) writes the proof. A developer chooses the component
and the property to verify and reviews a small part of the result, and Verus rejects any proof that
is wrong.

## Results

The paper evaluates ReFlex on six production systems.

| | |
|---|---|
| Bugs found | 48, of which 34 were not known before |
| Effort | one person with one Claude subscription, 8 to 42 hours per system |
| Part of the proof that needs a person | at most 2.2%; agents write the rest |
| Original code kept verbatim | 86–93% |
| Performance | comparable to the original systems |

## Demo

[![A Claude Code session in which ReFlex verifies OpenRaft's replication stream and finds a bug](docs/assets/openraft-demo.gif)](https://reflex-prover.github.io/#demo)

This is an unedited recording of a Claude Code session that uses ReFlex to verify OpenRaft's
replication stream. Verus rejects the proof because of a race in OpenRaft
([#2245](https://github.com/databendlabs/openraft/issues/2245)), in which a follower could apply an
entry that the cluster had already overwritten. The agent then fixes the code and proves the fixed
version.

## Verified systems

| System | Component | Spec and properties |
|---|---|---|
| [raft-rs](https://github.com/tikv/raft-rs) | Raft core: elections, replication, membership, snapshots, restart | Raft; safety and read output |
| [OpenRaft](https://github.com/databendlabs/openraft) | Engine and `RaftCore` | Raft (OpenRaft variant); safety and read output |
| [TiKV](https://github.com/tikv/tikv) | Transaction layer: MVCC, commands, latches, scheduler | Percolator; atomicity and snapshot isolation |
| [smoltcp](https://github.com/smoltcp-rs/smoltcp) | TCP socket | RFC 9293 endpoint; robustness to any peer, byte-stream safety |
| [rust-libp2p](https://github.com/libp2p/rust-libp2p) | Kademlia: routing, lookups, records, providers | Kademlia; lookup and record properties |
| [Timely Dataflow](https://github.com/TimelyDataflow/timely-dataflow) | Progress tracking | Combined progress model; frontier safety |
| [quinn](https://github.com/quinn-rs/quinn) | `quinn-proto` stream layer and flow control | RFC 9000 streams |
| [delta-rs](https://github.com/delta-io/delta-rs) | Commit loop and conflict checker | Delta Lake commit protocol |
| [Qdrant](https://github.com/qdrant/qdrant) | `ConsensusStateMachine` (cluster metadata) | Metadata operations and the crash rule |

The [full list](docs/verified-systems.md) links each system's documents and lists the bugs that
were found.

### Add your system

We want this list to grow. If you have verified a system with ReFlex, please send a pull request
that adds it to the [list of verified systems](docs/verified-systems.md#add-your-system), together
with any bugs you found.

## Try it

### Feeling lucky?

Give this prompt to a coding agent (Claude Code, Codex or similar):

```text
Clone https://github.com/reflex-prover/reflex and install Verus as its docs/quickstart.md says.
Then read docs/ghost-log/agent-playbook.md and follow it phase by phase to verify <component>
of <my system's repository URL> with ReFlex.
```

The [quick start](docs/quickstart.md#verify-your-own-system-with-an-ai-agent) has a longer prompt
that also gives the property, the specification and the upstream revision, and it explains which
parts you need to review yourself.

### Check a proof

You need [Verus](https://github.com/verus-lang/verus/releases); the
[quick start](docs/quickstart.md) gives the version we test with. This checks the top theorem of the
OpenRaft case, which takes about nine minutes:

```bash
git clone https://github.com/reflex-prover/reflex.git && cd reflex
verus --crate-type=dylib src/lib.rs --verify-module ports::openraft_exec_bridge
# verification results:: 39 verified, 0 errors
```

## Learn more

- The [paper](https://reflex-prover.github.io/assets/paper/reflex.pdf) describes the method and the evaluation.
- The [overview](docs/overview.md) explains how ReFlex works, what a person has to review, and what
  the proofs do not cover.
- The [verification guide](docs/ghost-log/verification-guide.md) and the
  [agent playbook](docs/ghost-log/agent-playbook.md) walk through verifying a new system.
<!-- - This repository used to be tla-rs. Its specifications, examples and spec-to-code tools are
  described in the [tla-rs overview](docs/tla-rs-overview.md). -->
- [CONTRIBUTING.md](CONTRIBUTING.md) explains how to contribute.

<!-- ## Citation

```bibtex
@misc{zhang2026reflex,
  title         = {{ReFlex}: Verifying Real-World Distributed Systems in {Rust} through Refinement},
  author        = {Zhang, Zihao and Yang, Zeyu and Chowdhury, Omar and Xu, Tianyin and Mu, Shuai},
  year          = {2026},
  archivePrefix = {arXiv},
  primaryClass  = {cs.DC}
}
``` -->

## License

[MIT](LICENSE). Imported source files keep their own notices.

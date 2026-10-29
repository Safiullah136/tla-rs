# Ghost-log refinement

A framework for proving that Rust systems implement abstract protocol specifications, using Verus.
The project studies how to verify existing implementations whose functions, state representations,
and I/O schedules differ from the spec's atomic actions.

A ghost log records the implementation's effects. Proofs connect those records to concrete state and
actual I/O, then establish that they form legal spec actions. Shared rules support batching, compaction,
persistence, and distributed composition. The resulting proof has explicit contracts that developers
can inspect while Verus checks the derivations.

**[Project overview](docs/ghost-log/README.md)** ·
**[Verification guide](docs/ghost-log/verification-guide.md)** ·
**[Proof framework](docs/ghost-log/theory/contract-framework.md)**

## Why a ghost log?

An atomic spec action may span several functions. A batch may combine multiple actions, and one action's
outputs may be delayed while another action runs. A snapshot may discard entries that the spec still
retains, and recovery must explain where the restored state came from.

The log preserves the execution evidence needed to explain these implementation choices. The proof
has two main obligations:

- **Faithfulness:** the records account for the implementation's state and observable effects.
- **Action validity:** certified segments satisfy complete spec actions, with any regrouping or
  reordering justified by proof.

Protocol-specific certificates and composition theorems connect the local results to distributed
safety properties. The shared library provides reusable rules; each implementation supplies its
coupling, I/O bindings, and code-path proofs. See the [method overview](docs/ghost-log/README.md#1-the-idea)
for examples and the division of work.

## Get started

Start with the [toy append service](src/examples/ghost_log_toy/mod.rs). It uses the shared library and
covers batching, compaction, durable images, and recovery. Read its [model](src/examples/ghost_log_toy/model.rs),
[representation](src/examples/ghost_log_toy/image.rs), and [implementation proof](src/examples/ghost_log_toy/server.rs).

With an installed Verus binary and its matching Rust toolchain, run this from the repository root:

```bash
VERUS_BIN=/absolute/path/to/verus
"$VERUS_BIN" --crate-type=lib --num-threads 4 src/lib.rs \
  --verify-only-module examples::ghost_log_toy::model \
  --verify-only-module examples::ghost_log_toy::image \
  --verify-only-module examples::ghost_log_toy::server \
  --verify-only-module examples::ghost_log_toy::path
```

This checks four example modules against their dependencies' contracts. The
[guide](docs/ghost-log/verification-guide.md#2-run-a-small-example-then-follow-a-full-case-study)
records a tested toolchain and result at a specific revision, then walks through a complete case study.
Toolchain requirements and verification commands vary across cases; a targeted example run does not
check the entire library or repository.

To apply the method to your own system, follow the [step-by-step guide](docs/ghost-log/verification-guide.md).
It covers choosing a spec, preserving behavior during porting, reusing the library, proving the
contracts, and assembling the material for human review.

## Case studies

These artifacts are present on `main`. Each proof applies to its documented component, configuration,
and environment contracts. The case records distinguish established results from ongoing extensions.

| System | Component and proof focus | Documentation |
|---|---|---|
| raft-rs | Raft core, membership, snapshots, recovery, and safety/read-output composition | [Overview and status](docs/ghost-log/raftrs/roadmap.md), [scope](docs/ghost-log/raftrs/gate.md) |
| Mako | Rust Raft core in a separate crate, with node certificates and safety composition | [Overview and status](docs/ghost-log/mako/roadmap.md), [host contract](docs/ghost-log/mako/host-contract.md) |
| libp2p-kad | Routing, lookups, records, providers, and maintenance; the current port includes documented fixes | [Overview and status](docs/ghost-log/libp2p/roadmap.md), [fixes](docs/ghost-log/libp2p/fixes.md) |
| Timely | Progress tracking and composed frontier safety | [Overview and status](docs/ghost-log/timely/roadmap.md), [scope](docs/ghost-log/timely/gate.md) |
| OpenRaft | Engine/carrier refinement with per-step coupling, I/O matching, and certified logs, plus composed safety; two reproduced defects remain as excluded points | [Overview and status](docs/ghost-log/openraft/roadmap.md), [coupling](docs/ghost-log/openraft/coupling.md) |
| smoltcp | TCP socket refined against an RFC 9293 endpoint spec, with robustness against any peer and two-endpoint byte-stream safety | [Overview and status](docs/ghost-log/smoltcp/roadmap.md), [coupling](docs/ghost-log/smoltcp/coupling.md) |

For detailed scope, source locations, porting evidence, and findings, see the
[case-study index](docs/ghost-log/README.md#4-case-studies).

## Proofs people can review

A successful verification run establishes the stated theorem under its assumptions. Reviewers still
need to check that the spec expresses the intended behavior, that views and bindings describe the
implementation, and that the scope and trusted contracts are appropriate.

The case studies collect these definitions in `surface/` directories and publish audit indexes.
Start with [raft-rs's audit surface](docs/ghost-log/raftrs/audit-surface.md) and the
[review procedure](docs/ghost-log/verification-guide.md#10-give-reviewers-a-single-starting-point).
This gives reviewers a consistent entry point without requiring them to reconstruct every
machine-checked derivation.

## Repository map

| Location | Contents |
|---|---|
| [docs/ghost-log/](docs/ghost-log/README.md) | Method, verification guide, case-study evidence, and research notes |
| [src/protocol/](src/protocol/) | Shared `ghost_log_*.rs` library, protocol instances, specifications, and safety proofs |
| [src/ports/](src/ports/) | Implementation ports, coupling proofs, I/O bindings, and review definitions |
| [src/examples/ghost_log_toy/](src/examples/ghost_log_toy/mod.rs) | Small example using the shared library |
| [Contract experiments](experiments/ghost-log/contract-example/README.md) and [ticket experiments](experiments/ghost-log/single-action-close/README.md) | Focused framework experiments with source and reproduction commands |
| [transpiler/](transpiler/) | The inherited tla-rs code generator, TLA+/Verus translation, and model-checking tools |
| [csharp/](csharp/) | Networking and service runtime from the tla-rs foundation |

## Contributing

Follow [AGENTS.md](AGENTS.md) and the [verification guide](docs/ghost-log/verification-guide.md).

- Reuse existing library interfaces and lemmas before adding another proof mechanism.
- Preserve executable behavior when porting; record compatibility adaptations and intentional fixes separately.
- Report proposed spec changes with their rationale and effect on the claimed properties.
- Keep the review definitions, supported scope, and trusted assumptions explicit.
- Do not hand-edit files under `src/generated/`. Change the source or generator and regenerate.
- Report verification commands, toolchain versions, revisions, and coverage with each result.

## Origins and related tooling

This repository grew out of tla-rs, a Rust/Verus implementation of ideas from
[IronFleet](https://github.com/microsoft/Ironclad/tree/main/ironfleet) and
[AutoMan](https://github.com/stonysystems/automan). It retains the spec-to-code transpiler,
protocol examples, model-checking tools, and C# runtime developed along that path.

The original workflow is documented in the [tla-rs overview](docs/tla-rs-overview.md) and
[The tla-rs Book](docs/tla-rs-book.md), including code generation, installation, and running services.

Parts of the native I/O, Verus utilities, marshalling, FFI, and C# runtime were adapted from
[IronKV](https://github.com/verus-lang/verified-ironkv).

## License

[MIT](LICENSE). See the notices retained in imported source files for their attribution and licenses.

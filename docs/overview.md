# ReFlex: how it works, what to review, where things are

This page holds the detail the [README](../README.md) leaves out. The paper is the full account of the
method; the [project overview](ghost-log/README.md) and the
[verification guide](ghost-log/verification-guide.md) are the working references.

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

The [project overview](ghost-log/README.md) explains the method;
the [contract framework](ghost-log/theory/contract-framework.md) gives the proof rules.

## What a person reviews

A verified theorem holds under its assumptions. Whether it is the right theorem is a human question:

- the **spec** and the properties proved of it;
- the **views** from concrete state and wire messages to spec state and messages;
- the **trusted contracts**: network, storage, clock, codecs, and the host's call sequence;
- the **scope**: features and paths outside the proof;
- the **port ledger**: every line that differs from upstream.

Each case collects these in a `surface/` directory and an audit index. Start with
[raft-rs's audit surface](ghost-log/raftrs/audit-surface.md) and the guide's
[review procedure](ghost-log/verification-guide.md#10-give-reviewers-a-single-starting-point).

## Scope and limits

- The proofs are about **safety**. Liveness needs a separate argument.
- A proof covers the **ported component**, not the whole system. Engines, transports and hosts enter
  as stated contracts; if a host breaks one, the theorem does not apply.
- Port ledgers and differential tests are evidence that the port matches upstream. They are not a
  proof of equivalence.
- Shared-memory concurrency is verified where a case models it (TiKV's latches and scheduler). The
  framework does not cover arbitrary concurrent Rust.

## Repository map

| Location | Contents |
|---|---|
| [`src/protocol/ghost_log_*.rs`](../src/protocol/) | The shared library: log handle and permissions, tickets, I/O records, persistence, composition, run model |
| [`src/protocol/<Proto>/`](../src/protocol/) | Specs and their safety proofs (Raft, RaftOR, TiKV, Tcp, Kademlia, Timely, Quic, Delta, Qdrant) |
| [`src/ports/<case>/`](../src/ports/) | Ported implementations with their coupling, I/O bindings and top theorems |
| [`src/examples/`](../src/examples/) | The toy append service and a two-node relay |
| [`docs/ghost-log/`](ghost-log/README.md) | Method, guide, agent playbook, per-case records (roadmap, coupling, port audit, findings, fixes) |
| [`scripts/`](../scripts/) | Local CI, lints, negative controls, upstream fetch scripts, measurement |
| [`third_party/`](../third_party/) | Pinned upstream revisions |
| [`experiments/ghost-log/`](../experiments/ghost-log/) | Small focused experiments on the proof rules |
| [`transpiler/`](../transpiler/), [`csharp/`](../csharp/) | The spec-to-code generator and runtime inherited from tla-rs |

## Origins

This repository was `stonysystems/tla-rs` (the old address redirects here), and everything tla-rs held
is still here and verifies in the same crate: its specifications, protocol examples, proofs and tools
are described in the [tla-rs overview](tla-rs-overview.md) and
[*The tla-rs Book*](tla-rs-book.md).

ReFlex grew out of tla-rs, which brings the methodology of two verified-systems projects to Rust and
Verus: [IronFleet](https://doi.org/10.1145/2815400.2815428)
([code](https://github.com/microsoft/Ironclad/tree/main/ironfleet)), whose specifications, proofs and
runtime structure are ported to Verus, and [AutoMan](https://doi.org/10.1145/3731569.3764822)
([code](https://github.com/stonysystems/automan)), whose specification-to-implementation workflow is
reimplemented as a Rust/Verus transpiler. The transpiler, the protocol examples and the C# runtime come
from that line. Parts of the native I/O, marshalling and runtime were adapted from
[IronKV](https://github.com/verus-lang/verified-ironkv).

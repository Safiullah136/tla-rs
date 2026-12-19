# ReFlex: how it works, what to review, where things are

This page has the details that the [README](../README.md) leaves out. The paper describes the method
in full. For day-to-day work, use the [project overview](ghost-log/README.md) and the
[verification guide](ghost-log/verification-guide.md).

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

1. Port the code. We change only what Verus rejects and record each change.
2. Record effects in a ghost log. Before the first effect of a step, the proof fixes a *permission*,
   which names the spec action, its writes in order, and its messages. Every write and message
   recorded after that must be the next one the permission allows.
3. Match the log to the code. Replaying the log gives the concrete state (StateMatch), and the
   messages the host sent and received are the ones in the log (IOMatch).
4. Compose the nodes. The logs of all nodes together form one behavior of the distributed spec, and
   the spec's safety is proved once.

The [project overview](ghost-log/README.md) explains the method in more detail, and the
[contract framework](ghost-log/theory/contract-framework.md) gives the proof rules.

## What a person reviews

Verus checks that the theorem follows from its assumptions. It cannot check that the theorem and
the assumptions are the ones you want, so a person has to review the following:

- the spec, and the properties proved of it;
- the views that map concrete state and wire messages to spec state and spec messages;
- the trusted contracts for the network, storage, clock and codecs, and for the order in which the
  host calls the component;
- the scope, meaning the features and code paths that the proof leaves out;
- the port ledger, which lists every line that differs from upstream.

Each case collects these in a `surface/` directory and an audit index. A good place to start is
[raft-rs's audit surface](ghost-log/raftrs/audit-surface.md) and the guide's
[review procedure](ghost-log/verification-guide.md#10-give-reviewers-a-single-starting-point).

## Scope and limits

- The proofs are about safety. We do not prove liveness.
- A proof covers the ported component and does not cover the whole system. Storage engines,
  transports and hosts appear as stated contracts, and the theorem does not apply to a host that
  breaks one of them.
- The port ledgers and differential tests give evidence that the port matches upstream, but we do
  not prove the two equivalent.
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
| [`transpiler/`](../transpiler/), [`runtime/`](../runtime/) | The spec-to-code generator and native runtime inherited from tla-rs |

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
reimplemented as a Rust/Verus transpiler. The transpiler, the protocol examples and the native runtime come
from that line. Parts of the native I/O, marshalling and runtime were adapted from
[IronKV](https://github.com/verus-lang/verified-ironkv).

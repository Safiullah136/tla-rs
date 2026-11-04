# Round 8: high-impact production systems for the last four case studies (2026-11-03)

The paper's case table has six systems (raft-rs, OpenRaft, TiKV's transaction layer, smoltcp, rust-libp2p
Kademlia, Timely). The goal is ten before the OSDI '27 paper deadline (2026-12-08), so four more. The user set the
rules for this round on 2026-11-03:

- production systems only (Mako stays out of the table);
- impact comes first;
- lock-based concurrency is supported now, as in TiKV's concurrent host, and any safe Rust is acceptable, including a
  small amount of `unsafe` that can be rewritten as safe code;
- quinn-proto, delta-rs and rumqttc are accepted candidates.

A new case has about three weeks for the port, the spec, our own safety proof, the refinement, the bug hunt and a
performance comparison. That bounds the core at a few thousand lines and the spec proof at one to two weeks.

Nothing in this round was built or run. Every bug lead was read in the code, not reproduced. Each slice file pins
the commits it measured.

| File | Slice |
|---|---|
| `data-systems.md` | Databases, storage, table formats, streaming, durable execution; delta-rs phase 0 (§3) |
| `network.md` | Production network-protocol cores; quinn-proto phase 0 (§3), rumqttc phase 0 (§4), a shared credit-flow-control spec (§2) |
| `coordination.md` | Coordination, membership, gossip, cluster control; spec reuse (§3) |

## 1. Phase 0 of the accepted candidates

| Candidate | Verdict | Core | Why |
|---|---|---|---|
| quinn-proto streams + flow control | go | 2,039 lines + 414 of range sets; 2 trivial `unsafe` | Four 2026 advisories fall in scope (GHSA-53rm, GHSA-465w; GHSA-4w2j and GHSA-qfwj are memory DoS only). #2650's STOP_SENDING half is open at HEAD. Release 0.11.19 still double-credits a reset stream on a later `stop()` (fixed on main by `6c69f9f4`, 2026-10-26). Risk: the `Chunks` reader credits flow control in `Drop` |
| delta-rs commit loop + conflict checker | go | 2,036 lines; no `unsafe`, locks or atomics; async, but sequential object-store calls | `PROTOCOL.md` gives five properties; #3665 is open and half fixed; #3622 was in the Python binding (not evidence for the core). Leads D1 (ambiguous conditional PUT commits a blind append twice) and D2 (table-creation race skips conflict checks). Outside contributors are auditing the checker now, so witness early |
| rumqttc | conditional go | v4 `state.rs` 883, v5 1,016 (physical) | Both earlier violations are still at HEAD; #1060 unfixed, fix PR #1075 unmerged. But upstream has had no commit for six months and only one named production user (thin-edge.io) was found |

## 2. New candidates across the three slices

Ordered by our judgement of impact and three-week feasibility together.

| # | Candidate | Domain | Impact | Core | Bug evidence | Verdict |
|---|---|---|---|---|---|---|
| 1 | **kube-rs `kube-runtime`** (watcher, reflector `Store`, controller runner) | cluster control plane | kube 24.6M recent downloads; CNCF Sandbox; adopters AWS, Datadog, Buoyant (Linkerd), Materialize, Vector. Anvil (Verus, OSDI'24) runs on its `Controller` and trusts it | 1.75K; `Store` is an `RwLock` with one writer | #2110 (2026-10-06): in streaming-list mode the store kept deleted objects after a broken initial stream; fixed by #2118, released in 5.0.0 on 2026-11-01, so 4.2.0 is a known affected version | yes |
| 2 | **Qdrant `ConsensusStateMachine`** (cluster metadata), on raft-rs | vector database | 35.4K stars; Tripadvisor, HubSpot | 2,640 pure lines: no async, locks, atomics or `unsafe` | #11199, #10885/#10887, open replay-test failure #10894, the snapshot-index lead at HEAD. Became the apply path on `dev` on 2026-10-23 (#11254); **no release ships it yet** (v1.20.0 is 2026-10-22). Our raft-rs proof sits underneath | yes |
| 3 | **tungstenite** WebSocket core | networking (web) | 117.7M recent; axum `ws`, warp, poem | 2,061; sequential `&mut self`; 5 `unsafe` lines (PR #576 removes them) | five open core PRs with reproducers for RFC 6455 violations (findings would be "known") | yes |
| 4 | **Restate `sdk-shared-core`** | durable execution | Restate 4.65K stars; TS SDK 1.3M/month on npm | 4,090 pure lines | #99/#101 (2026-10-27): a second delivery of a named signal lost the first, also on replay | yes |
| 5 | **chitchat** (Quickwit gossip) | membership | Quickwit (Datadog; Binance at 1.6 PB/day) pins `eaa921d3` | 2,052; synchronous core behind a host mutex | #110 (a deleted key resurrects after GC) reproduced in round 7, unfixed, in Quickwit's current pin | yes |
| 6 | **Firecracker virtio-vsock** (+ rust-vmm vhost-device-vsock as a second, independent implementation) | virtualization | Firecracker 37.8K stars | 1.5K; 6 `unsafe` | vhost-device TX-ring bug delivered duplicate bytes | yes |
| 7 | **h2** streams + flow control | networking (HTTP/2) | 213.6M recent; under hyper, reqwest, tonic, pingora, linkerd2-proxy, Deno | 5,018 behind one coarse `Arc<Mutex<Inner>>` | #977 (END_STREAM lost on GOAWAY/EOF, 2026-10), #968; a release-mode "negative window" assert | stretch |
| 8 | **rustls TLS 1.3 client handshake** (0.23) | security protocol | 264.7M recent | 4.7K; `forbid(unsafe)`; `Box<dyn State>` | RUSTSEC-2026-0285; outside reviewers close leads within weeks | stretch |
| 9 | **iroh-gossip** (HyParView + Plumtree) | gossip | iroh 12.9K stars; Delta Chat | 2,560 sans-IO | 2026-10 fix wave (#161, #191, #207, #217); authors now check invariants in tests | yes, lower impact |
| 10 | **tikv/client-rust** | transactions (client half) | modest (TiKV's official clients, SurrealDB fork) | 3.1K, async | #555, #556, #561, #547; open #497 | yes, but reads as the TiKV case's other half |

Also ranked in the slice files: Materialize persist (stretch; strongest bug record, BSL), tikv/raft-engine (stretch;
group commit + recovery), SlateDB (stretch), Temporal sdk-core (largest reach, but a 7.1K macro DSL), Fuchsia
netstack3 TCP (would reuse our RFC 9293 spec; stretch), quiche (only as a second refinement of a QUIC spec),
WireGuard (OwlC, USENIX Security 2025, already verified its handshake and transport routines in Verus).

## 3. Observations

- No production Rust Raft implementation exists besides raft-rs and openraft; the others are hosts.
- One credit-flow-control spec could cover QUIC, HTTP/2 and vsock (`network.md` §2): reuse across protocols, with
  less padding risk than several QUIC stacks.
- Four round-7 leads were closed by others within a month (the rustls ECH ordering lead became GHSA-vp88). Leads go
  stale fast; witness early.
- Neon's public repository is effectively frozen (12 commits since 2025-08).

## 4. Recommendation (for the user's decision)

The six existing domains are consensus, transactions, networking, P2P and dataflow. quinn-proto and delta-rs pass
phase 0. For the other two slots, kube-runtime (cluster control plane, high impact, a fresh released bug and a direct
link to Anvil's trusted base) and Qdrant's `ConsensusStateMachine` (stacked on our raft-rs proof) add new domains and
the most impact. rumqttc passes phase 0 only conditionally (no upstream activity for six months, one named
production user) and is the first backup, with tungstenite and Restate behind it.

**Decision (user, 2026-11-03).** The four new cases are quinn-proto, delta-rs, kube-runtime and Qdrant's
`ConsensusStateMachine`, as recommended. rumqttc, tungstenite and Restate are the backups, in that order. The plan,
pins, first witnesses and schedule are in `../../selection.md` §0.1.

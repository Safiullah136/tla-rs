# smoltcp: RFC-based safety, source fidelity, and counterexamples

Started 2026-10-06 on branch `work/smoltcp`. Selection provenance:
[smoltcp survey](../case-studies/survey/smoltcp.md).

## Result

**The prove-or-find study is complete. The universal RFC-refinement target is
refuted, not proved.** The independent model proves conditional byte-prefix
safety. The decoded port preserves four native counterexamples rather than
changing source behavior or weakening the model to hide them.

The two obligations remain distinct:

- **Protocol target:** every socket transition refines the selected RFC 9293 /
  RFC 5961 safety profile. Four actual counterexamples refute this target.
- **Source bridge:** the decoded port executes the pinned socket/storage
  decisions. Source contracts verify, and differential replay matched all
  compared snapshots in 51 scenarios / 1,337 commands. This is finite fidelity
  evidence, not a proof that every original Rust execution equals the port.

The two-endpoint theorem applies to legal/refined histories with actual returned
bytes and prior-emission provenance. **Native end-to-end byte-stream safety is
not a corollary**, because universal native refinement has not been established.

## Acceptance gates

| Phase | Delivered result | Status |
|---|---|---|
| T0 | Read-only source pin; synchronous socket boundary; ownership, clock, serial-domain, dispatch, emission, and scheduling contracts | Complete |
| T1a | Independent RFC-based state/segment model, ACK and receive guards, storage invariants, and parameterized byte-prefix proofs | Complete |
| T1b | Separate SYN/FIN sequence slots; current-frontier receive epoch; SYN protection before window rejection; stale ACK retains acceptable text; selected reset protection | Complete |
| T2 | Runnable decoded `accepts` / `process` / `dispatch` and application/control APIs; ring storage; four-descriptor assembler; serial arithmetic; source-to-port ledger | Complete |
| T3 | Erased actual-I/O journal, physical representation, verified `send` / `recv` records, positive transmitted-ACK / in-order-data guards, and four failed-refinement guards | Complete: target refuted |
| T4 | Two-endpoint legal-history prefix theorem and actual native/port differential replay, including wraparound and adversarial reorder/overlap | Complete, conditional theorem |
| T5 | Native witnesses, #851 fixed control, four inverted-proof negative controls, and reproducible evidence/tooling | Complete |

The model is not decoded from smoltcp's catch-all decisions. In particular, a
synchronized SYN requires the selected challenge behavior; silent drop is not
introduced as a model exception. Reset mitigation is an explicit profile
choice, not an unconditional RFC 9293 requirement.

## Findings at the pin

| Trace | Native and port decision | Independent requirement |
|---|---|---|
| Synchronized SYN ([#815](https://github.com/smoltcp-rs/smoltcp/issues/815)) | Silent drop in ESTABLISHED | Selected RFC 5961 SYN protection: challenge ACK |
| Non-exact in-window RST | Close connection | Selected RFC 5961 reset protection: challenge ACK, retain connection; this mitigation is optional in RFC 9293 |
| ACK of queued, unsent `abc` | Dequeue bytes and advance UNA / transmit cursor before dispatch | ACK above SND.NXT must not acknowledge merely queued bytes |
| Text after received FIN | Buffer and return `abc` in CLOSE-WAIT | Ignore segment text after FIN in CLOSE-WAIT |

**[#851](https://github.com/smoltcp-rs/smoltcp/issues/851) is fixed at this pin:**
the listener rejects RST ownership and remains LISTEN. Historical findings are
not treated as current defects. Zero, wraparound, and both directions of the
half-space serial tie are exercised; the honest-order proof explicitly excludes
the tie and source panic-prone arithmetic outside the written domain.

See [boundary-study.md](boundary-study.md) for complete traces, primary RFC
citations, controls, and classification. A transition counterexample alone does
not prove corruption of an honest two-peer stream.

## Recorded verification

Tested toolchain: Verus `0.2026.08.30.b432e82`, Rust `1.97.1`.

| Executed check | Observed result |
|---|---|
| Integrated model / core / coupling with `--no-cheating` | **132 verified, 0 errors** |
| Port-only source contracts with `--no-cheating` | **76 verified, 0 errors** |
| Negative controls | Real baseline verifies; **all four** inverted refinement claims fail at their postconditions |
| Verified executable versus actual native pin | **51 scenarios / 1,337 commands**, all compared snapshots equal |

[native-evidence.json](native-evidence.json) records source hashes and full
witness snapshots, including the unsent queue before/after and the post-FIN
application read. Verification uses independent per-function solver contexts;
no trusted proof bodies or assumed source specifications close these results.

Reproduce from the repository root:

```bash
VERUS=/path/to/verus scripts/verify_smoltcp.sh --no-cheating
/path/to/verus src/ports/smoltcp/driver.rs --num-threads 1 --no-cheating --multiple-errors 40
python3 scripts/bench/smoltcp/controls.py --verus /path/to/verus
python3 scripts/bench/smoltcp/conformance.py --verus /path/to/verus \
  --output /tmp/smoltcp-conformance.json
```

## Pin and claim boundary

Native source: [`smoltcp-rs/smoltcp@87b463f50c15f30e4cd2e2725a3bcd5cb883e4d9`](https://github.com/smoltcp-rs/smoltcp/tree/87b463f50c15f30e4cd2e2725a3bcd5cb883e4d9),
recorded in `third_party/smoltcp.lock`. The source export is not modified. The
runner prepares a disposable pinned checkout and adds only observation code.

Exercised features:
`std,medium-ip,proto-ipv4,socket-tcp,assembler-max-segment-count-4`.
The proof boundary uses one synchronous owner, fixed RX/TX capacities, bounded
unscaled windows/payloads, bounded timer arithmetic, and decoded IPv4 segments.
No async, congestion-control, timestamps/window-scale negotiation, offload,
wire-codec/checksum, interface-routing, or crash/restart claim is made.

The port keeps the source's retransmission cursor, which may rewind; the model
history separately records previously emitted stream extent. A returned TX
reply descriptor must be consumed before later buffer mutation. Loss,
duplication, and reordering select prior same-incarnation emissions; arbitrary
payload forgery and fairness are outside the prefix theorem.

Artifacts and precise contracts:

- [model-plan.md](model-plan.md): independent model, physical I/O checkpoints,
  erased journal, positive/negative guard cells, and conditional composition.
- [port-audit.md](port-audit.md): source-to-port transformations, storage and
  allocation decisions, supported options, and excluded fidelity claims.
- [boundary-study.md](boundary-study.md): native findings, source hashes,
  mechanism contracts, negative controls, and measured evidence.

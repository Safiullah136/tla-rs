# MQTT: bytebeamio/rumqtt (`rumqttc` client state machine; `rumqttd` broker)

Surveyed 2026-09-29. Clone: `repos/rumqtt` (depth 1, HEAD e886a788, 2026-05-01).

## Identity
| | |
|---|---|
| URL | https://github.com/bytebeamio/rumqtt |
| Stars / last push | 2171 / 2026-05-01 (`gh api repos/bytebeamio/rumqtt`) |
| crates.io | `rumqttc` 8,593,870 total / 2,019,726 recent; `rumqttd` 709,812 / 112,569 (crates.io API) |
| Reverse deps | `rumqttc` 207 crates (`/reverse_dependencies` meta.total) |
| Maintenance | Slowing. Last commit 2026-05-01, previous 2025-11-21. An active fork `thehouseisonfire/rumqtt` publishes `rumqttc-next` (175,900 total / 136,959 recent downloads, pushed 2026-09-29). Open state-machine bugs from July 2026 have no maintainer response. |

## Core and shape
- The core is `rumqttc/src/state.rs` (`MqttState`, MQTT 3.1.1) and `rumqttc/src/v5/state.rs` (MQTT 5). Both are sans-IO: `handle_outgoing_packet(Request) -> Result<Option<Packet>>` and `handle_incoming_packet(Incoming) -> Result<Option<Packet>>`, and they push `Event`s into a `VecDeque`. The async `EventLoop` in `eventloop.rs` (7 `async fn`, 27 `.await`) owns the socket and calls into `MqttState`, so it counts as host.
- Size without the inline test module (cut at the first column-0 `#[cfg(test)]`, then `cloc`): **v4 361 LOC, v5 521 LOC.** File totals are 654 and 760.
- Shape of the v4 core (non-test part, `out/transport/shape.sh`): async_fn 0, await 0, tokio 0, unsafe 0, atomic 0, Mutex 0, unwrap 0, panic-family 1, dyn 0. v5 is the same except for 1 unwrap.
- State: `outgoing_pub: Vec<Option<Publish>>` indexed by pkid, `outgoing_rel` and `incoming_pub` (`FixedBitSet`), `inflight`, `last_pkid`, `collision: Option<Publish>`, plus ping bookkeeping. `Instant::now()` is called inside `handle_incoming_packet` for keep-alive. In Verus it would sit behind a trusted clock.
- For the whole crate (`rumqttc/src`, 10,758 LOC): async_fn 51, await 99, tokio 18, unsafe 0.
- Broker (`rumqttd/src`, 10,315 LOC): async_fn 50, await 87. Its router (`router/`, 2,701 LOC) is a synchronous single-thread loop fed by flume channels (0 async, 2 atomic lines, 7 Mutex lines). A second-phase target at most.

## Safety properties (crisp, from normative statements)
1. **Packet-identifier uniqueness** [MQTT-2.3.1-2]: a new SUBSCRIBE, UNSUBSCRIBE or QoS>0 PUBLISH gets a pkid that is not in use. A pkid is in use until the flow finishes: PUBACK for QoS 1, PUBCOMP for QoS 2, SUBACK/UNSUBACK for the others.
2. **QoS 2 exactly-once delivery to the receiver's application** [MQTT-4.3.3-2]: until PUBREL arrives, a re-sent PUBLISH with the same pkid is answered with PUBREC and is not delivered again.
3. **QoS 1/2 sender obligations**: an unacknowledged PUBLISH or PUBREL is kept and re-sent on session resumption [MQTT-4.4.0-1]. After PUBREC, only PUBREL is sent for that pkid [MQTT-4.3.3-x].
4. **Inflight accounting**: `inflight` equals the number of unfinished QoS>0 flows. This is the property that #1060 violates.

## Bugs witnessed by this survey
I appended two unit tests to `state.rs` in the scratch clone, ran `cargo test --lib survey_probe`, then removed them (saved as `out/transport/rumqttc_probe_tests.rs`). **Both fail on HEAD e886a788:**
- **Probe 1, pkid reuse during a QoS 2 flow.** Setup: max_inflight=3; PUBLISH QoS2 (pkid 1), then QoS1 (pkid 2) and QoS1 (pkid 3); PUBREC(1) arrives, then PUBACK(2) and PUBACK(3). `inflight` is 1 < 3, so the event loop admits a new request. The next QoS1 PUBLISH **gets pkid 1 while `outgoing_rel` still holds 1**, i.e. PUBREL(1) has not been completed. The cause is that `outgoing_publish` checks for collisions only in `outgoing_pub[pkid]`, which PUBREC has already emptied. This violates [MQTT-2.3.1-2]. A Method-B broker still holding pkid 1 may treat the new message as a duplicate, so it could be lost.
- **Probe 2, QoS 2 duplicate delivery.** An incoming QoS2 PUBLISH pkid 5, followed by its DUP retransmission before PUBREL, produces **2 `Event::Incoming(Publish)`** for the application. The cause is that `handle_incoming_packet` pushes the event before looking at `incoming_pub`. This violates [MQTT-4.3.3-2].
- I found no existing issue for either (searches: `repo:bytebeamio/rumqtt qos2 OR "exactly once" OR duplicate OR pubrel OR pkid`, 79 hits; `"qos 2" duplicate`; `reuse OR outgoing_rel OR incoming_pub OR dup`). The closest is #1057 (subscribe/unsubscribe pkid reuse).

## Bug signal (existing issues)
- `label:bug` gives 5 issues (2 open) out of 368 total. The label is barely used, so it understates the problem. State-machine issues filed in 2026 and still open:
  - #1057 "Subscribe/unsubscribe packet ids can be reused while still unacknowledged … spec violation" (2026-07-09)
  - #1056 "`MqttState::clean()` does not clear `collision` — permanent reconnect livelock" (2026-07-09); fix PR #1058 open
  - #1060 "MQTTv5 inflight counter leak on PUBREC failure" (2026-07-14)
  - #664 "Handling PubRel when reconnecting to existing session" (2023-07-22, open). Cause: `clean()` wipes `incoming_pub`, so a resumed session's PUBREL is rejected as unsolicited. The same wipe also re-opens duplicate delivery after reconnect.
  - #1054 "Several MQTT v5.0 … Compliance Issues" (2026-06-21, mostly the broker)
- No RustSec advisories (`advisory-db/crates/rumqttc` does not exist).

## Spec availability
- Normative text: OASIS MQTT 3.1.1 and 5.0, with numbered normative statements `[MQTT-x.y.z-n]`. These work as B-row anchors the way RFC 9293 does for smoltcp.
- Formal models:
  - Aziz, "A Formal Model and Analysis of the MQ Telemetry Transport Protocol" (ARES 2014; journal version "A formal model and analysis of an IoT protocol", Ad Hoc Networks (Elsevier), year not checked). A timed message-passing process algebra. QoS 0/1 are correct; **QoS 2 is "prone to error and at best ambiguous"** around duplicate handling.
  - Houimli et al., "Formal specification, verification and evaluation of the MQTT protocol in the Internet of Things" (2017, UPPAAL timed/probabilistic automata).
  - "Formal Specification and Verification of MQTT Protocol in PlusCal-2" (Wireless Personal Communications 2021, TLA+/PlusCal, safety + liveness).
  - Rodríguez, Kristensen, Rutle, "Formal Modelling and Incremental Verification of the MQTT IoT Protocol" (ToPNoC 2019, Coloured Petri Nets).
  - All are bounded model checks of the protocol, not of this code.
- Prior verification or fuzzing of rumqttc itself: none found.

## Effort and blocker
- **Port:** about 0.4K LOC for v4, plus 0.5K for v5. `Publish` payloads are `Bytes`; the codec (`mqttbytes`) is trusted.
- **Spec:** an abstract per-session QoS spec (client + broker + lossy, reconnecting transport), small and model-checkable.
- **Composition:** client and broker nodes. The broker could be an abstract environment node, or later the synchronous `rumqttd` router.
- **Rough size:** 2-4 weeks for v4 and the QoS 1/2 properties. The ghost-log proofs are easy because each handler is one short match arm.
- **Biggest blocker:** the headline guarantee depends on reconnect and session persistence semantics, which `clean()` currently gets wrong. So the proof needs a fix or an explicit B-row, and ideally upstream engagement, while upstream is quiet. A secondary risk is that the core is small, so the case study may read as "easy".

## Verdict: **Recommended**
Best fit of the slice: a sans-IO handler with zero async, unsafe or atomics, a crisp normative safety property (pkid uniqueness, QoS 2 exactly-once), and real influence (8.6M downloads, 207 dependent crates). Four open 2026 state-machine bugs, plus two more this survey witnessed, show the method would find real violations. Main caveats are maintainer inactivity and the small core size. Doing v4 and v5 together, plus the broker's sync router, would give a meatier study.

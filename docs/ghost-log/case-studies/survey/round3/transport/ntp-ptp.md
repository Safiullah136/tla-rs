# NTP / PTP: pendulum-project/ntpd-rs (`ntp-proto`) and pendulum-project/statime

Surveyed 2026-09-29. Clones: `repos/ntpd-rs`, `repos/statime`.

## Identity
| | ntpd-rs | statime |
|---|---|---|
| Stars / last push | 1147 / 2026-09-29 | 318 / 2026-09-28 |
| crates.io | `ntp-proto` 67,308 / 12,635 (6 reverse deps); `ntpd` 62,957 / 5,861 | `statime` 1,828,184 total / 37,054 recent (1 reverse dep) |
| Users | **Let's Encrypt production** (letsencrypt.org/2024/06/24/ntpd-rs-deployment). **Ubuntu** announced ntpd-rs as the future default time sync client and server: testing in 26.10, target default 27.04, replacing chrony, linuxptp and gpsd (Trifecta Tech Foundation blog; Phoronix; OMG! Ubuntu, 2026-03/07). | Deployed in PTP experiments; production users not determined. |
| Note | The ntpd-rs repo now also contains `statime-algo`, `statime-base`, `statime-wire`, `statime-netptp` and `statime-csptp` (the merged NTP+PTP daemon for Ubuntu). | The standalone statime repo is still active. |

## Core and shape
- **ntp-proto** is 15,028 LOC in total.
  - Protocol per source: `source.rs` ≤1,422 LOC, with `handle_timer()` and `handle_incoming(...)` returning action iterators. `system.rs` is 187.
  - The rest is NTS key exchange (`nts/` 4.7K), packet codec (`packet/` 5K) and the server (1.5K).
  - Shape of source.rs + system.rs + cookiestash.rs: async 0, **tokio 3** (`tokio::time::Instant` inside `current_request_identifier`), unsafe 0, Mutex 12 lines.
  - Whole crate: async_fn 38, await 166 (NTS-KE over TLS is async).
- **Clock selection and filtering** moved to `statime-algo` in the ntpd-rs repo: `filter.rs` 2,269 lines, `estimator.rs` 1,366, `matrix.rs` 543. This is Kalman-filter floating-point code; confidence-interval intersection is at `filter.rs:882-910`.
- **statime** (`statime/statime/src`, 9,095 LOC):
  - BMCA (`bmc/`, 1,020 LOC) plus port state machine and instance (`port/`, `ptp_instance.rs`): 2,390 non-test LOC.
  - Shape: async 0, unsafe 0, atomic 6 lines, Mutex 6 lines (whole crate). A sans-IO port API: `handle_event_receive`, `handle_general_receive`, `handle_*_timer`, `start_bmca`/`end_bmca` (`port/mod.rs:341-539`).

## Safety properties (honest assessment)
- **NTP.** The crisp but small property is per-source anti-replay and association: a response is accepted only if its origin timestamp equals the outstanding request identifier, and at most once (`current_request_identifier` is cleared after acceptance, `source.rs:558-653`; RFC 5905 §8 "bogus/duplicate" tests; RFC 8915 NTS unique-identifier). A second one is NTS cookie non-reuse: each cookie is used once, for unlinkability.
- The substantive NTP correctness claim is the clock-selection intersection. It is **numerical** (floating-point Kalman filter and confidence intervals). Stated as "the selected time lies in the intersection of a majority of truechimers' intervals" it is a real invariant, but it is about float arithmetic, which Verus supports poorly, and it is not a distributed protocol property.
- **PTP (IEEE 1588).** BMCA is a deterministic comparison, and the port state machine follows IEEE 1588-2019 §9.2. The distributed property "at most one grandmaster" is **not** a safety invariant: it holds only after convergence and can fail transiently by design. What remains is local FSM conformance and sequence-id matching of Sync/Follow_Up and Delay_Req/Resp.

## Spec
- RFC 5905 (NTPv4) and RFC 8915 (NTS). IEEE 1588-2019 is paywalled.
- Formal work: I did not survey NTP/PTP model-checking literature in depth, and found none on this code. ntpd-rs has fuzz targets (`ntpd-rs/fuzz`). I did not check whether it has had a security audit.

## Bug signal
- ntpd-rs `label:bug`: 6 of 416 issues, all operational. Examples: #1860 "ntp-ctl force-sync crashes", #1778 "Single-threaded time synchronization performance regression", #956 "NTS spawning floods connection attempts", #132 "Exceeding panic threshold does not cause proper termination".
- statime: 0 labelled bug of 61. #750 "Slave-only assert" (open); latest commit (2026-09-01) "Remove false-positive debug assert hits against normative behavior".
- No RustSec advisories for `ntp-proto`, `ntpd` or `statime`.

## Verdict
- **ntpd-rs: No.** High-profile users (Let's Encrypt, Ubuntu) but the wrong property type. The per-source anti-replay check is a few dozen lines, and the real correctness content (selection and filtering) is numerical estimation, not a protocol state machine.
- **statime: No / weak Optional.** Clean sans-IO shape, but PTP's safety story is local FSM conformance. Its only distributed property (single grandmaster) is convergence and liveness, which the method does not prove.

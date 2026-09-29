# Quick assessments (infra / embedded slice), 2026-09-29

Counts: `notest.py` = `cloc` code lines after stripping `#[cfg(test)] mod` blocks; shape =
async fn / .await / unsafe / atomic / Mutex|RwLock (`shape.sh`, comment lines excluded). Stars from
`gh api repos/o/r`, downloads from the crates.io API (total / recent).

| Candidate | Stars; downloads | Core measured | Shape | Property | Verdict and reason |
|---|---|---|---|---|---|
| **rust-embedded-community/usb-device** (5d6c437) | 531★ (push 2026-06-19); 4,901,238 / 769,233; 129 rev deps | control_pipe + device + control 827 | 0/0/6/8/0 in `src` (unsafe: `mem::transmute` in `control.rs:110-112`; `AtomicPtr` bus pointer `bus.rs:154`, `endpoint.rs:112`) | USB 2.0 ch.9 control transfer: data stage ≤ wLength, SET_ADDRESS applied after the status stage | **No.** Highest download count in the slice, but 0.8K lines and a one-sided, mostly local property. Bugs are enumeration interop (#82, #128 Windows enumeration, #36 pipe errors). |
| **embassy-usb** (embassy 4e2fa2e, sparse) | embassy 9,894★; 1,204,576 / 346,276; 39 rev deps | top-level `src/*.rs` 2,308 | 9/20/13/0/0 | as usb-device | **No.** Same thin property, async, 13 unsafe. |
| **elagil/usbpd** (72008c4) | 28★; 10,865 / 304 | whole lib 6,622 | 97/284/0/0/0 | USB PD: sink never requests more than the source advertised; MessageID retry dedup | **No.** Async policy engines (awaits inside the state machine), tiny user base. |
| **influxdata/rskafka** (aee209c) | 342★; 1,000,338 / 623,770 | `src` 10,953 | 96/231/0/5/30 | none: client does not implement the idempotent producer (`producer_id`/`base_sequence` only in the record codec, `protocol/record.rs:336-338`) | **No.** Async client with no protocol state machine worth a safety proof. |
| **bluecatengineering/dora** (64f21e2) | 536★ (push 2026-05-24); `dora-core` 127,019 | ip-manager 1,110; leases plugin 394 | ip-manager 60/120/0/1/0 | one lease per address at a time | **No.** Async request handlers; lease exclusivity is delegated to SQLite (`libs/ip-manager`), not a protocol state machine. |
| **chirpstack/chirpstack** (3237e30) | 1,113★ | `chirpstack/src/uplink` 4,093 | 87/191/0/0/0 | FCnt validation, multi-gateway uplink dedup | **No.** Async over Redis/PostgreSQL; the dedup and counter state live in the external stores. Would pair with lorawan-device only in a multi-threaded / DB-backed follow-up. |
| **ethercrab-rs/ethercrab** (ea2860c) | 444★; 67,705 / 16,829 | `src` 14,585 | 145/287/**145**/**83**/11 | EtherCAT PDU index / working counter | **No.** Lock-free PDU storage with 145 unsafe and 83 atomics. |
| **martindisch/coap-lite** (5c29d9f) | 35★ (last push 2025-05-10); 771,771 / 112,409 | `src` 2,545 | 0/0/3/0/0 | CoAP CON dedup / retransmission | **No.** Codec + observe helper; no message-layer reliability state machine; stalled. |
| **osrg/rustybgp** (783d6df) | 599★ | tree 32,147 | 296/658/4/137/34 | BGP | **No.** tokio throughout, 648 `Arc` hits. |
| **stepfunc/rodbus** | 111★; 44,502 | not measured | async (same framework as dnp3) | Modbus request/response has no safety mechanism beyond transaction-id matching | **No**, not measured. |
| **slowtec/tokio-modbus** | 567★; 1,750,377 / 350,646 | not measured | tokio | as rodbus | **No**, not measured. |
| **oxidecomputer/management-gateway-service** | 6★ | cloned, not measured | | SP ↔ MGS UDP request/response | Not assessed further: no evident safety mechanism beyond request ids. |
| **tansu-io/tansu** (Kafka-compatible broker) | 1,875★; `tansu` 2,351 | not measured | | consumer-group generation fencing | Not measured. Storage-backed (PostgreSQL/S3) async broker; likely fails 1. |
| BLE `bluer` | | | | | Skipped: BlueZ D-Bus bindings, no protocol core. |
| Thread / OpenThread | | | | | Skipped: no Rust implementation with users (OpenThread is C++). |

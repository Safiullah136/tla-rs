# Round 3, infra / embedded slice: network control plane, IoT/embedded, virtualization (2026-09-29)

Scope: routing suites (holo, maghemite), Matter (rs-matter), embedded stacks (BLE, USB, USB-PD, LoRaWAN,
EtherCAT, CoAP), industrial (DNP3, Modbus), virtualization (virtio-queue, Firecracker vsock, VMMs), other
infra (Kafka client, DHCP). One note per serious candidate; the rest are in `quick-assessments.md`.

Method. Clones are `git clone --depth 1` under `<scratchpad>/cat2/repos/` (commits in each note). Stars and
push dates are from `gh api repos/o/r` and downloads from the crates.io API, all on 2026-09-29. Line counts are
`cloc` code lines after `tools/notest.py` strips `#[cfg(test)] mod` blocks. Shape counts come from
`tools/shape.sh`: comment lines are excluded, and the columns are `async fn` / `.await` / `unsafe` / atomic
(`Atomic*` or a memory `Ordering::`) / `Mutex|RwLock`. Issue counts are from `gh api search/issues`.
Criteria are the fixed 1-9 of `slate.md`.

## Summary table

| Candidate | Stars; downloads | Core LOC | Shape (async fn/await/unsafe/atomic/Mutex) | Safety property | Spec source | Bug signal | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | Verdict |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| **rs-matter** session + MRP (`transport/`) | 588★; 6,411 (git deps dominate) | ≈3-4K (session 1,441 + mrp/dedup 333 + exchange 1,036 + transport.rs 1,949) | mrp/dedup 0/0/0/0/0; transport.rs 27/55/0/0/4 (+ `RefCell`) | a message counter is delivered at most once per session; retransmission entry cleared only by its ack | CSA Matter Core spec (normative) + C++ reference | PR #462 counter arithmetic / group rollover; #261→PR #520 Sigma2 retransmission; #255 | △ | ✓ | ✓ | ✓ | △ | △ | △ | ✓ | ✓ | **Optional** |
| **stepfunc/dnp3** outstation | 159★; 58,718 | ≈4.7K (session 1,954 + control 970 + event buffer 1,810) | session.rs 35/70/0/0/0; db `Arc<Mutex<Database>>` | OPERATE runs only after a matching SELECT (seq+1, same objects, no intervening frame, in time); an event leaves the buffer only when confirmed | IEEE 1815-2012 (normative) | **#423 (2026)** unconfirmed events stranded + stale selected events leak; #283 | △ | ✓ | ✓ | ✓ | △ | ✓ | ✓ | ✓ | ✓ | **Optional** (licence!) |
| **holo** BGP (+BFD) | 541★; not on crates.io | BGP 3,774 (+2,284 codec); BFD session 523 | bgp core 1/0/0/1/0 (1 Relaxed stats counter) | FSM conformance; Adj-RIB-In mirrors peer's advertisements; ≤1 session per peer (collision detection **not implemented**, `events.rs:52`) | RFC 4271 / 5880 | 6 bug-labelled of 38; #116 tiebreak inversion; PR #126 collision open | ✓ | △ | ✓ | ✓ | ✗ | △ | △ | ✓ | ✓ | **Optional (weak)** |
| **maghemite** BGP/BFD/DDM | 94★; not on crates.io; ships in Oxide racks | session.rs 6,917; BGP 9.4-16.7K | bgp 0/0/4/193/85; thread per session | RIB holds a peer's paths only while Established and advertised; BFD discriminators unique | RFC 4271 / 5880 | **73 bug-labelled**; #349, #649 (customer site), #865 | ✗ | ✓ | ✓ | ✗ | ✓ | ✓ | ✓ | ✓ | ✓ | **No** (multi-threaded follow-up) |
| **trouble** L2CAP credits | 449★; 318,759 | channel_manager 1,376 (+conn mgr 1,352) | 13/19/0/0/0 + `RefCell` shared across futures | no K-frame without a credit; credits ≤ 65535; SDU ≤ MTU | Bluetooth Core spec | 0 labelled; #563 accept/listen race; no credit bug | △ | ✓ | ✓ | △ | △ | △ | ✗ | ✓ | ✓ | **No / weak Optional** |
| **lorawan-device** MAC | 473★ (monorepo); 19,948 / 936 | mac 1,530 + nb_device 603 | 0/0/0/0/0 | FCntUp never reused; FCntDown strictly increasing; DevNonce never reused | LoRaWAN 1.0.4 (normative) | **#335 / #425 open**: random DevNonce violates 1.0.4 at HEAD (`otaa.rs:36`) | ✓ | ✓ | ✓ | △ | ✗ | △ | ✓ | ✓ | ✓ | **No** (impact) |
| **Firecracker vsock** `csm/` | 37,027★ | 517 | 0/0/0/0/0 (packet.rs 3 unsafe, guest memory) | host never exceeds guest credit; in-order stream | virtio 1.2 (normative); peer is Linux C | #5475 corruption was in iovec, not the CSM | △ | ✓ | ✓ | ✗ | ✓ | ✓ | △ | △ | ✓ | **No** (too thin) |
| **virtio-queue** (rust-vmm) | 473★ (archived); 3,393,779 | — | 0/0/19/22/7 | ring protocol with the guest | virtio | — | ✗ | ✓ | ✓ | ✓ | ✓ | ✓ | — | ✗ (Kani, 3 harnesses) | ✓ | **No** |
| usb-device | 531★; 4,901,238 | 827 | 0/0/6/8/0 | control transfer ≤ wLength; address after status | USB 2.0 ch.9 | enumeration interop (#82, #128) | △ | △ | ✓ | ✗ | ✓ | △ | ✗ | ✓ | ✓ | **No** |

Rejected on measurement (`quick-assessments.md`): embassy-usb, usbpd, rskafka, dora, chirpstack, ethercrab,
coap-lite, rustybgp. Rejected by architecture, not measured: cloud-hypervisor, crosvm, propolis, rodbus,
tokio-modbus, tansu, MGS.

## Ranking

Nothing in this slice reaches **Recommended**. Unlike smoltcp, sctp-proto or rumqttc, no candidate here
combines a sans-IO core, clear influence and a bug stream on a distributed safety property.

1. **rs-matter, session + MRP layer.** It has the best spec story: a normative industry standard, a C++
   reference implementation to compare against, and prior formal work only on the crypto handshakes
   (ProVerif, IACR ePrint 2025/1268). It is a new family (IoT secure session with reliable messaging), the
   project is active (213 commits and 41 contributors in a year), and the counter window has a recent fix
   (PR #462). *Biggest risk: the cut.* Exchanges are async futures sharing `Mutex<RefCell>` state and a single
   rx buffer. A sequential cut exists (`decode_packet` + session + dedup + mrp), but the property then shrinks
   to replay protection and the retransmission table. Adoption is also pre-product: no certified device, 6.4K
   downloads.
2. **stepfunc/dnp3 outstation.** It has the best safety semantics in the slice: select-before-operate is a
   real interlock on grid control, and #423 (2026) is a textbook violation of event confirmation. Size
   ≈4.7K, IEEE 1815 normative, and a strong evaluation (thousands of associations with link drops).
   *Biggest risk: licence and shape.* The code is source-available under a non-commercial licence, so
   publishing a derived port needs Step Function I/O's consent. The protocol state lives in async control
   flow (`wait_for_*_confirm`), the database is `Arc<Mutex>` shared with application threads, and the project
   is quiet (4 contributors, 26 commits a year).
3. **holo BGP.** It has the best code shape: an actor with a synchronous `process_protocol_msg`, 0 unsafe or
   Mutex, and a 3.8K core. *Biggest risk: impact and property.* Its only users are research networks, it is
   not on crates.io, and its crisp properties are FSM conformance plus the two-party Adj-RIB mirror, with no
   holo bug showing that mirror violated. Collision detection is missing at HEAD (`events.rs:52`, PR #126
   open), but that is a missing feature, not a found bug.

Worth recording for the multi-threaded follow-up: **maghemite**. It ships in Oxide racks, has 73
bug-labelled issues, and RIB-consistency bugs seen at customer sites (#349, #649). It fails only on shape
(a thread per session, `Arc<Mutex>` RIB) and size.

## What could not be determined
- Named production deployments of holo, rs-matter, trouble or dnp3: dnp3's is vendor-asserted only, and
  rs-matter's git-dependency users are invisible to crates.io.
- IEEE 1815 clause numbers for SBO and event confirmation (the standard is paywalled). The Bluetooth L2CAP
  and virtio section numbers were not checked either.
- Whether holo shows the Adj-RIB mirror or collision problems in practice: nothing was run.
- Tansu, rodbus, tokio-modbus, cloud-hypervisor, crosvm and propolis were not cloned or measured. MGS was cloned
  but not measured.
- Whether any real deployment of rs-matter turns on the opt-in `sync-mutex` feature (then the state is shared
  across OS threads, not only across futures). The default is `NoopRawMutex` (`utils/sync/blocking.rs:121-130`,
  `Cargo.toml:15,189`).

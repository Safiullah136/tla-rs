# stepfunc/dnp3: DNP3 (IEEE 1815) outstation, select-before-operate and event confirmation

Surveyed 2026-09-29, clone `repos/dnp3` at d7ccb9f (2026-09-21). Not on the task's list; found while
surveying industrial protocols (Modbus crates have no comparable safety mechanism).

## Identity
| | |
|---|---|
| URL | https://github.com/stepfunc/dnp3, **source-available, non-commercial licence** (`LICENSE.txt`: "non-commercial and non-production Purpose"); commercial licences sold by Step Function I/O |
| Stars / last push | 159 / 2026-09-21 |
| crates.io | `dnp3` 58,718 total / 12,013 recent, 1 reverse dep (bindings for C, C++, .NET, Java ship outside crates.io) |
| Activity | **26 commits since 2025-09-29, 4 contributors** (low) |
| Users | Vendor statement (stepfunc.io blog "DNP3 1.0.0"): customers deployed it in production through all language bindings. Same authors wrote OpenDNP3 (C++), widely used in utility SCADA. No customer named publicly. |

## Code shape
- Outstation: one tokio task per association, `OutstationSession::run` (`outstation/session.rs:368`).
  Protocol state lives partly in async control flow: `run_idle_state` (`:469`),
  `wait_for_unsolicited_confirm` (`:724`), `wait_for_sol_confirm` (`:2069`), `sleep_until` (`:877`).
  Handlers are `async fn` (`handle_select :1659`, `handle_operate :1709`, `handle_direct_operate :1512`)
  because the user's control handler is awaited.
- The measurement/event database is shared with application threads: `outstation/database/mod.rs:445-447`
  `DatabaseHandle { inner: Arc<Mutex<Database>>, notify: Arc<tokio::sync::Notify> }`. Each application
  update is one locked section, so it can be modelled as a host input, but it is shared memory.
- Sizes (`notest.py`): session.rs **1,954**; `outstation/control/*` 970; event buffer
  (`database/details/event/*`) **1,810**; so an SBO + event-confirm core ≈ 4.7K. Master association + tasks
  3,375; transport + link layers 2,196; whole crate 40,577.
- Shape greps (`shape.sh`):

  | Scope | async fn | .await | tokio:: | unsafe | atomic | Mutex | Arc |
  |---|---|---|---|---|---|---|---|
  | outstation/session.rs | 35 | 70 | 22 | 0 | 0 | 0 | 0 |
  | outstation/control | 1 | 1 | 3 | 0 | 0 | 0 | 0 |
  | outstation/database | 2 | 2 | 2 | 0 | 0 | 3 | 4 |
  | transport + link | 13 | 14 | 0 | 0 | 0 | 0 | 0 |

## Safety properties (clean, and physically meaningful)
1. **Select-before-operate** (IEEE 1815-2012; the standard is paywalled and the clause number was not checked): an OPERATE is
   executed only if it is byte-identical to the immediately preceding SELECT, has sequence number
   SELECT+1, arrives with no intervening fragment, within the select timeout. Code: `control/select.rs`
   `match_operate` checks seq, `frame_id + 1`, `object_hash`, elapsed time; `session.rs:1722-1750`.
   Note: identity is checked by a 64-bit xxh64 hash (`app/parse/parser.rs:431`), not by bytes, so a proof
   needs a collision-freedom assumption: that is something a verifier surfaces.
2. **Event confirmation**: an event leaves the outstation buffer only after the master confirmed the
   response that carried it; unconfirmed events are re-reported after a link failure; a response never
   carries events selected for an earlier response.
3. Repeated request (same seq and hash) is answered from the cached response and never re-executed
   (`session.rs:1053-1060`): at-most-once control execution.

## Spec source
IEEE 1815-2012 (normative, paywalled). Prior formal work is on Secure Authentication v5 (CPN and
ProVerif-style models, e.g. "Formal modelling and analysis of DNP3 secure authentication", JNCA 2015), which
this library does not implement; nothing on SBO or event confirmation, nothing code-level.

## Bug signal
192 issues, 15 `label:bug`, 17 match unsolicited/confirm, 7 select/operate.
- **#423** (closed 2026-06-16): "Outstation event buffer not reset on session teardown: unconfirmed events
  stranded (not re-reported on reconnect) + stale Selected events can leak into later responses". Violates
  property 2; found in a customer support investigation.
- #283 (2023) outstation responded to any master address (link-layer addressing).
- #90 (2021) master can miss unsolicited fragments due to a race creating the association.
- #7 infinite loop on unknown data type (parser).

## Evaluation
Run the verified outstation under the `examples/outstation` binary against a master (this library's own
master, or OpenDNP3 / a commercial SCADA test set) with thousands of associations (the library advertises
scaling to many thousands of sessions) while injecting link drops: exactly the #423 scenario.

## Criteria
| # | | Evidence |
|---|---|---|
| 1 | △ | single task per association, 0 unsafe/atomic, but protocol state in async control flow and `Arc<Mutex<Database>>` shared with app threads |
| 2 | ✓ | SBO and event-confirm are crisp safety |
| 3 | ✓ | IEEE 1815 normative (paywalled) |
| 4 | ✓ | ≈4.7K core |
| 5 | △ | vendor-reported production use, 58.7K downloads, but unnamed users, 4 contributors, 26 commits/yr |
| 6 | ✓ | outstation + master under load with link failures is realistic |
| 7 | ✓ | #423 (2026) is a textbook violation of property 2 |
| 8 | ✓ | only SAv5 models exist |
| 9 | ✓ | SCADA / industrial control is a new family |

## Verdict: **Optional**. The best safety story in the slice (a control interlock and a 2026 event-loss bug),
held back by async-shaped protocol state, a non-commercial source licence (publishing a derived port needs
Step Function's consent: check before starting) and low project activity.

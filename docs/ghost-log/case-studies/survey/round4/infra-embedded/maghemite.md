# oxidecomputer/maghemite: BGP (`bgp/`), BFD (`bfd/`), DDM (`ddm/`)

Surveyed 2026-09-29, clone `repos/maghemite` at fc9563c (2026-09-17).

## Identity
| | |
|---|---|
| URL | https://github.com/oxidecomputer/maghemite, MPL-2.0 |
| Stars / last push | 94 / 2026-09-29 (`gh api repos/oxidecomputer/maghemite`) |
| crates.io | not published |
| Activity | 209 commits since 2025-09-29, 20 contributors |
| Users | Ships in every Oxide rack (`mgd` is the rack's BGP/BFD daemon peering with customer routers; `ddmd` runs the rack-internal DDM underlay). #649 was "noticed at a customer site". |

## Code shape: fails criterion 1
- BGP: one OS thread per session running a blocking per-state loop:
  `session.rs:2322 run_fsm`, `:2464 fsm_idle`, `:2728 fsm_connect`, `:3066 fsm_active`, `:3439 fsm_open_sent`,
  `:4019 fsm_open_confirm`, `:4499 fsm_connection_collision`, `:6338 fsm_established`, each blocking on
  `event_rx`. Session state and the routing DB are shared across threads: `router.rs:190`
  `sessions: Arc<Mutex<SessionMap>>`, `:214-215` `fanout4/6: Arc<RwLock<..>>`; `rdb/src/db.rs:93-105`
  `rib4_in/rib4_loc/rib6_in/rib6_loc: Arc<Mutex<Rib>>`; `session.rs:1094-1111` dozens of `AtomicU64` counters
  plus `AtomicU8` state.
- Sizes (`notest.py`, test modules stripped): `session.rs` **6,917**; session + router + connection_tcp +
  policy + dispatcher 9,449; whole `bgp/src` minus test.rs/proptest.rs 16,668. bfd non-test 1,614;
  ddm 3,578.
- Shape greps (`shape.sh`):

  | Scope | async fn | .await | tokio:: | unsafe | atomic | Mutex/RwLock | spawn | Arc |
  |---|---|---|---|---|---|---|---|---|
  | bgp (non-test files) | 0 | 0 | 0 | 4 | 193 | 85 | 8 | 155 |
  | session.rs | 0 | 0 | 0 | 0 | 120 | 22 | 0 | 58 |
  | bfd (non-test) | 19 | 30 | 28 | 0 | 14 | 8 | 11 | 26 |
  | ddm | 18 | 15 | 28 | 3 | 33 | 30 | 10 | 60 |

## Safety properties
- Adj-RIB-In / Loc-RIB consistency: Loc-RIB holds a path from peer P only while P's session is Established
  and P advertised it and has not withdrawn it; distinct peers' paths are never merged.
- Collision resolution (RFC 4271 §6.8): at most one Established connection per peer pair. Maghemite has a
  dedicated `ConnectionCollision` state (`session.rs:208 collision_resolution`, `:4499`).
- BFD: local discriminators unique and non-zero (RFC 5880 §6.3).

## Spec source
RFC 4271 / 5880 (normative). DDM is Oxide's own protocol; no spec or model in `docs/` (only
`bgp-architecture.md`, `bgp-unnumbered.md`, `types-organization.md`); no `.tla/.pml/.als` in the repo.

## Bug signal: the best in the slice
251 issues, **73 `label:bug`**, 125 mention bgp, 28 bfd, 5 collision. Safety-typed examples:
- #349 "Administrative removal of peers does not remove prefixes in RIB imported by that peer" (closed 2024).
- #649 "Silent path loss during RIB update for distinct peers with identical path attributes", seen at a
  customer site (closed 2026-03).
- #403 advertised routes double-sent; #405 all NLRI of an UPDATE dropped for one bad prefix.
- #865 BFD discriminators not guaranteed unique or non-zero (open 2026-07); #864 BFD transitions after
  building the Poll response instead of before (open); #860 missing receive validation (open).
- #921 no admission control on the FSM event queue (open 2026-09-28).

## Evaluation
Would be excellent (swap `mgd`'s BGP in an Oxide-style falcon/`interop-lab` topology against Arista cEOS /
FRR, both already in the repo), but only after the concurrency problem is solved.

## Criteria
| # | | Evidence |
|---|---|---|
| 1 | ✗ | thread per session, `Arc<Mutex>` session map and RIB, 193 atomic hits in bgp |
| 2 | ✓ | RIB-consistency and collision properties are crisp |
| 3 | ✓ | RFC 4271 / 5880 |
| 4 | ✗ | `session.rs` alone 6,917 lines; BGP ≈ 9.4K-16.7K |
| 5 | ✓ | ships in Oxide racks |
| 6 | ✓ | `interop-lab`, `falcon-lab` exist in repo |
| 7 | ✓ | 73 bug-labelled; #349, #649, #865 |
| 8 | ✓ | none found |
| 9 | ✓ | routing |

## Verdict: **No for this paper** (multi-threaded core, twice the size budget). Put it on the list for the
multi-threaded follow-up: its bug stream (#349, #649, #865) is exactly what a RIB-consistency invariant rules out.

# holo-routing/holo: BGP (and BFD) neighbor FSM

Surveyed 2026-09-29, clone `repos/holo` at af71aed (2026-09-06). Round 3 transport slice gave it a quick
"No / watch-list"; this is the proper re-check.

## Identity
| | |
|---|---|
| URL | https://github.com/holo-routing/holo, MIT |
| Stars / last push | 541 / 2026-09-07, not archived (`gh api repos/holo-routing/holo`) |
| crates.io | not published (`holo-bgp`, `holo-daemon`: no crate) |
| Activity | 260 commits since 2025-09-29, 15 contributors (`gh api repos/.../commits?since=...`) |
| Users | Author's own statement (Medium, "Introducing the Holo Routing Protocol Suite"): small-scale use in research networks in Brazil and France, "not yet battle-tested on a large scale". NLnet / NGI Zero Core funded. No named production operator found. |

## Code shape
- Actor per protocol instance: `holo-protocol/src/lib.rs:42-77` trait `ProtocolInstance` with
  `fn process_protocol_msg(&mut self, msg)` and `fn process_ibus_msg(&mut self, msg)`, both synchronous.
  BGP dispatch `holo-bgp/src/instance.rs:514-545` routes `TcpAccept / TcpConnect / NbrRx / NbrTimer` to
  `events::process_*` (`events.rs:41,76,102,434,453,538,644`). All I/O is in `tasks.rs` / `network.rs`
  (spawned tokio tasks that send messages back). Policy evaluation runs in `Task::spawn_blocking`
  (`tasks.rs:470`) and returns results as messages: no shared mutable state.
- Per-crate sizes (`cloc` code lines, whole `src`): bgp 9,699; bfd 2,253; vrrp 2,869; ldp 8,468; rip 4,128;
  ospf 25,790; isis 19,499. No inline `#[cfg(test)]` modules in bgp/bfd.
- **BGP core** = neighbor.rs + events.rs + rib.rs + instance.rs + af.rs + policy.rs: **3,774** code lines
  (`notest.py`); packet codec (`packet/*`) 2,284 more, trustable.
- Shape greps (`shape.sh`, comment lines excluded):

  | Scope | async fn | .await | tokio:: | unsafe | atomic | Mutex/RwLock | spawn | Arc |
  |---|---|---|---|---|---|---|---|---|
  | bgp core (6 files) | 1 | 0 | 5 | 0 | 1 | 0 | 0 | 30 |
  | bgp whole crate | 5 | 26 | 10 | 0 | 8 | 0 | 10 | 43 |
  | bfd core (session, events, master) | 1 | 0 | 3 | 0 | 6 | 0 | 0 | 8 |

  The one core atomic is a `Relaxed` statistics counter (`neighbor.rs:95,1219`). The `Arc`s are immutable
  interned path attributes (`rib.rs:101-206`, `Arc<RouteAttrs>`). The single core `async fn` is the
  channel `recv` (`instance.rs:426`).

## Safety properties (and which are not)
- BGP FSM conformance (RFC 4271 §8): e.g. UPDATE is processed only in Established. Single-node.
- Adj-RIB-In mirrors the peer: every route in A's Adj-RIB-In for B was advertised by B on the current
  session and not withdrawn; on leaving Established all of B's routes leave Loc-RIB. This is two-party
  (A, B over TCP) and crisp. It is the property whose violations maghemite shows (#349, #649).
- At most one session per peer pair: RFC 4271 §6.8 collision detection. Holo has **not implemented it**:
  `events.rs:52` and `:88` "Workaround to prevent connection collision until collision resolution is
  implemented" (drop the accepted connection if one exists), `neighbor.rs:453,848` "TODO: collision
  detection"; PR #126 implementing it is open since 2026-06-21.
- NOT safety: BGP convergence / loop freedom (only at a stable state; BGP can oscillate), VRRP "one master"
  (fails under partitions), OSPF LSDB synchronisation (convergence).
- BFD (RFC 5880 §6.2/6.8.6): session Up at A implies B sent Init/Up with A's discriminator since A last went
  Down. Crisp but tiny (session.rs 523 lines).

## Spec source
RFC 4271 (normative), RFC 5880 for BFD. Plenty of abstract BGP models exist (SPVP, Griffin-Shepherd-Wilfong),
but they target convergence; the FSM + Adj-RIB mirror spec would be ours, anchored to RFC text.

## Bug signal (`gh api search/issues`, repo:holo-routing/holo)
- 38 issues total, 6 `label:bug`, 9 mention bgp, 11 ospf, 2 bfd; 32 PRs match `fix`.
- #116 (merged 2026-04-18) IGP-cost tiebreaker inverted in `Route::compare` (RFC 4271 §9.1.2.2 (f)):
  decision-process correctness, single node.
- #43, #44, #71 (2025): fuzzing panics in BGP decode (codec, the trusted part).
- #100, #101: OSPF virtual link / wait timer conformance bugs.
- Collision detection missing at HEAD (above). Nothing yet shows a Adj-RIB-In mirror violation in holo.

## Evaluation (criterion 6)
The verified BGP core would replace `holo-bgp` inside `holod`; run it in a containerlab topology peered with
FRR/BIRD, replaying a full Internet table (~1M prefixes, e.g. from a RouteViews MRT dump) and flapping
sessions. That is a real system, not a production deployment.

## Criteria
| # | | Evidence |
|---|---|---|
| 1 | ✓ | sync `process_protocol_msg`, 0 unsafe/Mutex in core, 1 Relaxed stats atomic |
| 2 | △ | FSM conformance and Adj-RIB mirror are crisp but local/two-party; global BGP properties are liveness |
| 3 | ✓ | RFC 4271 / 5880 normative; spec can stay abstract |
| 4 | ✓ | BGP core 3,774 lines (+2,284 codec) |
| 5 | ✗ | 541 stars, not on crates.io, only research-network users |
| 6 | △ | containerlab + FRR + table replay; no production deployment to join |
| 7 | △ | 6 bug-labelled issues; missing collision detection; #116; codec panics |
| 8 | ✓ | no code-level verification of holo found |
| 9 | ✓ | routing control plane is a new family |

## Verdict: **Optional (weak)**. Best code shape of the slice, but the impact is research-only and the
safety story is local FSM conformance; the one distributed property (Adj-RIB mirror) has no bug evidence in
holo itself.

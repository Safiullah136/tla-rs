# Findings in rust-libp2p Kademlia (`libp2p-kad`)

> Ten findings, KAD-01 to KAD-10, in rust-libp2p's Kademlia crate, made in the libp2p-kad work of
> 2026-10-04/05 (Shuai) and counted as this project's findings. Upstream reference:
> `libp2p/rust-libp2p` at `4c083786`, crate `libp2p-kad` 0.49.0. Witnesses:
> `scripts/bench/libp2p-kad/integration/`. None has been reported upstream.
>
> §1 is the log as recorded with the first cut. §2 replays every witness on the newest upstream code,
> §3 weighs each finding, and §4 states what the current proof does and does not show about how they
> were found. §5 records the findings made since on the unmodified port (`port-audit.md`): KAD-11 to
> KAD-13 (K2, 2026-10-05). Criterion (user, 2026-10-06): a finding counts as found through verification when
> the verifier confirms it; KAD-11 to KAD-13 meet it. They are exec-safety findings, counted apart from the
> refinement findings that K3 is to produce.

## 1. The findings log, as recorded with the first cut

These are the concrete failure cases investigated in the work committed as
[`09b1ea65`](https://github.com/ZhangZihao270/ghost-log-refinement/commit/09b1ea65),
not merely a list of changes made to obtain a proof. Zihao's earlier `9231885b` contributed the survey
and historical issue inventory; the witnesses and corrections below were added in this work.
Finding IDs group related contract failures; they are not a count of distinct vulnerabilities or CVEs.

**Status shared by KAD-01 through KAD-10:**

- **Affected revision:** immutable upstream `4c08378612b6d410a22d141a0fe9df3e114b8755`.
  The public-status check on 2026-10-05 resolved public `master` to that exact commit, so these
  observations still apply to public `master` at that check.
- **Private correction:** included in `09b1ea65` and the hash-checked patch `third_party/libp2p-kad-correctness.patch`.
  This work has not submitted these findings or fixes as public upstream issues/PRs.
- **Novelty:** targeted searches of public issues, PRs and relevant discussions found no exact
  matching defect report for KAD-01 through KAD-09. KAD-10's novelty was not separately assessed.
  This is not an exhaustive novelty result. Related prior discussions are identified explicitly;
  “unfixed” does not mean “previously unknown.”
- **Evidence boundary:** the witnesses call the actual original/corrected crate implementations.
  RPC witnesses inject authenticated-peer/connection events at the Swarm boundary after real
  codec/handler conversion; they are not deployed-network attacks. Maintenance witnesses install
  actual collected snapshots as running job state to select an interleaving deterministically.
  KAD-08 uses synthetic hash geometry. KAD-10 distinguishes an upstream return-value/cache defect
  from the payload-loss regression introduced by our initial correction.

Source locations below are relative to upstream `protocols/kad/src/`. The original witness asserts
the observed bad outcome, while the corrected witness asserts the revised outcome; therefore both
witness programs should exit successfully. Successful execution of the original witness does not
mean the defect is absent.

### KAD-01 — Responses are not bound to the requested key, value and RPC kind

- **Source:** `behaviour.rs` response handling and `handler.rs` response conversion.
  **Witness:** [rpc.rs][kad-rpc-witness], default mode.
- **Failure:** issue a GET for A, then deliver a GET response containing a record for B. Upstream
  emits `FoundRecord` despite `matching_key=false`. For PUT quorum-one, an acknowledgement with
  the wrong key, wrong value, or both still produces success. A `FIND_NODE` response to a pending
  GET is counted as `success=1 failure=0`.
- **Impact:** the application receives an unrelated GET result, or a PUT succeeds on an
  acknowledgement that does not match its request. This is response-correlation failure, not
  evidence of remote durable storage or a cryptographic-authentication bypass.
- **Private fix / observed result:** check active request kind and GET key or PUT key/value before
  consuming the response; wrong-key GET emits no record, mismatched PUT does not satisfy quorum,
  and wrong-kind GET records `success=0 failure=1`.
- **Prior public context:** [open #6217](https://github.com/libp2p/rust-libp2p/issues/6217) concerns
  PUT response wire shape, not this validation failure. The expectation that echoed PUT values
  match was already discussed in [#1144's review](https://github.com/libp2p/rust-libp2p/pull/1144#discussion_r287119797).
  We do not claim that expectation itself is new.
- **Verifier confirmation (K3):** the refinement proof of the response arms (`lemma_response`) fails on
  `request_matches`: a reply of another kind is learnt from, and a GET_VALUE record for another key is
  reported ([failure-log](failure-log.md) #27, #28, [evidence/k3-5-f27-f29-raw.txt](evidence/k3-5-f27-f29-raw.txt)); and the
  publication's acknowledgement fails on the echo: it may echo another key or value, or answer the lookup's
  FIND_NODE request of the earlier step (#30, [evidence/k3-5-f30-raw.txt](evidence/k3-5-f30-raw.txt)); gate KG28.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-09).** A reply is checked against its request (kind, key,
  value) and a mismatch fails the request, KG28's axiom is gone, and a regression test that fails on upstream passes
  ([fixes.md](fixes.md) §4, [evidence/fix-kad01.txt](evidence/fix-kad01.txt)).

### KAD-02 — A reply from an earlier query phase is accepted by its successor

- **Source:** `query.rs` continuation/identity handling, `handler.rs`, and `behaviour.rs`.
  **Witness:** [rpc.rs][kad-rpc-witness], `BOOTSTRAP previous_phase_response_accepted`.
- **Failure:** start bootstrap with an RPC outstanding; call the public query `finish()`; poll the
  continuation; deliver the old phase's reply. The reused public query ID lets the reply update the
  new phase: `previous_phase_response_accepted=true`.
- **Impact:** a completed phase's response is attributed to a different active phase. The witness
  uses the public finish/continuation path; it does not assert unsafe normal iterator completion.
- **Private fix / observed result:** retain the public ID but issue a fresh internal generation for
  every phase and carry it through handler contexts. The old reply is rejected. The normal two-phase
  PUT witness still retains its public ID and succeeds on a matching store-phase acknowledgement.
- **Verifier confirmation (K7-1):** with bootstrap in the gate (its phases are steps of one spec query, `Continue`),
  the refinement proof of the response arm fails where it matches the reply to the pending request of the current
  phase ([failure-log](failure-log.md) #36, [evidence/k7-1-f36-raw.txt](evidence/k7-1-f36-raw.txt)); gate KG37. The
  failure needs no `finish()`: a phase that times out continues with its requests out. Witness
  `BOOTSTRAP_TIMEOUT` (`rpc.rs`, `bootstrap_timeout_phase`): phase 2 times out, phase 3 contacts the same peer, and
  the reply to phase 2's request is counted as phase 3's success, 5/5 on upstream and on the verified port; the
  first cut's corrected source rejects it ([evidence/k7-1-kad02-witness.txt](evidence/k7-1-kad02-witness.txt)).
- **Prior public context:** [merged #4971](https://github.com/libp2p/rust-libp2p/pull/4971) fixes
  concurrent RPC bookkeeping under a shared query ID, not late cross-phase acceptance.
  [Merged #1567](https://github.com/libp2p/rust-libp2p/pull/1567) deliberately retained public IDs
  across phases; public ID stability itself is not the defect.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-09).** Requests carry their query's phase and the outcome of
  another phase's request is dropped, KG37's axiom is gone, and a regression test that fails on upstream passes
  ([fixes.md](fixes.md) §4, [evidence/fix-kad02.txt](evidence/fix-kad02.txt)).

### KAD-03 — Duplicate custom destinations inflate the PUT quorum denominator

- **Source:** `behaviour.rs::put_record_to` and the deduplicating fixed-peer iterator.
  **Witnesses:** [rpc.rs][kad-rpc-witness] and [records_behaviour.rs][kad-record-behaviour-witness].
- **Failure:** call `put_record_to` with `[P, P]` and `Quorum::All`. Upstream computes `required=2`
  from two input entries, but contacts the one distinct peer once. Even its matching acknowledgement
  leaves `quorum_all_succeeded=false`.
- **Impact:** an otherwise successful write to every distinct requested destination cannot satisfy
  the requested quorum.
- **Private fix / observed result:** deduplicate destinations before computing quorum and reuse that
  buffer for the iterator. The witness has `required=1` and `quorum_all_succeeded=true`.
  Ordinary replication-factor quorum semantics are intentionally unchanged.
- **Verifier confirmation (K3):** the refinement proof of `put_record_to` fails on `StartQuery(Put)`'s
  `quorum_ok` (the required count over the distinct targets), and closes when the destinations are distinct
  ([failure-log](failure-log.md) #16); gate KG21.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-08).** The verified port carries the fix (the caller's order
  kept, unlike the first cut's sort), KG21's `requires` is gone, and a regression test that fails on upstream passes
  ([fixes.md](fixes.md) §4, [evidence/fix-kad03.txt](evidence/fix-kad03.txt)).

### KAD-04 — Maintenance acts on obsolete record/provider snapshots

- **Source:** `jobs.rs`, `PutRecordJob` and `AddProviderJob`.
  **Witness:** [records_jobs.rs][kad-job-witness], reached by `--records`.
- **Failure A:** collect an expiring record snapshot, replace the stored record at the same key with
  a fresh value, then poll the old snapshot at expiry. Upstream removes the replacement:
  `RECORD_JOB stale_expired_snapshot: replacement_survives=false`. The corresponding provider
  replacement is also deleted.
- **Failure B:** remove the local provider after its snapshot is collected. The queued job still
  emits it: `PROVIDER_JOB stopped_after_snapshot: emitted=true`.
- **Failure C:** replace provider addresses after collection. The old snapshot is still emitted:
  `PROVIDER_JOB replaced_addresses: stale_emitted=true`.
- **Impact:** fresh local data can be deleted; pending local publication can outlive a stop or a
  replacement. The stop case is not a claim that already-sent remote advertisements can be revoked.
- **Private fix / observed result:** compare the full current entry before emission or removal,
  including provider expiry and addresses. Replacements survive; stopped/stale provider snapshots
  are not emitted.
- **Prior public context:** [open #4817](https://github.com/libp2p/rust-libp2p/issues/4817) discusses
  snapshot allocation; [merged #5980](https://github.com/libp2p/rust-libp2p/pull/5980) discusses
  provider garbage collection. Neither reviewed discussion reports these replacement/stop sequences.
- **Verifier confirmation (K3):** case A, records: the refinement proof of the record job's removals
  (`lemma_job_expires`, from `run_jobs_k3`) fails on `Expire`'s guard, the record stored now under the key has
  expired, since the job tested its snapshot copy ([failure-log](failure-log.md) #32,
  [evidence/k3-7-f32-raw.txt](evidence/k3-7-f32-raw.txt)); gate KG31. The provider half of case A is unreachable in
  the gate: the node's own provider records never expire (`own_ok`), so the provider job never removes one.
  Case B: the refinement proof of the provider publication the job starts (`start_add_provider`) fails on the
  invariant that every provider publication in the pool is for a key the node provides (`providing_ok`, KG26), since
  the job hands out its snapshot copy ([failure-log](failure-log.md) #33,
  [evidence/k3-7-f33-f34-raw.txt](evidence/k3-7-f33-f34-raw.txt)); gate KG32.
- **Case D, found by the verifier (K3-7):** the record job also hands out its snapshot copy for publication
  (`start_put_record`), and `StartQuery(Put)`'s guard, that a node publishes the record it stores (up to an earlier
  deadline), one a query found, or an origination, fails ([failure-log](failure-log.md) #34, same evidence); gate KG33.
  A record replaced or removed after the snapshot is published again with its old value, to the closest peers, which
  store the incoming record under the key: the job pushes an outdated value back into the network. The private fix's
  "compare the full current entry before emission" covers it; the logged witnesses do not exercise it.
  **Witness** ([stale_republish/main.rs][kad-stale-republish-witness], unmodified upstream, 5 of 5 runs,
  [evidence/kad-04d-witness.txt](evidence/kad-04d-witness.txt)): X holds 11 records; 90 queries to a silent peer
  fill the jobs' capacity of 100, so the replication run that snapshots the 11 records starts 10 publications (the
  pool holds 100 queries when X replaces every record with a new value); once capacity frees, the run's last
  snapshot copy is published with the old value: all 11 keys' first PUT carries `old` although X's store holds
  `new` for all of them. (The test keeps the silent peer out of X's table with `BucketInserts::Manual`, so that it
  does not join the publications' lookups.)
- **Fixed and proved, cases A, B, D (branch `libp2p-kad-fixes`, 2026-10-08).** The jobs act on the stored entries,
  KG31–KG33's axioms are gone, and three regression tests that fail on upstream pass ([fixes.md](fixes.md) §4,
  [evidence/fix-kad04.txt](evidence/fix-kad04.txt)). Case C stays out of scope.

### KAD-05 — Wire TTL conversion loses finite lifetime information

- **Source:** `protocol.rs::record_to_proto` / `record_from_proto`.
  **Witness:** [records_protocol.rs][kad-wire-witness], reached by `--records`.
- **Failure A:** encode a record with about 800 ms of remaining lifetime. Flooring to whole seconds
  produces `ttl=0`, whose decoded meaning is unbounded: `finite=false`.
- **Failure B:** encode a lifetime greater than `u32::MAX` seconds. The unchecked narrowing wraps;
  the recorded large-lifetime witness encoded `ttl=8` instead of saturating.
- **Impact:** a finite record can become unbounded on decode, or a very long lifetime can become
  short. Actual subsequent retention also depends on the receiver's local TTL policy.
- **Private fix / observed result:** ceil finite TTLs to seconds and saturate at `u32::MAX`.
  The subsecond witness produces `ttl=1 finite=true`; the large witness produces `4294967295`.
  Only an unbounded lifetime encodes zero.
- **Verifier confirmation (K3):** the refinement proof of `Behaviour::poll` fails on `SendRequest`'s encoding
  clause "a record with a deadline is sent with a lifetime" for a record with under a second left
  ([failure-log](failure-log.md) #23); gate KG25.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-08).** The verified port carries the fix (both failures),
  KG25's axiom is now a lemma, and a regression test that fails on upstream passes ([fixes.md](fixes.md) §4,
  [evidence/fix-kad05.txt](evidence/fix-kad05.txt)).
- **Prior public context:** [merged #1492](https://github.com/libp2p/rust-libp2p/pull/1492) fixed a
  different overflow in distance-based right shifting. TTL is a Rust-specific wire extension
  introduced by [#1189](https://github.com/libp2p/rust-libp2p/pull/1189); this finding concerns its
  lifetime-preservation semantics, not a claimed shared TTL contract across all implementations.

### KAD-06 — Disabling local TTL erases a received finite expiry

- **Source:** `behaviour.rs::record_received`.
  **Witness:** [records_witness.rs][kad-record-witness], `RECORD_INBOUND` in `--records`.
- **Failure:** configure `record_ttl=None`, use unfiltered storage, and receive a record expiring in
  60 seconds. Upstream stores it but changes the deadline to unbounded:
  `filtered=false ack=true stored=true ... finite=false`.
- **Impact:** “no additional local TTL cap” becomes “discard the sender's finite expiry.”
  This is distinct from the wire-rounding error in KAD-05.
- **Private fix / observed result:** preserve the inbound deadline when there is no local cap;
  otherwise use the earlier deadline. The same witness stores `finite=true`.
  Filtered records remain offered to the application rather than automatically stored.
- **Verifier confirmation (K3):** the refinement proof of `record_received` fails on `RecvPut`'s `no_later` clause with `record_ttl = None` ([failure-log](failure-log.md) #4); gate KG13.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-08).** The verified port carries the fix, KG13's gate is gone,
  and a regression test that fails on upstream passes ([fixes.md](fixes.md) §4, [evidence/fix-kad06.txt](evidence/fix-kad06.txt)).

### KAD-07 — Local provider registration succeeds without retaining publication intent

- **Source:** `record/store/memory.rs::add_provider` and `behaviour.rs::start_providing`.
  **Witness:** [records_witness.rs][kad-record-witness], `PROVIDER_SATURATION` in `--records`.
- **Failure:** set per-key provider capacity to one, fill it with a remote provider, then call
  `start_providing` locally. Upstream returns success while retaining no local provider entry:
  `started=true local_intent_retained=false`.
- **Impact:** the caller believes local publication was registered, but the `provided` index has
  no corresponding entry for subsequent republication.
- **Private fix / observed result:** return `MaxProvidersPerKey` for a new local provider that
  cannot be retained. The witness gets `started=false`; existing remote entries are not evicted.
- **Prior public context / qualification:** [merged #5536](https://github.com/libp2p/rust-libp2p/pull/5536)
  deliberately keeps old providers and drops newcomers. That policy is known and remains intact
  for remote announcements. The finding is the local success/intent mismatch, not newcomer dropping
  in general; upstream agreement on that API interpretation has not been obtained.
- **Verifier confirmation (K3):** the refinement proof of `start_providing` fails on the outcome where the store returns `Ok` without keeping the own provider record ([failure-log](failure-log.md) #2); gate KG12. At the store itself (K3-2b), `MemoryStore::add_provider` proved against the trait's contract fails exactly that clause at the exit where a full list drops the record ([failure-log](failure-log.md) #35, [evidence/k3-2b-f35-raw.txt](evidence/k3-2b-f35-raw.txt)).
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-08).** The own record is refused with
  `Error::MaxProvidersPerKey`, KG12's axiom is gone, and a regression test that fails on upstream passes
  ([fixes.md](fixes.md) §4, [evidence/fix-kad07.txt](evidence/fix-kad07.txt)).

### KAD-08 — Nearest enumeration visits bucket zero twice

- **Source:** `kbucket.rs::ClosestBucketsIter`.
  **Witness:** [routing_source.rs][kad-routing-witness], reached by `--routing`.
- **Failure:** install a key at XOR distance one and enumerate toward it. Upstream visits bucket zero
  twice, produces a 257-entry bucket schedule, and returns that key twice:
  `routing-distance-one count=2 bucket0_visits=2`.
- **Impact:** the nearest-peer enumeration violates uniqueness.
- **Private fix / observed result:** handle a bucket-zero starting point without revisiting it.
  The schedule has 256 entries and the witness prints `count=1 bucket0_visits=1`.
- **Reachability qualification:** this uses synthetic `KeyBytes` hash geometry, not a found pair of
  naturally SHA-256-hashed peer IDs at distance one. A practical network trigger was not established.
- **Verifier confirmation (K3):** `ClosestBucketsIter::next` fails its contract "a bucket not yielded before" in exactly one arm, when the zoom-in has reached bucket 0 ([failure-log](failure-log.md) #11); the spec property it breaks is the distinct closer-peers list that `theorem_reply_size` needs. Gate KG15 (no peer at XOR distance one from the local key).
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-08).** The verified port carries the fix, KG15's axiom is gone,
  and a regression test that fails on upstream passes ([fixes.md](fixes.md) §4, [evidence/fix-kad08.txt](evidence/fix-kad08.txt)).
  The test also shows a second case: the walk toward the node's own key (distance 0) names bucket 0 twice too.

### KAD-09 — Replacing an address can introduce duplicates

- **Source:** `addresses.rs::Addresses::replace`.
  **Witness:** [routing_addresses_source.rs][kad-address-witness], reached by `--routing`.
- **Failure:** start with `[A, B]`, then replace A with the already-present B. Upstream returns success
  but leaves `[B, B]`.
- **Impact:** address-set uniqueness is lost. The witness also observes changed last-address removal
  semantics: removing B reports success while another B remains.
- **Private fix / observed result:** remove A when B already exists, leaving `[B]`; the existing rule
  prohibiting removal of the last address then applies.
- **Prior public context:** [merged #4816](https://github.com/libp2p/rust-libp2p/pull/4816) corrected
  `Addresses::remove` for an absent address, a different failure from replacement introducing duplicates.

### KAD-10 — Disjoint callback result and cache ignore an accepting nonowner

- **Source:** `query/peers/closest/disjoint.rs::on_success` / `on_failure`.
  **Witness:** [disjoint_source.rs][kad-disjoint-witness], `--disjoint-traces`.
- **Failure:** use `k=1`, two paths and seeds A/B. A discovers nearer C on its owning path. The other
  path finishes on A while the first still waits for B/C. B's owner is now finished, but the nonowner
  still accepts B's callback. Upstream updates that child yet returns `success:false` or
  `failure:false`, and leaves the shared response cache at `W` (waiting).
- **Observed original/corrected comparison:** the success trace changes the nonowner states to
  `[W,S,S]` in both variants, but only the corrected version returns true and caches `S`.
  The failure trace changes them to `[W,S,F]`; only the corrected version returns true and caches `F`.
- **Private fix:** return the disjunction of actual child acceptances and cache the first accepted
  outcome once. Continue passing referrals only to the owner.
- **Attribution boundary:** untouched upstream still delivers the matching GET payload in the
  [RPC witness][kad-rpc-witness]. Dropping that payload occurred only after our first acceptance
  guard trusted the incorrect boolean; that regression is recorded separately below.
  The public issue search above did not separately establish novelty for this iterator API case.
- **Verifier confirmation (K7-2):** with the disjoint iterator verified against the spec's disjoint paths (S/Kademlia;
  each path owns the requests it sends, and a request's outcome is recorded for the paths that join the peer later),
  the contracts of `on_success_collected` and `on_failure` fail where the outcome must be recorded: the code records it
  only if the owning path takes it ([failure-log](failure-log.md) #37, [evidence/k7-2-f37-raw.txt](evidence/k7-2-f37-raw.txt));
  gate KG38. The verified iterator still matches the original step for step on the first cut's disjoint traces
  (`port-audit.md` §6), the KAD-10 traces included.
- **Effect in practice (O-K1, 2026-10-08).** On an in-memory network of 30 nodes with disjoint paths, KAD-10
  stalls a lookup for 10 s now and then. A reply reaches a peer whose owning path has finished, nobody records
  the outcome, and paths that reach the peer later wait until the idle connection closes or the per-peer timeout
  expires. Upstream had 10 stalled lookups in 7 of 10 runs. The first cut's correction (the outcome recorded when a
  non-owning path takes it) leaves the case where no path was waiting yet: 4 stalls in 3 of 10 runs. Recording the
  outcome whenever it is still `Waiting`, which is the spec's semantics and what KG38's axiom assumes, removes it:
  0 stalls in 20 runs, and upstream's suite passes ([evidence/k7-2d-stall.txt](evidence/k7-2d-stall.txt),
  `scripts/bench/libp2p-kad/perf/stall/kg38fix.diff`).
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-08).** The verified port carries the fix, KG38's axiom is gone,
  and a regression test that fails on upstream passes ([fixes.md](fixes.md) §4, [evidence/fix-kad10.txt](evidence/fix-kad10.txt)).

### Reproducing the logged findings

First run the integrated gate in “Fidelity boundary and reproduction” of `first-cut.md`; it builds both variants
and runs KAD-01 through KAD-09 and the whole-behaviour disjoint payload check. The individual commands
are then available from the repository root:

```bash
base=scripts/bench/libp2p-kad/target
for variant in integration integration-fixed; do
    exe="$base/$variant/target/debug/kad-integration-witness"
    "$exe"             # RPC binding, phases, custom quorum, disjoint payload
    "$exe" --records   # TTL, maintenance, inbound expiry, provider capacity
    "$exe" --routing   # bucket-zero and address uniqueness
    printf '%s\n' \
      '1:2:2,3|n:0:5|n:0:5|n:0:5|s:2:1|n:0:5|n:0:5|s:3:-|r' \
      '1:2:2,3|n:0:5|n:0:5|n:0:5|s:2:1|n:0:5|n:0:5|f:3|r' \
      | "$exe" --disjoint-traces
done
```

The last two inputs are KAD-10's success/failure traces, using fixture ranks C=1, A=2, B=3.
Their penultimate snapshots expose the callback boolean and shared cached response described above.
The lifecycle differential gate also retains these traces against the corrected source.

### Historical findings and mistakes in our own work — not new upstream bugs

- **HIST-01: #4932.** Already fixed upstream; originally catalogued in Zihao's survey. Our historical
  parent/fix witness reproduces its progress/capacity difference, not unsafe normal completion.
- **OWN-01: disjoint payload loss after adding the response guard.** KAD-10's false callback result
  made our initial corrected `Behaviour` discard a valid GET record accepted by a nonowner path.
  The intermediate fork printed `matching_record_delivered=false`; untouched upstream and the final
  corrected fork print `true`. This was our regression, fixed before `09b1ea65`, not a claim that
  original upstream discarded that payload.
- **OWN-02: requiring identical source/received record expiry.** Our initial retrieval composition
  used full-record equality across TTL encoding and receipt. Relative TTL rebasing invalidates that
  premise for ordinary finite records. The correction relates content separately from per-peer
  send/receive clocks and permits distinct repair deadlines. This was a specification/composition
  mistake, not an upstream defect.
- **Additional corrective boundaries, not independently reproduced findings:** fail-stop query-ID
  allocation avoids wraparound reuse; maintenance separates outgoing default publication expiry
  from an originally unbounded stored record. They are covered by the corrected contracts, but are
  not counted here as additional original-source executable counterexamples.
- **Not bugs claimed by this work:** a PUT ACK is not proof of storage, a provider advertisement
  completion is not remote confirmation, and local `stop_providing` cannot revoke messages already
  received by other nodes.

[kad-rpc-witness]: ../../../scripts/bench/libp2p-kad/integration/rpc.rs
[kad-record-behaviour-witness]: ../../../scripts/bench/libp2p-kad/integration/records_behaviour.rs
[kad-job-witness]: ../../../scripts/bench/libp2p-kad/integration/records_jobs.rs
[kad-wire-witness]: ../../../scripts/bench/libp2p-kad/integration/records_protocol.rs
[kad-record-witness]: ../../../scripts/bench/libp2p-kad/integration/records_witness.rs
[kad-routing-witness]: ../../../scripts/bench/libp2p-kad/integration/routing_source.rs
[kad-address-witness]: ../../../scripts/bench/libp2p-kad/integration/routing_addresses_source.rs
[kad-disjoint-witness]: ../../../scripts/bench/libp2p-kad/integration/disjoint_source.rs

## 2. Replay on the newest upstream (2026-10-05)

Every witness was rebuilt and rerun against the two newest versions of the code, with the tracked
integration `Cargo.lock` and `--locked`:

| Target | Version | Difference from the `4c083786` pin | Result |
|---|---|---|---|
| Upstream `master` | `2e3407e8` (2026-10-05, "update igd-next to 0.18", #6664) | three commits later, none under `protocols/kad`; the crate source is byte-identical | all ten reproduce |
| crates.io release | `libp2p-kad` 0.49.0 (published 2026-09-11, built from `7171dce2`) | `kbucket/key.rs` only: `construct_uint!` is called through `uint::` instead of a glob import (#6660), no change in behaviour | all ten reproduce |

"Reproduce" means that each of the sixteen observations the original witness prints for KAD-01 to
KAD-10 appears verbatim (for example `GET_VALUE matching_key=false: FoundRecord=true`,
`RECORD_JOB stale_expired_snapshot: replacement_survives=false`, `RECORD_WIRE subsecond: ttl=0
finite=false`, `routing-distance-one count=2 bucket0_visits=2`), and that KAD-10's two traces end with
the non-owner callback returning `false` and the cache left at `W`. The release result matters most:
the defects are in the version users install, not only on the development branch.

The replay used a copy of `integration/prepare.py` pointed at an exported tree instead of
`third_party/rust-libp2p`; the tracked script now takes such a tree (`--fork DIR`, added for K5, which runs the
same witnesses on the verified port).

## 3. Weighing the findings

The behaviour every witness shows is real: the witnesses run the upstream crate. Whether each is a defect
worth fixing is a separate question.

| Class | Finding | Why |
|---|---|---|
| Defect, reachable in the default configuration | KAD-01 | upstream's own handler says `// TODO: must check that the response corresponds to the request`, present since the handler was added (#580, 2018-11-29). The security weight is limited, since record values are not authenticated and a dishonest peer can return a false value for the right key anyway; the defect is a broken contract of the library |
| | KAD-02 | a late reply from a finished phase is applied to the next phase of the same query, e.g. a bootstrap lookup for one target absorbs a reply about another |
| | KAD-04 | a maintenance pass acting on an old snapshot deletes a fresh record stored under the same key, and still advertises a provider that was stopped or replaced: local data loss and stale advertisement |
| | KAD-09 | `Behaviour::on_address_change` calls `Addresses::replace`; a peer whose new address is already listed ends up with a duplicate entry. Low weight |
| | KAD-10 | `Query::on_success` / `on_failure` use the boolean only to count successes and failures, so upstream's visible effect is under-counted query statistics; the payload is still delivered |
| Defect, restricted trigger | KAD-05 | a record with less than a second to live is sent as never expiring; the code handles the already-expired case and misses this one. A receiver with the default 48-hour cap bounds the damage. The wrap above `u32::MAX` seconds needs a lifetime of over 136 years and does not matter in practice |
| | KAD-06 | contradicts the comment above it ("only if neither TTL is set is the record stored forever"); needs `record_ttl = None`, a documented but non-default setting |
| | KAD-03 | needs a caller to pass duplicate destinations to `put_record_to`; nothing forbids it, but upstream may call it misuse |
| Contested | KAD-07 | upstream deliberately drops newcomers to a full provider list (#5536); whether a local `start_providing` must then fail rather than report success is a question of how the API is read |
| | KAD-11 | a zero or overflowing job interval passed to a public `Config` setter panics the node (§5). Configuration only, not remote; the zero case was already noted downstream |
| | KAD-12 | an overflowing bucket pending timeout passed to `Config::set_kbucket_pending_timeout` panics the node the next time a confirmed peer meets a full bucket (§5). The value is local configuration, the moment is chosen by remote peers; no prior record found |
| | KAD-13 | an overflowing record or provider TTL passed to `Config::set_record_ttl` / `set_provider_record_ttl` lets any remote peer panic the node with an ordinary PUT_VALUE or ADD_PROVIDER request (§5). The heaviest of the K2 findings; no prior record found |
| Latent, not reachable in practice | KAD-08 | routing-table keys are SHA-256 hashes; a peer at XOR distance one from the local key needs a hash that differs from ours in the last bit only. The witness uses constructed keys |

**Seen on the public network (K8-3, `port-audit.md` §7).** An instrumented copy of upstream on the public IPFS
DHT, three 10-minute runs: KAD-18's condition about 225 times a run (87–122 of them reported to the application),
KAD-16's in about 39,000 GET_PROVIDERS replies a run, KAD-02's a conservative 10–31 times a run (bootstrap phases),
KAD-01's never (no dishonest peer met).

For a paper: KAD-01, -02, -04, -05 and -06 as the main findings, KAD-09, -10 and -03 as minor ones,
KAD-07 as an API-contract inconsistency, and KAD-08 as a latent defect, stated as unreachable.

## 4. How the findings were found (the detection record, K6)

The K3 refinement proof ran on the unmodified port (`port-audit.md`: syntax-level changes only) and logged every
failed obligation before any gate, witness or fix ([failure-log.md](failure-log.md), 37 entries with K7-1 and K7-2; the raw Verus
output of each is under `evidence/`). A failure is classified as *spec too strict* (the spec is widened in a
general action), *code violates the spec* (a boundary row gates the path, and the failure is matched to a finding),
or *proof incomplete*. The table maps each finding to the failed obligation that exposed it. "Verifier first" means
the failure came before any witness was written in this work; for KAD-01 to KAD-10 the first cut had witnesses
already (§1), so for them the entry records that the unmodified code fails the new spec at the predicted place.

| Finding | Step | Failed obligation (failure-log) | Gate | Evidence | Witness |
|---|---|---|---|---|---|
| KAD-01 | K3-5b | `RecvResponse`: the reply matches the request it answers (`request_matches`): the kind (#27), a GET record's key (#28), a PUT echo's key and value (#30) | KG28 | `k3-5-f27-f29-raw.txt`, `k3-5-f30-raw.txt` | `rpc.rs` (first cut) |
| KAD-02 | K7-1 | `RecvResponse`: the reply answers the pending request of the query's current step; a bootstrap's earlier phase's request is not ruled out (#36) | KG37 | `k7-1-f36-raw.txt` | `rpc.rs` (first cut); `BOOTSTRAP_TIMEOUT` (K7-1, no `finish`) |
| KAD-03 | K3-6c | `StartQuery(Put)`: the quorum is at most the number of distinct destinations (#16) | KG21 | `k3-6-f16-f17-raw.txt` | `records_behaviour.rs` (first cut) |
| KAD-04 A | K3-7 | `Expire`: the record stored now has expired; the job tested its snapshot copy (#32) | KG31 | `k3-7-f32-raw.txt` | `records_jobs.rs` (first cut) |
| KAD-04 B | K3-7 | `providing_ok` (KG26): a provider publication is for a key the node still provides (#33) | KG32 | `k3-7-f33-f34-raw.txt` | `records_jobs.rs` (first cut) |
| KAD-04 C | — | pending: since failure-log #25 the announced addresses are the node's choice, so stale ones violate nothing (user, 2026-10-07/08) | — | — | `records_jobs.rs` (first cut) |
| KAD-04 D | K3-7, verifier first | `StartQuery(Put)`: the record published is the stored one (#34) | KG33 | `k3-7-f33-f34-raw.txt` | `stale_republish` |
| KAD-05 | K3-6d | `SendRequest`: the record's wire lifetime is its remaining lifetime (#23) | KG25 | `k3-6-f22-f23-raw.txt` | `records_protocol.rs` (first cut) |
| KAD-06 | K3-3a | `RecvPut`: a stored deadline is no later than the decoded one (#4) | KG13 | `k3-3-f3-f4-raw.txt` | `records_witness.rs` (first cut) |
| KAD-07 | K3-2a, K3-2b | `start_providing`'s outcome against the store's contract (#2); `MemoryStore::add_provider` against that contract (#35) | KG12 | `k3-2-f2-raw.txt`, `k3-2b-f35-raw.txt` | first cut |
| KAD-08 | K3-3b | `ClosestBucketsIter::next`: a bucket not yielded before (#11) | KG15 | `k3-3-f11-raw.txt` | first cut |
| KAD-09 | K3-8 | none: the spec's addresses are a set, so a duplicate is not a spec state; outside the spec | — | — | first cut |
| KAD-10 | K7-2 | the disjoint iterator's `on_success` / `on_failure` against the spec's `learn` / `failed`: the request's outcome is recorded (#37) | KG38 | `k7-2-f37-raw.txt` | `disjoint_source.rs` (first cut) |
| KAD-11, -12, -13 | K2, verifier first | exec safety on the unmodified port (§5) | KG10 | `k2-step9/10/11-raw.txt` | `job_interval`, `pending_timeout`, `remote_ttl` |
| KAD-14 | K3-3c, verifier first | `closest_reply`: the reply is cut at the replication factor (#13) | KG16 | `k3-3-f12-f13-raw.txt` | `k3_witnesses` |
| KAD-15 | K3-6d, verifier first | `SendAddProvider`: the node provides the key (`theorem_provider_intent`) (#24) | KG26 | `k3-6-f24-f25-raw.txt` | `k3_witnesses` |
| KAD-16 | K3-5b, verifier first | `RecvResponse`: the lookup learns the closer peers (#29) | KG29 | `k3-5-f27-f29-raw.txt` | `k3_witnesses` |
| KAD-17 | K3-5a, verifier first | `connection_updated`: a connected peer with an address runs in server mode (#26) | KG27 | `k3-5-f26-raw.txt` | `client_mode` |
| KAD-18 | K3-4b, verifier first | a response arm's event is a spec output (`reports_output`), for a lookup that no longer waits for the source (#31) | KG30 | `k3-4b-f31-raw.txt` | `late_reply` |

Of the 18 findings (counting KAD-04's cases once), 14 are caught by the refinement proof (KAD-01, -02, -03, -04
A/B/D, -05, -06, -07, -08, -10, -14, -15, -16, -17, -18; KAD-02 since K7-1 brought bootstrap into the gate, KAD-10
since K7-2 verified the disjoint iterator against the spec's disjoint paths), 3 by the exec-safety pass of K2 (KAD-11,
-12, -13), and 1 is not reached: KAD-09 lies outside the spec (KAD-04 case C is pending). Nine
items are new in this work and were found by the verifier before any witness: KAD-14 to KAD-18 and KAD-04 case D
(K3), KAD-11 to KAD-13 (K2).

**Before K3 (the first cut, kept for the record).** The first cut's proofs checked the corrected fork, and its
history did not show which finding first appeared as a failed obligation; re-injecting upstream behaviour into that
port failed contracts that mostly restated the fixes. That is why K3 re-ran the detection on the unmodified port
against an abstract spec written before the coupling, with the protocol of `roadmap.md` §6.

## 5. Findings on the unmodified port

Found while moving the unmodified upstream code into `verus!` (`port-audit.md` §4). Each entry gives the
obligation first and the witness second, in the order they happened.

### KAD-11 — A zero or overflowing job interval panics the periodic jobs

- **Source:** `jobs.rs::PutRecordJob::{new, poll}`, `AddProviderJob::{new, poll}`; the values come unchecked
  from `Config::set_replication_interval`, `set_publication_interval` and
  `set_provider_publication_interval` through `Behaviour::with_config` (`behaviour.rs`).
  **Witness:** [job_interval/main.rs][kad-job-interval-witness], `bash scripts/bench/libp2p-kad/job_interval/run.sh`.
- **The obligation (K2 step 3).** Each job's `poll` ends a run with `assert!(!self.inner.check_ready(cx, now))`,
  which K2 turns into a call of `abort` (`requires false`), so the verifier must show the assertion holds.
  `check_ready`'s trusted contract says it returns `now >= deadline || delay_fired(delay)`. Just before the
  assertion the job sets `deadline = now + interval` and `delay = Delay::new(interval)`, so the call is
  unreachable exactly when `interval` is positive. With the job invariant `wf` stating
  `dur_ticks(interval) > 0` and `bounded_dur(interval)`, `jobs.rs` verifies (9 items); with the positivity
  clause removed, both `abort` calls fail ("precondition not satisfied", `jobs.rs` lines 316 and 417 of
  the port). The constructors therefore require a positive bounded interval. The second clause,
  `bounded_dur`, is the precondition of `Instant + Duration` (std panics on overflow), needed by `new`'s
  `now + interval`.
- **Who violates it.** The three setters store any `Option<Duration>`, and `with_config` passes it to the
  constructors. With `with_config` in `verus!` and no precondition (K2 step 10), the verifier rejects both
  constructor calls ("precondition not satisfied", [evidence/k2-step10-raw.txt](evidence/k2-step10-raw.txt));
  `with_config` now carries `requires config.wf()`, a precondition on the caller of the public API that the
  setters do not ensure (boundary row KG10).
- **Also on this family: the periodic bootstrap interval.** The same run rejects `bootstrap::Status::new`,
  whose `Delay::new(interval)` needs a bounded interval; `Config::set_periodic_bootstrap_interval` does not
  ensure it. Whether this panics depends on the timer crate: futures-timer 3.0.3, which upstream's own lock
  pins, computes `Instant::now() + dur` and panics in `with_config` (`futures-timer-3.0.3/src/native/delay.rs:37`);
  3.0.4 saturates to a far-future deadline instead. Witness:
  `bash scripts/bench/libp2p-kad/bootstrap_interval/run.sh 3.0.3` (panics) and `... 3.0.4` (does not).
- **Failure (witnessed).** `Duration::ZERO` for any of the three intervals: the job is ready at once, the
  snapshot drains (an empty store suffices), the job re-arms with `deadline = now`, and the assertion fails
  on the first `Behaviour::poll`: `assertion failed: !self.inner.check_ready(cx, now)` at `jobs.rs:251`
  (records) or `:331` (providers). `Duration::MAX` panics earlier, in the constructor:
  `overflow when adding duration to instant` at `jobs.rs:153` / `:274`. `assert!` is not `debug_assert!`,
  so release builds panic too. A control run with the jobs disabled does not panic.
- **Reproduced on:** the pin `4c083786`, `master` `2e3407e8`, and the 0.49.0 release (its `jobs.rs` and
  `behaviour.rs` are byte-identical to `master`'s).
- **Weight.** A configuration-only trigger: a remote peer cannot cause it. Nothing in the setters' docs
  forbids zero (`None` is the documented way to disable a job), and the failure is a panic of the node's
  event loop rather than an error at configuration time.
- **Prior record.** The zero case is already public downstream: a review comment of 2026-09-08 on
  [telcoin-network #1299](https://github.com/Telcoin-Association/telcoin-network/pull/1299) describes the same
  panic at the same assertion and works around it by validating the configuration at startup. A targeted
  search found no upstream rust-libp2p issue for it, and nothing for the `Duration::MAX` overflow. So the
  zero case is an independent rediscovery, not a new bug; what is new is that it fell out of a proof
  obligation of the unmodified code. The overflow belongs to the class of
  [CVE-2026-34219](https://cvefeed.io/vuln/detail/CVE-2026-34219) (gossipsub, `Instant` + remote backoff), but
  here the duration is local configuration.
- **How it was found.** Through verification: a finding counts as found by the method when the verifier
  confirms it (user, 2026-10-06). The verifier required the positivity clause, rejecting both `abort` calls
  without it, and the witness was written after. The obligation is one of exec safety (K2), not a violation of
  the abstract spec. Order of events, for the record: the clause was expected while writing the contract of
  `check_ready`.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-09).** `Config`'s setters cap or drop the durations the
  behaviour cannot use, `with_config`'s precondition is gone, and regression tests that fail on upstream pass
  ([fixes.md](fixes.md) §4, [evidence/fix-kad11-12-13.txt](evidence/fix-kad11-12-13.txt)).

### KAD-12 — An overflowing bucket pending timeout panics on a peer's arrival

- **Source:** `kbucket/bucket.rs::KBucket::insert`, the `Connected` arm on a full bucket:
  `replace: Instant::now() + self.pending_timeout`. The value comes unchecked from
  `Config::set_kbucket_pending_timeout` through `KBucketConfig` and `KBucketsTable::new`.
  **Witness:** [pending_timeout/main.rs][kad-pending-timeout-witness],
  `bash scripts/bench/libp2p-kad/pending_timeout/run.sh`.
- **The obligation (K2 step 8).** `Instant + Duration` panics on overflow, so the addition needs
  `bounded_dur(pending_timeout)`. The bucket invariant carries it and `KBucket::new` requires it of its
  configuration (`KBucketConfig::wf`); with the clause removed from the invariant, the addition fails
  ("precondition not satisfied", `kbucket/bucket.rs` line 388 of the port). The setter stores any `Duration`.
  The caller's side is reported too: `KBucketsTable::new` requires the configuration's bound for every
  bucket, and with `with_config` in `verus!` and no precondition, the verifier rejects that call
  ([evidence/k2-step10-raw.txt](evidence/k2-step10-raw.txt); boundary row KG10).
- **Failure (witnessed).** Two in-memory swarms (libp2p-swarm-test) with identify and Kademlia. Node X has
  bucket size 1 and pending timeout `Duration::MAX`, and knows one disconnected peer A in the bucket of peer B.
  X dials B; identify confirms that B speaks Kademlia; X inserts B as connected; the bucket is full and its
  first node is disconnected, so B becomes the pending node, and computing its eviction time panics:
  `overflow when adding duration to instant` at `kbucket/bucket.rs:340`. The control run (default 60 s) takes
  the same path and emits `PendingRoutablePeer` for B.
- **Reproduced on:** the pin `4c083786` and `master` `2e3407e8`; `kbucket/bucket.rs` is byte-identical in the
  0.49.0 release.
- **Weight.** Only absurd values overflow (beyond about 2^63 seconds for std's `Instant` on Linux), but
  `Duration::MAX` is a natural way to say "never evict", nothing in the setter's docs forbids it, and the panic
  is then triggered by ordinary remote activity: any peer that connects into a full bucket. Bucket size 1 only
  makes the witness short; any full bucket will do.
- **Prior record.** A targeted search found no report. The class is that of KAD-11 (configured durations used
  unchecked) and of [CVE-2026-34219](https://cvefeed.io/vuln/detail/CVE-2026-34219) (`Instant` overflow), but the
  site and the setter are different.
- **How it was found.** Through verification (the verifier confirms it; user's criterion, 2026-10-06): the
  verifier requires the bound, rejects the addition without it, and rejects `with_config`'s call without a
  precondition; the witness was written last. An exec-safety obligation (K2), not a spec violation. Order of
  events, for the record: the addition was noticed while planning the bucket invariant.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-09).** `Config`'s setters cap or drop the durations the
  behaviour cannot use, `with_config`'s precondition is gone, and regression tests that fail on upstream pass
  ([fixes.md](fixes.md) §4, [evidence/fix-kad11-12-13.txt](evidence/fix-kad11-12-13.txt)).

### KAD-13 — An overflowing record or provider TTL lets any peer panic the node

- **Source:** `behaviour.rs::record_received`, `now + exp_decrease(ttl, num_beyond_k)`, and
  `behaviour.rs::provider_received`, `Instant::now() + ttl`. The TTLs come unchecked from
  `Config::set_record_ttl` and `Config::set_provider_record_ttl`. Both functions run on every inbound
  PUT_VALUE and ADD_PROVIDER request.
  **Witness:** [remote_ttl/main.rs][kad-remote-ttl-witness], `bash scripts/bench/libp2p-kad/remote_ttl/run.sh`.
- **The obligation (K2 step 9), verifier first.** With both functions moved into `verus!` unchanged and no
  contract, the verifier rejects exactly two expressions and nothing else in them: "precondition not
  satisfied" at `now + exp_decrease(ttl, num_beyond_k)` and at `Instant::now() + ttl` (`Instant + Duration`
  panics on overflow). Giving `Behaviour` the invariant that both configured TTLs are bounded, and
  `exp_decrease` the contract that it never lengthens its argument, both functions verify. The setters store any
  `Duration`, so `Behaviour::with_config` cannot establish the invariant: with `with_config` in `verus!` and
  no precondition, the verifier rejects its postcondition `r.wf()`
  ([evidence/k2-step10-raw.txt](evidence/k2-step10-raw.txt); boundary row KG10).
- **Failure (witnessed).** Two in-memory swarms (libp2p-swarm-test) with identify and Kademlia. B dials X and
  adds X to its routing table, then calls `put_record` (or `start_providing`) for some key: X, B's only peer,
  receives a PUT_VALUE (or ADD_PROVIDER) request. With X's record TTL (or provider TTL) set to `Duration::MAX`,
  X panics while computing the record's expiry: `overflow when adding duration to instant` at `behaviour.rs:1866`
  (records) and `behaviour.rs:1959` (providers). The control runs (default TTLs) show X receiving and processing
  the same requests (`Event::InboundRequest::PutRecord` / `AddProvider`) without panicking.
- **Reproduced on:** the pin `4c083786` and `master` `2e3407e8`; `behaviour.rs` is byte-identical in the 0.49.0
  release.
- **Weight.** The trigger is any remote peer sending an ordinary request; the misconfiguration only has to be
  present. A huge TTL is a plausible way to ask for "records never expire locally", the more so since the
  documented way, `None`, has its own defect (KAD-06: it erases a finite expiry received with the record). For
  records, `exp_decrease` halves the TTL once per node beyond the replication factor between the local node and
  the key, so very large tables can bring the value back under the limit; small and medium deployments cannot.
- **Prior record.** A targeted search found no report for Kademlia. The same class was fixed elsewhere in
  rust-libp2p: rendezvous capped remote TTLs before building an expiry timer
  ([#6619](https://github.com/libp2p/rust-libp2p/pull/6619)), and gossipsub's remote backoff overflow is
  [CVE-2026-34219](https://cvefeed.io/vuln/detail/CVE-2026-34219). Here the duration is local configuration and
  the moment is chosen by any remote peer.
- **Also on this setter: the local API.** `put_record` and `put_record_to` compute `Instant::now() + ttl` from
  the same record TTL. Run on the unchanged functions with no contract (K2 step 11), the verifier rejects
  exactly these two additions ([evidence/k2-step11-raw.txt](evidence/k2-step11-raw.txt)); both verify under
  `Behaviour::wf`. The witness's `local_*` cases call them without a swarm: `Duration::MAX` panics at
  `behaviour.rs:876` and `:921`.
- **How it was found.** Through verification (the verifier confirms it; user's criterion, 2026-10-06): run on
  the unchanged functions, the verifier named exactly these two expressions
  ([evidence/k2-step9-raw.txt](evidence/k2-step9-raw.txt)), and rejected `with_config`'s postcondition
  ([evidence/k2-step10-raw.txt](evidence/k2-step10-raw.txt)); the witness was written after. An exec-safety
  obligation (K2), not a spec violation. Order of events, for the record: the sites were first seen in a scan
  for duration arithmetic while choosing the next file.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-09).** `Config`'s setters cap or drop the durations the
  behaviour cannot use, `with_config`'s precondition is gone, and regression tests that fail on upstream pass
  ([fixes.md](fixes.md) §4, [evidence/fix-kad11-12-13.txt](evidence/fix-kad11-12-13.txt)).

### KAD-14 — Closer-peer replies ignore the configured replication factor

- **Source:** `behaviour.rs::find_closest_local_peers`, `.take(K_VALUE.get())`. Its documentation says the
  function "only returns number of peers equal to configured replication factor"; the code takes the
  constant `K_VALUE` (20) whatever `Config::set_replication_factor` set. It serves the closer peers of every
  inbound `FIND_NODE`, `GET_VALUE` and `GET_PROVIDERS` request.
- **The obligation (K3-3), verifier first.** The serving arms must answer with a valid list of closer peers
  (the spec's `closest_reply`: at most `k` peers, and nothing nearer left out unless the list holds `k`,
  where `k` is the replication parameter). With the walk's schedule verified (`ClosestBucketsIter`) and the
  reply's order and distinctness proved (`reply.rs`), the obligation fails on exactly the conjuncts that
  compare the reply's length with the replication parameter: `r.len() <= c.replication` and, for a peer left
  out, `c.replication == 20` ([failure-log](failure-log.md) #13,
  [evidence/k3-3-f12-f13-raw.txt](evidence/k3-3-f12-f13-raw.txt)). Under the gate KG16 (the factor is 20)
  it verifies.
- **Failure.** With a replication factor above 20, a node's reply omits nearer peers it knows of, so each
  lookup step learns at most 20 candidates although the lookup aims at the factor's number of closest peers;
  with a factor below 20, replies are longer than the protocol parameter.
- **Witness.** [k3_witnesses/main.rs][kad-k3-witnesses] (`kad14`), unmodified upstream, 5 of 5 runs
  ([evidence/kad-14-15-16-witness.txt](evidence/kad-14-15-16-witness.txt)): a node configured with replication factor 3 and 10 peers in its table answers a
  FIND_NODE with all 10 (`find_node_reply_closer_peers=Some(10)`), as it does with factor 20.
- **Weight.** Minor: correctness of lookups is preserved by iteration; the defect is a documented contract
  the code does not keep, observable only with a non-default factor.
- **Prior record (checked 2026-10-08, branch `libp2p-kad-fixes`).** The cut at `K_VALUE` is upstream's choice:
  [#5971](https://github.com/libp2p/rust-libp2p/pull/5971) (commit 12acde3b, April 2025, after discussion
  [#5969](https://github.com/libp2p/rust-libp2p/discussions/5969)) replaced `.take(replication_factor)` with
  `.take(K_VALUE.get())` and added the test `get_closest_peers_should_return_up_to_k_peers`. The doc comment was
  left as it was. So the code does what upstream intends, and the stale part is the comment. Our spec ties the
  reply's length to the replication parameter, so it disagrees with that intent. Held for the user: either the
  spec cuts replies at `K_VALUE` (a spec change), or the finding stays a code/documentation mismatch ([fixes.md](fixes.md) §2).
- **How it was found.** Through verification (the verifier confirms it; user's criterion, 2026-10-06).

### KAD-15 — A publication keeps announcing the node after `stop_providing`

- **Source:** `behaviour.rs::stop_providing` and the publication query `start_providing` starts
  (`QueryInfo::AddProvider`, its second phase sent from `poll`).
- **The obligation (K3-6d), verifier first.** Each ADD_PROVIDER the behaviour hands out must be one the spec
  allows: `SendAddProvider` requires the node to provide the key, and `theorem_provider_intent` states that
  after `StopProviding(key)` and until a new `StartProviding(key)` the node sends no ADD_PROVIDER for it. The
  obligation fails on exactly that conjunct ([failure-log](failure-log.md) #24,
  [evidence/k3-6-f24-f25-raw.txt](evidence/k3-6-f24-f25-raw.txt)). Under the gate KG26 (no publication of the
  key runs when the application stops providing it) it verifies.
- **Failure.** `stop_providing(key)` removes the own provider record but leaves the running publication of
  `key` in the pool; once its lookup ends, it announces the node as a provider to the closest peers. KAD-04's
  failure B is the same effect through the maintenance job's snapshot; this is the publication's own query.
- **Witness.** [k3_witnesses/main.rs][kad-k3-witnesses] (`kad15`), unmodified upstream, 5 of 5 runs
  ([evidence/kad-14-15-16-witness.txt](evidence/kad-14-15-16-witness.txt)): X calls `start_providing(key)` and then `stop_providing(&key)`; X no longer provides the
  key (`x_still_provides=false`), yet Y receives X's ADD_PROVIDER and stores X as a provider of the key.
- **Weight.** Minor: the peers receive a provider record the node no longer backs, until it expires.
- **Prior record (checked 2026-10-08).** No issue or PR about it found. `stop_providing` has removed only the local
  record since [#1189](https://github.com/libp2p/rust-libp2p/pull/1189) (2019); its documentation says it "stops the
  local node from announcing that it is a provider for the given key".
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-08).** An announcement goes out only while the node provides
  the key, KG26's `requires` and invariant are gone, and a regression test that fails on upstream passes
  ([fixes.md](fixes.md) §4, [evidence/fix-kad15.txt](evidence/fix-kad15.txt)).
- **How it was found.** Through verification (user's criterion, 2026-10-06; classification by the user,
  2026-10-07).

### KAD-16 — A GET_PROVIDERS reply's providers become lookup candidates

- **Source:** `behaviour.rs`, the `GetProvidersRes` arm of `on_connection_handler_event`
  (`self.discovered(&query_id, &source, closer_peers.iter().chain(provider_peers.iter()))`).
- **The obligation (K3-5b), verifier first.** A lookup reply is `RecvResponse`, which learns the reply's closer
  peers. The obligation fails on that update: the code's candidates also gain the reply's providers
  ([failure-log](failure-log.md) #29, [evidence/k3-5-f27-f29-raw.txt](evidence/k3-5-f27-f29-raw.txt)). Under the gate KG29 (the providers are among the
  closer peers, or are the node) it verifies.
- **Failure.** A provider of the key, which may be far from it in the keyspace, enters the provider lookup as a
  candidate referred by the replying peer; the lookup then contacts it and may count it among the peers it
  converges on.
- **Weight.** Minor: candidates are still real peers referred by a peer that answered; the lookup's result can
  include peers that were never anyone's closer peers.
- **Witness.** [k3_witnesses/main.rs][kad-k3-witnesses] (`kad16`), unmodified upstream, 5 of 5 runs
  ([evidence/kad-14-15-16-witness.txt](evidence/kad-14-15-16-witness.txt)): X looks up the providers of a key; Y's reply names provider P, which is not among its closer
  peers; X then sends P a GET_PROVIDERS request (`p_sent_get_providers=true`). Without the provider record at Y,
  P is never contacted.
- **Prior record (checked 2026-10-08).** Introduced by [#1097](https://github.com/libp2p/rust-libp2p/pull/1097)
  ("Fix self-dialing in Kademlia", 2019): before it, the arm gave the query only the closer peers; #1097 folded closer
  peers and providers into one `discovered` call. No issue or PR about providers as candidates was found.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-08).** Only the closer peers are candidates (the providers'
  addresses are still filed), KG29's axiom is gone, and a regression test that fails on upstream passes
  ([fixes.md](fixes.md) §4, [evidence/fix-kad16.txt](evidence/fix-kad16.txt)).
- **How it was found.** Through verification (user's criterion, 2026-10-06; classification by the user,
  2026-10-07).

[kad-job-interval-witness]: ../../../scripts/bench/libp2p-kad/job_interval/main.rs
### KAD-17 — A client-mode peer the node dialed enters the routing table

- **Source:** `handler.rs::on_fully_negotiated_inbound`, which marks the protocol supported on the first inbound
  Kademlia stream ("we know that the remote is configured with the same protocol name"), and the behaviour's
  `ProtocolConfirmed` arm, which then calls `connection_updated` with the dialed address.
- **The obligation (K3-5a), verifier first.** The spec's routing table admits only peers that run in server mode
  (`Insert` / `SetPending`), so `connection_updated` requires it of a connected peer with an address. Nothing in
  the code discharges it at the `ProtocolConfirmed` arm; without a trusted clause the verifier rejects the
  precondition there ([failure-log](failure-log.md) #26, [evidence/k3-5-f26-raw.txt](evidence/k3-5-f26-raw.txt)).
  Reading the handler for a boundary clause showed the inbound path. Under the gate KG27 (a peer that confirms
  the protocol on a connection the node dialed runs in server mode) it verifies.
- **Failure.** A server-mode node X dials C, a peer in client mode (C does not accept Kademlia streams). When C
  uses the connection for a lookup of its own, X's handler reports `ProtocolConfirmed` with the dialer's address
  and X inserts C into its routing table. X's later lookups contact C, whose requests fail; X also hands C out as
  a closer peer. Identify corrects the status only if it is in use and its report arrives first (not tested).
- **Witness.** [client_mode/main.rs][kad-client-mode-witness]: two in-memory swarms on unmodified upstream, no
  identify, 5 of 5 runs ([evidence/kad-17-witness.txt](evidence/kad-17-witness.txt)). A silent client-mode C
  stays out of X's table; a client-mode C that issues one lookup is inserted (`RoutingUpdated`), and X's next
  lookup ends with no peers; a server-mode C in the same steps is inserted and returned.
- **Weight.** Minor to moderate: the IPFS Kademlia DHT spec states that "DHT Clients are never included in a
  Routing Table" and that a client must not offer the protocol for incoming streams
  ([kad-dht spec](https://specs.ipfs.tech/routing/kad-dht/)); this path admits one, wasting lookup requests and
  handing out a peer that serves nothing. Needs the node to dial the client.
- **Prior record.** A targeted search (2026-10-07) found no report.
- **Fixed (branch `libp2p-kad-fixes`, 2026-10-09).** The handler no longer confirms the protocol on an inbound
  stream; KG27's axiom is now a true trusted fact about the handler, and a regression test that fails on upstream
  passes ([fixes.md](fixes.md) §4, [evidence/fix-kad17.txt](evidence/fix-kad17.txt)). Without identify, a server-mode
  peer that only opens streams to the node is no longer inserted on that evidence.
- **How it was found.** Through verification (user's criterion, 2026-10-06; classification by the user,
  2026-10-07); the witness was written after.

### KAD-18 — A reply that arrives after its peer failed is still reported

- **Source:** `behaviour.rs::on_dial_failure` and `on_connection_closed` (`for query in self.queries.iter_mut() {
  query.on_failure(&peer_id); }`), with the `GetRecordRes` and `GetProvidersRes` arms of `on_connection_handler_event`.
- **The obligation (K3-4b), verifier first.** Coupling the connection events made a lookup's request leave the spec's
  pending set when a dial failure or a closed connection fails its peer (`RequestFailed`), so KG2 could no longer
  promise that a response answers a pending request. With each response arm's application event tied to one spec
  output, the verifier rejects exactly the branch where the lookup no longer waits for the source
  ([failure-log](failure-log.md) #31, [evidence/k3-4b-f31-raw.txt](evidence/k3-4b-f31-raw.txt)). Under the gate KG30
  (such a reply reports neither a record nor providers) it verifies.
- **Failure.** A dial failure fails the peer in every query even while a connection to it is up and a request is in
  flight on it; a request parked in `pending_rpcs` for a dial is not cleared either, and goes out on the next
  connection to the peer. When the reply arrives, the arm reports `FoundRecord` (or `FoundProviders`) from a peer the
  query counts as failed.
- **Witness.** [late_reply/main.rs][kad-late-reply-witness]: three in-memory swarms on unmodified upstream, 5 of 5 runs
  ([evidence/k3-4b-f31-witness.txt](evidence/k3-4b-f31-witness.txt)). X asks Y for a record while Y is not polled; a dial
  to Y at an unreachable address fails; Y then answers, and X reports the record from Y with
  `failures=1 successes=0` in the query's statistics. A third swarm Z, asked and never polled, keeps the query running.
- **Weight.** Minor: the record is genuine and the peer was asked; the inconsistency is between the query's account
  of the peer (failed, already replaced in the lookup) and what it reports. Same family as KAD-02 (a late reply
  accepted), within one step.
- **Prior record (checked 2026-10-08).** No issue or PR about it found. The arm has taken a reply's record before
  handing the reply to the query since at least before [#2712](https://github.com/libp2p/rust-libp2p/pull/2712)
  (2022), when it also counted the record toward the quorum.
- **Fixed and proved (branch `libp2p-kad-fixes`, 2026-10-08).** The arms report only what the query takes, KG30's
  axiom is gone, and a regression test that fails on upstream passes ([fixes.md](fixes.md) §4,
  [evidence/fix-kad18.txt](evidence/fix-kad18.txt)).
- **How it was found.** Through verification (user's criterion, 2026-10-06; classification by the user, 2026-10-07);
  the witness was written after.

[kad-client-mode-witness]: ../../../scripts/bench/libp2p-kad/client_mode/main.rs
[kad-k3-witnesses]: ../../../scripts/bench/libp2p-kad/k3_witnesses/main.rs
[kad-stale-republish-witness]: ../../../scripts/bench/libp2p-kad/stale_republish/main.rs
[kad-late-reply-witness]: ../../../scripts/bench/libp2p-kad/late_reply/main.rs
[kad-remote-ttl-witness]: ../../../scripts/bench/libp2p-kad/remote_ttl/main.rs
[kad-pending-timeout-witness]: ../../../scripts/bench/libp2p-kad/pending_timeout/main.rs

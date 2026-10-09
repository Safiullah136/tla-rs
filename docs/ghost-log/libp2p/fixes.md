# libp2p-kad: the fixes, proved (branch `libp2p-kad-fixes`)

> Started 2026-10-08 at the user's request, after O-K1 showed that KAD-10 stalls disjoint lookups in
> practice (`roadmap.md` §0.1). The branch starts from the closed line (`libp2p-kad-spec` at 8feb32cf). On this
> branch the port is no longer upstream's code: each fix changes the code on purpose.

## 0. Status (2026-10-09)

Every finding in scope is fixed but one, and every fix is verified with its gate removed, except KAD-17, whose fix
lies in the trusted handler.
- **Fixed and proved (15):** KAD-10, KAD-06, KAD-08, KAD-03, KAD-05, KAD-16 (tier 1); KAD-18, KAD-15, KAD-04 cases A,
  B and D, KAD-07, KAD-11, KAD-12, KAD-13 (tier 2); KAD-02, KAD-01 (tier 3). Their gate rows are gone; KG10 became a
  trusted row (`Config::new`'s defaults). 760 items verified, 0 errors, no automatically chosen triggers.
- **Fixed, trusted (1):** KAD-17. The fix is in the handler, outside the verified code (KG20); KG27's axiom stays and is
  now true of the code.
- **Held for the user (1):** KAD-14. The `K_VALUE` cut is upstream's choice (#5971); following it needs a spec change
  (§2).
- **Out of scope:** KAD-09 (outside the spec), KAD-04 case C (never ruled a violation).

The fork of the fixed port passes upstream's suite with 17 regression tests (90 + 4), each failing on unmodified
upstream. Every first-cut witness line of a fixed finding prints the first cut's corrected outcome. The lifecycle
differential agrees with upstream except where KAD-10 and KAD-08 change behaviour, every difference explained. The
disjoint network lookups that stalled for 10 s on upstream (O-K1) run without a stall, about 1.9 s per 60 lookups
instead of 10.9 s to 20.8 s ([evidence/fix-perf.txt](evidence/fix-perf.txt)); the other workloads are as on the main
line. Interoperability with go-libp2p-kad-dht is as upstream's ([evidence/fix-interop.txt](evidence/fix-interop.txt)). The repository gate
(`scripts/ci_local.sh format test lint rolling drift`, rolling Verus 1004) is at its baseline: format, test, lint and
drift pass; rolling has the two known errors (`membership_induction.rs:230`, `libp2p_kad/disjoint.rs:685`), and its
automatically chosen triggers are all in `ports/libp2p_kad/`, none in `ports/kad` or the spec.

New trusted facts the fixes rely on, each small: a second is a positive number of ticks (KAD-05, KG3);
`Duration::subsec_nanos` and `Duration::is_zero` as std documents them (KAD-05, KAD-11); key equality is byte
equality (KAD-04); `store.provided()` yields the owner's records (KAD-04, KG5); `Config::new`'s defaults (KG10);
`Config`'s field-wise clone; the handler hands back a request's phase token (KAD-02, KG2); a query's phase counter
stays below `usize::MAX` (KAD-02, KG17). The spec's model is unchanged; its proof gained one invariant clause
(`step_ok`, KAD-01).

Performance after the fixes, against upstream: the disjoint network lookups are 5-10× faster (KAD-10); the local query
workloads were 30-50% slower, the port's known overhead P-K2, which this branch now removes (made on `libp2p-kad-perf`, merged 2026-10-09) (std's mutable
iterators through trusted forwards with a prophecy): the query workloads are then at upstream's speed
(`port-audit.md` §6, [evidence/perf-pk2.txt](evidence/perf-pk2.txt)).

Design choices to review: a zero job interval disables the job and durations are capped at `u32::MAX` seconds
(KAD-11/12/13); a new error variant, `Error::MaxProvidersPerKey` (KAD-07); without identify, a server-mode peer that
only opens streams to the node is no longer inserted (KAD-17).

## 1. What a fix is here

Every code violation of the K line is a gate row: an axiom, or a `requires` the code cannot meet. The proof
holds because of that row. A fix here is complete only when all of the following hold:

1. **The code.** The smallest change that makes the code do what the spec says, in upstream's style. Each changed
   line is marked `// [fix, KAD-xx]`. Ghost code may change with it.
2. **The proof.** The gate row's axiom or `requires` is deleted, and the kad modules verify without it. Any
   contract the fix strengthens is stated and proved, not assumed.
3. **The spec.** It does not change. A fix that seems to need a spec change is stopped and brought to the user.
4. **The checks.** On a fork carrying the fixed port:
   - upstream's kad suite passes;
   - the finding's witness no longer shows the bad outcome;
   - the lifecycle differential still agrees wherever the fix does not change behaviour;
   - O-K1's workload is rerun for KAD-10, and the perf suite at the end.
5. **The record.** A row in §3: the change, the proof delta, the evidence file, the commit.

Out of scope:
- KAD-09: it lies outside the spec.
- KAD-04 case C: never ruled a violation (`findings.md` §4).

## 2. The order

Smallest and most local first. Fixes that change request identity or the handler come last, because they touch
the trusted transport boundary (KG2, KG20) and may need its contract restated.

| Tier | Finding (gate) | The bug | The fix, as planned |
|---|---|---|---|
| 1 | KAD-10 (KG38) | the disjoint iterator records an outcome only if the owning path takes it | record the outcome whenever it is still `Waiting` (O-K1's `kg38fix.diff`) |
| 1 | KAD-06 (KG13) | with `record_ttl = None`, a received finite deadline becomes "never expires" | keep the received deadline when no local TTL caps it |
| 1 | KAD-14 (KG16) | closer-peer replies are cut at `K_VALUE`, not the replication factor | **held for the user**: the cut is upstream's choice (#5971, with a test that asserts it), and only the doc comment is stale. Fixing the code would revert upstream; following upstream needs a spec change (`findings.md` KAD-14) |
| 1 | KAD-08 (KG15) | the closest-buckets walk visits bucket 0 twice | visit each bucket once (the first cut's `kbucket.rs` hunk) |
| 1 | KAD-03 (KG21) | `put_record_to`'s quorum counts duplicate destinations | deduplicate the destinations before the quorum check |
| 1 | KAD-05 (KG25) | `record_to_proto` floors the remaining lifetime, and 0 means "never expires" | round up, so a live record is sent with a positive TTL |
| 1 | KAD-16 (KG29) | a GET_PROVIDERS reply's providers become lookup candidates | learn only the reply's closer peers |
| 2 | KAD-18 (KG30) | a late reply of a peer the query counts as failed still reports a record or providers | report only what the query took (`on_success` returned true) |
| 2 | KAD-15 (KG26) | after `stop_providing`, a running publication keeps announcing the node | an announcement is sent only while the node still provides the key (as built; finishing the publication would have skipped to announcing, §4) |
| 2 | KAD-04 A/B/D (KG31–KG33) | the jobs act on snapshot copies without checking the store | check the current record or provider before removing or publishing |
| 2 | KAD-07 (KG12) | `start_providing` reports success although the store dropped the own record | report the store's refusal (as built: a new `Error::MaxProvidersPerKey`) |
| 2 | KAD-11/12/13 (KG10) | `Config`'s setters accept durations the behaviour cannot use | the setters bound what they accept, so `with_config` needs no `wf` from the caller (as built: durations capped at `u32::MAX` s, a zero job interval disables the job) |
| 3 | KAD-02 (KG37) | a reply to an ended bootstrap phase is taken by the next phase | tag requests with the query's phase; drop replies of another phase |
| 3 | KAD-01 (KG28) | a response is not checked against the request it answers | check the reply's kind, key and value against the pending request |
| 3 | KAD-17 (KG27) | `ProtocolConfirmed` is reported on inbound streams too | confirm only on a stream the node opened |

## 3. Record

| Finding | Commit | Code change | Proof delta | Evidence |
|---|---|---|---|---|
| KAD-10 (KG38) | 41ee2d8a | `disjoint.rs` `on_failure` / `on_success`: `if updated { record }` -> record if the cache still says `Waiting` (2 sites); a regression test | `axiom_owner_waits` deleted; the iterator's invariant `outcomes_ok` proves what the axiom assumed; a ghost set `glearned` keeps the union view equal to the spec's after a reply nobody takes; `takes` in the `Query` contracts | [fix-kad10.txt](evidence/fix-kad10.txt) |
| KAD-06 (KG13) | 44911f55 | `behaviour.rs` `record_received`: the stored deadline is the earlier of the received one and the local TTL's, `None` meaning "no deadline" (1 site); a regression test | the gate `record_ttl is Some` deleted (from `inv`, four `requires`, `with_config`'s `Config::kg13`); `lemma_publish_guard` admits a record stored with no deadline; no new lemma | [fix-kad06.txt](evidence/fix-kad06.txt) |
| KAD-08 (KG15) | 3db08869 | `kbucket.rs` `ClosestBucketsIter::next`: reaching bucket 0 (from `Start` or the zoom-in) goes straight to zooming out (2 sites, the first cut's hunk); a regression test | `view::axiom_no_unit_distance` deleted; the schedule `sched` names bucket 0 once (`mid0`); `lemma_sched_repeats` -> `lemma_sched_distinct`; the iterator yields distinct buckets with no exception; `lemma_walk_ok` and `lemma_code_reply` drop "bucket 0 is empty" | [fix-kad08.txt](evidence/fix-kad08.txt) |
| KAD-03 (KG21) | 3bc04227 | `behaviour.rs` `put_record_to`: the destinations are collected and repeats dropped (first occurrence kept, the caller's order) before the quorum is evaluated and the query built; a regression test | `put_record_to`'s `requires` "the destinations are distinct" deleted; a loop invariant proves the list it builds is duplicate-free with the same peers | [fix-kad03.txt](evidence/fix-kad03.txt) |
| KAD-05 (KG25) | 60397a2a | `protocol.rs` `record_to_proto`: the seconds left are rounded up and saturate at `u32::MAX` (1 site); a regression test | `transport::axiom_encoded_with_lifetime` (a timing assumption) becomes `lemma_encoded_with_lifetime`; `proto_ttl`, the trusted description of what `record_to_proto` writes, follows the code; `lemma_proto_ttl_le` reproved; new trusted facts: a second is a positive number of ticks (`view::axiom_ticks_per_sec_pos`, KG3) and `Duration::subsec_nanos` is below a second (std) | [fix-kad05.txt](evidence/fix-kad05.txt) |
| KAD-16 (KG29) | 4b65347b | `behaviour.rs`: the `GetProvidersRes` arm makes only the reply's closer peers lookup candidates; the providers' addresses are still filed in the query (`discovered_k3` takes how many leading peers are candidates; the other arms pass all); a regression test | KG29's half of `transport::axiom_response_gate` deleted; `log_response` / `lemma_response` take the closer peers as the peers learnt, as for the other replies, and the providers' subset proof is gone | [fix-kad16.txt](evidence/fix-kad16.txt) |
| KAD-18 (KG30) | 93ab5798 | `behaviour.rs`: the `GetRecordRes` arm learns the reply first and records and reports its record (or caching candidate) only if the query took the reply, with the statistics from before it; the `GetProvidersRes` arm reports providers only if taken; `Query::on_success_collected` and `discovered_k3` return whether the query took the reply (`ClosestDisjointPeersIter::awaits` for disjoint paths); a regression test | `transport::axiom_late_reply_gate` deleted; `reports_output` holds only for a reply the query takes, so the branch for a reply it does not take needs no axiom | [fix-kad18.txt](evidence/fix-kad18.txt) |
| KAD-15 (KG26) | 44728162 | `behaviour.rs` `poll`: an ADD_PROVIDER is handed to the handler only if the node's own provider record for the key is stored (`provides_k3`); a regression test | `stop_providing`'s `requires` and the invariant `providing_ok` (with its two carry-over lemmas) deleted; the announcement's "the node provides the key" comes from the check (`lemma_provides`); `log_sent` / `lemma_sent` take whether the announcement is sent | [fix-kad15.txt](evidence/fix-kad15.txt) |
| KAD-04 A/B/D (KG31–KG33) | b406caa6 | `jobs.rs`: the record job removes a key only if the record stored under it has expired too (A), and hands out a copy only if it is still the stored record (D, `is_still_stored`); the provider job hands out a copy only while the node still provides the key (B, `provides_k3`); three regression tests | the three job axioms deleted; `job_removed` states that the stored record had expired when its key was removed, and `lemma_job_expires` proves `Expire`'s guard from it; `lemma_still_stored` proves `query_record_source`; `own_snapshot` records that the copies are the node's; new trusted: `record::key_eq`, and `provided_owned_k3` states the owner as provider | [fix-kad04.txt](evidence/fix-kad04.txt) |
| KAD-07 (KG12) | ccfee1e1 | `record/store/memory.rs` `add_provider`: when the key's provider list is full, the local node's own record is refused with a new `Error::MaxProvidersPerKey` (a remote one is still ignored with `Ok`); `start_providing` passes the error on; a regression test | `record::store::axiom_own_record_room` deleted; `MemoryStore::add_provider` meets the trait's "the owner's record is kept on success" without it | [fix-kad07.txt](evidence/fix-kad07.txt) |
| KAD-11/12/13 (KG10) | 1a60e500 | `behaviour.rs` `Config`: the eight setters of the fields `with_config` relies on cap a duration at `u32::MAX` seconds, and a zero job interval disables the job; their bodies are verified functions; two regression tests | `with_config`'s precondition `config.wf()` deleted: `wf` is `Config`'s type invariant, kept by the setters; `KBucketConfig`'s setters get contracts; trusted: `Config::new`'s defaults meet `wf` (by inspection), the field-wise `Clone`, `Duration::is_zero` | [fix-kad11-12-13.txt](evidence/fix-kad11-12-13.txt) |
| KAD-02 (KG37) | 7fd9fd08 | `query.rs`: a `Query` has a phase (0, then one more at each continuation) and requests carry `QueryPhaseId` (the query and its phase) through the handler instead of `QueryId`; `behaviour.rs`: the dispatcher drops the outcome of a request whose phase is not the query's; a regression test | `transport::axiom_phase_reply_gate` deleted; `pq_ok` makes a lookup's phase its step; `axiom_response` states the request's step is the token's phase (handler echo, KG2); `keeps` and the pool relations carry the phase; trusted: `axiom_phase_bounded` (KG17) | [fix-kad02.txt](evidence/fix-kad02.txt) |
| KAD-01 (KG28) | d58ec743 | `behaviour.rs`: `QueryInfo::matches_response` checks a reply against the query's current phase (kind; a GET_VALUE record's key; a PUT_VALUE echo's key and value); the dispatcher turns a reply that does not match into the request's failure (`QueryError`); a regression test | `transport::axiom_response_gate` deleted; the spec proof's `step_ok` gains "a request of the current step has the step's kind" (`step_kind`); `lemma_reply_kind` proves the match from `pq_ok` and the check; `pq_ok`'s phase clause covers record publications too | [fix-kad01.txt](evidence/fix-kad01.txt) |
| KAD-17 (KG27) | 93e5921d | `handler.rs` `on_fully_negotiated_inbound`: an inbound stream no longer confirms the protocol (an outbound stream the remote accepted, or its advertised protocols, still do); a regression test | none in Verus: the handler is trusted (KG20). KG27's axiom stays, as a trusted fact about the handler that is now true (a code violation before) | [fix-kad17.txt](evidence/fix-kad17.txt) |

## 4. How each fix was made

### KAD-10 (KG38): an outcome the owning path does not take

**The bug.** The disjoint iterator records a request's outcome (`ResponseState`) only when the path that sent the
request takes it. That path takes nothing once it has finished. A later reply is then recorded nowhere: the peer
stays `Waiting`, and any path that reaches the peer afterwards waits for a request that is no longer out. It waits
until the idle connection closes or the per-peer timeout expires, 10 s in both cases (O-K1, `roadmap.md` §0.1).
The first cut's correction recorded the outcome when some other path took it. That misses the case where no path
was waiting yet, which is the case O-K1 measured.

**The code** (`query/peers/closest/disjoint.rs`, both callbacks):

```rust
// before: if updated { response = Failed }            (Succeeded in on_success)
// after:
match self.contacted_peers.get_mut(peer) {
    Some(ps) => { if let ResponseState::Waiting = ps.response { ps.response = ResponseState::Failed; } }
    None => {}
}
```

The return value (did the owning path take it) and the callbacks to the other paths are unchanged. The fix is the
same two lines in upstream's own code (`perf/stall/kg38fix.diff`, which O-K1 measured).

**The proof.** The gate was `axiom_owner_waits`: when a reply arrives for a peer still `Waiting`, its owning path
waits for it. With the fix that is no longer needed, and the proof changes in four places:
1. *The iterator's invariant.* `outcomes_ok` became two parts:
   - `recorded_ok`: no unfinished path waits for a peer whose outcome is recorded.
   - `waiting_ok` (new): a peer still `Waiting` is known to its owning path, and that path has either finished or
     still waits for it.

   `waiting_ok` is what the axiom assumed. It is now proved: by `next` (a new contact is `Waiting` in the path that
   made it, and a path waiting for a peer keeps waiting or times out), by the callbacks (a peer other than the one
   answered keeps its owner's state), and by `finish`. The view lemmas (`lemma_next_view`, `lemma_outcome_common`,
   `lemma_failure_view`, `lemma_success_view`, `lemma_finish_view`) prove it with no admit.
2. *The union view.* When the owning path has finished, it does not learn the reply's closer peers, but the spec's
   `learn` adds them to the query's candidates. A ghost field `glearned` (the peers of every recorded reply) closes
   the gap: the union view is the paths' candidates, the contacted peers and `glearned`. It is set in
   `on_success_collected` only.
3. *The query's contracts.* A disjoint lookup now records a late outcome even after every path has finished. So the
   `Query` contracts say "the query takes the outcome" with a predicate, `takes`: it waits for the peer and, unless
   it runs disjoint paths, has not finished. `on_failure`'s "a finished query stays" becomes "unless it runs
   disjoint paths". The per-path effect (`success_paths`) gives a finished owner nothing to learn. That matches the
   spec, whose `path_learn` leaves a finished path as it is. The spec is unchanged.
4. *The behaviour.* `learnt`, `responded`, `put_responded` and `informed` use `takes`, and `paths_learnt` leaves a
   finished owner's path as it was. No other proof changed.

Result: 746 items, 0 errors, no automatically chosen triggers. The KG38 row is gone.

**The checks.**
- A regression test (`outcome_recorded_when_owner_finished`, in the port's test module) stages the case: path 0
  learns D from A and contacts it, path 0 is finished (`finish_paths`), D's reply arrives, then path 1 reaches D.
  On unmodified upstream the test fails: D's outcome stays `Waiting`. On the fixed port it passes, and the lookup
  finishes at once.
- Upstream's suite passes with the test (74 + 4).
- O-K1's workload: no 10 s stall in 20 runs (upstream: 10 stalls in 7 of 10 runs).
- The finding's witness, the disjoint lifecycle traces (`fork/lifecycle_diff_fixes.py`): 134 traces are equal to the
  original's. 609 differ, and in each the first difference is the fix itself: a callback for a peer whose owning
  path has finished records the outcome (`S` or `F`) where the original leaves `W`. Everything else in those
  traces agrees up to that point, and the callbacks return what upstream returns. The other five trace families are
  equal (3,045 traces).
- The first cut's witnesses (the default run, `--records`, `--routing`; `fork/witnesses_first_cut.sh`) print the same
  lines as on upstream.

### KAD-06 (KG13): a received deadline dropped when no local TTL is set

**The bug.** When a node stores a record it received, the deadline should be the earlier of two: the deadline the
record carries and the node's own TTL (`record_ttl`). Upstream computes it as
`record.expires.or(expiration).min(expiration)`. `Option`'s order puts `None` before every `Some`, so `min` treats
`None` as the earliest deadline, not as "no deadline". With `record_ttl = None` (documented: "records never
expire"), `expiration` is `None` and every received record is stored as "never expires", even one that carries a
deadline. The comment right above the line says the opposite: "Only if neither TTL is set is the record stored
forever."

**The code** (`behaviour.rs`, `record_received`):

```rust
// before: record.expires = record.expires.or(expiration).min(expiration);
// after:
record.expires = match (record.expires, expiration) {
    (Some(a), Some(b)) => Some(if a <= b { a } else { b }),
    (a, None) => a,
    (None, b) => b,
};
```

When both deadlines are set, or only the local one, the result is upstream's. It differs only when the node has no
local TTL and the record carries a deadline: the deadline is kept.

**The proof.** The gate excluded `record_ttl = None` everywhere: the behaviour's invariant required
`record_ttl is Some`, four `requires` repeated it, and `with_config` required `Config::kg13()`. All of it is deleted.
Without the gate, the spec's `RecvPut` clause (the stored deadline is no later than the received one) holds for
`record_received` as written, with no new lemma. One lemma needed a wider precondition: `lemma_publish_guard`, which
checks the node's own `put_record`. With no local TTL, `put_record` stores a record without a deadline, a case the
gate had excluded; the lemma now admits it, and what it proves (the record is a query's source; it is live when a
TTL is set) is unchanged. No other proof changed.

Result: 746 items, 0 errors, no automatically chosen triggers. The KG13 row is gone, and `with_config` accepts
`record_ttl = None`.

**The checks.**
- A regression test (`received_record_keeps_its_deadline_without_local_ttl`, in the port's behaviour tests): node 0
  puts a record that expires in an hour to node 1, which has `record_ttl = None`. Node 1 must store it with a
  deadline. On unmodified upstream the test fails: node 1 stores `expires: None`. On the fixed port it passes.
- Upstream's suite passes with both regression tests (75 + 4).
- The finding's witness (`RECORD_INBOUND`, `--records`) now prints `finite=true` where upstream prints
  `finite=false`. Every other line of the first cut's witnesses is the same as upstream's.
- The lifecycle differential is the same as after KAD-10: no trace receives a record on a node without a local TTL.

### KAD-08 (KG15): bucket 0 visited twice

**The bug.** `ClosestBucketsIter` gives the order in which `closest` walks the routing table's buckets: the bucket
covering the target, then "zooming in" through the set bits of the target's distance down to bucket 0, then "zooming
out" through the clear bits up to bucket 255. Upstream yields bucket 0 at the end of the zoom-in unconditionally. If
the zoom-in has already yielded it (bit 0 of the distance is set, or the walk started at bucket 0 because the distance
is 0 or 1), bucket 0 comes twice, and a peer in it is returned twice. The walk toward the node's own key (distance 0,
as in a bootstrap's self-lookup) is one such case. In practice bucket 0 stays empty with SHA-256 keys, so no peer has
been seen twice outside a synthetic table; the gate was an axiom saying exactly that.

**The code** (`kbucket.rs`, `ClosestBucketsIter::next`, the first cut's hunk):

```rust
// `Start(i)` and the zoom-in's `Some(i)`:
// before: self.state = ClosestBucketsIterState::ZoomIn(i);
// after:
self.state = if i.get() == 0 {
    ClosestBucketsIterState::ZoomOut(i)
} else {
    ClosestBucketsIterState::ZoomIn(i)
};
```

At bucket 0 there is nothing below to zoom in to, so the iterator zooms out at once. The zoom-in's `None` branch
(it found no set bit below a bucket above 0) still yields bucket 0, once.

**The proof.** The gate was `view::axiom_no_unit_distance`: no peer sits in bucket 0. It existed because the proof of
the closest-peers reply had to show that a bucket named twice is empty. With the fix the schedule names every bucket
once, so that obligation holds trivially and the axiom is deleted. The changes:
1. *The schedule.* `sched(d)` is `[start] + zoom-in + mid0(d) + zoom-out`, where `mid0(d)` is bucket 0 unless the
   start or the zoom-in already named it. `lemma_sched_covers` and `lemma_sched_range` follow the new shape.
   `lemma_sched_repeats` ("a bucket named twice is bucket 0") became `lemma_sched_distinct` ("each bucket once").
2. *The iterator.* `sched_inv` requires the yielded buckets to be distinct with no exception, and a zoom-in never sits
   at bucket 0. `next`'s contract drops "or bucket 0". The three transitions that reach bucket 0 prove the new shape.
   For example, when the zoom-in finds no set bit below `i > 0`, bit 0 is clear and the start is above 0, so `mid0` is
   `[0]` and bucket 0 is yielded for the first time.
3. *The reply.* `lemma_walk_ok` and `lemma_code_reply` no longer require bucket 0 to be empty, and
   `lemma_serves_closest` no longer calls the axiom.

The trusted XOR axiom `axiom_xor_geometry` is stated over `sched`, so it now speaks about the new schedule. It still
holds: the new schedule is the old one with an adjacent repeat of bucket 0 removed, and the axiom compares only
different buckets. The spec is unchanged. The trusted contract of `closest_keys` (`external_body`) says it yields each key once; that
claim leaned on KG15 before and now on the verified schedule (`ClosestBucketsIter::next` yields distinct buckets).

Result: 745 items, 0 errors (one fewer: the axiom), no automatically chosen triggers. The KG15 row is gone.

**The checks.**
- A regression test (`closest_buckets_visit_each_bucket_once`, in the port's `kbucket` tests): for seven distances
  (0, 1, 2, 3, 6, 7, 0x8000_0001), the schedule names 256 distinct buckets; a key at distance one is returned once.
  On unmodified upstream it fails at the first distance, 0: bucket 0 comes twice (257 indices). On the fixed port it
  passes.
- Upstream's suite passes with the three regression tests (76 + 4).
- The finding's witness (`routing-distance-one`, `--routing`) now prints `count=1 bucket0_visits=1` with 256 indices,
  where upstream prints `count=2 bucket0_visits=2` with 257. Every other line of the first cut's witnesses, except
  KAD-06's, is the same as upstream's.
- The lifecycle differential: 78 routing-geometry traces differ, each first where KAD-08's fix changes behaviour.
  These are the traces whose target distance has bit 0 set or is zero: the schedule names bucket 0 once instead of
  twice in a row, a peer at distance one is returned once, and the population is the same. The other 330 geometry
  traces are equal, and the other families are as after KAD-10.

### KAD-03 (KG21): the PUT quorum counts a repeated destination

**The bug.** `put_record_to(record, peers, quorum)` sends the record to the destinations the caller names, and
evaluates the quorum over `peers.len()`. The query that sends it (`FixedPeersIter`) keeps one entry per peer, so a
peer named twice is contacted once, but counted twice in the quorum. With `[P, P]` and `Quorum::All`, two successes
are required and only one can come: the put fails although every destination stored the record.

**The code** (`behaviour.rs`, `put_record_to`):

```rust
// before: let quorum = if peers.len() > 0 { quorum.eval(NonZeroUsize::new(peers.len())...) } ...
//         ... self.queries.add_fixed(peers, info)
// after:
let all: Vec<PeerId> = Vec::from_iter(peers);
let mut seen: FnvHashSet<PeerId> = FnvHashSet::default();
let mut distinct: Vec<PeerId> = Vec::new();
let mut i: usize = 0;
while i < all.len() {
    let peer = all[i];
    if seen.insert(peer) {
        distinct.push(peer);
    }
    i += 1;
}
let peers = distinct;
// then the quorum over `peers.len()` and `add_fixed(peers, info)`, as before
```

In idiomatic Rust this is `peers.filter(|p| seen.insert(*p)).collect::<Vec<_>>()`; the loop is the same thing in the
form the verifier accepts. The first cut sorted and deduplicated the list instead. That also reorders the
destinations, which decides which peers the query contacts first under its parallelism limit. Here the caller's
order is kept.

**The proof.** The gate was a `requires` on `put_record_to`: the destinations are distinct. It is deleted. The loop
proves that the list it builds has no repeats and holds the same peers as the input (its invariant: `distinct` is
duplicate-free, `seen` is its set, and that set equals the set of the input's first `i` peers). The rest of the
proof was already written for a duplicate-free list: `lemma_targets_len` gives "the quorum is evaluated over the
number of distinct targets", which the spec's `StartQuery(Put)` requires (`quorum_ok`). The targets handed to the
spec are the same set as before. No lemma and no spec changed.

Result: 746 items, 0 errors, no automatically chosen triggers. The KG21 row is gone: `put_record_to` takes any
destinations.

**The checks.**
- A regression test (`put_record_to_counts_distinct_destinations`, in the port's behaviour tests): node 0 puts a
  record to `[P, P]` with `Quorum::All`, P being node 1. On unmodified upstream the put fails with
  `QuorumFailed { success: [P], quorum: 2 }`. On the fixed port it succeeds.
- Upstream's suite passes with the four regression tests (77 + 4).
- The finding's two witnesses now print `quorum_all_succeeded=true` (`PUT_VALUE duplicate_destination`, default
  run) and `required=1` (`RECORD_QUORUM`, `--records`), where upstream prints `false` and `2`.
- The lifecycle differential is the same as after KAD-08: no trace calls `put_record_to`.

### KAD-05 (KG25): a record's lifetime lost on the wire

**The bug.** A record goes on the wire with a relative lifetime in whole seconds (`ttl`, a `u32`), where 0 means
"does not expire". `record_to_proto` computes it as `(t - now).as_secs() as u32`. Two things go wrong:
- *Flooring.* A record with less than a second left is written with 0, so the receiver stores it as never
  expiring.
- *Wrapping.* A lifetime above `u32::MAX` seconds (about 136 years) wraps: 2^32 + 8 seconds is written as 8.

**The code** (`protocol.rs`, `record_to_proto`):

```rust
// before: (t - now).as_secs() as u32
// after:
let left = t - now;
let secs = left.as_secs();
if secs >= u32::MAX as u64 {
    u32::MAX
} else if left.subsec_nanos() > 0 {
    secs as u32 + 1
} else {
    secs as u32
}
```

A record with time left is written with at least 1. Rounding up gives the receiver at most one second more than
the sender had left; the spec already allows that slack, because the lifetime is encoded some time after the send
is decided. A record past its deadline is still written with 1, as before, and one without a deadline with 0.

**The proof.** The gate was `transport::axiom_encoded_with_lifetime`: a record whose deadline is ahead when the
handler encodes it gets a lifetime, i.e. `proto_ttl` is not `None`. The code did not ensure it; the axiom assumed
that encoding never happens in a record's last second. The changes:
1. *What the wire says.* `proto_ttl` is the trusted description of what `record_to_proto` writes (the encoding happens
   behind the handler boundary, KG20, at a clock reading the proof names but does not see). It now describes the new
   code: the seconds left, rounded up, saturating at `u32::MAX`.
2. *The axiom becomes a lemma.* `lemma_encoded_with_lifetime` proves it: with time left, the rounded-up seconds are
   at least one, and the saturation keeps them nonzero. Its proof needs one fact, that a second is a positive number
   of clock ticks. That is a new trusted fact about the clock's unit, `view::axiom_ticks_per_sec_pos` (KG3). It
   replaces an assumption about timing with one about units, which std's and `web_time`'s nanosecond clocks satisfy
   by definition.
3. *The bound.* `lemma_proto_ttl_le` (the written lifetime is at most the time left plus a second) is reproved for
   rounding up and saturation.
4. *The code.* `record_to_proto` itself verifies, with no overflow. It calls `Duration::subsec_nanos`, which vstd
   does not specify; its specification is std's contract, "below one second" (`shims/std_specs.rs`).

The two call sites (the PUT request in `poll` and the GET_VALUE reply) call the lemma where they called the axiom.
The spec is unchanged.

Result: 748 items, 0 errors, no automatically chosen triggers. The KG25 row is gone.

**The checks.**
- A regression test (`record_ttl_keeps_a_finite_lifetime`, in the port's protocol tests): 800 ms left is written as
  1, 2^32 + 8 seconds as `u32::MAX`, no deadline as 0. On unmodified upstream the first assertion already fails:
  800 ms left is written as 0. On the fixed port it passes.
- Upstream's suite passes with the five regression tests (78 + 4).
- The finding's two witnesses (`RECORD_WIRE`, `--records`) now print `subsecond: ttl=1 finite=true` and
  `large: ttl=4294967295`, where upstream prints `ttl=0 finite=false` and `ttl=8`.
- The lifecycle differential is the same as after KAD-03: no trace encodes a record.

### KAD-16 (KG29): a provider becomes a lookup candidate

**The bug.** A GET_PROVIDERS lookup asks peers for the providers of a key; each reply carries providers and closer
peers. The behaviour passes both lists to `discovered`, which does two things with each peer: it files the peer's
addresses in the query (the address book `handle_pending_outbound_connection` reads while the query runs), and it
hands the peer to the lookup as a candidate. So a provider, which can be anywhere in the keyspace, is contacted by
the lookup and can end up among the peers it converges on.

**Where it came from.** Before [#1097](https://github.com/libp2p/rust-libp2p/pull/1097) ("Fix self-dialing in
Kademlia", 2019) the arm gave the query only the closer peers (`inject_rpc_result(closer_peers)`) and reported the
providers in a separate event. #1097 folded both into one `discovered(closer ∪ providers)` call, to filter the node
itself out in one place, and from then on the providers were candidates too. Nothing in that PR asks for it.

**The code** (`behaviour.rs`, the `GetProvidersRes` arm and `discovered_k3`):

```rust
// the arm: before   self.discovered(&query_id, &source, closer_peers.iter().chain(provider_peers.iter()));
//          after    the same peers, with the number of leading ones that are candidates:
let candidates = closer_peers.len();
self.discovered_k3(&query_id, &source, peers, candidates);

// discovered_k3, in the loop over the peers (the node itself skipped, as before):
file the peer's addresses in the query;           // every peer, as upstream does
if i < candidates { others.push(peer.node_id); }  // only these go to `on_success`
```

The FIND_NODE and GET_VALUE arms pass all their peers as candidates, so nothing changes for them. The providers'
addresses stay in the query's address book, so an application that dials a provider while the query runs still
finds them there; the fix does not undo that part of #1097.

**The proof.** The gate was the second half of `transport::axiom_response_gate`: a GET_PROVIDERS reply's providers
are among its closer peers (or are the node). The proof needed it because the code learnt providers and the spec's
`RecvResponse` learns the closer peers only. It is deleted; the first half (KG28, KAD-01) stays. The changes:
1. `discovered_k3` takes the number of candidates and ensures the query learnt exactly the first `candidates` peers.
   Its loop invariant counts only those.
2. `log_response` and `lemma_response` take, for a GET_PROVIDERS reply, the closer peers as the peers learnt, as
   for FIND_NODE and GET_VALUE replies. The subset argument over the providers is gone.
3. The three reply arms pass their candidates; the GET_PROVIDERS arm relates the first `closer_peers.len()` peers to
   the reply's closer peers (`lemma_reported_refs`).

The spec is unchanged. Result: 748 items, 0 errors, no automatically chosen triggers. The KG29 row is gone.

**The checks.**
- A regression test (`providers_are_not_lookup_candidates`, in the port's behaviour tests): X knows only Y; Y holds
  a provider record naming P and has no closer peer; X looks up the key's providers. X must report P as a provider
  and must not send P a request. On unmodified upstream the test fails: P receives a GET_PROVIDERS request. On the
  fixed port it passes (also in 5 repeated runs).
- Upstream's suite passes with the six regression tests (79 + 4).
- The finding's witness (`kad16`, `k3_witnesses/run.sh`) now prints `p_sent_get_providers=false` where upstream
  prints `true`.
- The first cut's witnesses and the lifecycle differential are the same as after KAD-05; neither reaches this arm.

### KAD-18 (KG30): a reply reported after its peer failed

**The bug.** A dial failure, or the close of a peer's last connection, fails the peer in every query
(`on_failure`), even while a request to it is still in flight on another connection or parked for a dial. When the
reply arrives, the query no longer waits for that peer and ignores what it says for the lookup. But the GET_VALUE arm
has already reported the reply's record (`FoundRecord`) and advanced the query's step, because it reports before it
hands the reply to the query. The GET_PROVIDERS arm reports the providers after the query has ignored the reply. In
both, the application gets a result from a peer the query's statistics count as failed.

**The code** (`behaviour.rs`, both reply arms; `query.rs`; `disjoint.rs`):

```rust
// GET_VALUE arm: before   1. record a found record (or a caching candidate), report it    2. self.discovered(..)
//                after:
let stats = match self.queries.get(&query_id) { Some(query) => *query.stats(), None => QueryStats::empty() };
let taken = self.discovered_k3(&query_id, &source, peers, candidates);   // learn first
if taken {
    // upstream's step 1, unchanged, with `stats` from before the reply
}

// GET_PROVIDERS arm: `let taken = self.discovered_k3(..); if taken { report the providers, as before }`
```

`discovered` already passes the reply to the query; it now also returns whether the query took it.
`Query::on_success_collected` computes that: for a lookup without disjoint paths it is what the iterator's
`on_success` returns; for disjoint paths it is a new check on the iterator, `awaits`, "the peer's outcome is still
`Waiting`". This is not the iterator's own return value: since KAD-10's fix, a reply nobody's path takes is still
recorded, and the spec counts it as taken. A fixed-peers query never takes a reply here.

The events the application sees are unchanged in every other case, statistics included: they are captured before the
reply, as upstream reports them. The witness's control run prints the same statistics on both.

**The proof.** The gate was `transport::axiom_late_reply_gate`: a reply for a lookup that no longer waits for its
peer reports neither a record nor providers. The code did not ensure that. The changes:
1. `ClosestDisjointPeersIter::awaits` is proved to equal the union view's "awaiting" for the peer.
2. `Query::on_success_collected` ensures its result equals `takes(query, peer)`, the predicate KAD-10's fix
   introduced; `discovered_k3` passes it on.
3. The GET_VALUE arm learns first, then changes the info, which is the order the GET_PROVIDERS arm's proof already
   used (`lemma_learnt_responded`, then `lemma_info_responded` only if the reply was taken).
4. `reports_output`, the ghost count of the outputs an arm's events stand for, holds only for a taken reply. In
   `lemma_response`'s branch for a reply the query does not take, it is false by definition and the axiom call is
   gone.

The spec is unchanged. Result: 748 items, 0 errors, no automatically chosen triggers. The KG30 row is gone.

**The checks.**
- A regression test (`late_reply_from_failed_peer_is_not_reported`, the `late_reply` witness as an async test in the
  port's behaviour tests): X asks Y and Z; a dial to Y at an unreachable address fails while Y's request is in
  flight; Y answers. On unmodified upstream X reports `FoundRecord` from Y and the test fails. On the fixed port
  nothing from Y is reported (also in 5 repeated runs).
- Upstream's suite passes with the seven regression tests (80 + 4).
- The finding's witness (`late_reply/run.sh`): the bug case now prints `found_from_y=false`; the control run is the
  same as upstream's, statistics included.
- The first cut's witnesses and the lifecycle differential are the same as after KAD-16. The first cut's
  `DISJOINT_GET` line, a record from a peer the union view still waits for, is still delivered.

### KAD-15 (KG26): a publication announcing a key the node stopped providing

**The bug.** `start_providing(key)` stores the node's own provider record and starts a publication: a lookup of the
key's closest peers, then an ADD_PROVIDER to each of them. `stop_providing(key)` is documented as "Stops the local
node from announcing that it is a provider for the given key", but it only removes the record from the store. A
publication already running carries on, and once its lookup ends it announces the node to the closest peers.

**Where to stop it.** The plan was to have `stop_providing` finish the key's running publications. That does not
work: a finished publication in its lookup phase moves on to announcing (`query_finished` turns it into the
ADD_PROVIDER phase with the peers found so far). In the spec, an announcement is a step of its own,
`SendAddProvider`, allowed while the node provides the key; the lookup before it is an ordinary lookup. So the fix
checks at the send:

```rust
// `poll`, where the pool hands out a peer to contact:
let sends = match &query.info {
    QueryInfo::AddProvider { key, phase: AddProviderPhase::AddProvider { .. }, .. } =>
        provides_k3(&self.store, self.kbuckets.local_key().preimage(), key),
    _ => true,
};
if !sends {
} else if self.connected_peers.contains(&peer_id) { /* notify the handler, as before */ }
else if &peer_id != self.kbuckets.local_key().preimage() { /* park it for a dial, as before */ }
```

`provides_k3` asks the store for the key's provider records and looks for the node's own (`providers(key)`, then
`any`). A publication of a stopped key runs to its end as before and reports its result, but announces nothing. If
the application starts providing the key again while the publication runs, the remaining announcements go out, as
the spec allows. The check costs one store lookup per announcement.

**The proof.** The gate was a `requires` on `stop_providing` (no publication of the key runs) and the invariant
`providing_ok` (every publication in the pool is for a key the node provides) that made it useful: the announcement
step took "the node provides the key" from the invariant. Both are deleted, with the invariant's two carry-over
lemmas and its conjuncts in about twenty contracts. In their place:
1. `provides_k3` is verified: a `true` result means the store holds the node's own record for the key. Only that
   direction is needed; the store's `providers` contract says every record it returns is stored.
2. `lemma_provides` turns that into the spec's "the node provides the key".
3. `log_sent` and `lemma_sent` take whether the announcement is sent. If it is, the send step is logged as before,
   now with the check as its premise. If not, only the timeouts are logged: the request maps are unchanged, which
   `sent_one` already allows for a publication's contact.
4. `lemma_send_step` asks for "the node provides the key" only for an announcement, not for the publication's lookup.

The spec is unchanged. Result: 748 items, 0 errors, no automatically chosen triggers. The KG26 row is gone:
`stop_providing` can be called at any time.

**The checks.**
- A regression test (`stopped_provider_is_not_announced`, the `kad15` witness as an async test): X starts and at
  once stops providing a key; both swarms run for 2 s. X's publication must end, and Y must neither receive an
  ADD_PROVIDER nor store X as a provider. On unmodified upstream the test fails: Y stores X. On the fixed port it
  passes (also in 5 repeated runs). A first version stopped watching when the publication ended and passed on
  upstream too: the announcement goes out in the poll that ends the publication, before Y reads it.
- Upstream's suite passes with the eight regression tests (81 + 4).
- The finding's witness (`kad15`) now prints `add_provider_reached_y=false y_stores_x_as_provider=false`; the
  control, without `stop_providing`, still announces.
- The first cut's witnesses and the lifecycle differential are the same as after KAD-18. The first cut's
  `PROVIDER_JOB stopped_after_snapshot` line (KAD-04 B) is unchanged: it observes the maintenance job's emission.

### KAD-04 cases A, B, D (KG31–KG33): the maintenance jobs act on stale snapshots

**The bug.** Both periodic jobs take a snapshot of the store when they start a run and then work through it, one
record per poll, over many polls. Between polls the application or a peer may change the store. The jobs act on the
snapshot copies:
- *A.* The record job removes a key when its copy has expired, even if a fresh record has since been stored under
  that key. The fresh record is lost.
- *D.* The record job hands out a live copy for publication, even if the record has since been replaced or removed.
  The old value is pushed back into the network, where the closest peers store it.
- *B.* The provider job hands out a copy for republication, even if the application has stopped providing the key.

Case C (a provider's addresses replaced after the snapshot) was never ruled a violation and stays out of scope.

**The code** (`jobs.rs`, the loops of `PutRecordJob::poll` and `AddProviderJob::poll`):

```rust
// PutRecordJob: before   if r.is_expired(now) { store.remove(&r.key); } else { return Poll::Ready(r); }
//               after:
if r.is_expired(now) {
    let expired_now = match store.get(&r.key) { Some(cur) => cur.is_expired(now), None => false };
    if expired_now { store.remove(&r.key); }                     // A
} else if is_still_stored(store, &r) {                            // D
    return Poll::Ready(r);
}

// AddProviderJob: before   else { return Poll::Ready(r); }
//                 after    else if provides_k3(store, &r.provider, &r.key) { return Poll::Ready(r); }   // B
```

`is_still_stored` reads the stored record under the copy's key and compares key, value and publisher, and checks
that the copy's deadline is no later than the stored one's. That is the spec's condition for publishing a stored
record (`query_record_source`): when publishing its own records, the job may give a record without a deadline the
TTL's deadline, which is earlier. `provides_k3` is KAD-15's check, moved to `jobs.rs`. A copy that fails a check is
skipped, and the job goes on with the next one, as it does after removing an expired one.

**The proof.** The gates were three axioms, one per case, each saying that the copy is as good as the stored entry.
All three are deleted:
1. *A.* `job_removed`, the record job's contract for its removals, now says that the record stored under each key
   had expired when its key was removed (formerly: the copy had). `lemma_job_expires`, which logs one `Expire` per
   removal, proves `Expire`'s guard from that.
2. *D.* `poll` ensures that a record it hands out is still stored (`still_stored`), and `lemma_still_stored` turns
   that into `query_record_source`, the precondition of `start_put_record`.
3. *B.* `poll` ensures that a copy it hands out is for a key whose own provider record is stored, the precondition
   of `start_add_provider`. That needs the copy's provider to be the node: `own_snapshot` now records it, from
   `provided_owned_k3`.

Two small trusted facts are new. `record::key_eq` compares two keys (the derived `Eq` compares the bytes; vstd has no
specification for it), as `PeerId`'s equality is trusted. `provided_owned_k3`'s contract, a trusted forward for
`store.provided()`, now also states that each record's provider is the store's owner, which is what `provided` is
documented to yield. The spec is unchanged. Result: 747 items, 0 errors, no automatically chosen triggers. The KG31,
KG32 and KG33 rows are gone.

**The checks.**
- Three regression tests in the port's `jobs` tests, one per case, built like the first cut's witness: take a
  snapshot, change the store, poll the job. On unmodified upstream all three fail. On the fixed port they pass.
- Upstream's suite passes with the eleven regression tests (84 + 4).
- The first cut's witnesses: `RECORD_JOB stale_expired_snapshot` now prints `replacement_survives=true` (A) and
  `PROVIDER_JOB stopped_after_snapshot` prints `emitted=false` (B). Two lines stay: case C's, out of scope, and the
  provider half of case A, an own provider record that expires, which the behaviour never stores.
- Case D's witness (`stale_republish`): upstream's 11 first PUTs all carry the old value; on the fork, 9 do and 2
  carry the new one. The snapshot copy left after the replacement is no longer published. The old values still seen
  come from the 10 publications the run started before the replacement, while the store held the old values; the
  spec checks a publication when it starts.
- The lifecycle differential is the same as after KAD-15.

### KAD-07 (KG12): the local provider record dropped with `Ok`

**The bug.** `MemoryStore::add_provider` keeps at most `max_providers_per_key` provider records per key. When the
list is full it ignores a new provider and returns `Ok(())`, which upstream chose on purpose against Sybil floods
([#5536](https://github.com/libp2p/rust-libp2p/pull/5536) keeps old providers and drops newcomers). For the local
node's own record that is wrong: `start_providing` calls `add_provider`, sees `Ok`, starts the publication and
reports success, but the store keeps no record of the node providing the key, so the provider job never republishes
it and `get_providers` does not list the node.

**The code** (`record/store/memory.rs`, `add_provider`, the full-list branch):

```rust
if providers.len() == self.config.max_providers_per_key {
    // [fix, KAD-07]
    if self.local_key.preimage() == &record.provider {
        return Err(Error::MaxProvidersPerKey);
    }
    return Ok(());
}
```

`Error` gains the variant `MaxProvidersPerKey` ("the key's provider list cannot hold the local provider"), as the
first cut did. Remote providers at capacity are still ignored with `Ok`, so #5536's policy is unchanged, and no
existing entry is evicted. `start_providing` already returns the store's error (`self.store.add_provider(record)?`),
so the application learns that the node does not provide the key. Adding a variant to a public enum is an API change
for code that matches on `store::Error` exhaustively.

**The proof.** The gate was `record::store::axiom_own_record_room`: the owner's record finds room in its key's list.
`MemoryStore::add_provider` needed it to meet the trait's contract "on `Ok`, the owner's own record is stored". With
the fix the full-list branch returns an error for the owner's record, which the contract allows (nothing changes on
an error), and the axiom is deleted. No other proof changed; the spec is unchanged. Result: 746 items, 0 errors, no
automatically chosen triggers. The KG12 row is gone.

**The checks.**
- A regression test (`own_provider_refused_when_list_full`, in the port's `MemoryStore` tests): with one provider
  per key and the list full, a second remote provider is ignored with `Ok`, the local node's own record is refused,
  and the store provides nothing. On unmodified upstream the own record is accepted with `Ok` and the test fails. On
  the fixed port it passes.
- Upstream's suite passes with the twelve regression tests (85 + 4). The fork's generator keeps the new variant:
  `fork_derives.py`, which restores upstream's `thiserror` derives, now carries over a variant a fix added.
- The finding's witness (`PROVIDER_SATURATION`, `--records`) now prints `started=false`, where upstream prints
  `started=true` with no intent retained.
- The lifecycle differential is the same as after KAD-04.

### KAD-11, KAD-12, KAD-13 (KG10): durations the behaviour cannot use

**The bug.** `Config`'s setters store any `Duration`, but the behaviour panics on some:
- *KAD-11.* A zero replication, publication or provider-publication interval: the job's `poll` asserts that the next
  run lies ahead (`assert!(!self.inner.check_ready(cx, now))`), and with a zero interval it does not.
- *KAD-12.* A bucket pending timeout too long to add to a clock reading: `Instant::now() + pending_timeout` panics
  when a peer arrives at a full bucket.
- *KAD-13.* A record or provider TTL too long to add to a clock reading: `now + ttl` panics in `record_received` and
  `provider_received`, which run on every PUT_VALUE and ADD_PROVIDER request. Any peer can make such a node panic.

The gate was a precondition on `Behaviour::with_config`, `config.wf()`: an obligation on the caller that the setters
gave no way to check.

**The code** (`behaviour.rs`, `Config`'s setters):

```rust
// before: pub fn set_record_ttl(&mut self, record_ttl: Option<Duration>) -> &mut Self { self.record_ttl = record_ttl; self }
// after:  the setter calls a verified body:
fn set_record_ttl_k3(&mut self, record_ttl: Option<Duration>) { self.record_ttl = capped_opt_k3(record_ttl); }

fn capped_k3(d: Duration) -> Duration {                 // any clock reading can take it
    if d.as_secs() > u32::MAX as u64 { Duration::from_secs(u32::MAX as u64) } else { d }
}
fn job_interval_k3(i: Option<Duration>) -> Option<Duration> {
    match i { Some(d) => { let d = capped_k3(d); if d.is_zero() { None } else { Some(d) } } None => None }
}
```

The setters that touch a field `with_config` relies on (the two TTLs, the three job intervals, the periodic bootstrap
interval, the bucket size and the pending timeout) now cap a duration at `u32::MAX` seconds, about 136 years, which
any clock can add; a shorter duration is kept as it is. A zero job interval disables the job, as `None` does: a job
cannot run every zero seconds. These are choices, made here because a setter returning `&mut Self` cannot report an
error. Panicking in the setter would also be honest, but it would still panic, now on configuration. Each setter
keeps upstream's signature; its body is a verified function (`set_*_k3`), and the setter calls it.

**The proof.** `with_config`'s precondition `config.wf()` is deleted. In its place `wf` is `Config`'s type invariant
(`#[verifier::type_invariant]`), and `with_config` takes it from the value (`use_type_invariant`):
1. The eight setter bodies are verified to keep the invariant. `capped_k3` ensures a bounded duration (with
   `axiom_max_dur_secs`, KG3), `job_interval_k3` a positive one or `None` (with `Duration::is_zero`'s specification,
   std's contract in the clock's units). `KBucketConfig::set_bucket_size` and `set_pending_timeout` get contracts
   (they keep its `wf`) and are marked `no_unwind`, which Verus asks of a function given a mutable field of a type
   with an invariant.
2. `Config`'s `Clone` was derived; the derived clone builds a `Config` the invariant cannot follow, so it is written
   out field by field with the contract `r == *self` (T9-derive, as `Addresses` and `Key` do).
3. `Config::new` stays outside `verus!` (it calls several constructors outside it). That its defaults meet `wf` (48 h
   TTLs; 1 h, 22 h and 12 h intervals; 5 min bootstrap; a 60 s pending timeout; 20 nodes per bucket) is trusted by
   inspection. KG10 becomes that row.

The spec is unchanged. Result: 756 items, 0 errors, no automatically chosen triggers.

**The checks.**
- Two regression tests in the port's behaviour tests. `config_keeps_only_usable_durations` sets every duration to
  zero or `Duration::MAX` and checks what the configuration holds: on upstream it fails at once (a zero interval is
  kept). `huge_record_ttl_survives_a_put` is KAD-13 end to end: node 1 with `record_ttl = Duration::MAX` receives a
  PUT from node 0. On upstream node 1 panics, "overflow when adding duration to instant"; on the fixed port it stores
  the record.
- Upstream's suite passes with the fourteen regression tests (87 + 4).
- The findings' witnesses: `job_interval` (KAD-11), `pending_timeout` (KAD-12) and `remote_ttl` (KAD-13) report no
  panic on the fork, where upstream panics in every non-control case; the controls are the same.
- The first cut's witnesses and the lifecycle differential are the same as after KAD-07.

### KAD-02 (KG37): a reply from an ended query phase

**The bug.** Some queries run in phases under one public identifier: a bootstrap looks up the node's own key, then
one key per farther bucket; a publication looks up the closest peers, then stores at them. The handler tags each
request with the `QueryId` and hands it back with the outcome, and the behaviour matches the outcome to the query by
that identifier alone. A request of a phase that has ended (it timed out, or the application called `finish`) is not
cancelled. If the next phase contacts the same peer, the old request's reply is taken as that peer's answer for the
new phase's target.

**The code** (`query.rs`, `handler.rs`, `behaviour.rs`), following the first cut's corrected source:
- A `Query` has a `phase`: 0 when it starts, the finished query's phase plus one when `query_finished` or
  `query_timeout` continues it under the same identifier (`continue_iter_closest`, `continue_fixed` take it).
- Requests carry a `QueryPhaseId { query, phase }` (`query.request_id()`) through the handler in place of the
  `QueryId`; the handler is unchanged otherwise (the type of the token it stores and hands back).
- The dispatcher checks every outcome (a reply or an error) first:

```rust
if let Some(id) = response_id {                       // the token of a FindNodeRes, GetRecordRes, ..., QueryError
    if let Some(query) = self.queries.get(&id.query) {
        if query.phase != id.phase {
            return;                                   // an outcome of an ended phase: dropped
        }
    }
}
```

The public identifier is unchanged across phases, as #1567 wants. The first cut drew a fresh generation from the
query-identifier counter; here the phase is a per-query counter, because the proof numbers the spec's queries by that
counter and a generation drawn from it would leave gaps.

**The proof.** The gate was `transport::axiom_phase_reply_gate`: the request a lookup reply answers is of the query's
current step. It is deleted. In its place:
1. `pq_ok` makes a lookup's phase its spec step. A new query starts at phase 0 and step 0. A bootstrap's next phase
   is `EndStep { finish: true }` (the step stays) and `Continue` (the step goes up by one), and the continuation's
   phase is the finished phase's plus one.
2. `axiom_response`, the trusted contract of a response event (KG2), states one more fact: the step of the request
   the event answers is the phase in its token. The handler hands back the token it was given, and the behaviour
   gives a request its query's phase (`to_request(query.request_id())`), which `pq_ok` makes the step. The second
   half is true by the code but not tracked by the ghost state (the issued requests record a step, not a token), so it
   sits in the trusted contract with the first.
3. The dispatcher's check gives the response lemmas (`lemma_response`, `lemma_put_ack`, `log_response`, ...) that the
   query, if it is in the pool, has the token's phase. With 1 and 2 that is the request's step: what the axiom assumed.
4. `keeps` and the pool relations (`info_changed`, `responded`, `put_responded`, the address-book frame) carry the
   phase, which nothing but a continuation changes.
5. A phase counter's overflow is excluded as the other counters are (KG17, `axiom_phase_bounded`).

The spec is unchanged. Result: 759 items, 0 errors, no automatically chosen triggers. The KG37 row is gone.

**The checks.**
- A regression test (`reply_of_an_ended_phase_is_dropped`, the first cut's bootstrap witness as a test): a bootstrap
  with one peer, `finish` on its first phase, then the first phase's reply. On unmodified upstream the next phase
  counts it as a success and the test fails. On the fixed port it is dropped.
- Upstream's suite passes with the fifteen regression tests (88 + 4), the handler's tests included.
- The first cut's witnesses: `BOOTSTRAP previous_phase_response_accepted=false` (was `true`), and
  `PUT_VALUE discovery/store ... fresh_phase=true valid_ack_succeeded=true`: the store phase has a fresh token and a
  matching acknowledgement still succeeds. `BOOTSTRAP_TIMEOUT` (a timeout ends the phase, no `finish`), compared by
  hand because it depends on timing: `previous_phase_response_accepted=false` in 3 of 3 runs, `true` on upstream.
- The lifecycle differential is the same as after KAD-11/12/13.

### KAD-01 (KG28): a reply not checked against its request

**The bug.** The handler hands every reply to the behaviour with the token of the request whose stream it came on,
and upstream says what is missing: `process_kad_response`, "TODO: must check that the response corresponds to the
request". The behaviour does not check either. A reply of another kind is taken as the answer (a FIND_NODE reply to
a GET_VALUE request counts as a success); a GET_VALUE reply's record for another key is reported as found; a
PUT_VALUE echo of another key or value counts toward the publication's quorum.

**The code** (`behaviour.rs`, `QueryInfo::matches_response` and the dispatcher):

```rust
fn matches_response(&self, event: &HandlerEvent) -> bool {
    match (self, event) {
        (QueryInfo::GetRecord { key, .. }, HandlerEvent::GetRecordRes { record, .. }) =>
            match record { Some(r) => key_eq(&r.key, key), None => true },
        (QueryInfo::GetProviders { .. }, HandlerEvent::GetProvidersRes { .. }) => true,
        (QueryInfo::PutRecord { record, phase: PutRecordPhase::PutRecord { .. }, .. }, HandlerEvent::PutRecordRes { key, value, .. }) =>
            key_eq(key, &record.key) && *value == record.value,
        // the lookups (a node lookup, a bootstrap phase, a publication's lookup phase): a FIND_NODE reply
        (QueryInfo::GetClosestPeers { .. } | .., HandlerEvent::FindNodeRes { .. }) => true,
        (_, HandlerEvent::QueryError { .. }) => true,
        _ => false,
    }
}

// the dispatcher, after KAD-02's phase check: a reply that does not match is the request's failure
let event = if mismatch { HandlerEvent::QueryError { error: HandlerQueryErr::UnexpectedMessage, query_id: id } } else { event };
```

The check is made against the query in its current phase, which KAD-02's phase check guarantees is the phase of the
request answered. A mismatched reply is then handled exactly as an unexpected message from the handler is: the
request fails (`on_failure`), which is also the spec's `RecvMismatch`. The first cut checked in the behaviour too.

**The proof.** The gate was `transport::axiom_response_gate`'s remaining half: a reply matches the request it answers
(`request_matches`). It is deleted. The match now follows from the check, in three parts:
1. *The spec's own invariant.* `node_inv::step_ok`, part of the spec's proof (not of its model), gains a clause: a
   request of its query's current step has the kind the query sends at that step (`step_kind`, `request_for`'s). It is
   proved for every node step: most keep a query's kind and step (`lemma_step_frame`), a send issues a request of the
   step's kind, and `Continue` moves the query to the next step.
2. *The code's side.* `lemma_reply_kind`: from `pq_ok` (the code's query info and the spec query's kind) and the
   check's spec form (`body_matches`, which the response lemmas now require), the reply matches `step_kind`.
3. *The step.* KAD-02 made the answered request's step the query's current step (for lookups). A record publication's
   store phase needs it too, so `pq_ok`'s phase clause now covers record publications (their phase is 0, then 1, as
   their step).

A mismatched reply goes the way of a `QueryError`, whose proof (the spec's `RequestFailed`) is unchanged. The spec's
model is unchanged. Result: 760 items, 0 errors, no automatically chosen triggers. The KG28 row is gone.

**The checks.**
- A regression test (`reply_that_does_not_answer_its_request_fails_it`): a FIND_NODE reply to a GET_VALUE request
  must count as a failure, and a GET_VALUE reply with a record for another key must not be reported. On unmodified
  upstream the first already fails (one success, no failure). On the fixed port both hold.
- Upstream's suite passes with the sixteen regression tests (89 + 4).
- The first cut's witnesses: `GET_VALUE matching_key=false: FoundRecord=false`; the three mismatched `PUT_VALUE`
  echoes no longer meet a quorum of one; `GET_VALUE wrong_response_kind success=0 failure=1`. The matching controls are
  unchanged. Every first-cut witness line of a fixed finding now prints the first cut's corrected outcome.
- The lifecycle differential is the same as after KAD-02.

### KAD-17 (KG27): a client-mode peer the node dialed enters the routing table

**The bug.** A connection's handler reports `ProtocolConfirmed` once it knows the remote serves Kademlia, and the
behaviour then puts the remote into the routing table with the address it dialed. The handler also concluded this
from the first *inbound* Kademlia stream ("we know that the remote is configured with the same protocol name"). But a
client-mode peer opens Kademlia streams too, to run its own lookups; it only refuses inbound ones. So a server-mode
node that dials a client, which then looks something up through it, inserts the client. The IPFS kad-dht specification
says clients are never included in a routing table.

**The code** (`handler.rs`, `on_fully_negotiated_inbound`): the block that set the protocol status to "supported" is
removed. The protocol is still confirmed when a stream the node opened is accepted
(`on_fully_negotiated_outbound`), and when the remote advertises the protocol (`RemoteProtocolsChange`, from
identify); a client-mode peer does neither.

The cost: without identify, a server-mode peer that only opens streams to the node is no longer inserted on that
evidence alone. It is inserted once the node opens a Kademlia stream to it, or once identify reports its protocols.
rust-libp2p's documentation asks for identify to be hooked up, and upstream's own client/server mode tests, which do
so, pass unchanged.

**The proof.** The handler lies outside the verified code (KG20), so no proof changes. The gate was an axiom,
`transport::axiom_confirmed_server`: a peer that confirms the protocol on a connection the node dialed runs in server
mode. It stays, but its standing changes. Before the fix the handler broke it (a code violation, the user's ruling of
2026-10-07); now it is true of the handler and of peers that follow the kad-dht specification. KG27 is a trusted row
like KG2, not a code violation. Result: 760 items, 0 errors.

**The checks.**
- A regression test (`dialed_client_that_queries_stays_out_of_the_table`, the witness's `client_queries` case): X in
  server mode dials C in client mode, and C runs a lookup through X. On unmodified upstream C enters X's table and the
  test fails. On the fixed port it stays out.
- Upstream's suite passes with the seventeen regression tests (90 + 4), the client/server mode tests included.
- The finding's witness (`client_mode`, no identify): `client_queries` now prints `routing_updated_c=false
  c_in_x_table=false`. The server-mode control is not inserted either, the cost above.
- The first cut's witnesses and the lifecycle differential are the same as after KAD-01.
